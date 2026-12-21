local KEYWORDS = {
	abstract = true,
	as = true,
	codata = true,
	coinductive = true,
	constructor = true,
	data = true,
	["do"] = true,
	["eta-equality"] = true,
	field = true,
	forall = true,
	hiding = true,
	import = true,
	["in"] = true,
	inductive = true,
	infix = true,
	infixl = true,
	infixr = true,
	instance = true,
	interleaved = true,
	let = true,
	macro = true,
	module = true,
	mutual = true,
	["no-eta-equality"] = true,
	opaque = true,
	open = true,
	overlap = true,
	pattern = true,
	postulate = true,
	primitive = true,
	private = true,
	public = true,
	quote = true,
	quoteTerm = true,
	record = true,
	renaming = true,
	rewrite = true,
	syntax = true,
	tactic = true,
	to = true,
	unfolding = true,
	unquote = true,
	unquoteDecl = true,
	unquoteDef = true,
	using = true,
	variable = true,
	where = true,
	with = true,
}

local BUILTIN_CONSTRUCTORS = {
	just = true,
	nothing = true,
	yes = true,
	no = true,
	refl = true,
	tt = true,
	["true"] = true,
	["false"] = true,
	["inj₁"] = true,
	["inj₂"] = true,
}

local function escape_html(text)
	return (text:gsub("&", "&amp;")
		:gsub("<", "&lt;")
		:gsub(">", "&gt;"))
end

local function span(class_name, text)
	return '<span class="' .. class_name .. '">' .. escape_html(text) .. '</span>'
end

local function is_whitespace(c)
	return c == " " or c == "\t" or c == "\n" or c == "\r"
end

local function is_delimiter(c)
	return c == "(" or c == ")" or c == "{" or c == "}"
		or c == "[" or c == "]" or c == ";" or c == ","
		or c == "@" or c == "."
end

local function is_ident(text)
	local first = true
	for _, cp in utf8.codes(text) do
		if first then
			if not ((cp >= 65 and cp <= 90) or (cp >= 97 and cp <= 122) or cp == 95) then
				return false
			end
			first = false
		else
			local ok = (cp >= 48 and cp <= 57)
				or (cp >= 65 and cp <= 90)
				or (cp >= 97 and cp <= 122)
				or cp == 95 or cp == 39 or cp == 45
				or (cp >= 0x2080 and cp <= 0x209C)
				or (cp >= 0x1D62 and cp <= 0x1D6A)
			if not ok then
				return false
			end
		end
	end
	return not first
end

local function is_universe(text)
	local rest
	if text:sub(1, 3) == "Set" then
		rest = text:sub(4)
	elseif text:sub(1, 4) == "Prop" then
		rest = text:sub(5)
	else
		return false
	end
	for _, cp in utf8.codes(rest) do
		if not ((cp >= 48 and cp <= 57) or (cp >= 0x2080 and cp <= 0x209C)) then
			return false
		end
	end
	return true
end

local function collect_info(text, info)
	local in_data = false
	local in_record = false
	local in_fields = false

	for line in (text .. "\n"):gmatch("(.-)\n") do
		local trimmed = line:match("^%s*(.-)%s*$")
		if trimmed ~= "" then
			if line:match("^%s") then
				if in_fields then
					local field = line:match("^%s+([%a_][%w_'-]*)%s*:")
					if field and not KEYWORDS[field] then
						info.fields[field] = true
					end
				elseif in_record and trimmed == "field" then
					in_fields = true
				end
				if in_data and line:match("^  %S") then
					local constructor = trimmed:match("^([%a_][%w_'-]*)[%s:]")
					if constructor and not KEYWORDS[constructor] then
						info.constructors[constructor] = true
					end
				end
				local record_constructor = trimmed:match("^constructor%s+([%a_][%w_'-]*)")
				if record_constructor then
					info.constructors[record_constructor] = true
				end
			else
				in_data = false
				in_record = false
				in_fields = false
				if trimmed:match("^data%s") then
					in_data = true
				elseif trimmed:match("^record%s") then
					in_record = true
				end
				local record_constructor = trimmed:match("^constructor%s+([%a_][%w_'-]*)")
				if record_constructor then
					info.constructors[record_constructor] = true
				end
			end

			local name = line:match("^%s*([%a_][%w_'-]*)%s*:")
			if name and not KEYWORDS[name] then
				if in_fields then
					info.fields[name] = true
				else
					info.functions[name] = true
				end
			end

			local module_name = trimmed:match("^module%s+([%a_][%w_'-]*)")
			if module_name then
				info.modules[module_name] = true
			end
		end
	end
end

local function highlight_token(token, info)
	if KEYWORDS[token] then
		return span("kw", token)
	end
	if is_universe(token) then
		return span("dt", token)
	end
	if token:match("^%d+$") then
		return span("dv", token)
	end
	if is_ident(token) then
		if info.modules[token] then
			return span("im", token)
		end
		if info.fields[token] then
			return span("at", token)
		end
		if info.constructors[token] or BUILTIN_CONSTRUCTORS[token] then
			return span("cn", token)
		end
		if info.functions[token] then
			return span("fu", token)
		end
		if token:match("^[A-Z]") then
			return span("dt", token)
		end
		return span("va", token)
	end
	return span("op", token)
end

local function highlight_agda(text, info)
	local out = {}
	local i = 1
	local n = #text

	local function emit(token)
		out[#out + 1] = highlight_token(token, info)
	end

	while i <= n do
		local c = text:sub(i, i)
		local two = text:sub(i, i + 1)
		local three = text:sub(i, i + 2)

		if is_whitespace(c) then
			out[#out + 1] = c
			i = i + 1
		elseif two == "--" then
			local newline = text:find("\n", i, true)
			local stop = newline and (newline - 1) or n
			out[#out + 1] = span("co", text:sub(i, stop))
			i = stop + 1
		elseif three == "{-#" then
			local close = text:find("#-}", i + 3, true)
			local stop = close and (close + 1) or n
			out[#out + 1] = span("pp", text:sub(i, stop))
			i = stop + 1
		elseif two == "{-" then
			local depth = 0
			local j = i
			while j <= n do
				local pair = text:sub(j, j + 1)
				if pair == "{-" then
					depth = depth + 1
					j = j + 2
				elseif pair == "-}" then
					depth = depth - 1
					j = j + 2
					if depth == 0 then
						break
					end
				else
					j = j + 1
				end
			end
			local stop = math.min(j - 1, n)
			out[#out + 1] = span("co", text:sub(i, stop))
			i = stop + 1
		elseif two == "{!" then
			local close = text:find("!}", i + 2, true)
			local stop = close and (close + 1) or n
			out[#out + 1] = span("al", text:sub(i, stop))
			i = stop + 1
		elseif c == '"' then
			local j = i + 1
			while j <= n do
				local ch = text:sub(j, j)
				if ch == "\\" then
					j = j + 2
				elseif ch == '"' then
					j = j + 1
					break
				else
					j = j + 1
				end
			end
			local stop = math.min(j - 1, n)
			out[#out + 1] = span("st", text:sub(i, stop))
			i = stop + 1
		elseif c == "'" then
			local literal = text:match("^'(\\.|[^'\\])'", i)
			if literal then
				local stop = i + #literal + 1
				out[#out + 1] = span("st", text:sub(i, stop))
				i = stop + 1
			else
				local j = i
				while j <= n and not is_whitespace(text:sub(j, j))
					and not is_delimiter(text:sub(j, j)) do
					j = j + 1
				end
				emit(text:sub(i, j - 1))
				i = j
			end
		elseif three == "..." then
			out[#out + 1] = span("op", three)
			i = i + 3
		elseif is_delimiter(c) then
			out[#out + 1] = escape_html(c)
			i = i + 1
		else
			local j = i
			while j <= n do
				local ch = text:sub(j, j)
				if is_whitespace(ch) or is_delimiter(ch) or ch == '"' then
					break
				end
				local pair = text:sub(j, j + 1)
				if pair == "--" or pair == "{-" or pair == "{!" then
					break
				end
				j = j + 1
			end
			emit(text:sub(i, j - 1))
			i = j
		end
	end

	return table.concat(out)
end

local function is_agda(element)
	for _, class in ipairs(element.classes) do
		if class == "agda" then
			return true
		end
	end
	return false
end

local function render_code_block(element, info)
	local html = '<div class="sourceCode"><pre class="sourceCode agda">'
		.. '<code class="sourceCode agda">'
		.. highlight_agda(element.text, info)
		.. "</code></pre></div>"
	return pandoc.RawBlock("html", html)
end

local function collect_document(doc)
	local info = {
		constructors = {},
		fields = {},
		functions = {},
		modules = {},
	}
	doc:walk({
		CodeBlock = function(element)
			if is_agda(element) then
				collect_info(element.text, info)
			end
		end,
	})
	return info
end

return {
	{
		Pandoc = function(doc)
			local info = collect_document(doc)
			return doc:walk({
				CodeBlock = function(element)
					if is_agda(element) then
						return render_code_block(element, info)
					end
				end,
			})
		end,
	},
}
