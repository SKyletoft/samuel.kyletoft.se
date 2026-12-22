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

local function trim(text)
	return (text:match("^%s*(.-)%s*$"))
end

local function collect_imports(text, info)
	for list in text:gmatch("using%s*%(([^)]*)%)") do
		for entry in list:gmatch("[^;]+") do
			local name = trim(entry)
			if name ~= "" and not KEYWORDS[name] then
				if name:match("[A-Za-z]")
					and not name:match("^_")
					and not BUILTIN_CONSTRUCTORS[name]
				then
					local first = name:sub(1, 1)
					if first < "A" or first > "Z" then
						info.functions[name] = true
					end
				end
			end
		end
	end
end

local function collect_info(text, info)
	local in_data = false
	local in_record = false
	local in_fields = false

	for line in (text .. "\n"):gmatch("(.-)\n") do
		local trimmed = trim(line)
		if trimmed ~= "" and not trimmed:match("^%-%-") then
			local indented = line:match("^%s") ~= nil
			if not indented then
				in_data = false
				in_record = false
				in_fields = false

				local module_name = trimmed:match("^module%s+([%w_'-]+)")
				if module_name then
					info.modules[module_name] = true
				end

				local data_name = trimmed:match("^data%s+([^%s:{]+)")
				if data_name then
					info.types[data_name] = true
					in_data = true
				end

				local record_name = trimmed:match("^record%s+([^%s:{]+)")
				if record_name then
					info.types[record_name] = true
					in_record = true
				end

				local is_header = trimmed:match("^module%s")
					or trimmed:match("^open%s")
					or trimmed:match("^import%s")
					or trimmed:match("^variable%s")
					or trimmed:match("^infix")
					or trimmed:match("^postulate%s")
					or trimmed:match("^mutual%s")
					or trimmed:match("^private%s")
					or trimmed:match("^abstract%s")
				if not data_name and not record_name and not is_header then
					local name = trimmed:match("^([^%s:]+)%s*:")
					if name and not KEYWORDS[name] and #name > 1 then
						info.functions[name] = true
					end
				end
			else
				if in_data then
					if not trimmed:match("^%-%-") then
						local constructor = line:match("^  ([^%s:]+)%s*:")
						if constructor and not KEYWORDS[constructor] then
							info.constructors[constructor] = true
						end
					end
				end
				if in_record then
					if trimmed == "field" then
						in_fields = true
					end
					local record_constructor = trimmed:match("^constructor%s+([^%s:]+)")
					if record_constructor then
						info.constructors[record_constructor] = true
					end
					if in_fields then
						local field = line:match("^    ([^%s:]+)%s*:")
						if field and not KEYWORDS[field] then
							info.fields[field] = true
						end
					end
				end
			end
		end
	end

	collect_imports(text, info)
end

local function tokenize(text)
	local lines = { {} }

	local function add_token(value, kind)
		if value == "" then
			return
		end
		local start = 1
		while true do
			local newline = value:find("\n", start, true)
			local part = newline and value:sub(start, newline - 1) or value:sub(start)
			if part ~= "" then
				local line = lines[#lines]
				line[#line + 1] = { text = part, kind = kind }
			end
			if not newline then
				break
			end
			lines[#lines + 1] = {}
			start = newline + 1
		end
	end

	local i = 1
	local n = #text
	while i <= n do
		local c = text:sub(i, i)
		local two = text:sub(i, i + 1)
		local three = text:sub(i, i + 2)

		if is_whitespace(c) then
			local j = i + 1
			while j <= n and is_whitespace(text:sub(j, j)) do
				j = j + 1
			end
			add_token(text:sub(i, j - 1), "ws")
			i = j
		elseif two == "--" then
			local newline = text:find("\n", i, true)
			local stop = newline and (newline - 1) or n
			add_token(text:sub(i, stop), "comment")
			i = stop + 1
		elseif three == "{-#" then
			local close = text:find("#-}", i + 3, true)
			local stop = close and (close + 1) or n
			add_token(text:sub(i, stop), "pragma")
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
			add_token(text:sub(i, stop), "comment")
			i = stop + 1
		elseif two == "{!" then
			local close = text:find("!}", i + 2, true)
			local stop = close and (close + 1) or n
			add_token(text:sub(i, stop), "alert")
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
			add_token(text:sub(i, stop), "string")
			i = stop + 1
		elseif c == "'" then
			local _, literal_end = text:find("^'(\\.|[^'\\])'", i)
			if literal_end then
				add_token(text:sub(i, literal_end), "string")
				i = literal_end + 1
			else
				local j = i
				while j <= n and not is_whitespace(text:sub(j, j))
					and not is_delimiter(text:sub(j, j)) do
					j = j + 1
				end
				add_token(text:sub(i, j - 1), "word")
				i = j
			end
		elseif three == "..." then
			add_token(three, "word")
			i = i + 3
		elseif is_delimiter(c) then
			add_token(c, "delim")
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
			add_token(text:sub(i, j - 1), "word")
			i = j
		end
	end

	return lines
end

local function line_info(tokens)
	local indent = 0
	local seen = false
	for _, token in ipairs(tokens) do
		if token.kind == "ws" then
			if not seen then
				indent = indent + #token.text:gsub("[^\t ]", "")
			end
		else
			seen = true
			break
		end
	end
	local sig = {}
	for _, token in ipairs(tokens) do
		if token.kind == "word" or token.kind == "delim" then
			sig[#sig + 1] = token
		end
	end
	return indent, sig
end

local function is_binder_candidate(text)
	if text == "" or text == "_" then
		return false
	end
	local first = text:byte(1)
	if not ((first >= 97 and first <= 122) or first == 95) then
		return false
	end
	if first == 95 and text:sub(-1) == "_" then
		return false
	end
	if KEYWORDS[text] or is_universe(text) then
		return false
	end
	return true
end

local function is_local_function_name(text)
	if is_binder_candidate(text) then
		return true
	end
	return text:match("^[A-Z]") ~= nil and is_ident(text)
end

local function is_operator_name(text)
	if text == "" then
		return false
	end
	if text:sub(1, 1) == "_" and text:sub(-1) == "_" then
		return true
	end
	return not text:match("[A-Za-z]")
end

local function is_symbolic_operator(text)
	return not KEYWORDS[text] and not is_binder_candidate(text)
		and not is_universe(text) and text ~= "..."
end

local function is_constructor_name(text, info)
	return info.constructors[text] or BUILTIN_CONSTRUCTORS[text]
end

local CLOSE_FOR = { ["("] = ")", ["{"] = "}", ["["] = "]" }

local function find_close(tokens, open_index)
	local open_text = tokens[open_index].text
	local close_text = CLOSE_FOR[open_text]
	if not close_text then
		return nil
	end
	local depth = 0
	for i = open_index, #tokens do
		local token = tokens[i]
		if token.kind == "delim" then
			if token.text == open_text then
				depth = depth + 1
			elseif token.text == close_text then
				depth = depth - 1
				if depth == 0 then
					return i
				end
			end
		end
	end
	return nil
end

local function parse_binder_group(tokens, l, r, locals, allow_constructor, info)
	if l > r then
		return
	end
	local i = l
	while i <= r do
		local token = tokens[i]
		local text = token.text
		if token.kind == "delim" then
			if text == "(" or text == "{" or text == "[" then
				local close = find_close(tokens, i)
				if close and close <= r then
					parse_binder_group(tokens, i + 1, close - 1, locals, allow_constructor, info)
					i = close + 1
				else
					i = i + 1
				end
			elseif text == ":" then
				break
			else
				i = i + 1
			end
		elseif token.kind == "word" then
			if text == ":" then
				break
			elseif is_binder_candidate(text) then
				if allow_constructor or not is_constructor_name(text, info) then
					locals[text] = true
				end
				i = i + 1
			else
				i = i + 1
			end
		else
			i = i + 1
		end
	end
end

local function find_top_level(tokens, l, r, predicate)
	local depth = 0
	for i = l, r do
		local token = tokens[i]
		if token.kind == "delim" then
			if token.text == "(" or token.text == "{" or token.text == "[" then
				depth = depth + 1
			elseif token.text == ")" or token.text == "}" or token.text == "]" then
				depth = depth - 1
			end
		elseif token.kind == "word" and depth == 0 and predicate(token) then
			return i
		end
	end
	return nil
end

local function collect_type_binders(tokens, locals, local_funcs, info)
	local i = 1
	local n = #tokens
	while i <= n do
		local token = tokens[i]
		local text = token.text
		if token.kind == "word" and (text == "∀" or text == "forall") then
			local arrow = find_top_level(tokens, i + 1, n, function(t)
				return t.text == "→"
			end)
			if arrow then
				parse_binder_group(tokens, i + 1, arrow - 1, locals, true, info)
				i = arrow + 1
			else
				parse_binder_group(tokens, i + 1, n, locals, true, info)
				i = n + 1
			end
		elseif token.kind == "word" and text == "λ" then
			local next_token = tokens[i + 1]
			if next_token and next_token.kind == "delim" and next_token.text == "{" then
				local close = find_close(tokens, i + 1)
				if close then
					local seg_start = i + 2
					local arrow = nil
					local depth = 0
					for k = seg_start, close - 1 do
						local tk = tokens[k]
						if tk.kind == "delim" then
							if tk.text == "(" or tk.text == "{" or tk.text == "[" then
								depth = depth + 1
							elseif tk.text == ")" or tk.text == "}" or tk.text == "]" then
								depth = depth - 1
							end
						elseif tk.kind == "word" and tk.text == "→" and depth == 0 then
							arrow = k
							break
						end
					end
					if arrow then
						parse_binder_group(tokens, seg_start, arrow - 1, locals, false, info)
					end
					i = close + 1
				else
					i = i + 1
				end
			else
				local arrow = find_top_level(tokens, i + 1, n, function(t)
					return t.text == "→"
				end)
				if arrow then
					parse_binder_group(tokens, i + 1, arrow - 1, locals, false, info)
					i = arrow + 1
				else
					i = n + 1
				end
			end
		elseif token.kind == "word" and text == "∃" then
			local next_token = tokens[i + 1]
			if next_token and next_token.kind == "delim" and next_token.text == "[" then
				local close = find_close(tokens, i + 1)
				if close then
					parse_binder_group(tokens, i + 2, close - 1, locals, true, info)
					i = close + 1
				else
					i = i + 1
				end
			else
				i = i + 1
			end
		elseif token.kind == "delim" and (text == "(" or text == "{") then
			local close = find_close(tokens, i)
			if close then
				local colon = find_top_level(tokens, i + 1, close - 1, function(t)
					return t.text == ":"
				end)
				if colon then
					parse_binder_group(tokens, i + 1, colon - 1, locals, true, info)
				end
			end
			i = i + 1
		else
			i = i + 1
		end
	end
end

local function region_sig_tokens(region)
	local tokens = {}
	for _, line in ipairs(region.lines) do
		for _, token in ipairs(line.sig) do
			tokens[#tokens + 1] = token
		end
	end
	return tokens
end

local function detect_region_kind(region)
	local first_line = region.lines[1]
	if not first_line or #first_line.sig == 0 then
		return "header"
	end
	local first = first_line.sig[1]
	local first_text = first.text
	if first.kind == "word" then
		if first_text == "data" or first_text == "record" then
			return "type"
		end
		if first_text == "module" or first_text == "open" or first_text == "import"
			or first_text == "variable" or first_text == "infix"
			or first_text == "infixl" or first_text == "infixr"
			or first_text == "postulate" or first_text == "mutual"
			or first_text == "private" or first_text == "abstract"
		then
			return "header"
		end
	end
	local depth = 0
	for i = 2, #first_line.sig do
		local token = first_line.sig[i]
		if token.kind == "delim" then
			if token.text == "(" or token.text == "{" or token.text == "[" then
				depth = depth + 1
			elseif token.text == ")" or token.text == "}" or token.text == "]" then
				depth = depth - 1
			end
		elseif token.kind == "word" and depth == 0 then
			if token.text == ":" then
				return "signature"
			elseif token.text == "=" or token.text == "with" then
				return "clause"
			end
		end
	end
	return "clause"
end

local function collect_with_patterns(region, locals, info)
	for _, line in ipairs(region.lines) do
		local sig = line.sig
		if #sig >= 2 and sig[1].kind == "word" and sig[1].text == "..."
			and sig[2].text == "|"
		then
			local stop = nil
			for i = 3, #sig do
				local token = sig[i]
				if token.kind == "word" and (token.text == "=" or token.text == "with") then
					stop = i
					break
				end
			end
			local last = (stop and (stop - 1)) or #sig
			parse_binder_group(sig, 3, last, locals, false, info)
		end
	end
end

local function collect_with_aliases(region, locals)
	for _, line in ipairs(region.lines) do
		local sig = line.sig
		local with_index = nil
		for i, token in ipairs(sig) do
			if token.kind == "word" and token.text == "with" then
				with_index = i
				break
			end
		end
		if with_index then
			for i = with_index + 1, #sig do
				local token = sig[i]
				if token.kind == "word" and token.text == "in" then
					local alias = sig[i + 1]
					if alias and alias.kind == "word" and is_binder_candidate(alias.text) then
						locals[alias.text] = true
					end
					break
				end
			end
		end
	end
end

local function prescan_local_functions(region, funcs)
	local stop_line = 0
	local found_stop = false
	local depth = 0
	for line_index, line in ipairs(region.lines) do
		for _, token in ipairs(line.sig) do
			if token.kind == "delim" then
				if token.text == "(" or token.text == "{" or token.text == "[" then
					depth = depth + 1
				elseif token.text == ")" or token.text == "}" or token.text == "]" then
					depth = depth - 1
				end
			elseif token.kind == "word" and depth == 0
				and (token.text == "=" or token.text == ":"
					or token.text == "with" or token.text == "where")
			then
				stop_line = line_index
				found_stop = true
				break
			end
		end
		if found_stop then
			break
		end
	end

	for line_index, line in ipairs(region.lines) do
		if line_index > stop_line then
			local sig = line.sig
			local start = 1
			if sig[1] and sig[1].kind == "word" and sig[1].text == "let" then
				start = 2
			end
			if start <= #sig then
				local stop = find_top_level(sig, start, #sig, function(t)
					return t.text == "="
				end)
				if stop then
					local lhs_count = stop - start
					local first = sig[start]
					if lhs_count >= 2 and first.kind == "word"
						and is_local_function_name(first.text)
					then
						funcs[first.text] = true
					end
				end
			end
		end
	end
end

local function parse_clause_lhs(region, region_toks, locals, funcs, info)
	local stop = find_top_level(region_toks, 1, #region_toks, function(t)
		return t.text == "=" or t.text == ":" or t.text == "with" or t.text == "where"
	end)
	if not stop then
		stop = #region_toks + 1
	end
	local first = region_toks[1]
	local second = region_toks[2]
	local pattern_start = 1
	if first and first.kind == "word" then
		if info.functions[first.text] or funcs[first.text] then
			pattern_start = 2
		elseif second and second.kind == "word"
			and is_symbolic_operator(second.text)
			and not is_constructor_name(second.text, info)
		then
			pattern_start = 1
		else
			pattern_start = 2
		end
	elseif first and first.kind == "delim" then
		pattern_start = 1
	else
		pattern_start = 2
	end
	parse_binder_group(region_toks, pattern_start, stop - 1, locals, false, info)
end

local function parse_binding_lhs(sig, l, r, info)
	local result = {
		locals = {},
		funcs = {},
		args = {},
		is_function = false,
	}
	if l > r then
		return result
	end
	local first = sig[l]
	if first.kind == "delim" then
		parse_binder_group(sig, l, r, result.locals, true, info)
		return result
	end
	local count = r - l + 1
	if first.kind == "word" and is_local_function_name(first.text) then
		if count > 1 then
			result.is_function = true
			result.funcs[first.text] = true
			parse_binder_group(sig, l + 1, r, result.args, false, info)
		else
			result.locals[first.text] = true
		end
	else
		parse_binder_group(sig, l, r, result.locals, true, info)
	end
	return result
end

local function merge_table(dst, src)
	for key in pairs(src) do
		dst[key] = true
	end
end

local function classify_token(text, ctx, qualified, info)
	if KEYWORDS[text] then
		return "kw"
	end
	if is_universe(text) then
		return "dt"
	end
	if text:match("^%d+$") then
		return "dv"
	end
	if qualified then
		if info.fields[text] then
			return "at"
		end
		if is_constructor_name(text, info) then
			return "cn"
		end
		if info.types[text] and is_ident(text) then
			return "dt"
		end
		if info.functions[text] and not is_operator_name(text) then
			return "fu"
		end
		if is_ident(text) then
			if text:match("^[A-Z]") then
				return "dt"
			end
			return "at"
		end
		return "op"
	end
	if ctx.funcs[text] then
		return "fu"
	end
	if ctx.locals[text] then
		return "va"
	end
	if info.fields[text] then
		return "at"
	end
	if is_constructor_name(text, info) then
		return "cn"
	end
	if info.types[text] and is_ident(text) then
		return "dt"
	end
	if info.functions[text] and not is_operator_name(text) then
		return "fu"
	end
	if is_ident(text) then
		if text:match("^[A-Z]") then
			return "dt"
		end
		return "va"
	end
	return "op"
end

local function make_context(ambient_locals, ambient_funcs, stack)
	local ctx = { locals = {}, funcs = {} }
	merge_table(ctx.locals, ambient_locals)
	merge_table(ctx.funcs, ambient_funcs)
	for _, entry in ipairs(stack) do
		merge_table(ctx.locals, entry.locals)
		merge_table(ctx.funcs, entry.funcs)
	end
	return ctx
end

local function classify_region(region, ambient_locals, ambient_funcs, info)
	local stack = {}
	local lines = region.lines

	local function find_let_index(sig)
		for i, token in ipairs(sig) do
			if token.kind == "word" and token.text == "let" then
				return i
			end
		end
		return nil
	end

	local function classify_slice(sig, from, to, ctx, state)
		if from > to then
			return
		end
		for i = from, to do
			local token = sig[i]
			if token.kind == "word" then
				local qualified = state.prev == "."
				token.cls = classify_token(token.text, ctx, qualified, info)
			end
			state.prev = token.text
		end
	end

	local function find_binding_stop(sig, from, to)
		local depth = 0
		for i = from, to do
			local token = sig[i]
			if token.kind == "delim" then
				if token.text == "(" or token.text == "{" or token.text == "[" then
					depth = depth + 1
				elseif token.text == ")" or token.text == "}" or token.text == "]" then
					depth = depth - 1
				end
			elseif token.kind == "word" and depth == 0 then
				if token.text == "=" or token.text == ":" then
					return i
				end
			end
		end
		return nil
	end

	local function classify_binding_line(sig, from, to, target_entry, state)
		local stop = find_binding_stop(sig, from, to)
		local old_ctx = make_context(ambient_locals, ambient_funcs, stack)
		if not stop then
			classify_slice(sig, from, to, old_ctx, state)
			return
		end
		local lhs = parse_binding_lhs(sig, from, stop - 1, info)
		local lhs_ctx = make_context(ambient_locals, ambient_funcs, stack)
		merge_table(lhs_ctx.locals, lhs.locals)
		merge_table(lhs_ctx.locals, lhs.args)
		merge_table(lhs_ctx.funcs, lhs.funcs)
		classify_slice(sig, from, stop - 1, lhs_ctx, state)
		classify_slice(sig, stop, stop, old_ctx, state)
		local rhs_ctx = make_context(ambient_locals, ambient_funcs, stack)
		if lhs.is_function then
			merge_table(rhs_ctx.locals, lhs.args)
		end
		classify_slice(sig, stop + 1, to, rhs_ctx, state)
		if target_entry then
			if lhs.is_function then
				merge_table(target_entry.funcs, lhs.funcs)
			else
				merge_table(target_entry.locals, lhs.locals)
			end
		end
	end

	for _, line in ipairs(lines) do
		local sig = line.sig
		if #sig > 0 then
			local state = { prev = nil }
			local first = sig[1]
			local starts_in = first.kind == "word" and first.text == "in"
			local top = stack[#stack]

			while top and not starts_in and line.indent <= top.indent do
				table.remove(stack)
				top = stack[#stack]
			end

			if starts_in then
				local ctx = make_context(ambient_locals, ambient_funcs, stack)
				classify_slice(sig, 1, #sig, ctx, state)
			else
				local let_index = find_let_index(sig)
				if let_index then
					local outer_entry = stack[#stack]
					if outer_entry and line.indent > outer_entry.indent then
						local prefix_stop = find_binding_stop(sig, 1, let_index - 1)
						if prefix_stop then
							local prefix = {}
							for i = 1, let_index - 1 do
								prefix[i] = sig[i]
							end
							local old_ctx = make_context(ambient_locals, ambient_funcs, stack)
							local lhs = parse_binding_lhs(prefix, 1, prefix_stop - 1, info)
							local lhs_ctx = make_context(ambient_locals, ambient_funcs, stack)
							merge_table(lhs_ctx.locals, lhs.locals)
							merge_table(lhs_ctx.locals, lhs.args)
							merge_table(lhs_ctx.funcs, lhs.funcs)
							classify_slice(prefix, 1, prefix_stop - 1, lhs_ctx, state)
							classify_slice(prefix, prefix_stop, prefix_stop, old_ctx, state)
							local rhs_ctx = make_context(ambient_locals, ambient_funcs, stack)
							if lhs.is_function then
								merge_table(rhs_ctx.locals, lhs.args)
							end
							classify_slice(prefix, prefix_stop + 1, #prefix, rhs_ctx, state)
							if lhs.is_function then
								merge_table(outer_entry.funcs, lhs.funcs)
							else
								merge_table(outer_entry.locals, lhs.locals)
							end
						else
							local ctx = make_context(ambient_locals, ambient_funcs, stack)
							classify_slice(sig, 1, let_index - 1, ctx, state)
						end
					else
						local ctx = make_context(ambient_locals, ambient_funcs, stack)
						classify_slice(sig, 1, let_index - 1, ctx, state)
					end

					local entry = { indent = line.indent, locals = {}, funcs = {} }
					table.insert(stack, entry)
					local let_ctx = make_context(ambient_locals, ambient_funcs, stack)
					classify_slice(sig, let_index, let_index, let_ctx, state)
					if let_index < #sig then
						classify_binding_line(sig, let_index + 1, #sig, entry, state)
					end
				elseif top and line.indent > top.indent then
					local stop = find_binding_stop(sig, 1, #sig)
					if stop then
						classify_binding_line(sig, 1, #sig, top, state)
					else
						local ctx = make_context(ambient_locals, ambient_funcs, stack)
						classify_slice(sig, 1, #sig, ctx, state)
					end
				else
					local ctx = make_context(ambient_locals, ambient_funcs, stack)
					classify_slice(sig, 1, #sig, ctx, state)
				end
			end
		end
	end
end

local function highlight_agda(text, info)
	local lines = tokenize(text)
	local line_infos = {}
	local regions = {}
	local current = nil

	for i, tokens in ipairs(lines) do
		local indent, sig = line_info(tokens)
		local info_line = { tokens = tokens, sig = sig, indent = indent }
		line_infos[i] = info_line
		local first = sig[1]
		local starts_new = false
		if first and indent == 0 then
			if not (first.kind == "word" and first.text == "...") then
				starts_new = true
			end
		end
		if not first then
			starts_new = false
		end
		if starts_new then
			current = { lines = {} }
			regions[#regions + 1] = current
		elseif not current then
			if first then
				current = { lines = {} }
				regions[#regions + 1] = current
			end
		end
		if current then
			current.lines[#current.lines + 1] = info_line
		end
	end

	for _, region in ipairs(regions) do
		local kind = detect_region_kind(region)
		local region_toks = region_sig_tokens(region)
		local ambient_locals = {}
		local ambient_funcs = {}

		if kind == "type" or kind == "signature" then
			collect_type_binders(region_toks, ambient_locals, ambient_funcs, info)
		elseif kind == "clause" then
			collect_with_patterns(region, ambient_locals, info)
			prescan_local_functions(region, ambient_funcs)
			parse_clause_lhs(region, region_toks, ambient_locals, ambient_funcs, info)
			collect_with_aliases(region, ambient_locals)
			collect_type_binders(region_toks, ambient_locals, ambient_funcs, info)
		else
			collect_type_binders(region_toks, ambient_locals, ambient_funcs, info)
		end

		classify_region(region, ambient_locals, ambient_funcs, info)
	end

	local out = {}
	for line_index, tokens in ipairs(lines) do
		if line_index > 1 then
			out[#out + 1] = "\n"
		end
		for _, token in ipairs(tokens) do
			if token.kind == "ws" or token.kind == "delim" then
				out[#out + 1] = escape_html(token.text)
			elseif token.kind == "word" then
				out[#out + 1] = span(token.cls or "op", token.text)
			elseif token.kind == "comment" then
				out[#out + 1] = span("co", token.text)
			elseif token.kind == "pragma" then
				out[#out + 1] = span("pp", token.text)
			elseif token.kind == "alert" then
				out[#out + 1] = span("al", token.text)
			elseif token.kind == "string" then
				out[#out + 1] = span("st", token.text)
			else
				out[#out + 1] = escape_html(token.text)
			end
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
		types = {},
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
