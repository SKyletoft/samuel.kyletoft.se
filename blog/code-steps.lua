local states = {}
local step_number = 0

local function split_lines(text)
	text = text:gsub("\r\n", "\n"):gsub("\r", "\n")
	text = text:gsub("\n$", "")
	if text == "" then
		return {}
	end

	local lines = {}
	local position = 1
	while true do
		local newline = text:find("\n", position, true)
		if not newline then
			lines[#lines + 1] = text:sub(position)
			break
		end
		lines[#lines + 1] = text:sub(position, newline - 1)
		position = newline + 1
	end
	return lines
end

local function join_code(lines)
	local text = table.concat(lines, "\n")
	if lines[#lines] == "" then
		text = text .. "\n"
	end
	return text
end

local function escape_html(text)
	return (text:gsub("&", "&amp;")
		:gsub("<", "&lt;")
		:gsub(">", "&gt;")
		:gsub('"', "&quot;")
		:gsub("'", "&#39;"))
end

local function fail(file, message)
	error(string.format("code-step (block %d, %s): %s", step_number, file, message), 0)
end

local function parse_header(line, file)
	local old_start, old_count, new_start, new_count =
		line:match("^@@ %-(%d+),?(%d*) %+(%d+),?(%d*) @@")
	if not old_start then
		fail(file, "invalid hunk header: " .. line)
	end

	return tonumber(old_start),
		old_count == "" and 1 or tonumber(old_count),
		tonumber(new_start),
		new_count == "" and 1 or tonumber(new_count)
end

local function is_file_header(line)
	return line == ""
		or line:match("^diff %-%-git ")
		or line:match("^index ")
		or line:match("^%-%-%- ")
		or line:match("^%+%+%+ ")
		or line:match("^new file mode ")
		or line:match("^deleted file mode ")
		or line:match("^old mode ")
		or line:match("^new mode ")
		or line:match("^similarity index ")
		or line:match("^rename from ")
		or line:match("^rename to ")
end

local function apply_patch(file, current, patch_lines)
	local updated = current
	local delta = 0
	local added = {}
	local index = 1

	while index <= #patch_lines do
		local line = patch_lines[index]
		if line:match("^@@ ") then
			local old_start, old_count, _, new_count = parse_header(line, file)
			local old_chunk = {}
			local new_chunk = {}
			local added_offsets = {}
			local old_seen = 0
			local new_seen = 0

			index = index + 1
			while index <= #patch_lines and not patch_lines[index]:match("^@@ ") do
				local hunk_line = patch_lines[index]
				local prefix = hunk_line:sub(1, 1)
				local content = hunk_line:sub(2)

				if prefix == "\\" then
				elseif hunk_line == "" then
					old_chunk[#old_chunk + 1] = ""
					new_chunk[#new_chunk + 1] = ""
					old_seen = old_seen + 1
					new_seen = new_seen + 1
				elseif prefix == " " then
					old_chunk[#old_chunk + 1] = content
					new_chunk[#new_chunk + 1] = content
					old_seen = old_seen + 1
					new_seen = new_seen + 1
				elseif prefix == "-" then
					old_chunk[#old_chunk + 1] = content
					old_seen = old_seen + 1
				elseif prefix == "+" then
					new_chunk[#new_chunk + 1] = content
					added_offsets[#added_offsets + 1] = {
						offset = #new_chunk,
						text = content,
					}
					new_seen = new_seen + 1
				else
					fail(file, "invalid hunk line: " .. hunk_line)
				end
				index = index + 1
			end

			if old_seen ~= old_count then
				fail(file, string.format(
					"hunk header says %d old lines, found %d", old_count, old_seen))
			end
			if new_seen ~= new_count then
				fail(file, string.format(
					"hunk header says %d new lines, found %d", new_count, new_seen))
			end

			local position
			if old_count == 0 then
				position = old_start + delta
			else
				position = old_start - 1 + delta
			end

			if position < 0 or position + old_count > #updated then
				fail(file, string.format("hunk at old line %d is outside the file", old_start))
			end

			for offset = 1, old_count do
				if updated[position + offset] ~= old_chunk[offset] then
					fail(file, string.format(
						"hunk does not match the current file at old line %d", old_start + offset - 1))
				end
			end

			local result = {}
			for offset = 1, position do
				result[#result + 1] = updated[offset]
			end
			for offset = 1, #new_chunk do
				result[#result + 1] = new_chunk[offset]
			end
			for offset = position + old_count + 1, #updated do
				result[#result + 1] = updated[offset]
			end

			for _, entry in ipairs(added_offsets) do
				added[#added + 1] = {
					line = position + entry.offset,
					text = entry.text,
				}
			end

			updated = result
			delta = delta + new_count - old_count
		elseif is_file_header(line) then
			index = index + 1
		else
			fail(file, "expected a hunk header, found: " .. line)
		end
	end

	return updated, added
end

local function group_additions(added)
	table.sort(added, function(a, b) return a.line < b.line end)

	local groups = {}
	local previous_line
	for _, entry in ipairs(added) do
		local group = groups[#groups]
		if not group or entry.line ~= previous_line + 1 then
			group = {}
			groups[#groups + 1] = group
		end
		group[#group + 1] = entry.text
		previous_line = entry.line
	end

	return groups
end

local function render_step(element, file, language_classes)
	local text = element.text
	local patch_lines = split_lines(text)
	if #patch_lines == 0 then
		fail(file, "empty diff")
	end

	local current = states[file] or {}
	local updated, added = apply_patch(file, current, patch_lines)
	states[file] = updated

	local groups = group_additions(added)
	local additions = {}

	for group_index, group in ipairs(groups) do
		if group_index > 1 then
			additions[#additions + 1] = pandoc.RawBlock(
				"html", '<div class="code-step-gap" aria-hidden="true">⋯</div>')
		end
		additions[#additions + 1] = pandoc.CodeBlock(
			join_code(group), pandoc.Attr("", language_classes))
	end

	if #groups == 0 then
		additions[#additions + 1] = pandoc.RawBlock(
			"html", '<div class="code-step-empty">No added lines</div>')
	end

	local full = {}
	if #updated == 0 then
		full[#full + 1] = pandoc.RawBlock(
			"html", '<div class="code-step-empty">Empty file</div>')
	else
		full[#full + 1] = pandoc.CodeBlock(
			join_code(updated), pandoc.Attr("", language_classes))
	end

	local escaped_file = escape_html(file)
	local button = pandoc.RawBlock("html", string.format(
		'<button class="code-step-toggle" type="button" aria-expanded="false" '
		.. 'aria-label="Show full file: %s">Show full file</button>', escaped_file))

	return pandoc.Div({
		button,
		pandoc.Div(additions, pandoc.Attr("", { "code-step-additions" })),
		pandoc.Div(full, pandoc.Attr("", { "code-step-full" })),
	}, pandoc.Attr("", { "code-step" }, { ["data-file"] = file }))
end

local function append_hint(lines, hint)
	if #lines > 0 and lines[#lines] ~= "" then
		lines[#lines + 1] = ""
	end
	lines[#lines + 1] = hint
end

local function render_marked_block(element)
	local lines = split_lines(element.text)
	local closed_lines = {}
	local full_lines = {}
	local hiding = false
	local saw_marker = false

	for _, line in ipairs(lines) do
		if line:match("^%s*%-%- ## hide start%s*$") then
			if hiding then
				error("marked code block: nested hide start marker", 0)
			end
			hiding = true
			saw_marker = true
		elseif line:match("^%s*%-%- ## hide end%s*$") then
			if not hiding then
				error("marked code block: hide end marker without hide start", 0)
			end
			hiding = false
			saw_marker = true
		else
			if not hiding then
				closed_lines[#closed_lines + 1] = line
			end
			full_lines[#full_lines + 1] = line
		end
	end

	if not saw_marker then
		return nil
	end
	if hiding then
		error("marked code block: missing hide end marker", 0)
	end

	append_hint(closed_lines, "--- (Click to expand) ---")
	append_hint(full_lines, "--- (Click to collapse) ---")

	local language_classes = {}
	for _, class in ipairs(element.classes) do
		language_classes[#language_classes + 1] = class
	end
	local attr = pandoc.Attr("", language_classes)

	return {
		pandoc.RawBlock("html", '<details><summary><div class="closed">'),
		pandoc.CodeBlock(join_code(closed_lines), attr),
		pandoc.RawBlock("html", '</div><div class="open">'),
		pandoc.CodeBlock(join_code(full_lines), attr),
		pandoc.RawBlock("html", '</div></summary></details>'),
	}
end

local function code_steps(element)
	local marked = render_marked_block(element)
	if marked then
		return marked
	end

	local is_step = false
	for _, class in ipairs(element.classes) do
		if class == "step" then
			is_step = true
			break
		end
	end
	if not is_step then
		return nil
	end

	step_number = step_number + 1
	local file = element.attributes["file"]
	if not file or file == "" then
		fail("(unknown)", "missing file attribute")
	end

	local language_classes = {}
	for _, class in ipairs(element.classes) do
		if class ~= "step" then
			language_classes[#language_classes + 1] = class
		end
	end

	return render_step(element, file, language_classes)
end

return { { CodeBlock = code_steps } }
