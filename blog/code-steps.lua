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

return { { CodeBlock = render_marked_block } }
