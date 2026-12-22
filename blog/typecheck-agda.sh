#!/bin/sh
set -eu

MD=${1:-blog/formal-twitter.md}
AGDA_DIR=${AGDA_DIR:-"$HOME/git/agda-playground"}

BLOCK_DIR=""
cleanup() {
	cd /
	[ -n "$BLOCK_DIR" ] && rm -rf "$BLOCK_DIR"
}
trap cleanup EXIT

BLOCK_DIR=$(mktemp -d "$AGDA_DIR/blocks-tmp.XXXXXX")
mkdir -p "$BLOCK_DIR/lib"
printf 'name: blocks-tmp\ninclude: lib\ndepend: standard-library\n' \
	> "$BLOCK_DIR/blocks-tmp.agda-lib"

# Make support modules available without leaving Agda interface files behind.
for module in "$AGDA_DIR"/*.agda; do
	[ -e "$module" ] || continue
	ln -sf "$module" "$BLOCK_DIR/lib/$(basename "$module")"
done

awk -v dir="$BLOCK_DIR" -v imports="$AGDA_DIR/Imports.agda" '
BEGIN {
	while ((getline line < imports) > 0) {
		if (line ~ /using \(/ && line ~ /public/) {
			part = line
			sub(/^.*using \(/, "", part)
			sub(/\).*$/, "", part)
			n = split(part, names, /;/)
			for (i = 1; i <= n; i++) {
				name = names[i]
				gsub(/^[ \t]+|[ \t]+$/, "", name)
				sub(/[ \t].*/, "", name)
				if (name != "")
					exported[name] = 1
			}
		}
		if (line ~ /^(data|record)[ \t]+/) {
			name = line
			sub(/^(data|record)[ \t]+/, "", name)
			sub(/[ \t:{].*/, "", name)
			if (name != "")
				exported[name] = 1
		}
		if (line ~ /^[ \t]+[A-Za-z_][^ \t:]*[ \t]*:/) {
			name = line
			sub(/^[ \t]+/, "", name)
			sub(/[ \t]*:.*/, "", name)
			if (name != "")
				exported[name] = 1
		}
	}
	close(imports)
}
/^```agda[[:space:]]*$/ {
	inblock = 1
	count = 0
	next
}
inblock && /^```[[:space:]]*$/ {
	inblock = 0
	subdir = sprintf("%s/Block%02d", dir, blocknum++)
	system("mkdir -p " subdir)
	file = subdir "/FormalTwitter.agda"

	hidden = ""
	for (i = 1; i <= count; i++) {
		line = block[i]
		name = ""
		if (line ~ /^(data|record)[ \t]+/) {
			sub(/^(data|record)[ \t]+/, "", line)
			sub(/[ \t:{].*/, "", line)
			name = line
		} else if (line ~ /^variable[ \t]+/) {
			sub(/^variable[ \t]+/, "", line)
			sub(/[ \t]*:.*/, "", line)
			n = split(line, vnames, /[ \t]+/)
			for (j = 1; j <= n; j++) {
				vname = vnames[j]
				if (vname != "" && (vname in exported))
					hidden = hidden (hidden == "" ? "" : "; ") vname
			}
		} else if (line ~ /^[A-Za-z_][^ \t:]*[ \t]*:/) {
			sub(/[ \t]*:.*/, "", line)
			name = line
		}
		if (name != "" && (name in exported))
			hidden = hidden (hidden == "" ? "" : "; ") name
	}

	print "{-# OPTIONS --allow-unsolved-metas #-}" > file
	print "open import Imports" (hidden == "" ? "" : " hiding (" hidden ")") > file
	print "" > file
	for (i = 1; i <= count; i++)
		print block[i] > file
	close(file)
	next
}
inblock {
	block[++count] = $0
}
' "$MD"

run_agda() {
	if [ -n "${AGDA:-}" ]; then
		$AGDA "$@"
	else
		nix develop "$AGDA_DIR" --command agda "$@"
	fi
}

cd "$BLOCK_DIR/lib"
status=0
failed=""
for file in "$BLOCK_DIR"/Block*/FormalTwitter.agda; do
	echo "Checking $file"
	if ! run_agda \
		-i "$BLOCK_DIR/lib" -i "$(dirname "$file")" "$file"; then
		status=1
		failed="$failed $(basename "$(dirname "$file")")"
	fi
done
if [ "$status" -ne 0 ]; then
	echo "Failed blocks:$failed" >&2
fi
exit "$status"
