PANDOC ?= pandoc
AGDA_DIR ?= $(HOME)/git/agda-playground

CSS := dumb_writing/style.css
STEP_FILTER := blog/code-steps.lua
AGDA_HIGHLIGHT := blog/agda-highlight.lua
STEP_SCRIPT := blog/code-steps.js
STEP_INCLUDE := blog/code-steps.include.html
TYPECHECK := blog/typecheck-agda.sh
TYPECHECK_MD := blog/formal-twitter.md

PAGES := $(patsubst blog/%.md,blog/%.html,$(wildcard blog/*.md))

all: $(PAGES)

typecheck: $(TYPECHECK_MD) $(TYPECHECK)
	AGDA_DIR="$(AGDA_DIR)" ./$(TYPECHECK) $<

$(STEP_INCLUDE): $(STEP_SCRIPT)
	printf '%s\n' '<script src="$(notdir $(STEP_SCRIPT))"></script>' > $@

blog/%.html: blog/%.md $(CSS) $(STEP_FILTER) $(AGDA_HIGHLIGHT) $(STEP_SCRIPT) $(STEP_INCLUDE)
	title=$$(sed -n 's/^# //p' $< | head -n 1); \
	$(PANDOC) --standalone \
		--from=markdown --to=html5 \
		$< \
		--lua-filter=$(STEP_FILTER) \
		--lua-filter=$(AGDA_HIGHLIGHT) \
		--include-after-body=$(STEP_INCLUDE) \
		--css=../$(CSS) \
		--metadata pagetitle="$$title" \
		--output=$@ < /dev/null

clean:
	rm -f $(PAGES) $(STEP_INCLUDE)

.PHONY: all clean typecheck
