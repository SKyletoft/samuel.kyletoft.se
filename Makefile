PANDOC ?= pandoc
AGDA_DIR ?= $(HOME)/git/agda-playground

CSS := dumb_writing/style.css
CODE_FILTER := blog/code-steps.lua
AGDA_HIGHLIGHT := blog/agda-highlight.lua
TYPECHECK := blog/typecheck-agda.sh
TYPECHECK_MD := blog/formal-twitter.md

PAGES := $(patsubst blog/%.md,blog/%.html,$(wildcard blog/*.md))

all: $(PAGES)

typecheck: $(TYPECHECK_MD) $(TYPECHECK)
	AGDA_DIR="$(AGDA_DIR)" ./$(TYPECHECK) $<

blog/%.html: blog/%.md $(CSS) $(CODE_FILTER) $(AGDA_HIGHLIGHT)
	title=$$(sed -n 's/^# //p' $< | head -n 1); \
	$(PANDOC) --standalone \
		--from=markdown --to=html5 \
		$< \
		--lua-filter=$(CODE_FILTER) \
		--lua-filter=$(AGDA_HIGHLIGHT) \
		--css=../$(CSS) \
		--metadata pagetitle="$$title" \
		--output=$@ < /dev/null

clean:
	rm -f $(PAGES)

.PHONY: all clean typecheck
