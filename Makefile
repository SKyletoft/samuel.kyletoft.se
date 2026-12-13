PANDOC ?= pandoc

# Style used by the dumb_writing pages
CSS := dumb_writing/style.css

MD := blog/formal-twitter.md
HTML := blog/formal-twitter.html
TITLE := Formal Twitter: My adventures in formal specification

all: $(HTML)

$(HTML): $(MD) $(CSS)
	$(PANDOC) --standalone \
		--from=markdown --to=html5 \
		$(MD) \
		--css=../dumb_writing/style.css \
		--metadata pagetitle="$(TITLE)" \
		--output=$@ < /dev/null

clean:
	rm -f $(HTML)

.PHONY: all clean