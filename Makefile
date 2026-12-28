.PHONY: all
all: summary paper

summary: summary.typ
	typst compile summary.typ

paper: paper.tex refs.bib
	tectonic paper.tex

slides: slides.typ
	typst compile slides.typ

fmt: slides.typ
	typstyle -i slides.typ
