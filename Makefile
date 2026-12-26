.PHONY: all
all: summary WeightedL1ApproxByGMM LocallyUniformCMEConvergence LpAndMSECMEConvergence paper

summary: summary.typ
	typst compile summary.typ

WeightedL1ApproxByGMM: WeightedL1ApproxByGMM.typ
	typst compile WeightedL1ApproxByGMM.typ

LocallyUniformCMEConvergence: LocallyUniformCMEConvergence.typ
	typst compile LocallyUniformCMEConvergence.typ

LpAndMSECMEConvergence: LpAndMSECMEConvergence.typ
	typst compile LpAndMSECMEConvergence.typ

paper: paper.tex refs.bib
	tectonic paper.tex

slides: slides.typ
	typst compile slides.typ

fmt: slides.typ
	typstyle -i slides.typ
