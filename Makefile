.PHONY: all
all: summary WeightedL1ApproxByGMM LocallyUniformCMEConvergence L2CMEConvergence

summary: summary.typ
	typst compile summary.typ

WeightedL1ApproxByGMM: WeightedL1ApproxByGMM.typ
	typst compile WeightedL1ApproxByGMM.typ

LocallyUniformCMEConvergence: LocallyUniformCMEConvergence.typ
	typst compile LocallyUniformCMEConvergence.typ

L2CMEConvergence: L2CMEConvergence.typ
	typst compile L2CMEConvergence.typ
