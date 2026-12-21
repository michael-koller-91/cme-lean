.PHONY: all
all: summary WeightedL1ApproxByGMM

summary: summary.typ
	typst compile summary.typ

WeightedL1ApproxByGMM: WeightedL1ApproxByGMM.typ
	typst compile WeightedL1ApproxByGMM.typ
