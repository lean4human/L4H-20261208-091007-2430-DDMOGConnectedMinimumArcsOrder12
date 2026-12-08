# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum arc count of a connected difference distance magic oriented graph on 12 vertices

## Original statement

    Determine the minimum number of arcs in a connected difference distance magic oriented graph (DDMOG) on exactly $12$ vertices. Prove that a connected example with $19$ arcs exists and that every connected example has at least $19$ arcs. Compare this connected minimum with $MS(12)=18$, the minimum over DDMOGs of order $12$ with no isolated vertices from Theorem 1.14 and Table 2. The connected minimum exceeds $MS(12)$ by one.

## Source or original work

    Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher (2026), Questions of minimality for DDMOGs and cycle ornaments, arXiv:2611.10196v1. Section 1.2, both clauses of Question 1.15 at order $12$.

## Definitions and assumptions

    Each edge of a finite simple graph is given one direction. Connectivity and isolated vertices refer to the underlying undirected graph. A DDM labeling is a bijection $g:V\to\{1,\ldots,12\}$. The weight at each vertex is the sum of its incoming neighbors' labels minus the sum of its outgoing neighbors' labels. All weights equal a common integer $k$. Multiplying each weight by its vertex label and summing cancels the contribution of every arc. Since the labels are positive, $k=0$. The no-isolated-vertices condition applies to the class defining $MS(12)$.
