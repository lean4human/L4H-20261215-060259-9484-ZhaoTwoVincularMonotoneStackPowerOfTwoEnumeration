# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Zhao’s power-of-two enumeration for a stack avoiding two vincular patterns

## Original statement

    Let $\mathrm{SC}_{\underline{12}3,\,\underline{32}1}$ be the right-greedy stack-sorting map whose stack avoids both vincular patterns $\underline{12}3$ and $\underline{32}1$. Let $\mathrm{Sort}_n(\mathrm{SC}_{\underline{12}3,\,\underline{32}1})$ consist of the permutations in $\mathfrak{S}_n$ whose output under this map avoids classical $231$. Equivalently, West’s stack-sorting map $s$ sends that output to the identity. Zhao conjectured that for every positive integer $n$,
    
    $$\left|\mathrm{Sort}_n(\mathrm{SC}_{\underline{12}3,\,\underline{32}1})\right|=2^{n-1}.$$

## Source or original work

    William Zhao, Stack-sorting with stacks avoiding vincular patterns, arXiv:2410.17057v1 (2024), Section 5, Table 4, p. 21.

## Definitions and assumptions

    Read the input from left to right and the stack from top to bottom. In each forbidden pattern, the first two entries of an occurrence must be adjacent in the stack and the third can be farther down. Push the next input entry whenever the resulting stack avoids both patterns. Otherwise pop its top to the output and retry the same entry. When the input is exhausted, pop the rest of the stack to the output. A classical $231$ occurrence is a triple at indices $i<j<k$ with $w_k<w_i<w_j$. Table 4 matches the conjectural counts to OEIS A000079 starting at sequence index $n-1=0$ for length $n=1$.
