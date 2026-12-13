# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős matching conjecture

## Original statement

    Among all simple $r$-uniform hypergraphs on $n$ vertices with no $k$ pairwise vertex-disjoint edges, the maximum number of edges is
    
    $$\max\left\{\binom{rk-1}{r},\ \binom{n}{r}-\binom{n-k+1}{r}\right\}.$$
    
    The two terms count, respectively, all $r$-element subsets of a fixed set of $rk-1$ vertices and all $r$-element subsets meeting a fixed set of $k-1$ vertices.

## Source or original work

    Paul Erdős, A problem on independent r-tuples (1965), p. 95, equation (9). Erdős Problems lists it as Problem 1020.

## Definitions and assumptions

    Let $n,r,k$ be integers with $r\ge 3$, $k\ge 1$, and $n\ge rk$. Each edge is an $r$-element subset of the vertex set and occurs once.
    
    If $n<rk$, even the complete hypergraph has no such matching and the maximum is $\binom{n}{r}$.
