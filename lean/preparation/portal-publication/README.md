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

## Source attribution

Authors: Paul Erdős

Location: A problem on independent r-tuples, p. 93 (threshold and cover-family definitions), pp. 94–95 (large-vertex theorem), and p. 95, equation (9) (conjecture). Restated in Some unsolved problems in graph theory and combinatorial analysis, item 14, pp. 102–103, equation (4).

Paul Erdős formulated the conjecture and proved the large-vertex range in the original paper. Paul Erdős and Tibor Gallai proved the graph case. Paul Erdős, Chao Ko, and Richard Rado proved the two-edge case in the admissible range. Peter Frankl completed the three-uniform case following work by Frankl, Rödl, and Ruciński and by Łuczak and Mieczkowska. Jianfeng Hou, Caiyun Hu, and Xizhi Liu obtained the four-uniform formula for sufficiently large matching parameters. Mengyu Cao, Hong Liu, and Haixiang Zhang extended the range in general uniformity in which the family of edges meeting a fixed set is extremal.

Previous manuscript commit: `584ea40fcc69fefa9b7e8829219aac4a85d48374`

## 中文题名

埃尔德什匹配猜想

## 中文题面

在所有具有 $n$ 个顶点且不含 $k$ 条两两顶点不交的边的简单 $r$ 均匀超图中，最大边数为

$$\max\left\{\binom{rk-1}{r},\ \binom{n}{r}-\binom{n-k+1}{r}\right\}.$$

第一项计数固定的 $rk-1$ 个顶点中的所有 $r$ 元子集。第二项计数与固定的 $k-1$ 个顶点相交的所有 $r$ 元子集。

## 中文假设

设 $n,r,k$ 为整数，满足 $r\ge 3$、$k\ge 1$ 且 $n\ge rk$。每条边是顶点集的一个 $r$ 元子集，每个子集至多出现一次。

若 $n<rk$，则完全超图也不含这样的匹配，最大边数为 $\binom{n}{r}$。

## 中文来源说明

保罗·埃尔德什《独立 r 元组的一个问题》（1965 年）第 95 页式（9）。Erdős Problems 将其列为第 1020 题。
