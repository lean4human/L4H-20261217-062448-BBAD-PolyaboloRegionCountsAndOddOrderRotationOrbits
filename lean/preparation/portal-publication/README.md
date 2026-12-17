# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting polyabolos by the region they cover

## Original statement

    Start from the four half squares at the origin. Add a full-edge neighbor $k$ times and discard overlaps. Prove this generates exactly the admissible tilings having a tile in the root square. Record the occupied quarter squares, translate each occupied square in turn to the origin, and take the sets of these records under each allowed symmetry group. Prove that equality of codes is equivalent to congruence under the corresponding rule. For odd $n$ prove $T_n=4R_n$.

## Source or original work

    TOPP asks about polyabolos. The region convention follows the OEIS counts. Jakub Mráček records the odd-order identity in A353978.

## Definitions and assumptions

    Join $n=k+1$ nonoverlapping isosceles right triangles with unit legs along whole edges, with connected edge adjacency. Put the legs along the grid axes. Count the occupied region independently of internal diagonals. Use integer translations, then translations and quarter turns, then also reflections. Call the first two counts $T_n$ and $R_n$.
