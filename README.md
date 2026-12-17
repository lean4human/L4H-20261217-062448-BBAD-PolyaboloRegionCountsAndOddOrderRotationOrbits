# Counting polyabolos by the region they cover

## Original statement

Start from the four half squares at the origin. Add a full-edge neighbor $k$ times and discard overlaps. Prove this generates exactly the admissible tilings having a tile in the root square. Record the occupied quarter squares, translate each occupied square in turn to the origin, and take the sets of these records under each allowed symmetry group. Prove that equality of codes is equivalent to congruence under the corresponding rule. For odd $n$ prove $T_n=4R_n$.

## Source or original work

TOPP asks about polyabolos. The region convention follows the OEIS counts. Jakub Mráček records the odd-order identity in A353978.

## Definitions and assumptions

Join $n=k+1$ nonoverlapping isosceles right triangles with unit legs along whole edges, with connected edge adjacency. Put the legs along the grid axes. Count the occupied region independently of internal diagonals. Use integer translations, then translations and quarter turns, then also reflections. Call the first two counts $T_n$ and $R_n$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Counting Polyominoes

https://raw.githubusercontent.com/edemaine/topp/a60f0f12450cbb508a86c6608fe88c4dc8774553/Problems/P.000037

File SHA-256: 2adc145af6f3aa6d52bb409ae407edd5dd87185fa923755bccac5a376225549a

Problem 37, Related Open Problems, polyabolos

regular hexagons), polyabolos (edge-to-edge unions of unit right isosceles
triangles), polycubes (face-to-face unions of unit cubes), etc.
All of these problems are also open.
