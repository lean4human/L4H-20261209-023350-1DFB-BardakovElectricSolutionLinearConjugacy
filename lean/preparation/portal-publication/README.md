# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can the electric solution of the tetrahedron equation be obtained by conjugating a linear solution?

## Original statement

    The electric solution of the tetrahedron equation is given by
    \[D(x,y,z)=x+z+xyz,\qquad R_E(x,y,z)=\left(\frac{xy}{D(x,y,z)},\,D(x,y,z),\,\frac{yz}{D(x,y,z)}\right).\]
    Does there exist a real linear solution \(L\colon\mathbb R^3\to\mathbb R^3\) of the tetrahedron equation and a real rational function \(f\) of one variable with a rational compositional inverse for which the following identity holds?
    \[R_E=(f^{-1})^{\times 3}\circ L\circ f^{\times 3}.\]

## Source or original work

    V. Bardakov, B. Chuzhinov, I. Emel’yanenkov, M. Ivanov, T. Kozlovskaya and V. Leshkov, Set-Theoretical Solutions of Simplex Equations, arXiv:2206.08906v1 (2022). Section 4.4, Question 4.20, p. 22. The permitted change of variables is described on p. 21 and the electric solution is defined in Example 5.1, p. 23.

## Definitions and assumptions

    The same function \(f\) acts in all three coordinates, so \(f^{\times3}(x,y,z)=(f(x),f(y),f(z))\). The conjugacy is an identity of rational maps, with evaluations taken where the corresponding denominators are nonzero. The two outer coordinates of \(R_E\) have denominator \(D\), and its middle coordinate is polynomial. The linear map \(L\) acts by a real \(3\times3\) matrix and satisfies
    \[L_{123}L_{145}L_{246}L_{356}=L_{356}L_{246}L_{145}L_{123}.\]
    Here \(L_{ijk}\) acts on slots \(i,j,k\) of \(\mathbb R^6\) in that order and fixes the other slots.
