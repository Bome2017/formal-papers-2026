module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Saraogi, "Improved Subexponential
   Upper Bounds for $3$-Restricted Matching Vector Families", arXiv:2608.27859 (v1),
   https://arxiv.org/abs/2608.27859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MvPolynomial.BooleanInterpolation
public import PaperLib.LinearAlgebra.Matrix.MultilinearRank

/-!
# Multilinear Matrix Polynomials and Boolean Cube Interpolation

This module recalls Lemma 10 (`lem:polynomial_rank`) and multilinear interpolation on the Boolean
cube $\{0, 1\}^d$ (`main.tex` lines 114–120) from Sidhant Saraogi, *"Improved Subexponential Upper
Bounds for $3$-Restricted Matching Vector Families"* (`arXiv:2608.27859v1`) via
`PaperLib.Algebra.MvPolynomial.BooleanInterpolation` and
`PaperLib.LinearAlgebra.Matrix.MultilinearRank`:

- **Lemma 10 (`lem:polynomial_rank`, `prelims.tex` lines 135–180)**:
  `rank_hadamardProd_le` and `rank_evalMatrix_multilinear_le`.
- **Rank lower bound for $J - I$ (`main.tex` line 128)**:
  `card_sub_one_le_rank_vecMulVec_sub_one`.
- **Multilinear interpolation on the Boolean cube (`main.tex` lines 114–120)**:
  `boolCubeVec`, `boolLagrangeBasis`, `multilinearInterpolant`, and
  `existsUnique_multilinear_on_boolCube`.
-/

namespace Papers.arxiv_2608_27859

open scoped Matrix

public section

/-- A multivariate polynomial $f \in R[z_1, \dots, z_d]$ is *multilinear* (`prelims.tex` line 142)
if every variable has degree at most $1$ in every monomial of $f$. -/
abbrev IsMultilinear {d : ℕ} {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin d) R) : Prop :=
  f ∈ MvPolynomial.restrictDegree (Fin d) R 1

/-- The $0$-$1$ exponent `Fin d →₀ ℕ` corresponding to a subset $T \subseteq [d]$. -/
noncomputable abbrev indicatorMonomial := @MvPolynomial.indicatorMonomial

/-- Entrywise evaluation matrix $P_{ij} = f((B_1)_{ij}, \dots, (B_d)_{ij})$. -/
noncomputable abbrev evalMatrix := @Matrix.evalMatrix

/-- Iterated Hadamard product $(B_T)_{ij} = \prod_{h \in T} (B_h)_{ij}$. -/
abbrev hadamardProd := @Matrix.hadamardProd

/-- Characteristic $0$-$1$ vector $\mathbf{1}_S \in R^d$ of a subset $S \subseteq [d]$. -/
abbrev boolCubeVec := @MvPolynomial.boolCubeVec

/-- Multilinear Lagrange basis polynomial on the Boolean cube $\{0, 1\}^d$. -/
noncomputable abbrev boolLagrangeBasis := @MvPolynomial.boolLagrangeBasis

/-- Canonical multilinear interpolant on the Boolean cube $\{0, 1\}^d$. -/
noncomputable abbrev multilinearInterpolant := @MvPolynomial.multilinearInterpolant

/-- **Hadamard-product rank inequality (`prelims.tex` lines 162–167)**: If
$\mathrm{rank}_{\mathbb{F}}(B_h) \le n$ for all $h \in T$, then
$\mathrm{rank}_{\mathbb{F}}(B_T) \le n^{|T|}$. -/
theorem rank_hadamardProd_le {M N F : Type*} [Field F] [Fintype N] {d n : ℕ}
    (B : Fin d → Matrix M N F) (T : Finset (Fin d))
    (hB : ∀ h ∈ T, (B h).rank ≤ n) :
    (hadamardProd B T).rank ≤ n ^ T.card :=
  Matrix.rank_hadamardProd_le B T hB

/-- **Lemma 10 (`lem:polynomial_rank`, `prelims.tex` lines 135–180)**: Let $B_1, \dots, B_d$ be
$M \times N$ matrices over a field $\mathbb{F}$ such that $\mathrm{rank}_{\mathbb{F}}(B_h)
\le n$ for every $h \in [d]$. Let $f \in \mathbb{F}[z_1, \dots, z_d]$ be multilinear, and define
$P$ entrywise by $P_{ij} = f((B_1)_{ij}, \dots, (B_d)_{ij})$. Then
$\mathrm{rank}_{\mathbb{F}}(P) \le (n + 1)^d$. -/
theorem rank_evalMatrix_multilinear_le {M N F : Type*} [Field F] [Fintype N] {d n : ℕ}
    (B : Fin d → Matrix M N F) (hB : ∀ h : Fin d, (B h).rank ≤ n)
    {f : MvPolynomial (Fin d) F} (hf : IsMultilinear f) :
    (evalMatrix f B).rank ≤ (n + 1) ^ d :=
  Matrix.rank_evalMatrix_multilinear_le B hB hf

/-- **Rank lower bound for $J - I$ (`main.tex` line 128, `eqn:lower`)**: Over any field $F$, a
matrix $P = J - I \in F^{H \times H}$ with $0$ on the diagonal and $1$ off the diagonal satisfies
$|H| - 1 \le \mathrm{rank}_F(P)$. -/
theorem card_sub_one_le_rank_vecMulVec_sub_one {H F : Type*} [Field F] [Fintype H]
    [DecidableEq H] {P : Matrix H H F} (hP : ∀ h t : H, P h t = if h = t then 0 else 1) :
    Fintype.card H - 1 ≤ P.rank :=
  Matrix.card_sub_one_le_rank_vecMulVec_sub_one hP

/-- **Uniqueness and existence of multilinear interpolation on the Boolean cube
(`main.tex` lines 114–120)**: For every function $g : \{0, 1\}^d \to R$ (indexed by subsets
$S \subseteq [d]$), there exists a unique multilinear polynomial $f \in R[z_1, \dots, z_d]$
such that $f(\mathbf{1}_S) = g(S)$ for all $S \subseteq [d]$. -/
theorem existsUnique_multilinear_on_boolCube {d : ℕ} {R : Type*} [CommRing R]
    (g : Finset (Fin d) → R) :
    ∃! f : MvPolynomial (Fin d) R,
      IsMultilinear f ∧ ∀ S : Finset (Fin d), MvPolynomial.eval (boolCubeVec S) f = g S :=
  MvPolynomial.existsUnique_multilinear_on_boolCube g

end

end Papers.arxiv_2608_27859
