module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The construction of
   $q$-analogues via $_3\phi_2$-series and $q$-difference equations", arXiv:2602.14314 (v1),
   https://arxiv.org/abs/2602.14314v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14314.Foundations

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Field.Instances

/-!
# Multiparameter `q`-Analogues of Convergence Rate `-1/27` (Section 4.5)

This module formalizes under standard Lean axioms the `-1/27` convergence-rate `q`-WZ theory from
Section 4.5 of John M. Campbell's paper *"The construction of $q$-analogues via $_3\phi_2$-series
and $q$-difference equations"* (`arXiv:2602.14314v1`; Examples 38--40 are proved in
`Papers/arxiv_2602_14314/NegTwentySeventhRateExamples.lean`):

1. **`EKHAD`-normalized `q`-WZ pair (`negTwentySeventhFbar`, `negTwentySeventhRbar`,
   `negTwentySeventhGbar`)**: applying `EKHAD`-normalization to the seed
   `F(n, k) = q^k (α, β q^n; q)_k / (γ q^(2n), δ q^(2n); q)_k` (`\eqref{inputfor27}`) yields an
   exact `q`-WZ pair with uniformly bounded rational certificate on `1 < ‖q‖` when
   `‖α * β * q‖ < ‖γ * δ‖`.
2. **General `-1/27` `q`-WZ Theorem (`theoremnegtwentyseventh_alg`, `theoremnegtwentyseventh`,
   `theoremnegtwentyseventh_complex`)**: proves the bilateral WZ summation identity over any
   complete normed field `𝕜` (`1 < ‖q‖`) and specializes it to real base `1 < q : ℝ` and complex
   base `q : ℂ` (`1 < ‖q‖`) with real parameters `a, b, c, d : ℝ`.

## Main declarations

* `Papers.arxiv_2602_14314.negTwentySeventhPolyAlg`,
  `Papers.arxiv_2602_14314.negTwentySeventhPolyAlg_def`.
* `Papers.arxiv_2602_14314.negTwentySeventhFbar`,
  `Papers.arxiv_2602_14314.negTwentySeventhRbar`,
  `Papers.arxiv_2602_14314.negTwentySeventhGbar`.
* `Papers.arxiv_2602_14314.theoremnegtwentyseventh_alg`,
  `Papers.arxiv_2602_14314.theoremnegtwentyseventh`,
  `Papers.arxiv_2602_14314.theoremnegtwentyseventh_complex`.

## Source correspondence

* `qaccelerateV238.tex`:
  - `\label{inputfor27}` (lines 1492--1500): `negTwentySeventhFbar`, `negTwentySeventhRbar`,
    `negTwentySeventhGbar`, `negTwentySeventhPolyAlg`, `theoremnegtwentyseventh_alg`,
    `theoremnegtwentyseventh`, `theoremnegtwentyseventh_complex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_14314

open Filter Finset
open scoped Topology

/-! ### Part 1: Section 4.5 `-1/27` `q`-WZ Theorem (`1 < ‖q‖`) -/

section TheoremNegTwentySeventhQ

private noncomputable def negTwentySeventhC0 {R : Type*} [CommRing R] (α β γ δ q qn : R) : R :=
  q * (-α ^ 3 * β ^ 2 + α ^ 3 * β * δ * qn + α ^ 3 * β * γ * qn - α ^ 3 * γ * δ * qn ^ 2 -
    α ^ 2 * β * δ ^ 2 * qn ^ 3 - α ^ 2 * β * γ * δ * qn ^ 3 - α ^ 2 * β * γ ^ 2 * qn ^ 3 +
    α ^ 2 * γ * δ ^ 2 * qn ^ 4 + α ^ 2 * γ ^ 2 * δ * qn ^ 4 +
    α * β * γ * δ ^ 2 * q * qn ^ 5 + α * β * γ * δ ^ 2 * qn ^ 5 +
    α * β * γ ^ 2 * δ * q * qn ^ 5 + α * β * γ ^ 2 * δ * qn ^ 5 -
    α * γ ^ 2 * δ ^ 2 * q * qn ^ 6 - α * γ ^ 2 * δ ^ 2 * qn ^ 6 -
    β * γ ^ 2 * δ ^ 2 * q * qn ^ 7)

private noncomputable def negTwentySeventhC1 {R : Type*} [CommRing R] (α β γ δ q qn : R) : R :=
  qn ^ 4 * (α ^ 2 * β ^ 2 * δ ^ 2 * q + α ^ 2 * β ^ 2 * γ * δ * q ^ 2 +
    2 * α ^ 2 * β ^ 2 * γ * δ * q + α ^ 2 * β ^ 2 * γ * δ + α ^ 2 * β ^ 2 * γ ^ 2 * q -
    α ^ 2 * β * γ * δ ^ 2 * q ^ 2 * qn - α ^ 2 * β * γ * δ ^ 2 * q * qn -
    α ^ 2 * β * γ ^ 2 * δ * q ^ 2 * qn - α ^ 2 * β * γ ^ 2 * δ * q * qn +
    α ^ 2 * γ ^ 2 * δ ^ 2 * q ^ 2 * qn ^ 2 - α * β ^ 2 * γ * δ ^ 2 * q ^ 2 * qn ^ 2 -
    α * β ^ 2 * γ * δ ^ 2 * q * qn ^ 2 - α * β ^ 2 * γ ^ 2 * δ * q ^ 2 * qn ^ 2 -
    α * β ^ 2 * γ ^ 2 * δ * q * qn ^ 2 - α * β * γ ^ 2 * δ ^ 2 * q * qn ^ 3 -
    α * β * γ ^ 2 * δ ^ 2 * qn ^ 3 + β ^ 2 * γ ^ 2 * δ ^ 2 * q ^ 2 * qn ^ 4 +
    γ ^ 3 * δ ^ 3 * q ^ 2 * qn ^ 6 + γ ^ 3 * δ ^ 3 * q * qn ^ 6)

private noncomputable def negTwentySeventhC2 {R : Type*} [CommRing R] (α β γ δ q qn : R) : R :=
  qn ^ 6 * (γ * δ * q * qn ^ 3 - α * β) * γ * δ *
    (α * β * δ * q + α * β * δ + α * β * γ * q + α * β * γ - α * γ * δ * q * qn -
      β * γ * δ * q * qn ^ 2 - γ * δ ^ 2 * qn ^ 3 - γ ^ 2 * δ * qn ^ 3)

private noncomputable def negTwentySeventhC3 {R : Type*} [CommRing R] (α β γ δ q qn : R) : R :=
  -qn ^ 8 * (γ * δ * q * qn ^ 3 - α * β) * (α * β - γ * δ * qn ^ 3) * γ ^ 2 * δ ^ 2

/-- The `q`-polynomial factor `p(n)` in Section 4.5 expressed in algebraic parameters
`α = q^a, β = q^b, γ = q^c, δ = q^d`. -/
@[expose] noncomputable def negTwentySeventhPolyAlg {𝕜 : Type*} [Field 𝕜]
    (α β γ δ q : 𝕜) (n : ℕ) : 𝕜 :=
  (α / (β * q)) ^ n *
    (q * (-α ^ 3 * β ^ 2 + α ^ 3 * β * δ * q ^ n + α ^ 3 * β * γ * q ^ n -
        α ^ 3 * γ * δ * (q ^ n) ^ 2 - α ^ 2 * β * δ ^ 2 * (q ^ n) ^ 3 -
        α ^ 2 * β * γ * δ * (q ^ n) ^ 3 - α ^ 2 * β * γ ^ 2 * (q ^ n) ^ 3 +
        α ^ 2 * γ * δ ^ 2 * (q ^ n) ^ 4 + α ^ 2 * γ ^ 2 * δ * (q ^ n) ^ 4 +
        α * β * γ * δ ^ 2 * q * (q ^ n) ^ 5 + α * β * γ * δ ^ 2 * (q ^ n) ^ 5 +
        α * β * γ ^ 2 * δ * q * (q ^ n) ^ 5 + α * β * γ ^ 2 * δ * (q ^ n) ^ 5 -
        α * γ ^ 2 * δ ^ 2 * q * (q ^ n) ^ 6 - α * γ ^ 2 * δ ^ 2 * (q ^ n) ^ 6 -
        β * γ ^ 2 * δ ^ 2 * q * (q ^ n) ^ 7) +
      (q ^ n) ^ 4 * (α ^ 2 * β ^ 2 * δ ^ 2 * q + α ^ 2 * β ^ 2 * γ * δ * q ^ 2 +
        2 * α ^ 2 * β ^ 2 * γ * δ * q + α ^ 2 * β ^ 2 * γ * δ +
        α ^ 2 * β ^ 2 * γ ^ 2 * q - α ^ 2 * β * γ * δ ^ 2 * q ^ 2 * q ^ n -
        α ^ 2 * β * γ * δ ^ 2 * q * q ^ n - α ^ 2 * β * γ ^ 2 * δ * q ^ 2 * q ^ n -
        α ^ 2 * β * γ ^ 2 * δ * q * q ^ n + α ^ 2 * γ ^ 2 * δ ^ 2 * q ^ 2 * (q ^ n) ^ 2 -
        α * β ^ 2 * γ * δ ^ 2 * q ^ 2 * (q ^ n) ^ 2 -
        α * β ^ 2 * γ * δ ^ 2 * q * (q ^ n) ^ 2 -
        α * β ^ 2 * γ ^ 2 * δ * q ^ 2 * (q ^ n) ^ 2 -
        α * β ^ 2 * γ ^ 2 * δ * q * (q ^ n) ^ 2 -
        α * β * γ ^ 2 * δ ^ 2 * q * (q ^ n) ^ 3 -
        α * β * γ ^ 2 * δ ^ 2 * (q ^ n) ^ 3 +
        β ^ 2 * γ ^ 2 * δ ^ 2 * q ^ 2 * (q ^ n) ^ 4 +
        γ ^ 3 * δ ^ 3 * q ^ 2 * (q ^ n) ^ 6 + γ ^ 3 * δ ^ 3 * q * (q ^ n) ^ 6) +
      (q ^ n) ^ 6 * (γ * δ * q * (q ^ n) ^ 3 - α * β) * γ * δ *
        (α * β * δ * q + α * β * δ + α * β * γ * q + α * β * γ -
          α * γ * δ * q * q ^ n - β * γ * δ * q * (q ^ n) ^ 2 -
          γ * δ ^ 2 * (q ^ n) ^ 3 - γ ^ 2 * δ * (q ^ n) ^ 3) +
      -(q ^ n) ^ 8 * (γ * δ * q * (q ^ n) ^ 3 - α * β) *
        (α * β - γ * δ * (q ^ n) ^ 3) * γ ^ 2 * δ ^ 2)

theorem negTwentySeventhPolyAlg_def {𝕜 : Type*} [Field 𝕜]
    (α β γ δ q : 𝕜) (n : ℕ) :
    negTwentySeventhPolyAlg α β γ δ q n =
      (α / (β * q)) ^ n *
        (q * (-α ^ 3 * β ^ 2 + α ^ 3 * β * δ * q ^ n + α ^ 3 * β * γ * q ^ n -
            α ^ 3 * γ * δ * (q ^ n) ^ 2 - α ^ 2 * β * δ ^ 2 * (q ^ n) ^ 3 -
            α ^ 2 * β * γ * δ * (q ^ n) ^ 3 - α ^ 2 * β * γ ^ 2 * (q ^ n) ^ 3 +
            α ^ 2 * γ * δ ^ 2 * (q ^ n) ^ 4 + α ^ 2 * γ ^ 2 * δ * (q ^ n) ^ 4 +
            α * β * γ * δ ^ 2 * q * (q ^ n) ^ 5 + α * β * γ * δ ^ 2 * (q ^ n) ^ 5 +
            α * β * γ ^ 2 * δ * q * (q ^ n) ^ 5 + α * β * γ ^ 2 * δ * (q ^ n) ^ 5 -
            α * γ ^ 2 * δ ^ 2 * q * (q ^ n) ^ 6 - α * γ ^ 2 * δ ^ 2 * (q ^ n) ^ 6 -
            β * γ ^ 2 * δ ^ 2 * q * (q ^ n) ^ 7) +
          (q ^ n) ^ 4 * (α ^ 2 * β ^ 2 * δ ^ 2 * q + α ^ 2 * β ^ 2 * γ * δ * q ^ 2 +
            2 * α ^ 2 * β ^ 2 * γ * δ * q + α ^ 2 * β ^ 2 * γ * δ +
            α ^ 2 * β ^ 2 * γ ^ 2 * q - α ^ 2 * β * γ * δ ^ 2 * q ^ 2 * q ^ n -
            α ^ 2 * β * γ * δ ^ 2 * q * q ^ n - α ^ 2 * β * γ ^ 2 * δ * q ^ 2 * q ^ n -
            α ^ 2 * β * γ ^ 2 * δ * q * q ^ n + α ^ 2 * γ ^ 2 * δ ^ 2 * q ^ 2 * (q ^ n) ^ 2 -
            α * β ^ 2 * γ * δ ^ 2 * q ^ 2 * (q ^ n) ^ 2 -
            α * β ^ 2 * γ * δ ^ 2 * q * (q ^ n) ^ 2 -
            α * β ^ 2 * γ ^ 2 * δ * q ^ 2 * (q ^ n) ^ 2 -
            α * β ^ 2 * γ ^ 2 * δ * q * (q ^ n) ^ 2 -
            α * β * γ ^ 2 * δ ^ 2 * q * (q ^ n) ^ 3 -
            α * β * γ ^ 2 * δ ^ 2 * (q ^ n) ^ 3 +
            β ^ 2 * γ ^ 2 * δ ^ 2 * q ^ 2 * (q ^ n) ^ 4 +
            γ ^ 3 * δ ^ 3 * q ^ 2 * (q ^ n) ^ 6 + γ ^ 3 * δ ^ 3 * q * (q ^ n) ^ 6) +
          (q ^ n) ^ 6 * (γ * δ * q * (q ^ n) ^ 3 - α * β) * γ * δ *
            (α * β * δ * q + α * β * δ + α * β * γ * q + α * β * γ -
              α * γ * δ * q * q ^ n - β * γ * δ * q * (q ^ n) ^ 2 -
              γ * δ ^ 2 * (q ^ n) ^ 3 - γ ^ 2 * δ * (q ^ n) ^ 3) +
          -(q ^ n) ^ 8 * (γ * δ * q * (q ^ n) ^ 3 - α * β) *
            (α * β - γ * δ * (q ^ n) ^ 3) * γ ^ 2 * δ ^ 2) :=
  rfl

private lemma negTwentySeventhPolyAlg_eq_sum {𝕜 : Type*} [Field 𝕜]
    (α β γ δ q : 𝕜) (n : ℕ) :
    negTwentySeventhPolyAlg α β γ δ q n =
      (α / (β * q)) ^ n *
        (negTwentySeventhC0 α β γ δ q (q ^ n) + negTwentySeventhC1 α β γ δ q (q ^ n) +
          negTwentySeventhC2 α β γ δ q (q ^ n) + negTwentySeventhC3 α β γ δ q (q ^ n)) := rfl

/-- Normalized bivariate sequence `\overline{F}(n, k; q)` obtained by `EKHAD`-normalization of
`\eqref{inputfor27}`. -/
noncomputable def negTwentySeventhFbar {𝕜 : Type*} [Field 𝕜]
    (α β γ δ q : 𝕜) (n k : ℕ) : 𝕜 :=
  (-1 : 𝕜) ^ n * (α / β) ^ n * (q⁻¹) ^ (n.choose 2) *
    (q ^ k *
      (TauCeti.qPochhammer α q k * TauCeti.qPochhammer (β * q ^ n) q k /
        (TauCeti.qPochhammer (γ * q ^ (2 * n)) q k *
          TauCeti.qPochhammer (δ * q ^ (2 * n)) q k))) *
    (TauCeti.qPochhammer β q n * TauCeti.qPochhammer (γ / β) q n *
      TauCeti.qPochhammer (δ / β) q n * TauCeti.qPochhammer (γ / α) q (2 * n) *
      TauCeti.qPochhammer (δ / α) q (2 * n) /
      (TauCeti.qPochhammer γ q (2 * n) * TauCeti.qPochhammer δ q (2 * n) *
        TauCeti.qPochhammer (γ * δ / (α * β * q)) q (3 * n)))

/-- `q`-WZ rational certificate `\overline{R}(n, k; q)` for `negTwentySeventhFbar`. -/
noncomputable def negTwentySeventhRbar {𝕜 : Type*} [Field 𝕜]
    (α β γ δ q : 𝕜) (n k : ℕ) : 𝕜 :=
  (negTwentySeventhC0 α β γ δ q (q ^ n) * (q⁻¹) ^ k +
      negTwentySeventhC1 α β γ δ q (q ^ n) +
      negTwentySeventhC2 α β γ δ q (q ^ n) * q ^ k +
      negTwentySeventhC3 α β γ δ q (q ^ n) * (q ^ k) ^ 2) /
    (q ^ n * (γ * δ * q * (q ^ n) ^ 3 - α * β) * (α * β - γ * δ * (q ^ n) ^ 3) *
      (α * β * q - γ * δ * (q ^ n) ^ 3) * (1 - γ * q ^ (2 * n + k)) *
      (1 - δ * q ^ (2 * n + k)))

/-- Companion bivariate sequence
`\overline{G}(n, k; q) = \overline{R}(n, k; q) \overline{F}(n, k; q)` for Section 4.5. -/
noncomputable def negTwentySeventhGbar {𝕜 : Type*} [Field 𝕜]
    (α β γ δ q : 𝕜) (n k : ℕ) : 𝕜 :=
  negTwentySeventhRbar α β γ δ q n k * negTwentySeventhFbar α β γ δ q n k

private lemma qPochhammer_three_mul_shift_negTwentySeventh {𝕜 : Type*} [Field 𝕜]
    {α β γ δ q : 𝕜} (hα : α ≠ 0) (hβ : β ≠ 0) (hq0 : q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer (γ * δ / (α * β * q)) q (3 * n) *
        ((γ * δ * q * (q ^ n) ^ 3 - α * β) * (α * β - γ * δ * (q ^ n) ^ 3) *
          (α * β * q - γ * δ * (q ^ n) ^ 3)) =
      (γ * δ * q - α * β) * (γ * δ - α * β) * (γ * δ - α * β * q) *
        (TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 3) n *
          TauCeti.qPochhammer (γ * δ * q ^ 3 / (α * β)) (q ^ 3) n *
          TauCeti.qPochhammer (γ * δ * q ^ 4 / (α * β)) (q ^ 3) n) := by
  set D := α ^ 3 * β ^ 3 * q
  have hden : D ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hα) (pow_ne_zero 3 hβ)) hq0
  have hq3n : (q ^ n) ^ 3 = q ^ (3 * n) := by rw [← pow_mul, mul_comm n 3]
  have hx1 : (1 - (γ * δ / (α * β * q)) * q ^ (3 * n)) *
      (1 - (γ * δ / (α * β * q)) * q ^ (3 * n + 1)) *
      (1 - (γ * δ / (α * β * q)) * q ^ (3 * n + 2)) =
      -((γ * δ * q * (q ^ n) ^ 3 - α * β) * (α * β - γ * δ * (q ^ n) ^ 3) *
        (α * β * q - γ * δ * (q ^ n) ^ 3)) / D := by
    dsimp only [D]
    rw [hq3n, show q ^ (3 * n + 1) = q ^ (3 * n) * q from pow_succ _ _,
      show q ^ (3 * n + 2) = q ^ (3 * n) * q ^ 2 by rw [pow_add]]
    field_simp [hα, hβ, hq0]
    ring
  have hx2 : (1 - γ * δ / (α * β * q)) * (1 - (γ * δ / (α * β * q)) * q) *
      (1 - (γ * δ / (α * β * q)) * q ^ 2) =
      -((γ * δ * q - α * β) * (γ * δ - α * β) * (γ * δ - α * β * q)) / D := by
    dsimp only [D]; field_simp [hα, hβ, hq0]; ring
  have hleft : TauCeti.qPochhammer (γ * δ / (α * β * q)) q (3 * n + 3) =
      TauCeti.qPochhammer (γ * δ / (α * β * q)) q (3 * n) *
        ((1 - (γ * δ / (α * β * q)) * q ^ (3 * n)) *
          (1 - (γ * δ / (α * β * q)) * q ^ (3 * n + 1)) *
          (1 - (γ * δ / (α * β * q)) * q ^ (3 * n + 2))) := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]
    ring
  have hright : TauCeti.qPochhammer (γ * δ / (α * β * q)) q (3 * n + 3) =
      (1 - γ * δ / (α * β * q)) * (1 - (γ * δ / (α * β * q)) * q) *
        (1 - (γ * δ / (α * β * q)) * q ^ 2) *
        (TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 3) n *
          TauCeti.qPochhammer (γ * δ * q ^ 3 / (α * β)) (q ^ 3) n *
          TauCeti.qPochhammer (γ * δ * q ^ 4 / (α * β)) (q ^ 3) n) := by
    rw [show 3 * n + 3 = 3 + 3 * n by omega, TauCeti.qPochhammer_add,
      QCalculus.qPochhammer_three_mul,
      show (γ * δ / (α * β * q)) * q ^ 3 = γ * δ * q ^ 2 / (α * β) by field_simp [hα, hβ, hq0],
      show (γ * δ * q ^ 2 / (α * β)) * q = γ * δ * q ^ 3 / (α * β) by field_simp [hα, hβ],
      show (γ * δ * q ^ 2 / (α * β)) * q ^ 2 = γ * δ * q ^ 4 / (α * β) by
        field_simp [hα, hβ],
      TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_one,
      show (γ * δ / (α * β * q)) * q * q = (γ * δ / (α * β * q)) * q ^ 2 by ring]
    ring
  have heq := hleft.symm.trans hright
  rw [hx1, hx2] at heq
  have hneg :
      TauCeti.qPochhammer (γ * δ / (α * β * q)) q (3 * n) *
          (((γ * δ * q * (q ^ n) ^ 3 - α * β) * (α * β - γ * δ * (q ^ n) ^ 3) *
            (α * β * q - γ * δ * (q ^ n) ^ 3)) / D) =
        ((γ * δ * q - α * β) * (γ * δ - α * β) * (γ * δ - α * β * q) / D) *
          (TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 3) n *
            TauCeti.qPochhammer (γ * δ * q ^ 3 / (α * β)) (q ^ 3) n *
            TauCeti.qPochhammer (γ * δ * q ^ 4 / (α * β)) (q ^ 3) n) := by
    have hneg' := congrArg Neg.neg heq
    simpa only [neg_div, mul_neg, neg_mul, neg_neg] using hneg'
  calc
    TauCeti.qPochhammer (γ * δ / (α * β * q)) q (3 * n) *
        ((γ * δ * q * (q ^ n) ^ 3 - α * β) * (α * β - γ * δ * (q ^ n) ^ 3) *
          (α * β * q - γ * δ * (q ^ n) ^ 3))
        = D * (TauCeti.qPochhammer (γ * δ / (α * β * q)) q (3 * n) *
            (((γ * δ * q * (q ^ n) ^ 3 - α * β) * (α * β - γ * δ * (q ^ n) ^ 3) *
              (α * β * q - γ * δ * (q ^ n) ^ 3)) / D)) := by field_simp [hden]
    _ = (γ * δ * q - α * β) * (γ * δ - α * β) * (γ * δ - α * β * q) *
          (TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 3) n *
            TauCeti.qPochhammer (γ * δ * q ^ 3 / (α * β)) (q ^ 3) n *
            TauCeti.qPochhammer (γ * δ * q ^ 4 / (α * β)) (q ^ 3) n) := by
          rw [hneg]; field_simp [hden]

private lemma negTwentySeventh_denom_ne_zero {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) (n k : ℕ) :
    TauCeti.qPochhammer γ q (2 * n) ≠ 0 ∧ TauCeti.qPochhammer δ q (2 * n) ≠ 0 ∧
      TauCeti.qPochhammer (γ * δ / (α * β * q)) q (3 * n) ≠ 0 ∧
      γ * δ * q * (q ^ n) ^ 3 - α * β ≠ 0 ∧ α * β - γ * δ * (q ^ n) ^ 3 ≠ 0 ∧
      α * β * q - γ * δ * (q ^ n) ^ 3 ≠ 0 ∧
      1 - γ * q ^ (2 * n + k) ≠ 0 ∧ 1 - δ * q ^ (2 * n + k) ≠ 0 := by
  have hg : TauCeti.qPochhammer γ q (2 * n) ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ (sub_ne_zero.mp (hγ j)).symm
  have hd : TauCeti.qPochhammer δ q (2 * n) ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ (sub_ne_zero.mp (hδ j)).symm
  have h3n : TauCeti.qPochhammer (γ * δ / (α * β * q)) q (3 * n) ≠ 0 := by
    simpa only [pow_zero, mul_one, pow_one] using
      qPochhammer_div_mul_pow_ne_zero hq habcd 0 1 (3 * n)
  have hge : ‖γ * δ‖ ≤ ‖γ * δ * (q ^ n) ^ 3‖ := by
    rw [norm_mul (γ * δ), norm_pow, norm_pow]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (one_le_pow₀ hq.le))
  have hge_q : ‖γ * δ‖ ≤ ‖γ * δ * q * (q ^ n) ^ 3‖ := by
    have hq_ge1 : 1 ≤ ‖q * (q ^ n) ^ 3‖ := by
      rw [norm_mul, norm_pow, norm_pow]
      exact one_le_mul_of_one_le_of_one_le hq.le (one_le_pow₀ (one_le_pow₀ hq.le))
    rw [mul_assoc, norm_mul (γ * δ)]
    exact le_mul_of_one_le_right (norm_nonneg _) hq_ge1
  have hlt_ab : ‖α * β‖ < ‖α * β * q‖ := by
    rw [norm_mul (α * β) q]
    exact lt_mul_of_one_lt_right (norm_pos_iff.mpr (mul_ne_zero hα hβ)) hq
  have hsub1 : γ * δ * q * (q ^ n) ^ 3 - α * β ≠ 0 := fun h0 ↦ by
    have heq : ‖α * β‖ = ‖γ * δ * q * (q ^ n) ^ 3‖ := by rw [sub_eq_zero.mp h0]
    linarith
  have hsub2 : α * β - γ * δ * (q ^ n) ^ 3 ≠ 0 := fun h0 ↦ by
    have heq : ‖α * β‖ = ‖γ * δ * (q ^ n) ^ 3‖ := by rw [sub_eq_zero.mp h0]
    linarith
  have hsub3 : α * β * q - γ * δ * (q ^ n) ^ 3 ≠ 0 := fun h0 ↦ by
    have heq : ‖α * β * q‖ = ‖γ * δ * (q ^ n) ^ 3‖ := by rw [sub_eq_zero.mp h0]
    linarith
  exact ⟨hg, hd, h3n, hsub1, hsub2, hsub3, hγ (2 * n + k), hδ (2 * n + k)⟩

private lemma negTwentySeventhFbar_eq_combined {𝕜 : Type*} [Field 𝕜]
    (α β γ δ q : 𝕜) (n k : ℕ) :
    negTwentySeventhFbar α β γ δ q n k =
      (-1 : 𝕜) ^ n * (α / β) ^ n * (q⁻¹) ^ (n.choose 2) * q ^ k *
        (TauCeti.qPochhammer α q k * TauCeti.qPochhammer β q (n + k) *
          TauCeti.qPochhammer (γ / β) q n * TauCeti.qPochhammer (δ / β) q n *
          TauCeti.qPochhammer (γ / α) q (2 * n) * TauCeti.qPochhammer (δ / α) q (2 * n) /
          (TauCeti.qPochhammer γ q (2 * n + k) * TauCeti.qPochhammer δ q (2 * n + k) *
            TauCeti.qPochhammer (γ * δ / (α * β * q)) q (3 * n))) := by
  dsimp only [negTwentySeventhFbar]
  rw [TauCeti.qPochhammer_add β q n k, TauCeti.qPochhammer_add γ q (2 * n) k,
    TauCeti.qPochhammer_add δ q (2 * n) k]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma negTwentySeventhFbar_k_succ {𝕜 : Type*} [Field 𝕜]
    (α β γ δ q : 𝕜) (n k : ℕ) :
    negTwentySeventhFbar α β γ δ q n (k + 1) =
      ((1 - α * q ^ k) * (1 - β * q ^ (n + k)) * q /
        ((1 - γ * q ^ (2 * n + k)) * (1 - δ * q ^ (2 * n + k)))) *
        negTwentySeventhFbar α β γ δ q n k := by
  rw [negTwentySeventhFbar_eq_combined α β γ δ q n (k + 1),
    negTwentySeventhFbar_eq_combined α β γ δ q n k,
    show n + (k + 1) = (n + k) + 1 by omega,
    show 2 * n + (k + 1) = (2 * n + k) + 1 by omega,
    TauCeti.qPochhammer_succ α q k, TauCeti.qPochhammer_succ β q (n + k),
    TauCeti.qPochhammer_succ γ q (2 * n + k), TauCeti.qPochhammer_succ δ q (2 * n + k),
    pow_succ q k]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma negTwentySeventhFbar_succ {𝕜 : Type*} [Field 𝕜]
    (α β γ δ q : 𝕜) (n k : ℕ) :
    negTwentySeventhFbar α β γ δ q (n + 1) k =
      (-(α / β) * (q⁻¹) ^ n *
        ((1 - β * q ^ (n + k)) * (1 - (γ / β) * q ^ n) * (1 - (δ / β) * q ^ n) *
          (1 - (γ / α) * q ^ (2 * n)) * (1 - (γ / α) * q ^ (2 * n + 1)) *
          (1 - (δ / α) * q ^ (2 * n)) * (1 - (δ / α) * q ^ (2 * n + 1)) /
          ((1 - γ * q ^ (2 * n + k)) * (1 - γ * q ^ (2 * n + k + 1)) *
            (1 - δ * q ^ (2 * n + k)) * (1 - δ * q ^ (2 * n + k + 1)) *
            (1 - (γ * δ / (α * β * q)) * q ^ (3 * n)) *
            (1 - (γ * δ / (α * β * q)) * q ^ (3 * n + 1)) *
            (1 - (γ * δ / (α * β * q)) * q ^ (3 * n + 2))))) *
        negTwentySeventhFbar α β γ δ q n k := by
  have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm]
  rw [negTwentySeventhFbar_eq_combined α β γ δ q (n + 1) k,
    negTwentySeventhFbar_eq_combined α β γ δ q n k,
    hchoose, pow_add (q⁻¹), pow_succ (-1 : 𝕜) n, pow_succ (α / β) n,
    show (n + 1) + k = (n + k) + 1 by omega,
    show 2 * (n + 1) + k = ((2 * n + k) + 1) + 1 by omega,
    show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    show 3 * (n + 1) = ((3 * n + 1) + 1) + 1 by omega,
    TauCeti.qPochhammer_succ β q (n + k), TauCeti.qPochhammer_succ (γ / β) q n,
    TauCeti.qPochhammer_succ (δ / β) q n,
    TauCeti.qPochhammer_succ (γ / α) q (2 * n + 1),
    TauCeti.qPochhammer_succ (γ / α) q (2 * n),
    TauCeti.qPochhammer_succ (δ / α) q (2 * n + 1),
    TauCeti.qPochhammer_succ (δ / α) q (2 * n),
    TauCeti.qPochhammer_succ γ q ((2 * n + k) + 1),
    TauCeti.qPochhammer_succ γ q (2 * n + k),
    TauCeti.qPochhammer_succ δ q ((2 * n + k) + 1),
    TauCeti.qPochhammer_succ δ q (2 * n + k),
    TauCeti.qPochhammer_succ (γ * δ / (α * β * q)) q ((3 * n + 1) + 1),
    TauCeti.qPochhammer_succ (γ * δ / (α * β * q)) q (3 * n + 1),
    TauCeti.qPochhammer_succ (γ * δ / (α * β * q)) q (3 * n)]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma negTwentySeventh_wz_y0 {𝕜 : Type*} [CommRing 𝕜] (α β' γ' δ' q : 𝕜) :
    let C0 := negTwentySeventhC0 α β' γ' δ' q 1
    let C1 := negTwentySeventhC1 α β' γ' δ' q 1
    let S := (γ' * δ' * q - α * β') * (α * β' - γ' * δ') * (α * β' * q - γ' * δ')
    q * (β' - γ') * (β' - δ') * (α - γ') * (α - γ' * q) * (α - δ') * (α - δ' * q) - S =
      C0 * (-α - β' + γ' * q + δ' * q) + C1 * (q - 1) := by
  dsimp only [negTwentySeventhC0, negTwentySeventhC1]; ring

private lemma negTwentySeventh_wz_y1 {𝕜 : Type*} [CommRing 𝕜] (α β' γ' δ' q : 𝕜) :
    let C0 := negTwentySeventhC0 α β' γ' δ' q 1
    let C1 := negTwentySeventhC1 α β' γ' δ' q 1
    let C2 := negTwentySeventhC2 α β' γ' δ' q 1
    let S := (γ' * δ' * q - α * β') * (α * β' - γ' * δ') * (α * β' * q - γ' * δ')
    (-q * β' * (β' - γ') * (β' - δ') * (α - γ') * (α - γ' * q) * (α - δ') * (α - δ' * q) +
        S * ((γ' + δ') * (q + 1))) =
      C0 * (α * β' - γ' * δ' * q ^ 2) + C1 * (-(α + β') * q + (γ' + δ') * q) +
        C2 * (q ^ 2 - 1) := by
  dsimp only [negTwentySeventhC0, negTwentySeventhC1, negTwentySeventhC2]; ring

private lemma negTwentySeventh_wz_y234 {𝕜 : Type*} [CommRing 𝕜] (α β' γ' δ' q : 𝕜) :
    let C1 := negTwentySeventhC1 α β' γ' δ' q 1
    let C2 := negTwentySeventhC2 α β' γ' δ' q 1
    let C3 := negTwentySeventhC3 α β' γ' δ' q 1
    let S := (γ' * δ' * q - α * β') * (α * β' - γ' * δ') * (α * β' * q - γ' * δ')
    (-S * (γ' * δ' * (q + 1) ^ 2 + (γ' ^ 2 + δ' ^ 2) * q) =
      C1 * (α * β' * q - γ' * δ' * q ^ 2) + C2 * (-(α + β') * q ^ 2 + (γ' + δ') * q) +
        C3 * (q ^ 3 - 1)) ∧
    (S * γ' * δ' * (γ' + δ') * q * (q + 1) =
      C2 * (α * β' * q ^ 2 - γ' * δ' * q ^ 2) + C3 * (-(α + β') * q ^ 3 + (γ' + δ') * q)) ∧
    (-S * γ' ^ 2 * δ' ^ 2 * q ^ 2 = C3 * (α * β' * q ^ 3 - γ' * δ' * q ^ 2)) := by
  dsimp only [negTwentySeventhC1, negTwentySeventhC2, negTwentySeventhC3]
  refine ⟨by ring, by ring, by ring⟩

private lemma negTwentySeventh_wz_poly_identity {𝕜 : Type*} [CommRing 𝕜]
    (α β' γ' δ' q Y : 𝕜) :
    let C0 := negTwentySeventhC0 α β' γ' δ' q 1
    let C1 := negTwentySeventhC1 α β' γ' δ' q 1
    let C2 := negTwentySeventhC2 α β' γ' δ' q 1
    let C3 := negTwentySeventhC3 α β' γ' δ' q 1
    let S := (γ' * δ' * q - α * β') * (α * β' - γ' * δ') * (α * β' * q - γ' * δ')
    let D := (1 - γ' * Y) * (1 - γ' * q * Y) * (1 - δ' * Y) * (1 - δ' * q * Y)
    Y * (q * (1 - β' * Y) * (β' - γ') * (β' - δ') * (α - γ') * (α - γ' * q) *
        (α - δ') * (α - δ' * q) - S * D) =
      (C0 + C1 * Y * q + C2 * Y ^ 2 * q ^ 2 + C3 * Y ^ 3 * q ^ 3) *
          (1 - α * Y) * (1 - β' * Y) -
        (C0 + C1 * Y + C2 * Y ^ 2 + C3 * Y ^ 3) * (1 - γ' * q * Y) * (1 - δ' * q * Y) := by
  intro C0 C1 C2 C3 S D
  have hy0 := negTwentySeventh_wz_y0 α β' γ' δ' q
  have hy1 := negTwentySeventh_wz_y1 α β' γ' δ' q
  obtain ⟨hy2, hy3, hy4⟩ := negTwentySeventh_wz_y234 α β' γ' δ' q
  have hD : D = 1 - (γ' + δ') * (q + 1) * Y +
      (γ' * δ' * (q + 1) ^ 2 + (γ' ^ 2 + δ' ^ 2) * q) * Y ^ 2 -
      γ' * δ' * (γ' + δ') * q * (q + 1) * Y ^ 3 + γ' ^ 2 * δ' ^ 2 * q ^ 2 * Y ^ 4 := by
    dsimp only [D]; ring
  have hL : Y * (q * (1 - β' * Y) * (β' - γ') * (β' - δ') * (α - γ') * (α - γ' * q) *
        (α - δ') * (α - δ' * q) - S * D) =
      (q * (β' - γ') * (β' - δ') * (α - γ') * (α - γ' * q) * (α - δ') * (α - δ' * q) - S) *
          Y +
        (-q * β' * (β' - γ') * (β' - δ') * (α - γ') * (α - γ' * q) * (α - δ') * (α - δ' * q) +
          S * ((γ' + δ') * (q + 1))) * Y ^ 2 +
        (-S * (γ' * δ' * (q + 1) ^ 2 + (γ' ^ 2 + δ' ^ 2) * q)) * Y ^ 3 +
        (S * γ' * δ' * (γ' + δ') * q * (q + 1)) * Y ^ 4 +
        (-S * γ' ^ 2 * δ' ^ 2 * q ^ 2) * Y ^ 5 := by
    rw [hD]; ring
  have hR : (C0 + C1 * Y * q + C2 * Y ^ 2 * q ^ 2 + C3 * Y ^ 3 * q ^ 3) *
        (1 - α * Y) * (1 - β' * Y) -
      (C0 + C1 * Y + C2 * Y ^ 2 + C3 * Y ^ 3) * (1 - γ' * q * Y) * (1 - δ' * q * Y) =
      (C0 * (-α - β' + γ' * q + δ' * q) + C1 * (q - 1)) * Y +
        (C0 * (α * β' - γ' * δ' * q ^ 2) + C1 * (-(α + β') * q + (γ' + δ') * q) +
          C2 * (q ^ 2 - 1)) * Y ^ 2 +
        (C1 * (α * β' * q - γ' * δ' * q ^ 2) + C2 * (-(α + β') * q ^ 2 + (γ' + δ') * q) +
          C3 * (q ^ 3 - 1)) * Y ^ 3 +
        (C2 * (α * β' * q ^ 2 - γ' * δ' * q ^ 2) + C3 * (-(α + β') * q ^ 3 + (γ' + δ') * q)) *
          Y ^ 4 +
        (C3 * (α * β' * q ^ 3 - γ' * δ' * q ^ 2)) * Y ^ 5 := by
    ring
  rw [hL, hR, hy0, hy1, hy2, hy3, hy4]

private lemma negTwentySeventh_wz_core_alg {𝕜 : Type*} [Field 𝕜]
    {C0 C1 C2 C3 α β' γ' δ' q Y : 𝕜} (hα : α ≠ 0) (hβ' : β' ≠ 0) (hq0 : q ≠ 0) (hY : Y ≠ 0)
    (hgY : 1 - γ' * Y ≠ 0) (hgqY : 1 - γ' * q * Y ≠ 0)
    (hdY : 1 - δ' * Y ≠ 0) (hdqY : 1 - δ' * q * Y ≠ 0)
    (hs1 : γ' * δ' * q - α * β' ≠ 0) (hs2 : α * β' - γ' * δ' ≠ 0)
    (hs3 : α * β' * q - γ' * δ' ≠ 0)
    (hpoly : Y * (q * (1 - β' * Y) * (β' - γ') * (β' - δ') * (α - γ') * (α - γ' * q) *
        (α - δ') * (α - δ' * q) -
        ((γ' * δ' * q - α * β') * (α * β' - γ' * δ') * (α * β' * q - γ' * δ')) *
          ((1 - γ' * Y) * (1 - γ' * q * Y) * (1 - δ' * Y) * (1 - δ' * q * Y))) =
      (C0 + C1 * Y * q + C2 * Y ^ 2 * q ^ 2 + C3 * Y ^ 3 * q ^ 3) *
          (1 - α * Y) * (1 - β' * Y) -
        (C0 + C1 * Y + C2 * Y ^ 2 + C3 * Y ^ 3) * (1 - γ' * q * Y) * (1 - δ' * q * Y)) :
    (-(α / β') *
        ((1 - β' * Y) * (1 - γ' / β') * (1 - δ' / β') *
          (1 - γ' / α) * (1 - γ' * q / α) * (1 - δ' / α) * (1 - δ' * q / α) /
          ((1 - γ' * Y) * (1 - γ' * q * Y) * (1 - δ' * Y) * (1 - δ' * q * Y) *
            (1 - γ' * δ' / (α * β' * q)) * (1 - γ' * δ' / (α * β')) *
            (1 - γ' * δ' * q / (α * β')))) - 1) =
      ((C0 * (Y * q)⁻¹ + C1 + C2 * (Y * q) + C3 * (Y * q) ^ 2) /
        ((γ' * δ' * q - α * β') * (α * β' - γ' * δ') * (α * β' * q - γ' * δ') *
          (1 - γ' * q * Y) * (1 - δ' * q * Y)) *
        ((1 - α * Y) * (1 - β' * Y) * q / ((1 - γ' * Y) * (1 - δ' * Y))) -
      (C0 * Y⁻¹ + C1 + C2 * Y + C3 * Y ^ 2) /
        ((γ' * δ' * q - α * β') * (α * β' - γ' * δ') * (α * β' * q - γ' * δ') *
          (1 - γ' * Y) * (1 - δ' * Y))) := by
  set S := (γ' * δ' * q - α * β') * (α * β' - γ' * δ') * (α * β' * q - γ' * δ')
  set D := (1 - γ' * Y) * (1 - γ' * q * Y) * (1 - δ' * Y) * (1 - δ' * q * Y)
  have hS : S ≠ 0 := mul_ne_zero (mul_ne_zero hs1 hs2) hs3
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hgY hgqY) hdY) hdqY
  have hLHS : -(α / β') *
      ((1 - β' * Y) * (1 - γ' / β') * (1 - δ' / β') *
        (1 - γ' / α) * (1 - γ' * q / α) * (1 - δ' / α) * (1 - δ' * q / α) /
        (D * (1 - γ' * δ' / (α * β' * q)) * (1 - γ' * δ' / (α * β')) *
          (1 - γ' * δ' * q / (α * β')))) - 1 =
      (q * (1 - β' * Y) * (β' - γ') * (β' - δ') * (α - γ') * (α - γ' * q) *
          (α - δ') * (α - δ' * q) - S * D) / (S * D) := by
    have hnum_fac : -(α / β') * ((1 - β' * Y) * (1 - γ' / β') * (1 - δ' / β') *
        (1 - γ' / α) * (1 - γ' * q / α) * (1 - δ' / α) * (1 - δ' * q / α)) =
        (-(q * (1 - β' * Y) * (β' - γ') * (β' - δ') * (α - γ') * (α - γ' * q) *
          (α - δ') * (α - δ' * q))) / (α ^ 3 * β' ^ 3 * q) := by field_simp [hα, hβ', hq0]
    have hden_fac : D * (1 - γ' * δ' / (α * β' * q)) * (1 - γ' * δ' / (α * β')) *
        (1 - γ' * δ' * q / (α * β')) = D * (-S / (α ^ 3 * β' ^ 3 * q)) := by
      dsimp only [S]; field_simp [hα, hβ', hq0]; ring
    have hden_a : α ^ 3 * β' ^ 3 * q ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hα) (pow_ne_zero 3 hβ')) hq0
    have hstep : -(α / β') *
        ((1 - β' * Y) * (1 - γ' / β') * (1 - δ' / β') *
          (1 - γ' / α) * (1 - γ' * q / α) * (1 - δ' / α) * (1 - δ' * q / α) /
          (D * (1 - γ' * δ' / (α * β' * q)) * (1 - γ' * δ' / (α * β')) *
            (1 - γ' * δ' * q / (α * β')))) =
        (q * (1 - β' * Y) * (β' - γ') * (β' - δ') * (α - γ') * (α - γ' * q) *
          (α - δ') * (α - δ' * q)) / (S * D) := by
      rw [mul_div_assoc', hnum_fac, hden_fac]
      generalize q * (1 - β' * Y) * (β' - γ') * (β' - δ') * (α - γ') * (α - γ' * q) *
        (α - δ') * (α - δ' * q) = N
      generalize D = d at hD ⊢; generalize S = s at hS ⊢
      field_simp [hS, hD, hden_a]
    rw [hstep, div_sub_one (mul_ne_zero hS hD)]
  have hR1 : (C0 * (Y * q)⁻¹ + C1 + C2 * (Y * q) + C3 * (Y * q) ^ 2) /
      (S * (1 - γ' * q * Y) * (1 - δ' * q * Y)) *
      ((1 - α * Y) * (1 - β' * Y) * q / ((1 - γ' * Y) * (1 - δ' * Y))) =
      ((C0 + C1 * Y * q + C2 * Y ^ 2 * q ^ 2 + C3 * Y ^ 3 * q ^ 3) *
        (1 - α * Y) * (1 - β' * Y)) / (Y * (S * D)) := by
    dsimp only [D]
    generalize 1 - α * Y = oa; generalize 1 - β' * Y = ob
    generalize 1 - γ' * Y = a at hgY ⊢; generalize 1 - γ' * q * Y = b at hgqY ⊢
    generalize 1 - δ' * Y = c at hdY ⊢; generalize 1 - δ' * q * Y = d at hdqY ⊢
    field_simp [hY, hq0, hS, hgY, hgqY, hdY, hdqY]
  have hR0 : (C0 * Y⁻¹ + C1 + C2 * Y + C3 * Y ^ 2) / (S * (1 - γ' * Y) * (1 - δ' * Y)) =
      ((C0 + C1 * Y + C2 * Y ^ 2 + C3 * Y ^ 3) * (1 - γ' * q * Y) * (1 - δ' * q * Y)) /
        (Y * (S * D)) := by
    dsimp only [D]
    generalize 1 - γ' * Y = a at hgY ⊢; generalize 1 - γ' * q * Y = b at hgqY ⊢
    generalize 1 - δ' * Y = c at hdY ⊢; generalize 1 - δ' * q * Y = d at hdqY ⊢
    field_simp [hY, hS, hgY, hgqY, hdY, hdqY]
  change -(α / β') *
      ((1 - β' * Y) * (1 - γ' / β') * (1 - δ' / β') *
        (1 - γ' / α) * (1 - γ' * q / α) * (1 - δ' / α) * (1 - δ' * q / α) /
        (D * (1 - γ' * δ' / (α * β' * q)) * (1 - γ' * δ' / (α * β')) *
          (1 - γ' * δ' * q / (α * β')))) - 1 =
    (C0 * (Y * q)⁻¹ + C1 + C2 * (Y * q) + C3 * (Y * q) ^ 2) /
      (S * (1 - γ' * q * Y) * (1 - δ' * q * Y)) *
      ((1 - α * Y) * (1 - β' * Y) * q / ((1 - γ' * Y) * (1 - δ' * Y))) -
    (C0 * Y⁻¹ + C1 + C2 * Y + C3 * Y ^ 2) / (S * (1 - γ' * Y) * (1 - δ' * Y))
  rw [hLHS, hR1, hR0, div_sub_div_same,
    div_eq_div_iff (mul_ne_zero hS hD) (mul_ne_zero hY (mul_ne_zero hS hD)),
    ← mul_assoc _ Y (S * D), mul_comm _ Y]
  exact congrArg (· * (S * D)) hpoly

private lemma negTwentySeventh_wz_core {𝕜 : Type*} [Field 𝕜]
    {α β' γ' δ' q Y : 𝕜} (hα : α ≠ 0) (hβ' : β' ≠ 0) (hq0 : q ≠ 0) (hY : Y ≠ 0)
    (hgY : 1 - γ' * Y ≠ 0) (hgqY : 1 - γ' * q * Y ≠ 0)
    (hdY : 1 - δ' * Y ≠ 0) (hdqY : 1 - δ' * q * Y ≠ 0)
    (hs1 : γ' * δ' * q - α * β' ≠ 0) (hs2 : α * β' - γ' * δ' ≠ 0)
    (hs3 : α * β' * q - γ' * δ' ≠ 0) :
    (-(α / β') *
        ((1 - β' * Y) * (1 - γ' / β') * (1 - δ' / β') *
          (1 - γ' / α) * (1 - γ' * q / α) * (1 - δ' / α) * (1 - δ' * q / α) /
          ((1 - γ' * Y) * (1 - γ' * q * Y) * (1 - δ' * Y) * (1 - δ' * q * Y) *
            (1 - γ' * δ' / (α * β' * q)) * (1 - γ' * δ' / (α * β')) *
            (1 - γ' * δ' * q / (α * β')))) - 1) =
      ((negTwentySeventhC0 α β' γ' δ' q 1 * (Y * q)⁻¹ +
          negTwentySeventhC1 α β' γ' δ' q 1 +
          negTwentySeventhC2 α β' γ' δ' q 1 * (Y * q) +
          negTwentySeventhC3 α β' γ' δ' q 1 * (Y * q) ^ 2) /
        ((γ' * δ' * q - α * β') * (α * β' - γ' * δ') * (α * β' * q - γ' * δ') *
          (1 - γ' * q * Y) * (1 - δ' * q * Y)) *
        ((1 - α * Y) * (1 - β' * Y) * q / ((1 - γ' * Y) * (1 - δ' * Y))) -
      (negTwentySeventhC0 α β' γ' δ' q 1 * Y⁻¹ +
          negTwentySeventhC1 α β' γ' δ' q 1 +
          negTwentySeventhC2 α β' γ' δ' q 1 * Y +
          negTwentySeventhC3 α β' γ' δ' q 1 * Y ^ 2) /
        ((γ' * δ' * q - α * β') * (α * β' - γ' * δ') * (α * β' * q - γ' * δ') *
          (1 - γ' * Y) * (1 - δ' * Y))) :=
  negTwentySeventh_wz_core_alg hα hβ' hq0 hY hgY hgqY hdY hdqY hs1 hs2 hs3
    (negTwentySeventh_wz_poly_identity α β' γ' δ' q Y)

private lemma negTwentySeventhRbar_eq_scaled {𝕜 : Type*} [Field 𝕜] {α β γ δ q : 𝕜}
    (hq0 : q ≠ 0) (n k : ℕ) :
    negTwentySeventhRbar α β γ δ q n k =
      let β' := β * q ^ n; let γ' := γ * (q ^ n) ^ 2; let δ' := δ * (q ^ n) ^ 2; let Y := q ^ k
      (negTwentySeventhC0 α β' γ' δ' q 1 * Y⁻¹ +
          negTwentySeventhC1 α β' γ' δ' q 1 +
          negTwentySeventhC2 α β' γ' δ' q 1 * Y +
          negTwentySeventhC3 α β' γ' δ' q 1 * Y ^ 2) /
        ((γ' * δ' * q - α * β') * (α * β' - γ' * δ') * (α * β' * q - γ' * δ') *
          (1 - γ' * Y) * (1 - δ' * Y)) := by
  dsimp only [negTwentySeventhRbar]
  have hX : q ^ n ≠ 0 := pow_ne_zero n hq0
  have hX2 : q ^ (2 * n) = (q ^ n) ^ 2 := by rw [mul_comm, pow_mul]
  rw [show q ^ (2 * n + k) = (q ^ n) ^ 2 * q ^ k by rw [pow_add, hX2], inv_pow q k]
  generalize q ^ n = X at hX ⊢; generalize q ^ k = Y
  have hc0 : negTwentySeventhC0 α β γ δ q X * X ^ 2 =
      negTwentySeventhC0 α (β * X) (γ * X ^ 2) (δ * X ^ 2) q 1 := by
    dsimp only [negTwentySeventhC0]; ring
  have hc1 : negTwentySeventhC1 α β γ δ q X * X ^ 2 =
      negTwentySeventhC1 α (β * X) (γ * X ^ 2) (δ * X ^ 2) q 1 := by
    dsimp only [negTwentySeventhC1]; ring
  have hc2 : negTwentySeventhC2 α β γ δ q X * X ^ 2 =
      negTwentySeventhC2 α (β * X) (γ * X ^ 2) (δ * X ^ 2) q 1 := by
    dsimp only [negTwentySeventhC2]; ring
  have hc3 : negTwentySeventhC3 α β γ δ q X * X ^ 2 =
      negTwentySeventhC3 α (β * X) (γ * X ^ 2) (δ * X ^ 2) q 1 := by
    dsimp only [negTwentySeventhC3]; ring
  have hnum : (negTwentySeventhC0 α β γ δ q X * Y⁻¹ + negTwentySeventhC1 α β γ δ q X +
      negTwentySeventhC2 α β γ δ q X * Y + negTwentySeventhC3 α β γ δ q X * Y ^ 2) * X ^ 2 =
      negTwentySeventhC0 α (β * X) (γ * X ^ 2) (δ * X ^ 2) q 1 * Y⁻¹ +
        negTwentySeventhC1 α (β * X) (γ * X ^ 2) (δ * X ^ 2) q 1 +
        negTwentySeventhC2 α (β * X) (γ * X ^ 2) (δ * X ^ 2) q 1 * Y +
        negTwentySeventhC3 α (β * X) (γ * X ^ 2) (δ * X ^ 2) q 1 * Y ^ 2 := by
    linear_combination Y⁻¹ * hc0 + hc1 + Y * hc2 + Y ^ 2 * hc3
  have hden : X * (γ * δ * q * X ^ 3 - α * β) * (α * β - γ * δ * X ^ 3) *
      (α * β * q - γ * δ * X ^ 3) * (1 - γ * (X ^ 2 * Y)) * (1 - δ * (X ^ 2 * Y)) * X ^ 2 =
      ((γ * X ^ 2) * (δ * X ^ 2) * q - α * (β * X)) *
        (α * (β * X) - (γ * X ^ 2) * (δ * X ^ 2)) *
        (α * (β * X) * q - (γ * X ^ 2) * (δ * X ^ 2)) *
        (1 - (γ * X ^ 2) * Y) * (1 - (δ * X ^ 2) * Y) := by ring
  rw [← mul_div_mul_right _ _ (pow_ne_zero 2 hX), hnum, hden]

private lemma isWZPair_negTwentySeventhFbar {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) :
    IsWZPair (negTwentySeventhFbar α β γ δ q) (negTwentySeventhGbar α β γ δ q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  rw [isWZPair_iff]; intro n k
  obtain ⟨_, _, _, hsub1, hsub2, hsub3, hg_2nk, hd_2nk⟩ :=
    negTwentySeventh_denom_ne_zero hq habcd hα hβ hγ hδ n k
  have hX : q ^ n ≠ 0 := pow_ne_zero n hq0
  have hY : q ^ k ≠ 0 := pow_ne_zero k hq0
  have hβ' : β * q ^ n ≠ 0 := mul_ne_zero hβ hX
  have hX2 : q ^ (2 * n) = (q ^ n) ^ 2 := by rw [mul_comm, pow_mul]
  have h2nk1 : ∀ (x : 𝕜), (x * (q ^ n) ^ 2) * q * q ^ k = x * q ^ (2 * n + k + 1) := fun x ↦ by
    rw [← hX2, show 2 * n + k + 1 = 2 * n + 1 + k by omega, pow_add, pow_succ]; ring
  have hgY : 1 - (γ * (q ^ n) ^ 2) * q ^ k ≠ 0 := by
    rw [← hX2, mul_assoc, ← pow_add]; exact hg_2nk
  have hgqY : 1 - (γ * (q ^ n) ^ 2) * q * q ^ k ≠ 0 := by rw [h2nk1]; exact hγ (2 * n + k + 1)
  have hdY : 1 - (δ * (q ^ n) ^ 2) * q ^ k ≠ 0 := by
    rw [← hX2, mul_assoc, ← pow_add]; exact hd_2nk
  have hdqY : 1 - (δ * (q ^ n) ^ 2) * q * q ^ k ≠ 0 := by rw [h2nk1]; exact hδ (2 * n + k + 1)
  have hs1 : (γ * (q ^ n) ^ 2) * (δ * (q ^ n) ^ 2) * q - α * (β * q ^ n) ≠ 0 := by
    rw [show (γ * (q ^ n) ^ 2) * (δ * (q ^ n) ^ 2) * q - α * (β * q ^ n) =
      q ^ n * (γ * δ * q * (q ^ n) ^ 3 - α * β) by ring]
    exact mul_ne_zero hX hsub1
  have hs2 : α * (β * q ^ n) - (γ * (q ^ n) ^ 2) * (δ * (q ^ n) ^ 2) ≠ 0 := by
    rw [show α * (β * q ^ n) - (γ * (q ^ n) ^ 2) * (δ * (q ^ n) ^ 2) =
      q ^ n * (α * β - γ * δ * (q ^ n) ^ 3) by ring]
    exact mul_ne_zero hX hsub2
  have hs3 : α * (β * q ^ n) * q - (γ * (q ^ n) ^ 2) * (δ * (q ^ n) ^ 2) ≠ 0 := by
    rw [show α * (β * q ^ n) * q - (γ * (q ^ n) ^ 2) * (δ * (q ^ n) ^ 2) =
      q ^ n * (α * β * q - γ * δ * (q ^ n) ^ 3) by ring]
    exact mul_ne_zero hX hsub3
  have hcore := negTwentySeventh_wz_core hα hβ' hq0 hY hgY hgqY hdY hdqY hs1 hs2 hs3
  have hR0 := negTwentySeventhRbar_eq_scaled (α := α) (β := β) (γ := γ) (δ := δ) hq0 n k
  have hR1 := negTwentySeventhRbar_eq_scaled (α := α) (β := β) (γ := γ) (δ := δ) hq0 n (k + 1)
  dsimp only at hR0 hR1; rw [pow_succ q k] at hR1
  have hstep_n_eq :
      -(α / β) * (q⁻¹) ^ n *
          ((1 - β * q ^ (n + k)) * (1 - (γ / β) * q ^ n) * (1 - (δ / β) * q ^ n) *
            (1 - (γ / α) * q ^ (2 * n)) * (1 - (γ / α) * q ^ (2 * n + 1)) *
            (1 - (δ / α) * q ^ (2 * n)) * (1 - (δ / α) * q ^ (2 * n + 1)) /
            ((1 - γ * q ^ (2 * n + k)) * (1 - γ * q ^ (2 * n + k + 1)) *
              (1 - δ * q ^ (2 * n + k)) * (1 - δ * q ^ (2 * n + k + 1)) *
              (1 - (γ * δ / (α * β * q)) * q ^ (3 * n)) *
              (1 - (γ * δ / (α * β * q)) * q ^ (3 * n + 1)) *
              (1 - (γ * δ / (α * β * q)) * q ^ (3 * n + 2)))) =
        -(α / (β * q ^ n)) *
          ((1 - (β * q ^ n) * q ^ k) * (1 - (γ * (q ^ n) ^ 2) / (β * q ^ n)) *
            (1 - (δ * (q ^ n) ^ 2) / (β * q ^ n)) *
            (1 - (γ * (q ^ n) ^ 2) / α) * (1 - (γ * (q ^ n) ^ 2) * q / α) *
            (1 - (δ * (q ^ n) ^ 2) / α) * (1 - (δ * (q ^ n) ^ 2) * q / α) /
            ((1 - (γ * (q ^ n) ^ 2) * q ^ k) * (1 - (γ * (q ^ n) ^ 2) * q * q ^ k) *
              (1 - (δ * (q ^ n) ^ 2) * q ^ k) * (1 - (δ * (q ^ n) ^ 2) * q * q ^ k) *
              (1 - (γ * (q ^ n) ^ 2) * (δ * (q ^ n) ^ 2) / (α * (β * q ^ n) * q)) *
              (1 - (γ * (q ^ n) ^ 2) * (δ * (q ^ n) ^ 2) / (α * (β * q ^ n))) *
              (1 - (γ * (q ^ n) ^ 2) * (δ * (q ^ n) ^ 2) * q / (α * (β * q ^ n))))) := by
    have hp1 : -(α / β) * (q⁻¹) ^ n = -(α / (β * q ^ n)) := by rw [inv_pow]; field_simp [hβ, hX]
    have hp_gb : (γ / β) * q ^ n = (γ * (q ^ n) ^ 2) / (β * q ^ n) := by field_simp [hβ, hX]
    have hp_db : (δ / β) * q ^ n = (δ * (q ^ n) ^ 2) / (β * q ^ n) := by field_simp [hβ, hX]
    have hp_3n0 : (γ * δ / (α * β * q)) * q ^ (3 * n) =
        (γ * (q ^ n) ^ 2) * (δ * (q ^ n) ^ 2) / (α * (β * q ^ n) * q) := by
      rw [mul_comm 3 n, pow_mul]; field_simp [hα, hβ, hq0, hX]
    have hp_3n1 : (γ * δ / (α * β * q)) * q ^ (3 * n + 1) =
        (γ * (q ^ n) ^ 2) * (δ * (q ^ n) ^ 2) / (α * (β * q ^ n)) := by
      rw [pow_succ, mul_comm 3 n, pow_mul]; field_simp [hα, hβ, hq0, hX]
    have hp_3n2 : (γ * δ / (α * β * q)) * q ^ (3 * n + 2) =
        (γ * (q ^ n) ^ 2) * (δ * (q ^ n) ^ 2) * q / (α * (β * q ^ n)) := by
      rw [pow_add, mul_comm 3 n, pow_mul]; field_simp [hα, hβ, hq0, hX]
    rw [hp1, hp_gb, hp_db, hp_3n0, hp_3n1, hp_3n2,
      pow_add q n k, pow_add q (2 * n) k, pow_succ q (2 * n + k),
      pow_succ q (2 * n), hX2]
    simp only [div_eq_mul_inv]; ring
  have hstep_k_eq :
      (1 - α * q ^ k) * (1 - β * q ^ (n + k)) * q /
          ((1 - γ * q ^ (2 * n + k)) * (1 - δ * q ^ (2 * n + k))) =
        (1 - α * q ^ k) * (1 - (β * q ^ n) * q ^ k) * q /
          ((1 - (γ * (q ^ n) ^ 2) * q ^ k) * (1 - (δ * (q ^ n) ^ 2) * q ^ k)) := by
    rw [pow_add q n k, pow_add q (2 * n) k, hX2]; ring
  dsimp only [negTwentySeventhGbar]
  rw [negTwentySeventhFbar_succ, negTwentySeventhFbar_k_succ,
    hstep_n_eq, hstep_k_eq, hR1, hR0]
  linear_combination negTwentySeventhFbar α β γ δ q n k * hcore

private lemma exists_pos_le_finite {f : ℕ → ℝ} (M₀ : ℕ) (hf : ∀ m < M₀, 0 < f m) :
    ∃ c : ℝ, 0 < c ∧ ∀ m < M₀, c ≤ f m := by
  induction M₀ with
  | zero => exact ⟨1, zero_lt_one, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩
  | succ M₀ ih =>
    obtain ⟨c, hc, hle⟩ := ih fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)
    refine ⟨min c (f M₀), lt_min hc (hf M₀ (Nat.lt_succ_self M₀)), fun m hm ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact (min_le_left _ _).trans (hle m hlt)
    · exact min_le_right _ _

private lemma exists_pos_le_norm_qinv_pow_sub {𝕜 : Type*} [NormedField 𝕜] {δ q : 𝕜}
    (hq : 1 < ‖q‖) (hδ0 : δ ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, c ≤ ‖(q⁻¹) ^ m - δ‖ := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hqi : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ0
  have hpos_all : ∀ m : ℕ, 0 < ‖(q⁻¹) ^ m - δ‖ := fun m ↦ by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    apply hδ m
    rw [← heq, ← mul_pow, inv_mul_cancel₀ hq0, one_pow, sub_self]
  have hev : ∀ᶠ m : ℕ in atTop, ‖q⁻¹‖ ^ m < ‖δ‖ / 2 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q⁻¹) hqi).eventually
      (gt_mem_nhds (half_pos hδ_pos))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  obtain ⟨c₀, hc₀, hfin⟩ := exists_pos_le_finite M₀ fun m _ ↦ hpos_all m
  refine ⟨min c₀ (‖δ‖ / 2), lt_min hc₀ (half_pos hδ_pos), fun m ↦ ?_⟩
  rcases lt_or_ge m M₀ with hlt | hge
  · exact (min_le_left _ _).trans (hfin m hlt)
  · have htri := norm_sub_norm_le δ ((q⁻¹) ^ m)
    rw [norm_sub_rev, norm_pow] at htri
    have hm := hM₀ m hge
    have hge_half : ‖δ‖ / 2 ≤ ‖(q⁻¹) ^ m - δ‖ := by linarith
    exact (min_le_right _ _).trans hge_half

private lemma norm_qinv_mul_le {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hqi : ‖q⁻¹‖ ≤ 1) (c : 𝕜) (m : ℕ) : ‖c * (q⁻¹) ^ m‖ ≤ ‖c‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg c) (pow_le_one₀ (norm_nonneg _) hqi)

private lemma norm_pm_le {𝕜 : Type*} [NormedField 𝕜] {a b : 𝕜} {A B : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a + b‖ ≤ A + B ∧ ‖a - b‖ ≤ A + B :=
  ⟨(norm_add_le a b).trans (add_le_add ha hb), (norm_sub_le a b).trans (add_le_add ha hb)⟩

private lemma q_pow_mul_qinv_pow {𝕜 : Type*} [Field 𝕜] {q : 𝕜} (hq0 : q ≠ 0)
    (n : ℕ) {D r : ℕ} (hr : r ≤ D) :
    (q ^ n) ^ r * ((q⁻¹) ^ n) ^ D = (q⁻¹) ^ ((D - r) * n) := by
  have hmul : (q ^ n) ^ r * ((q⁻¹) ^ n) ^ r = 1 := by
    rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, one_pow]
  conv_lhs => rhs; rw [← Nat.add_sub_of_le hr, pow_add]
  rw [← mul_assoc, hmul, one_mul, ← pow_mul, mul_comm n]

private lemma one_sub_mul_q2nk {𝕜 : Type*} [Field 𝕜] {q : 𝕜} (hq0 : q ≠ 0) (x : 𝕜) (n k : ℕ) :
    (1 - x * q ^ (2 * n + k)) * (((q⁻¹) ^ n) ^ 2 * (q⁻¹) ^ k) = (q⁻¹) ^ (2 * n + k) - x := by
  have hxy : ((q⁻¹) ^ n) ^ 2 * (q⁻¹) ^ k = (q⁻¹) ^ (2 * n + k) := by
    rw [← pow_mul, mul_comm n 2, ← pow_add]
  have h1 : q ^ (2 * n + k) * (((q⁻¹) ^ n) ^ 2 * (q⁻¹) ^ k) = 1 := by
    rw [hxy, ← mul_pow, mul_inv_cancel₀ hq0, one_pow]
  rw [← hxy]; linear_combination -x * h1

private lemma norm_add4_qinv_le {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hqi : ‖q⁻¹‖ ≤ 1)
    (c₁ c₂ c₃ c₄ : 𝕜) (m₁ m₂ m₃ m₄ : ℕ) :
    ‖c₁ * (q⁻¹) ^ m₁ + c₂ * (q⁻¹) ^ m₂ + c₃ * (q⁻¹) ^ m₃ + c₄ * (q⁻¹) ^ m₄‖ ≤
      ‖c₁‖ + ‖c₂‖ + ‖c₃‖ + ‖c₄‖ :=
  (norm_pm_le (norm_pm_le (norm_pm_le (norm_qinv_mul_le hqi c₁ m₁)
    (norm_qinv_mul_le hqi c₂ m₂)).1 (norm_qinv_mul_le hqi c₃ m₃)).1
    (norm_qinv_mul_le hqi c₄ m₄)).1

private noncomputable def negTwentySeventhB0 {𝕜 : Type*} [NormedField 𝕜]
    (α β γ δ q : 𝕜) : ℝ :=
  ‖q‖ * ((‖α ^ 3 * β ^ 2‖ + ‖α ^ 3 * β * δ‖ + ‖α ^ 3 * β * γ‖ + ‖α ^ 3 * γ * δ‖) +
    (‖α ^ 2 * β * δ ^ 2‖ + ‖α ^ 2 * β * γ * δ‖ + ‖α ^ 2 * β * γ ^ 2‖ + ‖α ^ 2 * γ * δ ^ 2‖) +
    (‖α ^ 2 * γ ^ 2 * δ‖ + ‖α * β * γ * δ ^ 2 * q‖ + ‖α * β * γ * δ ^ 2‖ +
      ‖α * β * γ ^ 2 * δ * q‖) +
    (‖α * β * γ ^ 2 * δ‖ + ‖α * γ ^ 2 * δ ^ 2 * q‖ + ‖α * γ ^ 2 * δ ^ 2‖ +
      ‖β * γ ^ 2 * δ ^ 2 * q‖))

private noncomputable def negTwentySeventhB1 {𝕜 : Type*} [NormedField 𝕜]
    (α β γ δ q : 𝕜) : ℝ :=
  (‖α ^ 2 * β ^ 2 * δ ^ 2 * q‖ + ‖α ^ 2 * β ^ 2 * γ * δ * q ^ 2‖ +
      ‖2 * α ^ 2 * β ^ 2 * γ * δ * q‖ + ‖α ^ 2 * β ^ 2 * γ * δ‖) +
    (‖α ^ 2 * β ^ 2 * γ ^ 2 * q‖ + ‖α ^ 2 * β * γ * δ ^ 2 * q ^ 2‖ +
      ‖α ^ 2 * β * γ * δ ^ 2 * q‖ + ‖α ^ 2 * β * γ ^ 2 * δ * q ^ 2‖) +
    (‖α ^ 2 * β * γ ^ 2 * δ * q‖ + ‖α ^ 2 * γ ^ 2 * δ ^ 2 * q ^ 2‖ +
      ‖α * β ^ 2 * γ * δ ^ 2 * q ^ 2‖ + ‖α * β ^ 2 * γ * δ ^ 2 * q‖) +
    (‖α * β ^ 2 * γ ^ 2 * δ * q ^ 2‖ + ‖α * β ^ 2 * γ ^ 2 * δ * q‖ +
      ‖α * β * γ ^ 2 * δ ^ 2 * q‖ + ‖α * β * γ ^ 2 * δ ^ 2‖) +
    (‖β ^ 2 * γ ^ 2 * δ ^ 2 * q ^ 2‖ + ‖γ ^ 3 * δ ^ 3 * q ^ 2‖ + ‖γ ^ 3 * δ ^ 3 * q‖)

private lemma norm_negTwentySeventhC0_scaled_le {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq0 : q ≠ 0) (hqi : ‖q⁻¹‖ ≤ 1) (n : ℕ) :
    ‖negTwentySeventhC0 α β γ δ q (q ^ n) * ((q⁻¹) ^ n) ^ 7‖ ≤
      negTwentySeventhB0 α β γ δ q := by
  have p := fun r (hr : r ≤ 7) ↦ q_pow_mul_qinv_pow hq0 n (D := 7) hr
  have p0 := p 0 (by omega); simp only [pow_zero] at p0
  have p1 := p 1 (by omega); simp only [pow_one] at p1
  have p7 := p 7 le_rfl; simp only [Nat.sub_self] at p7
  have hrew : negTwentySeventhC0 α β γ δ q (q ^ n) * ((q⁻¹) ^ n) ^ 7 =
      q * (((-(α ^ 3 * β ^ 2)) * (q⁻¹) ^ (7 * n) + (α ^ 3 * β * δ) * (q⁻¹) ^ ((7 - 1) * n) +
          (α ^ 3 * β * γ) * (q⁻¹) ^ ((7 - 1) * n) + (-(α ^ 3 * γ * δ)) * (q⁻¹) ^ ((7 - 2) * n)) +
        ((-(α ^ 2 * β * δ ^ 2)) * (q⁻¹) ^ ((7 - 3) * n) +
          (-(α ^ 2 * β * γ * δ)) * (q⁻¹) ^ ((7 - 3) * n) +
          (-(α ^ 2 * β * γ ^ 2)) * (q⁻¹) ^ ((7 - 3) * n) +
          (α ^ 2 * γ * δ ^ 2) * (q⁻¹) ^ ((7 - 4) * n)) +
        ((α ^ 2 * γ ^ 2 * δ) * (q⁻¹) ^ ((7 - 4) * n) +
          (α * β * γ * δ ^ 2 * q) * (q⁻¹) ^ ((7 - 5) * n) +
          (α * β * γ * δ ^ 2) * (q⁻¹) ^ ((7 - 5) * n) +
          (α * β * γ ^ 2 * δ * q) * (q⁻¹) ^ ((7 - 5) * n)) +
        ((α * β * γ ^ 2 * δ) * (q⁻¹) ^ ((7 - 5) * n) +
          (-(α * γ ^ 2 * δ ^ 2 * q)) * (q⁻¹) ^ ((7 - 6) * n) +
          (-(α * γ ^ 2 * δ ^ 2)) * (q⁻¹) ^ ((7 - 6) * n) +
          (-(β * γ ^ 2 * δ ^ 2 * q)) * (q⁻¹) ^ 0)) := by
    dsimp only [negTwentySeventhC0]
    linear_combination q * (-α ^ 3 * β ^ 2 * p0 + α ^ 3 * β * δ * p1 + α ^ 3 * β * γ * p1 -
      α ^ 3 * γ * δ * p 2 (by omega) - α ^ 2 * β * δ ^ 2 * p 3 (by omega) -
      α ^ 2 * β * γ * δ * p 3 (by omega) - α ^ 2 * β * γ ^ 2 * p 3 (by omega) +
      α ^ 2 * γ * δ ^ 2 * p 4 (by omega) + α ^ 2 * γ ^ 2 * δ * p 4 (by omega) +
      α * β * γ * δ ^ 2 * q * p 5 (by omega) + α * β * γ * δ ^ 2 * p 5 (by omega) +
      α * β * γ ^ 2 * δ * q * p 5 (by omega) + α * β * γ ^ 2 * δ * p 5 (by omega) -
      α * γ ^ 2 * δ ^ 2 * q * p 6 (by omega) - α * γ ^ 2 * δ ^ 2 * p 6 (by omega) -
      β * γ ^ 2 * δ ^ 2 * q * p7)
  rw [hrew, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have b1 := norm_add4_qinv_le hqi (-(α ^ 3 * β ^ 2)) (α ^ 3 * β * δ) (α ^ 3 * β * γ)
    (-(α ^ 3 * γ * δ)) (7 * n) ((7 - 1) * n) ((7 - 1) * n) ((7 - 2) * n)
  have b2 := norm_add4_qinv_le hqi (-(α ^ 2 * β * δ ^ 2)) (-(α ^ 2 * β * γ * δ))
    (-(α ^ 2 * β * γ ^ 2)) (α ^ 2 * γ * δ ^ 2) ((7 - 3) * n) ((7 - 3) * n) ((7 - 3) * n)
    ((7 - 4) * n)
  have b3 := norm_add4_qinv_le hqi (α ^ 2 * γ ^ 2 * δ) (α * β * γ * δ ^ 2 * q)
    (α * β * γ * δ ^ 2) (α * β * γ ^ 2 * δ * q) ((7 - 4) * n) ((7 - 5) * n) ((7 - 5) * n)
    ((7 - 5) * n)
  have b4 := norm_add4_qinv_le hqi (α * β * γ ^ 2 * δ) (-(α * γ ^ 2 * δ ^ 2 * q))
    (-(α * γ ^ 2 * δ ^ 2)) (-(β * γ ^ 2 * δ ^ 2 * q)) ((7 - 5) * n) ((7 - 6) * n) ((7 - 6) * n) 0
  simp only [norm_neg] at b1 b2 b3 b4
  exact (norm_pm_le (norm_pm_le (norm_pm_le b1 b2).1 b3).1 b4).1

private lemma norm_negTwentySeventhC1_scaled_le {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq0 : q ≠ 0) (hqi : ‖q⁻¹‖ ≤ 1) (n : ℕ) :
    ‖negTwentySeventhC1 α β γ δ q (q ^ n) * ((q⁻¹) ^ n) ^ 10‖ ≤
      negTwentySeventhB1 α β γ δ q := by
  set Xi : 𝕜 := (q⁻¹) ^ n
  have p := fun r (hr : r ≤ 6) ↦ q_pow_mul_qinv_pow hq0 n (D := 6) hr
  have p0 := p 0 (by omega); simp only [pow_zero, Nat.sub_zero] at p0
  have p1 := p 1 (by omega); simp only [pow_one] at p1
  have p6 := p 6 le_rfl; simp only [Nat.sub_self] at p6
  have hmul4 : (q ^ n) ^ 4 * Xi ^ 10 = Xi ^ 6 := by
    have h4 := q_pow_mul_qinv_pow hq0 n (D := 4) (r := 4) le_rfl
    simp only [Nat.sub_self, zero_mul, pow_zero] at h4; dsimp only [Xi]
    rw [show ((q⁻¹) ^ n) ^ 10 = ((q⁻¹) ^ n) ^ 4 * ((q⁻¹) ^ n) ^ 6 by ring, ← mul_assoc, h4,
      one_mul]
  have hrew : negTwentySeventhC1 α β γ δ q (q ^ n) * Xi ^ 10 =
      ((α ^ 2 * β ^ 2 * δ ^ 2 * q) * (q⁻¹) ^ (6 * n) +
          (α ^ 2 * β ^ 2 * γ * δ * q ^ 2) * (q⁻¹) ^ (6 * n) +
          (2 * α ^ 2 * β ^ 2 * γ * δ * q) * (q⁻¹) ^ (6 * n) +
          (α ^ 2 * β ^ 2 * γ * δ) * (q⁻¹) ^ (6 * n)) +
        ((α ^ 2 * β ^ 2 * γ ^ 2 * q) * (q⁻¹) ^ (6 * n) +
          (-(α ^ 2 * β * γ * δ ^ 2 * q ^ 2)) * (q⁻¹) ^ ((6 - 1) * n) +
          (-(α ^ 2 * β * γ * δ ^ 2 * q)) * (q⁻¹) ^ ((6 - 1) * n) +
          (-(α ^ 2 * β * γ ^ 2 * δ * q ^ 2)) * (q⁻¹) ^ ((6 - 1) * n)) +
        ((-(α ^ 2 * β * γ ^ 2 * δ * q)) * (q⁻¹) ^ ((6 - 1) * n) +
          (α ^ 2 * γ ^ 2 * δ ^ 2 * q ^ 2) * (q⁻¹) ^ ((6 - 2) * n) +
          (-(α * β ^ 2 * γ * δ ^ 2 * q ^ 2)) * (q⁻¹) ^ ((6 - 2) * n) +
          (-(α * β ^ 2 * γ * δ ^ 2 * q)) * (q⁻¹) ^ ((6 - 2) * n)) +
        ((-(α * β ^ 2 * γ ^ 2 * δ * q ^ 2)) * (q⁻¹) ^ ((6 - 2) * n) +
          (-(α * β ^ 2 * γ ^ 2 * δ * q)) * (q⁻¹) ^ ((6 - 2) * n) +
          (-(α * β * γ ^ 2 * δ ^ 2 * q)) * (q⁻¹) ^ ((6 - 3) * n) +
          (-(α * β * γ ^ 2 * δ ^ 2)) * (q⁻¹) ^ ((6 - 3) * n)) +
        ((β ^ 2 * γ ^ 2 * δ ^ 2 * q ^ 2) * (q⁻¹) ^ ((6 - 4) * n) +
          (γ ^ 3 * δ ^ 3 * q ^ 2) * (q⁻¹) ^ 0 + (γ ^ 3 * δ ^ 3 * q) * (q⁻¹) ^ 0) := by
    dsimp only [negTwentySeventhC1]; rw [mul_comm ((q ^ n) ^ 4), mul_assoc, hmul4]; dsimp only [Xi]
    linear_combination (α ^ 2 * β ^ 2 * δ ^ 2 * q) * p0 +
      (α ^ 2 * β ^ 2 * γ * δ * q ^ 2) * p0 + (2 * α ^ 2 * β ^ 2 * γ * δ * q) * p0 +
      (α ^ 2 * β ^ 2 * γ * δ) * p0 + (α ^ 2 * β ^ 2 * γ ^ 2 * q) * p0 -
      (α ^ 2 * β * γ * δ ^ 2 * q ^ 2) * p1 - (α ^ 2 * β * γ * δ ^ 2 * q) * p1 -
      (α ^ 2 * β * γ ^ 2 * δ * q ^ 2) * p1 - (α ^ 2 * β * γ ^ 2 * δ * q) * p1 +
      (α ^ 2 * γ ^ 2 * δ ^ 2 * q ^ 2) * p 2 (by omega) -
      (α * β ^ 2 * γ * δ ^ 2 * q ^ 2) * p 2 (by omega) -
      (α * β ^ 2 * γ * δ ^ 2 * q) * p 2 (by omega) -
      (α * β ^ 2 * γ ^ 2 * δ * q ^ 2) * p 2 (by omega) -
      (α * β ^ 2 * γ ^ 2 * δ * q) * p 2 (by omega) -
      (α * β * γ ^ 2 * δ ^ 2 * q) * p 3 (by omega) - (α * β * γ ^ 2 * δ ^ 2) * p 3 (by omega) +
      (β ^ 2 * γ ^ 2 * δ ^ 2 * q ^ 2) * p 4 (by omega) +
      (γ ^ 3 * δ ^ 3 * q ^ 2) * p6 + (γ ^ 3 * δ ^ 3 * q) * p6
  have b1 := norm_add4_qinv_le hqi (α ^ 2 * β ^ 2 * δ ^ 2 * q) (α ^ 2 * β ^ 2 * γ * δ * q ^ 2)
    (2 * α ^ 2 * β ^ 2 * γ * δ * q) (α ^ 2 * β ^ 2 * γ * δ) (6 * n) (6 * n) (6 * n) (6 * n)
  have b2 := norm_add4_qinv_le hqi (α ^ 2 * β ^ 2 * γ ^ 2 * q) (-(α ^ 2 * β * γ * δ ^ 2 * q ^ 2))
    (-(α ^ 2 * β * γ * δ ^ 2 * q)) (-(α ^ 2 * β * γ ^ 2 * δ * q ^ 2))
    (6 * n) ((6 - 1) * n) ((6 - 1) * n) ((6 - 1) * n)
  have b3 := norm_add4_qinv_le hqi (-(α ^ 2 * β * γ ^ 2 * δ * q))
    (α ^ 2 * γ ^ 2 * δ ^ 2 * q ^ 2) (-(α * β ^ 2 * γ * δ ^ 2 * q ^ 2))
    (-(α * β ^ 2 * γ * δ ^ 2 * q)) ((6 - 1) * n) ((6 - 2) * n) ((6 - 2) * n) ((6 - 2) * n)
  have b4 := norm_add4_qinv_le hqi (-(α * β ^ 2 * γ ^ 2 * δ * q ^ 2))
    (-(α * β ^ 2 * γ ^ 2 * δ * q)) (-(α * β * γ ^ 2 * δ ^ 2 * q))
    (-(α * β * γ ^ 2 * δ ^ 2)) ((6 - 2) * n) ((6 - 2) * n) ((6 - 3) * n) ((6 - 3) * n)
  have b5 := (norm_pm_le (norm_pm_le (norm_qinv_mul_le hqi (β ^ 2 * γ ^ 2 * δ ^ 2 * q ^ 2)
    ((6 - 4) * n)) (norm_qinv_mul_le hqi (γ ^ 3 * δ ^ 3 * q ^ 2) 0)).1
    (norm_qinv_mul_le hqi (γ ^ 3 * δ ^ 3 * q) 0)).1
  simp only [norm_neg] at b1 b2 b3 b4 b5; rw [hrew]
  exact (norm_pm_le (norm_pm_le (norm_pm_le (norm_pm_le b1 b2).1 b3).1 b4).1 b5).1

private lemma norm_negTwentySeventhRbar_le {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n k : ℕ, ‖negTwentySeventhRbar α β γ δ q n k‖ ≤ M := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hqi : ‖q⁻¹‖ ≤ 1 := by rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ hq).le
  obtain ⟨hγ0, hδ0, _⟩ := norm_div_lt_one_of_norm_mul_lt habcd
  obtain ⟨cγ, hcγ_pos, hcγ_le⟩ := exists_pos_le_norm_qinv_pow_sub hq hγ0 hγ
  obtain ⟨cδ, hcδ_pos, hcδ_le⟩ := exists_pos_le_norm_qinv_pow_sub hq hδ0 hδ
  have hgd_pos : 0 < ‖γ * δ‖ - ‖α * β * q‖ := sub_pos.mpr habcd
  have hlt_ab : ‖α * β‖ < ‖α * β * q‖ := by
    rw [norm_mul (α * β) q]; exact lt_mul_of_one_lt_right (norm_pos_iff.mpr (mul_ne_zero hα hβ)) hq
  have hlt_gd : ‖γ * δ‖ < ‖γ * δ * q‖ := by
    rw [norm_mul (γ * δ) q]
    exact lt_mul_of_one_lt_right (norm_pos_iff.mpr (mul_ne_zero hγ0 hδ0)) hq
  have hgd_pos0 : 0 < ‖γ * δ‖ - ‖α * β‖ := by linarith
  have hgdq_pos : 0 < ‖γ * δ * q‖ - ‖α * β‖ := by linarith
  set B0 : ℝ := negTwentySeventhB0 α β γ δ q; set B1 : ℝ := negTwentySeventhB1 α β γ δ q
  set B2 : ℝ := (‖γ * δ * q‖ + ‖α * β‖) * ‖γ‖ * ‖δ‖ *
    ((‖α * β * δ * q‖ + ‖α * β * δ‖ + ‖α * β * γ * q‖ + ‖α * β * γ‖) +
      (‖α * γ * δ * q‖ + ‖β * γ * δ * q‖ + ‖γ * δ ^ 2‖ + ‖γ ^ 2 * δ‖))
  set B3 : ℝ := (‖γ * δ * q‖ + ‖α * β‖) * (‖α * β‖ + ‖γ * δ‖) * ‖γ ^ 2 * δ ^ 2‖
  set Cnum : ℝ := B0 + B1 + B2 + B3
  set Cden : ℝ := (‖γ * δ * q‖ - ‖α * β‖) * (‖γ * δ‖ - ‖α * β‖) *
    (‖γ * δ‖ - ‖α * β * q‖) * cγ * cδ
  have hCden_pos : 0 < Cden :=
    mul_pos (mul_pos (mul_pos (mul_pos hgdq_pos hgd_pos0) hgd_pos) hcγ_pos) hcδ_pos
  have hCnum_nn : 0 ≤ Cnum := by
    dsimp only [Cnum, B0, B1, negTwentySeventhB0, negTwentySeventhB1, B2, B3]; positivity
  refine ⟨Cnum / Cden, div_nonneg hCnum_nn hCden_pos.le, fun n k ↦ ?_⟩
  set Xi : 𝕜 := (q⁻¹) ^ n; set Yi : 𝕜 := (q⁻¹) ^ k
  have hXi_pow_le1 : ∀ m : ℕ, ‖Xi ^ m‖ ≤ 1 := fun m ↦ by
    dsimp only [Xi]; rw [norm_pow, norm_pow]; exact pow_le_one₀ (by positivity)
      (pow_le_one₀ (norm_nonneg _) hqi)
  have hYi_pow_le1 : ∀ m : ℕ, ‖Yi ^ m‖ ≤ 1 := fun m ↦ by
    dsimp only [Yi]; rw [norm_pow, norm_pow]; exact pow_le_one₀ (by positivity)
      (pow_le_one₀ (norm_nonneg _) hqi)
  have hqX : q ^ n * Xi = 1 := by dsimp only [Xi]; rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
  have hYi_mul : ∀ m : ℕ, (q ^ k) ^ m * Yi ^ m = 1 := fun m ↦ by
    dsimp only [Yi]; rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, one_pow]
  have p3 := fun r (hr : r ≤ 3) ↦ q_pow_mul_qinv_pow hq0 n (D := 3) hr
  have p30 := p3 0 (by omega); simp only [pow_zero, one_mul, Nat.sub_zero] at p30
  have p31' := p3 1 (by omega); simp only [pow_one] at p31'
  have p32' := p3 2 (by omega); simp only [show 3 - 2 = 1 by omega, one_mul] at p32'
  have p33 := p3 3 le_rfl; simp only [Nat.sub_self, zero_mul, pow_zero] at p33
  have p30' : (q ^ n) ^ 0 * Xi ^ 3 = Xi ^ 3 := by dsimp only [Xi]; rw [pow_zero, one_mul]
  have hf1_eq : (γ * δ * q * (q ^ n) ^ 3 - α * β) * Xi ^ 3 = γ * δ * q - α * β * Xi ^ 3 := by
    linear_combination γ * δ * q * p33 - α * β * p30'
  have hf2_eq : (α * β - γ * δ * (q ^ n) ^ 3) * Xi ^ 3 = α * β * Xi ^ 3 - γ * δ := by
    linear_combination α * β * p30' - γ * δ * p33
  have hf3_eq : (α * β * q - γ * δ * (q ^ n) ^ 3) * Xi ^ 3 = α * β * q * Xi ^ 3 - γ * δ := by
    linear_combination α * β * q * p30' - γ * δ * p33
  set N0 := negTwentySeventhC0 α β γ δ q (q ^ n) * Xi ^ 7 * (Xi ^ 7 * Yi ^ 3) +
    negTwentySeventhC1 α β γ δ q (q ^ n) * Xi ^ 10 * (Xi ^ 4 * Yi ^ 2) +
    negTwentySeventhC2 α β γ δ q (q ^ n) * Xi ^ 12 * (Xi ^ 2 * Yi) +
    negTwentySeventhC3 α β γ δ q (q ^ n) * Xi ^ 14
  have hXiYi_ne : Xi ^ 14 * Yi ^ 2 ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hq0)))
    (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hq0)))
  have hnum_eq :
      (negTwentySeventhC0 α β γ δ q (q ^ n) * (q⁻¹) ^ k +
          negTwentySeventhC1 α β γ δ q (q ^ n) +
          negTwentySeventhC2 α β γ δ q (q ^ n) * q ^ k +
          negTwentySeventhC3 α β γ δ q (q ^ n) * (q ^ k) ^ 2) * (Xi ^ 14 * Yi ^ 2) = N0 := by
    have hYi_k : (q⁻¹) ^ k * Yi ^ 2 = Yi ^ 3 := by dsimp only [Yi]; ring
    have hY_Yi : q ^ k * Yi ^ 2 = Yi := by
      conv_rhs => rw [← one_mul Yi, ← hYi_mul 1, pow_one, pow_one]
      rw [pow_two]; ring
    dsimp only [N0]; rw [show Xi ^ 14 * Yi ^ 2 = (Xi ^ 7 * Xi ^ 7) * Yi ^ 2 by rw [← pow_add]]
    linear_combination negTwentySeventhC0 α β γ δ q (q ^ n) * Xi ^ 14 * hYi_k +
      negTwentySeventhC2 α β γ δ q (q ^ n) * Xi ^ 14 * hY_Yi +
      negTwentySeventhC3 α β γ δ q (q ^ n) * Xi ^ 14 * hYi_mul 2
  have hden_eq :
      (q ^ n * (γ * δ * q * (q ^ n) ^ 3 - α * β) * (α * β - γ * δ * (q ^ n) ^ 3) *
          (α * β * q - γ * δ * (q ^ n) ^ 3) * (1 - γ * q ^ (2 * n + k)) *
          (1 - δ * q ^ (2 * n + k))) * (Xi ^ 14 * Yi ^ 2) =
        (γ * δ * q - α * β * Xi ^ 3) * (α * β * Xi ^ 3 - γ * δ) *
          (α * β * q * Xi ^ 3 - γ * δ) * ((q⁻¹) ^ (2 * n + k) - γ) *
          ((q⁻¹) ^ (2 * n + k) - δ) := by
    rw [show Xi ^ 14 * Yi ^ 2 =
        Xi * Xi ^ 3 * Xi ^ 3 * Xi ^ 3 * (Xi ^ 2 * Yi) * (Xi ^ 2 * Yi) by ring]
    calc
      _ = (q ^ n * Xi) * ((γ * δ * q * (q ^ n) ^ 3 - α * β) * Xi ^ 3) *
            ((α * β - γ * δ * (q ^ n) ^ 3) * Xi ^ 3) *
            ((α * β * q - γ * δ * (q ^ n) ^ 3) * Xi ^ 3) *
            ((1 - γ * q ^ (2 * n + k)) * (Xi ^ 2 * Yi)) *
            ((1 - δ * q ^ (2 * n + k)) * (Xi ^ 2 * Yi)) := by ring
      _ = _ := by rw [hqX, one_mul, hf1_eq, hf2_eq, hf3_eq,
        one_sub_mul_q2nk hq0 γ n k, one_sub_mul_q2nk hq0 δ n k]
  have hrew : negTwentySeventhRbar α β γ δ q n k =
      N0 / ((γ * δ * q - α * β * Xi ^ 3) * (α * β * Xi ^ 3 - γ * δ) *
        (α * β * q * Xi ^ 3 - γ * δ) * ((q⁻¹) ^ (2 * n + k) - γ) *
        ((q⁻¹) ^ (2 * n + k) - δ)) := by
    dsimp only [negTwentySeventhRbar]; rw [← mul_div_mul_right _ _ hXiYi_ne, hnum_eq, hden_eq]
  have hxy_le1 : ∀ a b : ℕ, ‖Xi ^ a * Yi ^ b‖ ≤ 1 := fun a b ↦ by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hYi_pow_le1 b)).trans (hXi_pow_le1 a)
  have hXi3_ab : ‖α * β * Xi ^ 3‖ ≤ ‖α * β‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hXi_pow_le1 3)
  have hc0_le : ‖negTwentySeventhC0 α β γ δ q (q ^ n) * Xi ^ 7 * (Xi ^ 7 * Yi ^ 3)‖ ≤ B0 := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hxy_le1 7 3)).trans
      (norm_negTwentySeventhC0_scaled_le hq0 hqi n)
  have hc1_le : ‖negTwentySeventhC1 α β γ δ q (q ^ n) * Xi ^ 10 * (Xi ^ 4 * Yi ^ 2)‖ ≤ B1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hxy_le1 4 2)).trans
      (norm_negTwentySeventhC1_scaled_le hq0 hqi n)
  have hc2_le : ‖negTwentySeventhC2 α β γ δ q (q ^ n) * Xi ^ 12 * (Xi ^ 2 * Yi)‖ ≤ B2 := by
    have hf6 := q_pow_mul_qinv_pow hq0 n (D := 6) (r := 6) le_rfl
    simp only [Nat.sub_self, zero_mul, pow_zero] at hf6
    have hlin2 : (α * β * δ * q + α * β * δ + α * β * γ * q + α * β * γ -
        α * γ * δ * q * q ^ n - β * γ * δ * q * (q ^ n) ^ 2 -
        γ * δ ^ 2 * (q ^ n) ^ 3 - γ ^ 2 * δ * (q ^ n) ^ 3) * Xi ^ 3 =
        ((α * β * δ * q) * (q⁻¹) ^ (3 * n) + (α * β * δ) * (q⁻¹) ^ (3 * n) +
            (α * β * γ * q) * (q⁻¹) ^ (3 * n) + (α * β * γ) * (q⁻¹) ^ (3 * n)) +
          ((-(α * γ * δ * q)) * (q⁻¹) ^ (2 * n) + (-(β * γ * δ * q)) * (q⁻¹) ^ n +
            (-(γ * δ ^ 2)) * (q⁻¹) ^ 0 + (-(γ ^ 2 * δ)) * (q⁻¹) ^ 0) := by
      linear_combination (α * β * δ * q + α * β * δ + α * β * γ * q + α * β * γ) * p30 -
        (α * γ * δ * q) * p31' - (β * γ * δ * q) * p32' - (γ * δ ^ 2) * p33 - (γ ^ 2 * δ) * p33
    have hC2_rew : negTwentySeventhC2 α β γ δ q (q ^ n) * Xi ^ 12 =
        (γ * δ * q - α * β * Xi ^ 3) * γ * δ *
          (((α * β * δ * q) * (q⁻¹) ^ (3 * n) + (α * β * δ) * (q⁻¹) ^ (3 * n) +
              (α * β * γ * q) * (q⁻¹) ^ (3 * n) + (α * β * γ) * (q⁻¹) ^ (3 * n)) +
            ((-(α * γ * δ * q)) * (q⁻¹) ^ (2 * n) + (-(β * γ * δ * q)) * (q⁻¹) ^ n +
              (-(γ * δ ^ 2)) * (q⁻¹) ^ 0 + (-(γ ^ 2 * δ)) * (q⁻¹) ^ 0)) := by
      dsimp only [negTwentySeventhC2]
      calc _ = ((q ^ n) ^ 6 * Xi ^ 6) * ((γ * δ * q * (q ^ n) ^ 3 - α * β) * Xi ^ 3) * γ * δ *
            ((α * β * δ * q + α * β * δ + α * β * γ * q + α * β * γ -
                α * γ * δ * q * q ^ n - β * γ * δ * q * (q ^ n) ^ 2 -
                γ * δ ^ 2 * (q ^ n) ^ 3 - γ ^ 2 * δ * (q ^ n) ^ 3) * Xi ^ 3) := by ring
        _ = _ := by rw [hf6, one_mul, hf1_eq, hlin2]
    have hf1_bd : ‖γ * δ * q - α * β * Xi ^ 3‖ ≤ ‖γ * δ * q‖ + ‖α * β‖ :=
      (norm_sub_le _ _).trans (add_le_add le_rfl hXi3_ab)
    have hb1 := norm_add4_qinv_le hqi (α * β * δ * q) (α * β * δ) (α * β * γ * q) (α * β * γ)
      (3 * n) (3 * n) (3 * n) (3 * n)
    have hb2 := norm_add4_qinv_le hqi (-(α * γ * δ * q)) (-(β * γ * δ * q))
      (-(γ * δ ^ 2)) (-(γ ^ 2 * δ)) (2 * n) n 0 0
    simp only [norm_neg] at hb2; rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (by simpa only [pow_one] using hxy_le1 2 1)).trans ?_
    rw [hC2_rew, norm_mul, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf1_bd
      (norm_nonneg _)) (norm_nonneg _)) (norm_pm_le hb1 hb2).1 (norm_nonneg _) (by positivity)
  have hc3_le : ‖negTwentySeventhC3 α β γ δ q (q ^ n) * Xi ^ 14‖ ≤ B3 := by
    have hf8 := q_pow_mul_qinv_pow hq0 n (D := 8) (r := 8) le_rfl
    simp only [Nat.sub_self, zero_mul, pow_zero] at hf8
    have hC3_rew : negTwentySeventhC3 α β γ δ q (q ^ n) * Xi ^ 14 =
        -(γ * δ * q - α * β * Xi ^ 3) * (α * β * Xi ^ 3 - γ * δ) * (γ ^ 2 * δ ^ 2) := by
      dsimp only [negTwentySeventhC3]
      calc _ = -(((q ^ n) ^ 8 * Xi ^ 8) * ((γ * δ * q * (q ^ n) ^ 3 - α * β) * Xi ^ 3) *
            ((α * β - γ * δ * (q ^ n) ^ 3) * Xi ^ 3) * (γ ^ 2 * δ ^ 2)) := by ring
        _ = _ := by rw [hf8, one_mul, hf1_eq, hf2_eq]; ring
    have hf1_bd : ‖-(γ * δ * q - α * β * Xi ^ 3)‖ ≤ ‖γ * δ * q‖ + ‖α * β‖ := by
      rw [norm_neg]; exact (norm_sub_le _ _).trans (add_le_add le_rfl hXi3_ab)
    have hf2_bd : ‖α * β * Xi ^ 3 - γ * δ‖ ≤ ‖α * β‖ + ‖γ * δ‖ :=
      (norm_sub_le _ _).trans (add_le_add hXi3_ab le_rfl)
    rw [hC3_rew, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hf1_bd hf2_bd (norm_nonneg _) (by positivity))
      (norm_nonneg _)
  have hnum_le : ‖N0‖ ≤ Cnum :=
    (norm_pm_le (norm_pm_le (norm_pm_le hc0_le hc1_le).1 hc2_le).1 hc3_le).1
  have hden_ge : Cden ≤
      ‖(γ * δ * q - α * β * Xi ^ 3) * (α * β * Xi ^ 3 - γ * δ) *
        (α * β * q * Xi ^ 3 - γ * δ) * ((q⁻¹) ^ (2 * n + k) - γ) *
        ((q⁻¹) ^ (2 * n + k) - δ)‖ := by
    have hXi3_abq : ‖α * β * q * Xi ^ 3‖ ≤ ‖α * β * q‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hXi_pow_le1 3)
    have hd1 : ‖γ * δ * q‖ - ‖α * β‖ ≤ ‖γ * δ * q - α * β * Xi ^ 3‖ := by
      have ht := norm_sub_norm_le (γ * δ * q) (α * β * Xi ^ 3); linarith
    have hd2 : ‖γ * δ‖ - ‖α * β‖ ≤ ‖α * β * Xi ^ 3 - γ * δ‖ := by
      have ht := norm_sub_norm_le (γ * δ) (α * β * Xi ^ 3); rw [norm_sub_rev] at ht; linarith
    have hd3 : ‖γ * δ‖ - ‖α * β * q‖ ≤ ‖α * β * q * Xi ^ 3 - γ * δ‖ := by
      have ht := norm_sub_norm_le (γ * δ) (α * β * q * Xi ^ 3); rw [norm_sub_rev] at ht; linarith
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hd1 hd2 hgd_pos0.le (norm_nonneg _))
      hd3 hgd_pos.le (by positivity)) (hcγ_le (2 * n + k)) hcγ_pos.le (by positivity))
      (hcδ_le (2 * n + k)) hcδ_pos.le (by positivity)
  rw [hrew, norm_div]
  exact div_le_div₀ hCnum_nn hnum_le hCden_pos hden_ge

private lemma negTwentySeventhFbar_col_summable_and_tendsto {𝕜 : Type*} [NormedField 𝕜]
    {α β γ δ q : 𝕜} (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖)
    (hα : α ≠ 0) (hβ : β ≠ 0) (k : ℕ) :
    Summable (fun n : ℕ ↦ ‖negTwentySeventhFbar α β γ δ q n k‖) ∧
      Tendsto (fun N : ℕ ↦ negTwentySeventhFbar α β γ δ q N k) atTop (𝓝 0) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hqi : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  obtain ⟨hγ0, hδ0, _⟩ := norm_div_lt_one_of_norm_mul_lt habcd
  let C : ℕ → 𝕜 := fun n ↦
    -(α / β) * (q⁻¹) ^ n *
      ((1 - β * q ^ (n + k)) * (1 - (γ / β) * q ^ n) * (1 - (δ / β) * q ^ n) *
        (1 - (γ / α) * q ^ (2 * n)) * (1 - (γ / α) * q ^ (2 * n + 1)) *
        (1 - (δ / α) * q ^ (2 * n)) * (1 - (δ / α) * q ^ (2 * n + 1)) /
        ((1 - γ * q ^ (2 * n + k)) * (1 - γ * q ^ (2 * n + k + 1)) *
          (1 - δ * q ^ (2 * n + k)) * (1 - δ * q ^ (2 * n + k + 1)) *
          (1 - (γ * δ / (α * β * q)) * q ^ (3 * n)) *
          (1 - (γ * δ / (α * β * q)) * q ^ (3 * n + 1)) *
          (1 - (γ * δ / (α * β * q)) * q ^ (3 * n + 2))))
  have hC_zero : Tendsto C atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ ↦ (q⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqi
    have hp_sub : ∀ s : ℕ, 0 < s → ∀ c : 𝕜,
        Tendsto (fun n : ℕ ↦ (q⁻¹) ^ (s * n) - c) atTop (𝓝 (-c)) := fun s hs c ↦ by
      simpa using (hp.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by
        nlinarith [hs]⟩)).sub tendsto_const_nhds
    have hp7 : Tendsto (fun n : ℕ ↦ -(α / β) * (q⁻¹) ^ (7 * n)) atTop (𝓝 0) := by
      simpa using (hp.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)).const_mul
        (-(α / β))
    have hrew : ∀ n : ℕ,
        C n = (-(α / β) * (q⁻¹) ^ (7 * n)) *
          ((((q⁻¹) ^ (1 * n) - β * q ^ k) * ((q⁻¹) ^ (1 * n) - γ / β) *
              ((q⁻¹) ^ (1 * n) - δ / β) * ((q⁻¹) ^ (2 * n) - γ / α) *
              ((q⁻¹) ^ (2 * n) - γ * q / α) * ((q⁻¹) ^ (2 * n) - δ / α) *
              ((q⁻¹) ^ (2 * n) - δ * q / α)) /
            (((q⁻¹) ^ (2 * n) - γ * q ^ k) * ((q⁻¹) ^ (2 * n) - γ * q ^ (k + 1)) *
              ((q⁻¹) ^ (2 * n) - δ * q ^ k) * ((q⁻¹) ^ (2 * n) - δ * q ^ (k + 1)) *
              ((q⁻¹) ^ (3 * n) - γ * δ / (α * β * q)) *
              ((q⁻¹) ^ (3 * n) - γ * δ / (α * β)) *
              ((q⁻¹) ^ (3 * n) - γ * δ * q / (α * β)))) := fun n ↦ by
      have hfac : ∀ (x : 𝕜) (m : ℕ), 1 - x * q ^ m = q ^ m * ((q⁻¹) ^ m - x) := fun x m ↦ by
        rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_comm x]
      have hfac_add : ∀ (x : 𝕜) (m r : ℕ),
          1 - x * q ^ (m + r) = q ^ m * ((q⁻¹) ^ m - x * q ^ r) := fun x m r ↦ by
        rw [add_comm m r, pow_add, ← mul_assoc, hfac]
      have hf5 : 1 - (γ / α) * q ^ (2 * n + 1) =
          q ^ (2 * n) * ((q⁻¹) ^ (2 * n) - γ * q / α) := by
        rw [hfac_add (γ / α) (2 * n) 1, pow_one, div_mul_eq_mul_div]
      have hf7 : 1 - (δ / α) * q ^ (2 * n + 1) =
          q ^ (2 * n) * ((q⁻¹) ^ (2 * n) - δ * q / α) := by
        rw [hfac_add (δ / α) (2 * n) 1, pow_one, div_mul_eq_mul_div]
      have hgd1 : 1 - (γ * δ / (α * β * q)) * q ^ (3 * n + 1) =
          q ^ (3 * n) * ((q⁻¹) ^ (3 * n) - γ * δ / (α * β)) := by
        rw [show (γ * δ / (α * β * q)) * q ^ (3 * n + 1) = (γ * δ / (α * β)) * q ^ (3 * n) by
          rw [pow_succ']; field_simp [hα, hβ, hq0], hfac]
      have hgd2 : 1 - (γ * δ / (α * β * q)) * q ^ (3 * n + 2) =
          q ^ (3 * n) * ((q⁻¹) ^ (3 * n) - γ * δ * q / (α * β)) := by
        rw [show (γ * δ / (α * β * q)) * q ^ (3 * n + 2) = (γ * δ * q / (α * β)) * q ^ (3 * n) by
          rw [pow_add]; field_simp [hα, hβ, hq0], hfac]
      dsimp only [C]
      rw [hfac_add β n k, hfac (γ / β) n, hfac (δ / β) n, hfac (γ / α) (2 * n), hf5,
        hfac (δ / α) (2 * n), hf7, hfac_add γ (2 * n) k,
        show 2 * n + k + 1 = 2 * n + (k + 1) by omega, hfac_add γ (2 * n) (k + 1),
        hfac_add δ (2 * n) k, hfac_add δ (2 * n) (k + 1),
        hfac (γ * δ / (α * β * q)) (3 * n), hgd1, hgd2,
        show (q⁻¹) ^ n = (q⁻¹) ^ (1 * n) by rw [one_mul]]
      generalize (q⁻¹) ^ (1 * n) - β * q ^ k = a1; generalize (q⁻¹) ^ (1 * n) - γ / β = a2
      generalize (q⁻¹) ^ (1 * n) - δ / β = a3; generalize (q⁻¹) ^ (2 * n) - γ / α = a4
      generalize (q⁻¹) ^ (2 * n) - γ * q / α = a5; generalize (q⁻¹) ^ (2 * n) - δ / α = a6
      generalize (q⁻¹) ^ (2 * n) - δ * q / α = a7; generalize (q⁻¹) ^ (2 * n) - γ * q ^ k = d1
      generalize (q⁻¹) ^ (2 * n) - γ * q ^ (k + 1) = d2
      generalize (q⁻¹) ^ (2 * n) - δ * q ^ k = d3
      generalize (q⁻¹) ^ (2 * n) - δ * q ^ (k + 1) = d4
      generalize (q⁻¹) ^ (3 * n) - γ * δ / (α * β * q) = d5
      generalize (q⁻¹) ^ (3 * n) - γ * δ / (α * β) = d6
      generalize (q⁻¹) ^ (3 * n) - γ * δ * q / (α * β) = d7
      have hq11 : q ^ n * q ^ n * q ^ n * q ^ (2 * n) * q ^ (2 * n) * q ^ (2 * n) *
          q ^ (2 * n) = q ^ (11 * n) := by simp only [← pow_add]; congr 1; omega
      have hq17 : q ^ (2 * n) * q ^ (2 * n) * q ^ (2 * n) * q ^ (2 * n) * q ^ (3 * n) *
          q ^ (3 * n) * q ^ (3 * n) = q ^ (11 * n) * q ^ (6 * n) := by
        simp only [← pow_add]; congr 1; omega
      have hq7 : (q⁻¹) ^ (7 * n) = (q⁻¹) ^ n * (q ^ (6 * n))⁻¹ := by
        rw [← inv_pow, ← pow_add, show 7 * n = n + 6 * n by omega]
      rw [show q ^ n * a1 * (q ^ n * a2) * (q ^ n * a3) * (q ^ (2 * n) * a4) *
          (q ^ (2 * n) * a5) * (q ^ (2 * n) * a6) * (q ^ (2 * n) * a7) =
          q ^ (11 * n) * (a1 * a2 * a3 * a4 * a5 * a6 * a7) by rw [← hq11]; ring,
        show q ^ (2 * n) * d1 * (q ^ (2 * n) * d2) * (q ^ (2 * n) * d3) * (q ^ (2 * n) * d4) *
          (q ^ (3 * n) * d5) * (q ^ (3 * n) * d6) * (q ^ (3 * n) * d7) =
          q ^ (11 * n) * (q ^ (6 * n) * (d1 * d2 * d3 * d4 * d5 * d6 * d7)) by
          rw [← mul_assoc (q ^ (11 * n)), ← hq17]; ring,
        mul_div_mul_left _ _ (pow_ne_zero (11 * n) hq0), hq7]
      generalize a1 * a2 * a3 * a4 * a5 * a6 * a7 = A
      generalize d1 * d2 * d3 * d4 * d5 * d6 * d7 = D
      rw [div_eq_mul_inv A (q ^ (6 * n) * D), mul_inv, div_eq_mul_inv A D]; ring
    have hnum := ((((((hp_sub 1 one_pos (β * q ^ k)).mul (hp_sub 1 one_pos (γ / β))).mul
      (hp_sub 1 one_pos (δ / β))).mul (hp_sub 2 (by omega) (γ / α))).mul
      (hp_sub 2 (by omega) (γ * q / α))).mul (hp_sub 2 (by omega) (δ / α))).mul
      (hp_sub 2 (by omega) (δ * q / α))
    have hden := ((((((hp_sub 2 (by omega) (γ * q ^ k)).mul
      (hp_sub 2 (by omega) (γ * q ^ (k + 1)))).mul (hp_sub 2 (by omega) (δ * q ^ k))).mul
      (hp_sub 2 (by omega) (δ * q ^ (k + 1)))).mul
      (hp_sub 3 (by omega) (γ * δ / (α * β * q)))).mul
      (hp_sub 3 (by omega) (γ * δ / (α * β)))).mul (hp_sub 3 (by omega) (γ * δ * q / (α * β)))
    have hden_ne : (-(γ * q ^ k)) * (-(γ * q ^ (k + 1))) * (-(δ * q ^ k)) *
        (-(δ * q ^ (k + 1))) * (-(γ * δ / (α * β * q))) * (-(γ * δ / (α * β))) *
        (-(γ * δ * q / (α * β))) ≠ 0 := by
      simp only [ne_eq, mul_eq_zero, neg_eq_zero, div_eq_zero_iff, pow_eq_zero_iff', not_or]
      exact ⟨⟨⟨⟨⟨⟨⟨hγ0, fun h ↦ hq0 h.1⟩, ⟨hγ0, fun h ↦ hq0 h.1⟩⟩, ⟨hδ0, fun h ↦ hq0 h.1⟩⟩,
        ⟨hδ0, fun h ↦ hq0 h.1⟩⟩, ⟨⟨hγ0, hδ0⟩, ⟨hα, hβ⟩, hq0⟩⟩, ⟨⟨hγ0, hδ0⟩, ⟨hα, hβ⟩⟩⟩,
        ⟨⟨⟨hγ0, hδ0⟩, hq0⟩, ⟨hα, hβ⟩⟩⟩
    have hlim := hp7.mul (hnum.div hden hden_ne)
    rw [zero_mul] at hlim
    exact hlim.congr fun n ↦ (hrew n).symm
  have hf : ∀ᶠ n : ℕ in atTop,
      negTwentySeventhFbar α β γ δ q (n + 1) k = C n * negTwentySeventhFbar α β γ δ q n k :=
    Eventually.of_forall fun n ↦ negTwentySeventhFbar_succ α β γ δ q n k
  exact ⟨summable_norm_of_tendsto_factor_lt_one (by norm_num) hC_zero hf,
    tendsto_zero_of_tendsto_factor_lt_one (by norm_num) hC_zero hf⟩

/-- **Section 4.5 `-1/27` `q`-WZ Theorem (general normed-field algebraic form)**:
for any complete normed field `𝕜`, any `q, α, β, γ, δ : 𝕜` with `1 < ‖q‖`,
`‖α * β * q‖ < ‖γ * δ‖`, `α ≠ 0`, `β ≠ 0`, and non-pole denominators `1 - γ q^m ≠ 0`,
`1 - δ q^m ≠ 0`, expresses
`(1 - γ)(1 - δ)(γ δ q - α β)(γ δ - α β)(γ δ - α β q) ₃ϕ₂(α, β, q; γ, δ | q; q)` as the
accelerated `-1/27` `q`-series. -/
theorem theoremnegtwentyseventh_alg {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α β γ δ q : 𝕜} (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) :
    HasSum (fun n : ℕ ↦
      (-1 : 𝕜) ^ n * (q⁻¹) ^ (n.choose 2) *
        (TauCeti.qPochhammer (γ / α) (q ^ 2) n *
          TauCeti.qPochhammer (γ * q / α) (q ^ 2) n *
          TauCeti.qPochhammer (δ / α) (q ^ 2) n *
          TauCeti.qPochhammer (δ * q / α) (q ^ 2) n /
          (TauCeti.qPochhammer (γ * q) (q ^ 2) n *
            TauCeti.qPochhammer (γ * q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (δ * q) (q ^ 2) n *
            TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 3) n *
            TauCeti.qPochhammer (γ * δ * q ^ 3 / (α * β)) (q ^ 3) n *
            TauCeti.qPochhammer (γ * δ * q ^ 4 / (α * β)) (q ^ 3) n)) *
        (TauCeti.qPochhammer β q n * TauCeti.qPochhammer (γ / β) q n *
          TauCeti.qPochhammer (δ / β) q n) *
        negTwentySeventhPolyAlg α β γ δ q n)
      ((1 - γ) * (1 - δ) * (γ * δ * q - α * β) * (γ * δ - α * β) * (γ * δ - α * β * q) *
        QCalculus.phi32 α β q γ δ q q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  obtain ⟨k₀, ρ, hρ0, hρ1, hbound⟩ :=
    exists_uniform_qPochhammer_step_bound hq habcd (r₁ := 0) (r₂ := 1) (s₁ := 2) (s₂ := 2)
      (by omega)
  obtain ⟨M, hM0, hR_le⟩ := norm_negTwentySeventhRbar_le hq habcd hα hβ hγ hδ
  have hF_col : ∀ k : ℕ, Summable (fun n : ℕ ↦ ‖negTwentySeventhFbar α β γ δ q n k‖) ∧
      Tendsto (fun N : ℕ ↦ negTwentySeventhFbar α β γ δ q N k) atTop (𝓝 0) := fun k ↦
    negTwentySeventhFbar_col_summable_and_tendsto hq habcd hα hβ k
  obtain ⟨_, hG0_norm, hsum_wz⟩ := hasSum_wz_of_uniform_cert_and_ratio
    (isWZPair_negTwentySeventhFbar hq habcd hα hβ hγ hδ) (fun k ↦ (hF_col k).2) hM0
    (fun n k ↦ by
      dsimp only [negTwentySeventhGbar]; rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hR_le n k) (norm_nonneg _))
    (fun k _ ↦ (hF_col k).1) hρ0 hρ1
    (fun n k hk ↦ by
      obtain ⟨_, _, hstep⟩ := hbound n k hk
      simp only [zero_mul, one_mul, zero_add] at hstep
      rw [negTwentySeventhFbar_k_succ α β γ δ q n k, norm_mul]
      exact mul_le_mul_of_nonneg_right hstep (norm_nonneg _))
  have hF0_eq : ∀ k : ℕ, negTwentySeventhFbar α β γ δ q 0 k =
      (TauCeti.qPochhammer α q k * TauCeti.qPochhammer β q k /
        (TauCeti.qPochhammer γ q k * TauCeti.qPochhammer δ q k)) * q ^ k := fun k ↦ by
    simp only [negTwentySeventhFbar, Nat.choose_zero_succ, pow_zero, mul_zero, mul_one, one_mul,
      TauCeti.qPochhammer_zero, div_one]; ring
  have hphi : (∑' k : ℕ, negTwentySeventhFbar α β γ δ q 0 k) =
      QCalculus.phi32 α β q γ δ q q := by
    rw [phi32_self_eq_tsum α β γ δ hq]; exact tsum_congr hF0_eq
  have hG0_eq : ∀ n : ℕ,
      (-1 : 𝕜) ^ n * (q⁻¹) ^ (n.choose 2) *
          (TauCeti.qPochhammer (γ / α) (q ^ 2) n *
            TauCeti.qPochhammer (γ * q / α) (q ^ 2) n *
            TauCeti.qPochhammer (δ / α) (q ^ 2) n *
            TauCeti.qPochhammer (δ * q / α) (q ^ 2) n /
            (TauCeti.qPochhammer (γ * q) (q ^ 2) n *
              TauCeti.qPochhammer (γ * q ^ 2) (q ^ 2) n *
              TauCeti.qPochhammer (δ * q) (q ^ 2) n *
              TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n *
              TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 3) n *
              TauCeti.qPochhammer (γ * δ * q ^ 3 / (α * β)) (q ^ 3) n *
              TauCeti.qPochhammer (γ * δ * q ^ 4 / (α * β)) (q ^ 3) n)) *
          (TauCeti.qPochhammer β q n * TauCeti.qPochhammer (γ / β) q n *
            TauCeti.qPochhammer (δ / β) q n) *
          negTwentySeventhPolyAlg α β γ δ q n =
        ((1 - γ) * (1 - δ) * (γ * δ * q - α * β) * (γ * δ - α * β) * (γ * δ - α * β * q)) *
          negTwentySeventhGbar α β γ δ q n 0 := fun n ↦ by
    obtain ⟨_, _, _, _, _, _, hg_2n0, hd_2n0⟩ :=
      negTwentySeventh_denom_ne_zero hq habcd hα hβ hγ hδ n 0
    simp only [add_zero] at hg_2n0 hd_2n0
    have hg_shift : TauCeti.qPochhammer γ q (2 * n) * (1 - γ * q ^ (2 * n)) =
        (1 - γ) * TauCeti.qPochhammer (γ * q) (q ^ 2) n *
          TauCeti.qPochhammer (γ * q ^ 2) (q ^ 2) n := by
      rw [← TauCeti.qPochhammer_succ, QCalculus.qPochhammer_two_mul_add_one]
    have hd_shift : TauCeti.qPochhammer δ q (2 * n) * (1 - δ * q ^ (2 * n)) =
        (1 - δ) * TauCeti.qPochhammer (δ * q) (q ^ 2) n *
          TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n := by
      rw [← TauCeti.qPochhammer_succ, QCalculus.qPochhammer_two_mul_add_one]
    have hga_shift : TauCeti.qPochhammer (γ / α) q (2 * n) =
        TauCeti.qPochhammer (γ / α) (q ^ 2) n *
          TauCeti.qPochhammer (γ * q / α) (q ^ 2) n := by
      rw [QCalculus.qPochhammer_two_mul, div_mul_eq_mul_div]
    have hda_shift : TauCeti.qPochhammer (δ / α) q (2 * n) =
        TauCeti.qPochhammer (δ / α) (q ^ 2) n *
          TauCeti.qPochhammer (δ * q / α) (q ^ 2) n := by
      rw [QCalculus.qPochhammer_two_mul, div_mul_eq_mul_div]
    have hpow_ne : ∀ (x : 𝕜), (∀ m : ℕ, 1 - x * q ^ m ≠ 0) → ∀ r : ℕ,
        TauCeti.qPochhammer (x * q ^ r) (q ^ 2) n ≠ 0 := fun x hx r ↦ by
      rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ hj; apply hx (r + 2 * j)
      rw [pow_add, pow_mul, ← mul_assoc, hj, sub_self]
    have hgd_ne : ∀ r : ℕ, TauCeti.qPochhammer (γ * δ * q ^ r / (α * β)) (q ^ 3) n ≠ 0 :=
      fun r ↦ by
        simpa only [div_mul_eq_mul_div] using qPochhammer_div_ab_mul_pow_ne_zero hq habcd r 3 n
    have h1g_ne : 1 - γ ≠ 0 := by simpa only [pow_zero, mul_one] using hγ 0
    have h1d_ne : 1 - δ ≠ 0 := by simpa only [pow_zero, mul_one] using hδ 0
    have hgq1_ne := by simpa only [pow_one] using hpow_ne γ hγ 1
    have hgq2_ne := hpow_ne γ hγ 2; have hdq2_ne := hpow_ne δ hδ 2
    have hdq1_ne := by simpa only [pow_one] using hpow_ne δ hδ 1
    have hgd2_ne := hgd_ne 2; have hgd3_ne := hgd_ne 3; have hgd4_ne := hgd_ne 4
    obtain ⟨_, _, _, hs1_0, hs2_0, hs3_0, _, _⟩ :=
      negTwentySeventh_denom_ne_zero hq habcd hα hβ hγ hδ 0 0
    simp only [pow_zero, one_pow, mul_one] at hs1_0 hs2_0 hs3_0
    have hp2_ne : γ * δ - α * β ≠ 0 := fun h0 ↦ hs2_0 (by linear_combination -h0)
    have hp3_ne : γ * δ - α * β * q ≠ 0 := fun h0 ↦ hs3_0 (by linear_combination -h0)
    have hqn_ne : q ^ n ≠ 0 := pow_ne_zero n hq0
    set P0 : 𝕜 := negTwentySeventhC0 α β γ δ q (q ^ n) + negTwentySeventhC1 α β γ δ q (q ^ n) +
      negTwentySeventhC2 α β γ δ q (q ^ n) + negTwentySeventhC3 α β γ δ q (q ^ n)
    have hpoly : (α / β) ^ n * P0 = q ^ n * negTwentySeventhPolyAlg α β γ δ q n := by
      rw [negTwentySeventhPolyAlg_eq_sum, ← mul_assoc (q ^ n),
        show q ^ n * (α / (β * q)) ^ n = (α / β) ^ n by
          rw [← mul_pow]; congr 1; field_simp [hβ, hq0]]
    dsimp only [negTwentySeventhGbar, negTwentySeventhRbar, negTwentySeventhFbar]
    simp only [pow_zero, mul_one, one_pow, add_zero, TauCeti.qPochhammer_zero, div_one]
    rw [hga_shift, hda_shift]
    set pga := TauCeti.qPochhammer (γ / α) (q ^ 2) n * TauCeti.qPochhammer (γ * q / α) (q ^ 2) n
    set pda := TauCeti.qPochhammer (δ / α) (q ^ 2) n * TauCeti.qPochhammer (δ * q / α) (q ^ 2) n
    set pnum := TauCeti.qPochhammer β q n * TauCeti.qPochhammer (γ / β) q n *
      TauCeti.qPochhammer (δ / β) q n
    set pref := (1 - γ) * (1 - δ) * (γ * δ * q - α * β) * (γ * δ - α * β) * (γ * δ - α * β * q)
    have hstep1 :
        pref * (P0 / (q ^ n * (γ * δ * q * (q ^ n) ^ 3 - α * β) *
            (α * β - γ * δ * (q ^ n) ^ 3) * (α * β * q - γ * δ * (q ^ n) ^ 3) *
            (1 - γ * q ^ (2 * n)) * (1 - δ * q ^ (2 * n))) *
            ((-1 : 𝕜) ^ n * (α / β) ^ n * (q⁻¹) ^ (n.choose 2) *
              (pnum * pga * pda /
                (TauCeti.qPochhammer γ q (2 * n) * TauCeti.qPochhammer δ q (2 * n) *
                  TauCeti.qPochhammer (γ * δ / (α * β * q)) q (3 * n))))) =
          pref * ((-1 : 𝕜) ^ n * (q⁻¹) ^ (n.choose 2) * pga * pda * pnum * ((α / β) ^ n * P0)) /
            (q ^ n * (TauCeti.qPochhammer γ q (2 * n) * (1 - γ * q ^ (2 * n))) *
              (TauCeti.qPochhammer δ q (2 * n) * (1 - δ * q ^ (2 * n))) *
              (TauCeti.qPochhammer (γ * δ / (α * β * q)) q (3 * n) *
                ((γ * δ * q * (q ^ n) ^ 3 - α * β) * (α * β - γ * δ * (q ^ n) ^ 3) *
                  (α * β * q - γ * δ * (q ^ n) ^ 3)))) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    symm
    rw [hstep1, hpoly, hg_shift, hd_shift,
      qPochhammer_three_mul_shift_negTwentySeventh (γ := γ) (δ := δ) hα hβ hq0 n]
    dsimp only [pga, pda, pnum, pref]
    generalize negTwentySeventhPolyAlg α β γ δ q n = Pn
    generalize (-1 : 𝕜) ^ n * (q⁻¹) ^ (n.choose 2) = sg; generalize q ^ n = qn at hqn_ne ⊢
    generalize TauCeti.qPochhammer (γ * q) (q ^ 2) n = pg1 at hgq1_ne ⊢
    generalize TauCeti.qPochhammer (γ * q ^ 2) (q ^ 2) n = pg2 at hgq2_ne ⊢
    generalize TauCeti.qPochhammer (δ * q) (q ^ 2) n = pd1 at hdq1_ne ⊢
    generalize TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n = pd2 at hdq2_ne ⊢
    generalize TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 3) n = pgd2 at hgd2_ne ⊢
    generalize TauCeti.qPochhammer (γ * δ * q ^ 3 / (α * β)) (q ^ 3) n = pgd3 at hgd3_ne ⊢
    generalize TauCeti.qPochhammer (γ * δ * q ^ 4 / (α * β)) (q ^ 3) n = pgd4 at hgd4_ne ⊢
    generalize 1 - γ = cg at h1g_ne ⊢; generalize 1 - δ = cd at h1d_ne ⊢
    generalize γ * δ * q - α * β = c1 at hs1_0 ⊢
    generalize γ * δ - α * β = c2 at hp2_ne ⊢; generalize γ * δ - α * β * q = c3 at hp3_ne ⊢
    field_simp [hqn_ne, h1g_ne, h1d_ne, hgq1_ne, hgq2_ne, hdq1_ne, hdq2_ne, hgd2_ne, hgd3_ne,
      hgd4_ne, hs1_0, hp2_ne, hp3_ne]
  have hsum_G0 : HasSum (fun n : ℕ ↦ negTwentySeventhGbar α β γ δ q n 0)
      (QCalculus.phi32 α β q γ δ q q) := by
    rw [← hphi, hsum_wz.tsum_eq]; exact hG0_norm.of_norm.hasSum
  exact (hsum_G0.mul_left
    ((1 - γ) * (1 - δ) * (γ * δ * q - α * β) * (γ * δ - α * β) * (γ * δ - α * β * q))).congr_fun
    hG0_eq

/-- **Section 4.5 `-1/27` `q`-WZ Theorem (real-parameter real-base specialization)**:
for `1 < q : ℝ` and real parameters `a, b, c, d : ℝ` satisfying `|q^(a + b + 1) / q^(c + d)| < 1`,
`∀ m : ℕ, c + m ≠ 0`, and `∀ m : ℕ, d + m ≠ 0`, specializes `theoremnegtwentyseventh_alg` to
`q^a, q^b, q^c, q^d`. -/
theorem theoremnegtwentyseventh {a b c d q : ℝ} (hq : 1 < q)
    (hconv : |q ^ (a + b + 1) / q ^ (c + d)| < 1)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) :
    HasSum (fun n : ℕ ↦
      (-1 : ℝ) ^ n * q ^ (-(n.choose 2 : ℝ)) *
        (TauCeti.qPochhammer (q ^ (-a + c)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (-a + c + 1)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (-a + d)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (-a + d + 1)) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ (c + 1)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (c + 2)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (d + 1)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (d + 2)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (-a - b + c + d + 2)) (q ^ 3) n *
            TauCeti.qPochhammer (q ^ (-a - b + c + d + 3)) (q ^ 3) n *
            TauCeti.qPochhammer (q ^ (-a - b + c + d + 4)) (q ^ 3) n)) *
        (TauCeti.qPochhammer (q ^ b) q n * TauCeti.qPochhammer (q ^ (-b + c)) q n *
          TauCeti.qPochhammer (q ^ (-b + d)) q n) *
        negTwentySeventhPolyAlg (q ^ a) (q ^ b) (q ^ c) (q ^ d) q n)
      ((1 - q ^ c) * (1 - q ^ d) * (q ^ (c + d + 1) - q ^ (a + b)) *
        (q ^ (c + d) - q ^ (a + b)) * (q ^ (c + d) - q ^ (a + b + 1)) *
        QCalculus.phi32 (q ^ a) (q ^ b) q (q ^ c) (q ^ d) q q) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq_norm : 1 < ‖q‖ := by rwa [Real.norm_eq_abs, abs_of_pos hq_pos]
  obtain ⟨_, habcd⟩ := abs_rpow_mul_lt_of_div_lt_one hq hconv
  have rpow_ne_one : ∀ {x : ℝ}, x ≠ 0 → q ^ x ≠ 1 := fun hx hp ↦ by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact (Real.rpow_lt_one_of_one_lt_of_neg hq hlt).ne hp
    · exact (Real.one_lt_rpow hq hgt).ne' hp
  have hqc : ∀ m : ℕ, 1 - q ^ c * q ^ m ≠ 0 := fun m hm ↦
    rpow_ne_one (hc m) (by rw [Real.rpow_add hq_pos, Real.rpow_natCast]; linear_combination -hm)
  have hqd : ∀ m : ℕ, 1 - q ^ d * q ^ m ≠ 0 := fun m hm ↦
    rpow_ne_one (hd m) (by rw [Real.rpow_add hq_pos, Real.rpow_natCast]; linear_combination -hm)
  have h := theoremnegtwentyseventh_alg hq_norm habcd (Real.rpow_pos_of_pos hq_pos a).ne'
    (Real.rpow_pos_of_pos hq_pos b).ne' hqc hqd
  have e1 : q ^ a * q ^ b = q ^ (a + b) := (Real.rpow_add hq_pos a b).symm
  have e2 : q ^ c * q ^ d = q ^ (c + d) := (Real.rpow_add hq_pos c d).symm
  have e3 : q ^ a * q ^ b * q = q ^ (a + b + 1) := by rw [e1, ← Real.rpow_add_one hq_pos.ne']
  have e4 : q ^ c * q ^ d * q = q ^ (c + d + 1) := by rw [e2, ← Real.rpow_add_one hq_pos.ne']
  have e_sub : ∀ x y : ℝ, q ^ x / q ^ y = q ^ (-y + x) := fun x y ↦ by
    rw [← Real.rpow_sub hq_pos]; ring_nf
  have e_sub1 : ∀ x y : ℝ, q ^ x * q / q ^ y = q ^ (-y + x + 1) := fun x y ↦ by
    rw [← Real.rpow_add_one hq_pos.ne', ← Real.rpow_sub hq_pos]; ring_nf
  have e_p1 : ∀ x : ℝ, q ^ x * q = q ^ (x + 1) := fun x ↦ (Real.rpow_add_one hq_pos.ne' x).symm
  have e_p2 : ∀ x : ℝ, q ^ x * q ^ 2 = q ^ (x + 2) := fun x ↦ by
    rw [← Real.rpow_natCast q 2, ← Real.rpow_add hq_pos]; norm_num
  have e_gd : ∀ r : ℕ, q ^ c * q ^ d * q ^ r / (q ^ a * q ^ b) =
      q ^ (-a - b + c + d + r) := fun r ↦ by
    rw [e1, e2, ← Real.rpow_natCast q r, ← Real.rpow_add hq_pos, ← Real.rpow_sub hq_pos]; ring_nf
  rw [e_sub c a, e_sub1 c a, e_sub d a, e_sub1 d a, e_p1 c, e_p2 c, e_p1 d, e_p2 d,
    e_gd 2, e_gd 3, e_gd 4, e_sub c b, e_sub d b, e4, e3, e1, e2] at h
  norm_num at h
  refine h.congr_fun fun n ↦ ?_
  rw [show q ^ (-(n.choose 2 : ℝ)) = (q ^ n.choose 2)⁻¹ by
    rw [Real.rpow_neg hq_pos.le, Real.rpow_natCast]]

/-- **Section 4.5 `-1/27` `q`-WZ Theorem (complex-base specialization)**:
for `q : ℂ` with `1 < ‖q‖`, real parameters `a, b, c, d : ℝ` with
`‖q ^ ((a + b + 1 : ℝ) : ℂ) / q ^ ((c + d : ℝ) : ℂ)‖ < 1`, and non-pole denominators
`1 - q ^ (c : ℂ) * q ^ m ≠ 0`, `1 - q ^ (d : ℂ) * q ^ m ≠ 0`. -/
theorem theoremnegtwentyseventh_complex {a b c d : ℝ} {q : ℂ} (hq : 1 < ‖q‖)
    (hconv : ‖q ^ ((a + b + 1 : ℝ) : ℂ) / q ^ ((c + d : ℝ) : ℂ)‖ < 1)
    (hc : ∀ m : ℕ, 1 - q ^ (c : ℂ) * q ^ m ≠ 0)
    (hd : ∀ m : ℕ, 1 - q ^ (d : ℂ) * q ^ m ≠ 0) :
    HasSum (fun n : ℕ ↦
      (-1 : ℂ) ^ n * q ^ ((-(n.choose 2 : ℝ) : ℂ)) *
        (TauCeti.qPochhammer (q ^ ((-a + c : ℝ) : ℂ)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ ((-a + c + 1 : ℝ) : ℂ)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ ((-a + d : ℝ) : ℂ)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ ((-a + d + 1 : ℝ) : ℂ)) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ ((c + 1 : ℝ) : ℂ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ ((c + 2 : ℝ) : ℂ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ ((d + 1 : ℝ) : ℂ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ ((d + 2 : ℝ) : ℂ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ ((-a - b + c + d + 2 : ℝ) : ℂ)) (q ^ 3) n *
            TauCeti.qPochhammer (q ^ ((-a - b + c + d + 3 : ℝ) : ℂ)) (q ^ 3) n *
            TauCeti.qPochhammer (q ^ ((-a - b + c + d + 4 : ℝ) : ℂ)) (q ^ 3) n)) *
        (TauCeti.qPochhammer (q ^ (b : ℂ)) q n *
          TauCeti.qPochhammer (q ^ ((-b + c : ℝ) : ℂ)) q n *
          TauCeti.qPochhammer (q ^ ((-b + d : ℝ) : ℂ)) q n) *
        negTwentySeventhPolyAlg (q ^ (a : ℂ)) (q ^ (b : ℂ)) (q ^ (c : ℂ)) (q ^ (d : ℂ)) q n)
      ((1 - q ^ (c : ℂ)) * (1 - q ^ (d : ℂ)) *
        (q ^ ((c + d + 1 : ℝ) : ℂ) - q ^ ((a + b : ℝ) : ℂ)) *
        (q ^ ((c + d : ℝ) : ℂ) - q ^ ((a + b : ℝ) : ℂ)) *
        (q ^ ((c + d : ℝ) : ℂ) - q ^ ((a + b + 1 : ℝ) : ℂ)) *
        QCalculus.phi32 (q ^ (a : ℂ)) (q ^ (b : ℂ)) q (q ^ (c : ℂ)) (q ^ (d : ℂ)) q q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hconv' : ‖q ^ ((a : ℂ) + b + 1) / q ^ ((c : ℂ) + d)‖ < 1 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using hconv
  obtain ⟨_, habcd⟩ := norm_cpow_mul_lt_of_div_lt_one hq hconv'
  have h := theoremnegtwentyseventh_alg hq habcd (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)) hc hd
  have hadd : ∀ x y : ℝ, q ^ (x : ℂ) * q ^ (y : ℂ) = q ^ ((x + y : ℝ) : ℂ) := fun x y ↦ by
    rw [Complex.ofReal_add, Complex.cpow_add _ _ hq0]
  have hsub : ∀ x y : ℝ, q ^ (x : ℂ) / q ^ (y : ℂ) = q ^ ((-y + x : ℝ) : ℂ) := fun x y ↦ by
    rw [Complex.ofReal_add, Complex.ofReal_neg, add_comm, ← Complex.cpow_sub _ _ hq0]; rfl
  have hm1 : ∀ x : ℝ, q ^ (x : ℂ) * q = q ^ ((x + 1 : ℝ) : ℂ) := fun x ↦ by
    simpa only [Complex.ofReal_one, Complex.cpow_one] using hadd x 1
  have hm2 : ∀ x : ℝ, q ^ (x : ℂ) * q ^ 2 = q ^ ((x + 2 : ℝ) : ℂ) := fun x ↦ by
    simpa only [Complex.ofReal_ofNat, Complex.cpow_two] using hadd x 2
  have hmn : ∀ r : ℕ, q ^ r = q ^ ((r : ℝ) : ℂ) := fun r ↦ by
    rw [Complex.ofReal_natCast, Complex.cpow_natCast]
  have e_sub1 : ∀ x y : ℝ, q ^ (x : ℂ) * q / q ^ (y : ℂ) = q ^ ((-y + x + 1 : ℝ) : ℂ) :=
    fun x y ↦ by rw [hm1 x, hsub]; congr 2; ring
  have e_gd : ∀ r : ℕ, q ^ (c : ℂ) * q ^ (d : ℂ) * q ^ r / (q ^ (a : ℂ) * q ^ (b : ℂ)) =
      q ^ ((-a - b + c + d + (r : ℝ) : ℝ) : ℂ) := fun r ↦ by
    rw [hadd c d, hmn r, hadd (c + d) r, hadd a b, hsub]; congr 2; ring
  rw [hsub c a, e_sub1 c a, hsub d a, e_sub1 d a, hm1 c, hm2 c, hm1 d, hm2 d,
    e_gd 2, e_gd 3, e_gd 4, hsub c b, hsub d b, show q ^ (c : ℂ) * q ^ (d : ℂ) * q =
      q ^ ((c + d + 1 : ℝ) : ℂ) by rw [hadd c d, hm1],
    show q ^ (a : ℂ) * q ^ (b : ℂ) * q = q ^ ((a + b + 1 : ℝ) : ℂ) by rw [hadd a b, hm1],
    hadd a b, hadd c d] at h
  simp only [show ((-a - b + c + d + ((2 : ℕ) : ℝ)) : ℝ) = -a - b + c + d + 2 by norm_num,
    show ((-a - b + c + d + ((3 : ℕ) : ℝ)) : ℝ) = -a - b + c + d + 3 by norm_num,
    show ((-a - b + c + d + ((4 : ℕ) : ℝ)) : ℝ) = -a - b + c + d + 4 by norm_num] at h
  refine h.congr_fun fun n ↦ ?_
  rw [show q ^ ((-(n.choose 2 : ℝ) : ℂ)) = (q⁻¹) ^ (n.choose 2) by
    rw [Complex.ofReal_natCast, Complex.cpow_neg, Complex.cpow_natCast, inv_pow]]

end TheoremNegTwentySeventhQ

end Papers.arxiv_2602_14314
