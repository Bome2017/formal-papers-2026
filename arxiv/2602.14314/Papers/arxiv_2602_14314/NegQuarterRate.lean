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

import Mathlib.Analysis.Normed.Field.Instances

/-!
# Multiparameter `q`-Analogues of Convergence Rate `-1/4` (Theorem 2)

This module formalizes under standard Lean axioms the `-1/4` convergence-rate `q`-WZ theory from
Section 4.2 of John M. Campbell's paper *"The construction of $q$-analogues via $_3\phi_2$-series
and $q$-difference equations"* (`arXiv:2602.14314v1`):

1. **`EKHAD`-normalized `q`-WZ pair (`negQuarterFbar`, `negQuarterRbar`, `negQuarterGbar`)**:
   applying `EKHAD`-normalization to the seed
   `F(n, k) = q^k (α, β q^n; q)_k / (γ q^n, δ q^(2n); q)_k` produces an exact `q`-WZ pair with
   uniformly bounded rational certificate on `1 < ‖q‖` when `‖α * β * q‖ < ‖γ * δ‖`.
2. **Theorem 2 (`theoremnegquart_alg`, `theoremnegquart`, `theoremnegquart_complex`)**:
   proves the bilateral WZ summation identity over any complete normed field `𝕜` (`1 < ‖q‖`) and
   specializes it to real base `1 < q : ℝ` and complex base `q : ℂ` (`1 < ‖q‖`) with real
   parameters `a, b, c, d : ℝ`.

## Main declarations

* `Papers.arxiv_2602_14314.negQuarterPolyAlg`, `Papers.arxiv_2602_14314.negQuarterPolyAlg_def`.
* `Papers.arxiv_2602_14314.negQuarterFbar`, `Papers.arxiv_2602_14314.negQuarterRbar`,
  `Papers.arxiv_2602_14314.negQuarterGbar`.
* `Papers.arxiv_2602_14314.theoremnegquart_alg`, `Papers.arxiv_2602_14314.theoremnegquart`,
  `Papers.arxiv_2602_14314.theoremnegquart_complex`.

## Source correspondence

* `qaccelerateV238.tex`:
  - `\label{inputnegquart}`: `negQuarterFbar`, `negQuarterRbar`, `negQuarterGbar`.
  - `\label{theoremnegquart}` (Theorem 2): `negQuarterPolyAlg`, `negQuarterPolyAlg_def`,
    `theoremnegquart_alg`, `theoremnegquart`, `theoremnegquart_complex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_14314

open Filter Finset
open scoped Topology

/-! ### Section 4.2: Theorem 2 (`q`-WZ Proof on `1 < ‖q‖`) -/

section TheoremNegQuarterQ

/-- The `q`-polynomial factor `p(n)` in Theorem 2 expressed in algebraic parameters
`α = q^a, β = q^b, γ = q^c, δ = q^d`. -/
noncomputable def negQuarterPolyAlg {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n : ℕ) : 𝕜 :=
  (α / (β * q)) ^ n *
    (-α * β * γ * δ * q ^ (3 * n) - α * β * γ * δ * q ^ (3 * n + 1) +
      α * β * γ * δ ^ 2 * q ^ (5 * n) - α * β * δ ^ 2 * q ^ (4 * n + 1) +
      α ^ 2 * β * q + α * γ * δ ^ 2 * q ^ (4 * n + 1) -
      α ^ 2 * δ * q ^ (n + 1) + α * δ ^ 2 * q ^ (3 * n + 1) +
      β * γ * δ ^ 2 * q ^ (5 * n + 1) - γ * δ ^ 2 * q ^ (4 * n + 1) +
      γ ^ 2 * δ ^ 2 * q ^ (5 * n) - γ ^ 2 * δ ^ 3 * q ^ (7 * n))

theorem negQuarterPolyAlg_def {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n : ℕ) :
    negQuarterPolyAlg α β γ δ q n =
      (α / (β * q)) ^ n *
        (-α * β * γ * δ * q ^ (3 * n) - α * β * γ * δ * q ^ (3 * n + 1) +
          α * β * γ * δ ^ 2 * q ^ (5 * n) - α * β * δ ^ 2 * q ^ (4 * n + 1) +
          α ^ 2 * β * q + α * γ * δ ^ 2 * q ^ (4 * n + 1) -
          α ^ 2 * δ * q ^ (n + 1) + α * δ ^ 2 * q ^ (3 * n + 1) +
          β * γ * δ ^ 2 * q ^ (5 * n + 1) - γ * δ ^ 2 * q ^ (4 * n + 1) +
          γ ^ 2 * δ ^ 2 * q ^ (5 * n) - γ ^ 2 * δ ^ 3 * q ^ (7 * n)) := by
  rfl

/-- Normalized bivariate sequence `\overline{F}(n, k; q)` in the proof of Theorem 2. -/
noncomputable def negQuarterFbar {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) : 𝕜 :=
  (-1 : 𝕜) ^ n * (α / β) ^ n * (q⁻¹) ^ (n.choose 2) *
    (q ^ k *
      (TauCeti.qPochhammer α q k * TauCeti.qPochhammer (β * q ^ n) q k /
        (TauCeti.qPochhammer (γ * q ^ n) q k * TauCeti.qPochhammer (δ * q ^ (2 * n)) q k))) *
    (TauCeti.qPochhammer β q n * TauCeti.qPochhammer (γ / α) q n *
      TauCeti.qPochhammer (δ / β) q n * TauCeti.qPochhammer (δ / α) q (2 * n) /
      (TauCeti.qPochhammer γ q n * TauCeti.qPochhammer δ q (2 * n) *
        TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n)))

/-- `q`-WZ rational certificate `\overline{R}(n, k; q)` in the proof of Theorem 2. -/
noncomputable def negQuarterRbar {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) : 𝕜 :=
  ((-γ * δ ^ 2 * q * (q ^ n) ^ 4 + α * δ ^ 2 * q * (q ^ n) ^ 3 -
        α ^ 2 * δ * q * q ^ n + α ^ 2 * β * q) * (q⁻¹) ^ k +
      (γ ^ 2 * δ ^ 2 * (q ^ n) ^ 5 + β * γ * δ ^ 2 * q * (q ^ n) ^ 5 +
        α * γ * δ ^ 2 * q * (q ^ n) ^ 4 - α * β * δ ^ 2 * q * (q ^ n) ^ 4 -
        α * β * γ * δ * (q ^ n) ^ 3 - α * β * γ * δ * q * (q ^ n) ^ 3) +
      (-γ ^ 2 * δ ^ 3 * (q ^ n) ^ 7 + α * β * γ * δ ^ 2 * (q ^ n) ^ 5) * q ^ k) /
    (q ^ n * (α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n)) *
      (1 - δ * q ^ (2 * n + k)))

/-- Companion bivariate sequence
`\overline{G}(n, k; q) = \overline{R}(n, k; q) \overline{F}(n, k; q)` in the proof of Theorem 2. -/
noncomputable def negQuarterGbar {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) : 𝕜 :=
  negQuarterRbar α β γ δ q n k * negQuarterFbar α β γ δ q n k

private lemma qPochhammer_two_mul_shift_negQuarter {𝕜 : Type*} [Field 𝕜] {α β γ δ q : 𝕜}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hq0 : q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) *
        ((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n))) =
      (γ * δ - α * β) * (γ * δ - α * β * q) *
        (TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
          TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n) := by
  set D := α ^ 2 * β ^ 2 * q
  have hden : D ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 2 hβ)) hq0
  have hx1 : (1 - (γ * δ / (α * β * q)) * q ^ (2 * n)) *
      (1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1)) =
      ((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n))) / D := by
    dsimp only [D]; rw [pow_succ']; field_simp [hα, hβ, hq0]
  have hx2 : (1 - γ * δ / (α * β * q)) * (1 - (γ * δ / (α * β * q)) * q) =
      ((γ * δ - α * β) * (γ * δ - α * β * q)) / D := by
    dsimp only [D]; field_simp [hα, hβ, hq0]; ring
  have hleft : TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n + 2) =
      TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) *
        ((1 - (γ * δ / (α * β * q)) * q ^ (2 * n)) *
          (1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1))) := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, mul_assoc]
  have hright : TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n + 2) =
      (1 - γ * δ / (α * β * q)) * (1 - (γ * δ / (α * β * q)) * q) *
        TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
          TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n := by
    rw [show 2 * n + 2 = 2 + 2 * n by omega, TauCeti.qPochhammer_add, QCalculus.qPochhammer_two_mul,
      show (γ * δ / (α * β * q)) * q ^ 2 = γ * δ * q / (α * β) by field_simp [hα, hβ, hq0],
      show (γ * δ * q / (α * β)) * q = γ * δ * q ^ 2 / (α * β) by field_simp [hα, hβ],
      TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_one, mul_assoc]
    ring
  have heq := hleft.symm.trans hright
  rw [hx1, hx2] at heq
  calc
    TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) *
        ((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n)))
        = D * (TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) *
            (((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n))) / D)) := by
          field_simp [hden]
    _ = (γ * δ - α * β) * (γ * δ - α * β * q) *
          (TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
            TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n) := by
          rw [heq]; field_simp [hden]

private lemma negQuarter_denom_ne_zero {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) (n k : ℕ) :
    TauCeti.qPochhammer γ q n ≠ 0 ∧ TauCeti.qPochhammer δ q (2 * n) ≠ 0 ∧
      TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) ≠ 0 ∧
      α * β - γ * δ * q ^ (2 * n) ≠ 0 ∧ α * β * q - γ * δ * q ^ (2 * n) ≠ 0 ∧
      1 - δ * q ^ (2 * n + k) ≠ 0 := by
  have hg : TauCeti.qPochhammer γ q n ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ (sub_ne_zero.mp (hγ j)).symm
  have hd : TauCeti.qPochhammer δ q (2 * n) ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ (sub_ne_zero.mp (hδ j)).symm
  have h2n : TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) ≠ 0 := by
    simpa only [pow_zero, mul_one, pow_one] using
      qPochhammer_div_mul_pow_ne_zero hq habcd 0 1 (2 * n)
  have hge : ‖γ * δ‖ ≤ ‖γ * δ * q ^ (2 * n)‖ := by
    rw [norm_mul (γ * δ), norm_pow]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hq.le)
  have hsub1 : α * β - γ * δ * q ^ (2 * n) ≠ 0 := fun h0 ↦ by
    have heq : ‖α * β‖ = ‖γ * δ * q ^ (2 * n)‖ := by rw [sub_eq_zero.mp h0]
    have hlt : ‖α * β‖ < ‖α * β * q‖ := by
      rw [norm_mul (α * β) q]
      exact lt_mul_of_one_lt_right (norm_pos_iff.mpr (mul_ne_zero hα hβ)) hq
    linarith
  have hsub2 : α * β * q - γ * δ * q ^ (2 * n) ≠ 0 := fun h0 ↦ by
    have heq : ‖α * β * q‖ = ‖γ * δ * q ^ (2 * n)‖ := by rw [sub_eq_zero.mp h0]
    linarith
  exact ⟨hg, hd, h2n, hsub1, hsub2, hδ (2 * n + k)⟩

private lemma negQuarterFbar_eq_combined {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) :
    negQuarterFbar α β γ δ q n k =
      (-1 : 𝕜) ^ n * (α / β) ^ n * (q⁻¹) ^ (n.choose 2) * q ^ k *
        (TauCeti.qPochhammer α q k * TauCeti.qPochhammer β q (n + k) *
          TauCeti.qPochhammer (γ / α) q n * TauCeti.qPochhammer (δ / β) q n *
          TauCeti.qPochhammer (δ / α) q (2 * n) /
          (TauCeti.qPochhammer γ q (n + k) * TauCeti.qPochhammer δ q (2 * n + k) *
            TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n))) := by
  dsimp only [negQuarterFbar]
  rw [TauCeti.qPochhammer_add β q n k, TauCeti.qPochhammer_add γ q n k,
    TauCeti.qPochhammer_add δ q (2 * n) k]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma negQuarterFbar_k_succ {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) :
    negQuarterFbar α β γ δ q n (k + 1) =
      ((1 - α * q ^ k) * (1 - β * q ^ (n + k)) * q /
        ((1 - γ * q ^ (n + k)) * (1 - δ * q ^ (2 * n + k)))) *
        negQuarterFbar α β γ δ q n k := by
  rw [negQuarterFbar_eq_combined α β γ δ q n (k + 1), negQuarterFbar_eq_combined α β γ δ q n k,
    show n + (k + 1) = (n + k) + 1 by omega, show 2 * n + (k + 1) = (2 * n + k) + 1 by omega,
    TauCeti.qPochhammer_succ α q k, TauCeti.qPochhammer_succ β q (n + k),
    TauCeti.qPochhammer_succ γ q (n + k), TauCeti.qPochhammer_succ δ q (2 * n + k), pow_succ q k]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma negQuarterFbar_succ {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) :
    negQuarterFbar α β γ δ q (n + 1) k =
      (-(α / β) * (q⁻¹) ^ n *
        ((1 - β * q ^ (n + k)) * (1 - (γ / α) * q ^ n) * (1 - (δ / β) * q ^ n) *
          (1 - (δ / α) * q ^ (2 * n)) * (1 - (δ / α) * q ^ (2 * n + 1)) /
          ((1 - γ * q ^ (n + k)) * (1 - δ * q ^ (2 * n + k)) * (1 - δ * q ^ (2 * n + k + 1)) *
            (1 - (γ * δ / (α * β * q)) * q ^ (2 * n)) *
            (1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1))))) *
        negQuarterFbar α β γ δ q n k := by
  have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm]
  rw [negQuarterFbar_eq_combined α β γ δ q (n + 1) k, negQuarterFbar_eq_combined α β γ δ q n k,
    hchoose, pow_add (q⁻¹), pow_succ (-1 : 𝕜) n, pow_succ (α / β) n,
    show (n + 1) + k = (n + k) + 1 by omega, show 2 * (n + 1) + k = ((2 * n + k) + 1) + 1 by omega,
    show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    TauCeti.qPochhammer_succ β q (n + k), TauCeti.qPochhammer_succ (γ / α) q n,
    TauCeti.qPochhammer_succ (δ / β) q n, TauCeti.qPochhammer_succ (δ / α) q (2 * n + 1),
    TauCeti.qPochhammer_succ (δ / α) q (2 * n), TauCeti.qPochhammer_succ γ q (n + k),
    TauCeti.qPochhammer_succ δ q ((2 * n + k) + 1), TauCeti.qPochhammer_succ δ q (2 * n + k),
    TauCeti.qPochhammer_succ (γ * δ / (α * β * q)) q (2 * n + 1),
    TauCeti.qPochhammer_succ (γ * δ / (α * β * q)) q (2 * n)]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma negQuarter_wz_core {𝕜 : Type*} [Field 𝕜]
    {α β' γ' δ' q Y : 𝕜} (hα : α ≠ 0) (hβ' : β' ≠ 0) (hq0 : q ≠ 0) (hY : Y ≠ 0)
    (hgY : 1 - γ' * Y ≠ 0) (hdY : 1 - δ' * Y ≠ 0) (hdqY : 1 - δ' * q * Y ≠ 0)
    (hs1 : α * β' - γ' * δ' ≠ 0) (hs2 : α * β' * q - γ' * δ' ≠ 0) :
    (-(α / β') *
        ((1 - β' * Y) * (1 - γ' / α) * (1 - δ' / β') *
          (1 - δ' / α) * (1 - δ' * q / α) /
          ((1 - γ' * Y) * (1 - δ' * Y) * (1 - δ' * q * Y) *
            (1 - γ' * δ' / (α * β' * q)) * (1 - γ' * δ' / (α * β')))) - 1) =
      (((-γ' * δ' ^ 2 * q + α * δ' ^ 2 * q - α ^ 2 * δ' * q + α ^ 2 * β' * q) * (Y * q)⁻¹ +
          (γ' ^ 2 * δ' ^ 2 + β' * γ' * δ' ^ 2 * q + α * γ' * δ' ^ 2 * q -
            α * β' * δ' ^ 2 * q - α * β' * γ' * δ' - α * β' * γ' * δ' * q) +
          (-γ' ^ 2 * δ' ^ 3 + α * β' * γ' * δ' ^ 2) * (Y * q)) /
        ((α * β' - γ' * δ') * (α * β' * q - γ' * δ') * (1 - δ' * q * Y)) *
        ((1 - α * Y) * (1 - β' * Y) * q / ((1 - γ' * Y) * (1 - δ' * Y))) -
      ((-γ' * δ' ^ 2 * q + α * δ' ^ 2 * q - α ^ 2 * δ' * q + α ^ 2 * β' * q) * Y⁻¹ +
          (γ' ^ 2 * δ' ^ 2 + β' * γ' * δ' ^ 2 * q + α * γ' * δ' ^ 2 * q -
            α * β' * δ' ^ 2 * q - α * β' * γ' * δ' - α * β' * γ' * δ' * q) +
          (-γ' ^ 2 * δ' ^ 3 + α * β' * γ' * δ' ^ 2) * Y) /
        ((α * β' - γ' * δ') * (α * β' * q - γ' * δ') * (1 - δ' * Y))) := by
  set u0 := -γ' * δ' ^ 2 * q + α * δ' ^ 2 * q - α ^ 2 * δ' * q + α ^ 2 * β' * q
  set u1 := γ' ^ 2 * δ' ^ 2 + β' * γ' * δ' ^ 2 * q + α * γ' * δ' ^ 2 * q -
    α * β' * δ' ^ 2 * q - α * β' * γ' * δ' - α * β' * γ' * δ' * q
  set u2 := -γ' ^ 2 * δ' ^ 3 + α * β' * γ' * δ' ^ 2
  set S := (α * β' - γ' * δ') * (α * β' * q - γ' * δ')
  set D := (1 - γ' * Y) * (1 - δ' * Y) * (1 - δ' * q * Y)
  have hS : S ≠ 0 := mul_ne_zero hs1 hs2
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hgY hdY) hdqY
  have hd1 : 1 - γ' * δ' / (α * β' * q) ≠ 0 := fun h0 ↦ hs2 <| by
    field_simp [hα, hβ', hq0] at h0; linear_combination h0
  have hd2 : 1 - γ' * δ' / (α * β') ≠ 0 := fun h0 ↦ hs1 <| by
    field_simp [hα, hβ'] at h0; linear_combination h0
  have hLHS : -(α / β') *
      ((1 - β' * Y) * (1 - γ' / α) * (1 - δ' / β') * (1 - δ' / α) * (1 - δ' * q / α) /
        (D * (1 - γ' * δ' / (α * β' * q)) * (1 - γ' * δ' / (α * β')))) - 1 =
      (-(q * (1 - β' * Y) * (α - γ') * (β' - δ') * (α - δ') * (α - δ' * q)) - S * D) /
        (S * D) := by
    have hstep : -(α / β') *
        ((1 - β' * Y) * (1 - γ' / α) * (1 - δ' / β') * (1 - δ' / α) * (1 - δ' * q / α) /
          (D * (1 - γ' * δ' / (α * β' * q)) * (1 - γ' * δ' / (α * β')))) =
        -(q * (1 - β' * Y) * (α - γ') * (β' - δ') * (α - δ') * (α - δ' * q)) / (S * D) := by
      rw [← neg_div, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero hβ' (mul_ne_zero (mul_ne_zero hD hd1) hd2))
          (mul_ne_zero hS hD)]
      dsimp only [S]; field_simp [hα, hβ', hq0]
    rw [hstep, div_sub_one (mul_ne_zero hS hD)]
  have hR1 : (u0 * (Y * q)⁻¹ + u1 + u2 * (Y * q)) / (S * (1 - δ' * q * Y)) *
      ((1 - α * Y) * (1 - β' * Y) * q / ((1 - γ' * Y) * (1 - δ' * Y))) =
      ((u0 + u1 * Y * q + u2 * Y ^ 2 * q ^ 2) * (1 - α * Y) * (1 - β' * Y)) / (Y * (S * D)) := by
    rw [div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hS hdqY) (mul_ne_zero hgY hdY))
        (mul_ne_zero hY (mul_ne_zero hS hD))]
    dsimp only [D]; simp only [← div_eq_mul_inv]; field_simp [hY, hq0]
  have hR0 : (u0 * Y⁻¹ + u1 + u2 * Y) / (S * (1 - δ' * Y)) =
      ((u0 + u1 * Y + u2 * Y ^ 2) * (1 - γ' * Y) * (1 - δ' * q * Y)) / (Y * (S * D)) := by
    rw [div_eq_div_iff (mul_ne_zero hS hdY) (mul_ne_zero hY (mul_ne_zero hS hD))]
    dsimp only [D]; simp only [← div_eq_mul_inv]; field_simp [hY]
  change -(α / β') * ((1 - β' * Y) * (1 - γ' / α) * (1 - δ' / β') * (1 - δ' / α) *
      (1 - δ' * q / α) / (D * (1 - γ' * δ' / (α * β' * q)) * (1 - γ' * δ' / (α * β')))) - 1 =
    (u0 * (Y * q)⁻¹ + u1 + u2 * (Y * q)) / (S * (1 - δ' * q * Y)) *
      ((1 - α * Y) * (1 - β' * Y) * q / ((1 - γ' * Y) * (1 - δ' * Y))) -
    (u0 * Y⁻¹ + u1 + u2 * Y) / (S * (1 - δ' * Y))
  rw [hLHS, hR1, hR0]
  conv_rhs => rw [div_sub_div_same]
  rw [div_eq_div_iff (mul_ne_zero hS hD) (mul_ne_zero hY (mul_ne_zero hS hD))]
  dsimp only [u0, u1, u2, S, D]; ring

private lemma negQuarterRbar_eq_scaled {𝕜 : Type*} [Field 𝕜] {α β γ δ q : 𝕜}
    (hq0 : q ≠ 0) (n k : ℕ) :
    negQuarterRbar α β γ δ q n k =
      let β' := β * q ^ n; let γ' := γ * q ^ n; let δ' := δ * (q ^ n) ^ 2; let Y := q ^ k
      ((-γ' * δ' ^ 2 * q + α * δ' ^ 2 * q - α ^ 2 * δ' * q + α ^ 2 * β' * q) * Y⁻¹ +
          (γ' ^ 2 * δ' ^ 2 + β' * γ' * δ' ^ 2 * q + α * γ' * δ' ^ 2 * q -
            α * β' * δ' ^ 2 * q - α * β' * γ' * δ' - α * β' * γ' * δ' * q) +
          (-γ' ^ 2 * δ' ^ 3 + α * β' * γ' * δ' ^ 2) * Y) /
        ((α * β' - γ' * δ') * (α * β' * q - γ' * δ') * (1 - δ' * Y)) := by
  dsimp only [negQuarterRbar]
  have hX : q ^ n ≠ 0 := pow_ne_zero n hq0
  have hX2 : q ^ (2 * n) = (q ^ n) ^ 2 := by rw [mul_comm, pow_mul]
  rw [show q ^ (2 * n + k) = (q ^ n) ^ 2 * q ^ k by rw [pow_add, hX2], hX2, inv_pow q k]
  generalize q ^ n = X at hX ⊢; generalize q ^ k = Y
  have hnum :
      ((-γ * δ ^ 2 * q * X ^ 4 + α * δ ^ 2 * q * X ^ 3 - α ^ 2 * δ * q * X + α ^ 2 * β * q) * Y⁻¹ +
          (γ ^ 2 * δ ^ 2 * X ^ 5 + β * γ * δ ^ 2 * q * X ^ 5 + α * γ * δ ^ 2 * q * X ^ 4 -
            α * β * δ ^ 2 * q * X ^ 4 - α * β * γ * δ * X ^ 3 - α * β * γ * δ * q * X ^ 3) +
          (-γ ^ 2 * δ ^ 3 * X ^ 7 + α * β * γ * δ ^ 2 * X ^ 5) * Y) * X =
        (-(γ * X) * (δ * X ^ 2) ^ 2 * q + α * (δ * X ^ 2) ^ 2 * q -
            α ^ 2 * (δ * X ^ 2) * q + α ^ 2 * (β * X) * q) * Y⁻¹ +
          ((γ * X) ^ 2 * (δ * X ^ 2) ^ 2 + (β * X) * (γ * X) * (δ * X ^ 2) ^ 2 * q +
            α * (γ * X) * (δ * X ^ 2) ^ 2 * q - α * (β * X) * (δ * X ^ 2) ^ 2 * q -
            α * (β * X) * (γ * X) * (δ * X ^ 2) - α * (β * X) * (γ * X) * (δ * X ^ 2) * q) +
          (-(γ * X) ^ 2 * (δ * X ^ 2) ^ 3 + α * (β * X) * (γ * X) * (δ * X ^ 2) ^ 2) * Y := by
    ring
  have hden :
      X * (α * β - γ * δ * X ^ 2) * (α * β * q - γ * δ * X ^ 2) * (1 - δ * (X ^ 2 * Y)) * X =
        (α * (β * X) - (γ * X) * (δ * X ^ 2)) *
          (α * (β * X) * q - (γ * X) * (δ * X ^ 2)) * (1 - (δ * X ^ 2) * Y) := by ring
  rw [← mul_div_mul_right _ _ hX, hnum, hden]

private lemma isWZPair_negQuarterFbar {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) :
    IsWZPair (negQuarterFbar α β γ δ q) (negQuarterGbar α β γ δ q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  rw [isWZPair_iff]; intro n k
  obtain ⟨_, _, _, hsub1, hsub2, hd_2nk⟩ := negQuarter_denom_ne_zero hq habcd hα hβ hγ hδ n k
  have hX : q ^ n ≠ 0 := pow_ne_zero n hq0
  have hY : q ^ k ≠ 0 := pow_ne_zero k hq0
  have hβ' : β * q ^ n ≠ 0 := mul_ne_zero hβ hX
  have hgY : 1 - (γ * q ^ n) * q ^ k ≠ 0 := by rw [mul_assoc, ← pow_add]; exact hγ (n + k)
  have hdY : 1 - (δ * (q ^ n) ^ 2) * q ^ k ≠ 0 := by
    rw [← pow_mul, mul_comm n 2, mul_assoc, ← pow_add]; exact hd_2nk
  have hdqY : 1 - (δ * (q ^ n) ^ 2) * q * q ^ k ≠ 0 := by
    rw [show (δ * (q ^ n) ^ 2) * q * q ^ k = δ * q ^ (2 * n + k + 1) by
      rw [← pow_mul, mul_comm n 2, show 2 * n + k + 1 = 2 * n + 1 + k by omega, pow_add, pow_succ]
      ring]
    exact hδ (2 * n + k + 1)
  have hs1 : α * (β * q ^ n) - (γ * q ^ n) * (δ * (q ^ n) ^ 2) ≠ 0 := by
    rw [show α * (β * q ^ n) - (γ * q ^ n) * (δ * (q ^ n) ^ 2) =
      q ^ n * (α * β - γ * δ * q ^ (2 * n)) by rw [mul_comm 2 n, pow_mul]; ring]
    exact mul_ne_zero hX hsub1
  have hs2 : α * (β * q ^ n) * q - (γ * q ^ n) * (δ * (q ^ n) ^ 2) ≠ 0 := by
    rw [show α * (β * q ^ n) * q - (γ * q ^ n) * (δ * (q ^ n) ^ 2) =
      q ^ n * (α * β * q - γ * δ * q ^ (2 * n)) by rw [mul_comm 2 n, pow_mul]; ring]
    exact mul_ne_zero hX hsub2
  have hcore := negQuarter_wz_core hα hβ' hq0 hY hgY hdY hdqY hs1 hs2
  have hR0 := negQuarterRbar_eq_scaled (α := α) (β := β) (γ := γ) (δ := δ) hq0 n k
  have hR1 := negQuarterRbar_eq_scaled (α := α) (β := β) (γ := γ) (δ := δ) hq0 n (k + 1)
  dsimp only at hR0 hR1; rw [pow_succ q k] at hR1
  have hstep_n_eq :
      -(α / β) * (q⁻¹) ^ n *
          ((1 - β * q ^ (n + k)) * (1 - (γ / α) * q ^ n) * (1 - (δ / β) * q ^ n) *
            (1 - (δ / α) * q ^ (2 * n)) * (1 - (δ / α) * q ^ (2 * n + 1)) /
            ((1 - γ * q ^ (n + k)) * (1 - δ * q ^ (2 * n + k)) * (1 - δ * q ^ (2 * n + k + 1)) *
              (1 - (γ * δ / (α * β * q)) * q ^ (2 * n)) *
              (1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1)))) =
        -(α / (β * q ^ n)) *
          ((1 - (β * q ^ n) * q ^ k) * (1 - (γ * q ^ n) / α) *
            (1 - (δ * (q ^ n) ^ 2) / (β * q ^ n)) *
            (1 - (δ * (q ^ n) ^ 2) / α) * (1 - (δ * (q ^ n) ^ 2) * q / α) /
            ((1 - (γ * q ^ n) * q ^ k) * (1 - (δ * (q ^ n) ^ 2) * q ^ k) *
              (1 - (δ * (q ^ n) ^ 2) * q * q ^ k) *
              (1 - (γ * q ^ n) * (δ * (q ^ n) ^ 2) / (α * (β * q ^ n) * q)) *
              (1 - (γ * q ^ n) * (δ * (q ^ n) ^ 2) / (α * (β * q ^ n))))) := by
    have hp1 : -(α / β) * (q⁻¹) ^ n = -(α / (β * q ^ n)) := by rw [inv_pow]; field_simp [hβ, hX]
    have hp4 : (δ / β) * q ^ n = (δ * (q ^ n) ^ 2) / (β * q ^ n) := by field_simp [hβ, hX]
    have hp10 : (γ * δ / (α * β * q)) * q ^ (2 * n) =
        (γ * q ^ n) * (δ * (q ^ n) ^ 2) / (α * (β * q ^ n) * q) := by
      rw [mul_comm 2 n, pow_mul]; field_simp [hα, hβ, hq0, hX]
    have hp11 : (γ * δ / (α * β * q)) * q ^ (2 * n + 1) =
        (γ * q ^ n) * (δ * (q ^ n) ^ 2) / (α * (β * q ^ n)) := by
      rw [pow_succ, mul_comm 2 n, pow_mul]; field_simp [hα, hβ, hq0, hX]
    rw [hp1, hp4, hp10, hp11, pow_add q n k, pow_add q (2 * n) k, pow_succ q (2 * n + k),
      pow_succ q (2 * n), mul_comm 2 n, pow_mul]
    simp only [div_eq_mul_inv]; ring
  have hstep_k_eq :
      (1 - α * q ^ k) * (1 - β * q ^ (n + k)) * q /
          ((1 - γ * q ^ (n + k)) * (1 - δ * q ^ (2 * n + k))) =
        (1 - α * q ^ k) * (1 - (β * q ^ n) * q ^ k) * q /
          ((1 - (γ * q ^ n) * q ^ k) * (1 - (δ * (q ^ n) ^ 2) * q ^ k)) := by
    rw [pow_add q n k, pow_add q (2 * n) k, mul_comm 2 n, pow_mul]; ring
  dsimp only [negQuarterGbar]
  rw [negQuarterFbar_succ, negQuarterFbar_k_succ, hstep_n_eq, hstep_k_eq, hR1, hR0]
  linear_combination negQuarterFbar α β γ δ q n k * hcore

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

private lemma pow_mul_inv_pow_eq {𝕜 : Type*} [Field 𝕜] {q : 𝕜} (hq0 : q ≠ 0)
    {a b M e : ℕ} (ha : a ≤ M) (he : M - a + b = e) :
    q ^ a * (q⁻¹) ^ b = q ^ M * (q⁻¹) ^ e := by
  subst he
  have h1 : q ^ M * (q⁻¹) ^ (M - a) = q ^ a := by
    conv_lhs => arg 1; rw [← Nat.add_sub_of_le ha]
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_one]
  rw [pow_add, ← mul_assoc, h1]

private lemma norm_mul_qinv_pow_le {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hqi : ‖q⁻¹‖ ≤ 1) (x : 𝕜) (m : ℕ) :
    ‖x * (q⁻¹) ^ m‖ ≤ ‖x‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg x) (pow_le_one₀ (norm_nonneg _) hqi)

private lemma norm_add_qinv_le {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hqi : ‖q⁻¹‖ ≤ 1)
    {y : 𝕜} {B : ℝ} (hy : ‖y‖ ≤ B) (x : 𝕜) (m : ℕ) :
    ‖y + x * (q⁻¹) ^ m‖ ≤ B + ‖x‖ :=
  (norm_add_le _ _).trans (add_le_add hy (norm_mul_qinv_pow_le hqi x m))

private lemma norm_sub_qinv_le {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hqi : ‖q⁻¹‖ ≤ 1)
    {y : 𝕜} {B : ℝ} (hy : ‖y‖ ≤ B) (x : 𝕜) (m : ℕ) :
    ‖y - x * (q⁻¹) ^ m‖ ≤ B + ‖x‖ :=
  (norm_sub_le _ _).trans (add_le_add hy (norm_mul_qinv_pow_le hqi x m))

private lemma norm_negQuarterRbar_le {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n k : ℕ, ‖negQuarterRbar α β γ δ q n k‖ ≤ M := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hqi : ‖q⁻¹‖ ≤ 1 := by rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ hq).le
  obtain ⟨_, hδ0, _⟩ := norm_div_lt_one_of_norm_mul_lt habcd
  obtain ⟨cδ, hcδ_pos, hcδ_le⟩ := exists_pos_le_norm_qinv_pow_sub hq hδ0 hδ
  have hgd_pos : 0 < ‖γ * δ‖ - ‖α * β * q‖ := sub_pos.mpr habcd
  have hgd_pos0 : 0 < ‖γ * δ‖ - ‖α * β‖ := by
    have hlt : ‖α * β‖ < ‖α * β * q‖ := by
      rw [norm_mul (α * β) q]
      exact lt_mul_of_one_lt_right (norm_pos_iff.mpr (mul_ne_zero hα hβ)) hq
    linarith
  set Cnum : ℝ :=
    ‖γ * δ ^ 2 * q‖ + ‖α * δ ^ 2 * q‖ + ‖α ^ 2 * δ * q‖ + ‖α ^ 2 * β * q‖ +
      ‖γ ^ 2 * δ ^ 2‖ + ‖β * γ * δ ^ 2 * q‖ + ‖α * γ * δ ^ 2 * q‖ +
      ‖α * β * δ ^ 2 * q‖ + ‖α * β * γ * δ‖ + ‖α * β * γ * δ * q‖ +
      ‖γ ^ 2 * δ ^ 3‖ + ‖α * β * γ * δ ^ 2‖
  set Cden : ℝ := (‖γ * δ‖ - ‖α * β‖) * (‖γ * δ‖ - ‖α * β * q‖) * cδ
  have hCden_pos : 0 < Cden := mul_pos (mul_pos hgd_pos0 hgd_pos) hcδ_pos
  have hCnum_nn : 0 ≤ Cnum := by dsimp only [Cnum]; positivity
  refine ⟨Cnum / Cden, div_nonneg hCnum_nn hCden_pos.le, fun n k ↦ ?_⟩
  set Nscaled : 𝕜 :=
    -(γ * δ ^ 2 * q) * (q⁻¹) ^ (3 * n + 2 * k) + (α * δ ^ 2 * q) * (q⁻¹) ^ (4 * n + 2 * k) -
      (α ^ 2 * δ * q) * (q⁻¹) ^ (6 * n + 2 * k) + (α ^ 2 * β * q) * (q⁻¹) ^ (7 * n + 2 * k) +
      (γ ^ 2 * δ ^ 2) * (q⁻¹) ^ (2 * n + k) + (β * γ * δ ^ 2 * q) * (q⁻¹) ^ (2 * n + k) +
      (α * γ * δ ^ 2 * q) * (q⁻¹) ^ (3 * n + k) - (α * β * δ ^ 2 * q) * (q⁻¹) ^ (3 * n + k) -
      (α * β * γ * δ) * (q⁻¹) ^ (4 * n + k) - (α * β * γ * δ * q) * (q⁻¹) ^ (4 * n + k) -
      (γ ^ 2 * δ ^ 3) * (q⁻¹) ^ 0 + (α * β * γ * δ ^ 2) * (q⁻¹) ^ (2 * n)
  have hrew : negQuarterRbar α β γ δ q n k =
      Nscaled / ((α * β * (q⁻¹) ^ (2 * n) - γ * δ) * (α * β * q * (q⁻¹) ^ (2 * n) - γ * δ) *
        ((q⁻¹) ^ (2 * n + k) - δ)) := by
    dsimp only [negQuarterRbar]
    have hsub_q : ∀ (x y : 𝕜) (m : ℕ), x - y * q ^ m = q ^ m * (x * (q⁻¹) ^ m - y) := fun x y m ↦ by
      rw [mul_sub, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_one, mul_comm y]
    have hden_eq : q ^ n * (α * β - γ * δ * q ^ (2 * n)) *
        (α * β * q - γ * δ * q ^ (2 * n)) * (1 - δ * q ^ (2 * n + k)) =
        q ^ (7 * n + k) * ((α * β * (q⁻¹) ^ (2 * n) - γ * δ) *
          (α * β * q * (q⁻¹) ^ (2 * n) - γ * δ) * ((q⁻¹) ^ (2 * n + k) - δ)) := by
      rw [hsub_q (α * β), hsub_q (α * β * q), hsub_q 1 δ (2 * n + k), one_mul]
      have hq7 : q ^ n * q ^ (2 * n) * q ^ (2 * n) * q ^ (2 * n + k) = q ^ (7 * n + k) := by
        simp only [← pow_add]; congr 1; omega
      rw [← hq7]; ring
    have hp_pow : ∀ r : ℕ, (q ^ n) ^ r = q ^ (r * n) := fun r ↦ by rw [← pow_mul, mul_comm]
    have ht1 := pow_mul_inv_pow_eq hq0 (a := 4 * n) (b := k) (M := 7 * n + k)
      (e := 3 * n + 2 * k) (by omega) (by omega)
    have ht2 := pow_mul_inv_pow_eq hq0 (a := 3 * n) (b := k) (M := 7 * n + k)
      (e := 4 * n + 2 * k) (by omega) (by omega)
    have ht3 := pow_mul_inv_pow_eq hq0 (a := n) (b := k) (M := 7 * n + k)
      (e := 6 * n + 2 * k) (by omega) (by omega)
    have ht4 := pow_mul_inv_pow_eq hq0 (a := 0) (b := k) (M := 7 * n + k)
      (e := 7 * n + 2 * k) (by omega) (by omega)
    have ht5 := pow_mul_inv_pow_eq hq0 (a := 5 * n) (b := 0) (M := 7 * n + k)
      (e := 2 * n + k) (by omega) (by omega)
    have ht6 := pow_mul_inv_pow_eq hq0 (a := 4 * n) (b := 0) (M := 7 * n + k)
      (e := 3 * n + k) (by omega) (by omega)
    have ht7 := pow_mul_inv_pow_eq hq0 (a := 3 * n) (b := 0) (M := 7 * n + k)
      (e := 4 * n + k) (by omega) (by omega)
    have ht9 := pow_mul_inv_pow_eq hq0 (a := 5 * n + k) (b := 0) (M := 7 * n + k)
      (e := 2 * n) (by omega) (by omega)
    simp only [pow_zero, mul_one, one_mul] at ht4 ht5 ht6 ht7 ht9
    have hnum_eq :
        ((-γ * δ ^ 2 * q * (q ^ n) ^ 4 + α * δ ^ 2 * q * (q ^ n) ^ 3 -
              α ^ 2 * δ * q * q ^ n + α ^ 2 * β * q) * (q⁻¹) ^ k +
            (γ ^ 2 * δ ^ 2 * (q ^ n) ^ 5 + β * γ * δ ^ 2 * q * (q ^ n) ^ 5 +
              α * γ * δ ^ 2 * q * (q ^ n) ^ 4 - α * β * δ ^ 2 * q * (q ^ n) ^ 4 -
              α * β * γ * δ * (q ^ n) ^ 3 - α * β * γ * δ * q * (q ^ n) ^ 3) +
            (-γ ^ 2 * δ ^ 3 * (q ^ n) ^ 7 + α * β * γ * δ ^ 2 * (q ^ n) ^ 5) * q ^ k) =
          q ^ (7 * n + k) * Nscaled := by
      dsimp only [Nscaled]
      rw [hp_pow 4, hp_pow 3, hp_pow 5, hp_pow 7]
      calc
        _ = -(γ * δ ^ 2 * q) * (q ^ (4 * n) * (q⁻¹) ^ k) +
              (α * δ ^ 2 * q) * (q ^ (3 * n) * (q⁻¹) ^ k) -
              (α ^ 2 * δ * q) * (q ^ n * (q⁻¹) ^ k) + (α ^ 2 * β * q) * (q⁻¹) ^ k +
              (γ ^ 2 * δ ^ 2) * q ^ (5 * n) + (β * γ * δ ^ 2 * q) * q ^ (5 * n) +
              (α * γ * δ ^ 2 * q) * q ^ (4 * n) - (α * β * δ ^ 2 * q) * q ^ (4 * n) -
              (α * β * γ * δ) * q ^ (3 * n) - (α * β * γ * δ * q) * q ^ (3 * n) -
              (γ ^ 2 * δ ^ 3) * q ^ (7 * n + k) + (α * β * γ * δ ^ 2) * q ^ (5 * n + k) := by
            rw [pow_add q (7 * n) k, pow_add q (5 * n) k]; ring
        _ = _ := by rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht9, pow_zero, mul_one]; ring
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (pow_ne_zero (7 * n + k) hq0)]
  rw [hrew, norm_div]
  have b0 : ‖-(γ * δ ^ 2 * q) * (q⁻¹) ^ (3 * n + 2 * k)‖ ≤ ‖γ * δ ^ 2 * q‖ := by
    simpa only [norm_neg] using norm_mul_qinv_pow_le hqi (-(γ * δ ^ 2 * q)) _
  have hnum_le : ‖Nscaled‖ ≤ Cnum :=
    norm_add_qinv_le hqi (norm_sub_qinv_le hqi (norm_sub_qinv_le hqi (norm_sub_qinv_le hqi
      (norm_sub_qinv_le hqi (norm_add_qinv_le hqi (norm_add_qinv_le hqi (norm_add_qinv_le hqi
        (norm_add_qinv_le hqi (norm_sub_qinv_le hqi (norm_add_qinv_le hqi b0 _ _) _ _) _ _)
          _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _
  have hden_ge : Cden ≤
      ‖(α * β * (q⁻¹) ^ (2 * n) - γ * δ) * (α * β * q * (q⁻¹) ^ (2 * n) - γ * δ) *
        ((q⁻¹) ^ (2 * n + k) - δ)‖ := by
    have hd1 : ‖γ * δ‖ - ‖α * β‖ ≤ ‖α * β * (q⁻¹) ^ (2 * n) - γ * δ‖ := by
      have ht := norm_sub_norm_le (γ * δ) (α * β * (q⁻¹) ^ (2 * n))
      rw [norm_sub_rev] at ht; linarith [norm_mul_qinv_pow_le hqi (α * β) (2 * n)]
    have hd2 : ‖γ * δ‖ - ‖α * β * q‖ ≤ ‖α * β * q * (q⁻¹) ^ (2 * n) - γ * δ‖ := by
      have ht := norm_sub_norm_le (γ * δ) (α * β * q * (q⁻¹) ^ (2 * n))
      rw [norm_sub_rev] at ht; linarith [norm_mul_qinv_pow_le hqi (α * β * q) (2 * n)]
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hd1 hd2 hgd_pos.le (norm_nonneg _)) (hcδ_le (2 * n + k))
      hcδ_pos.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact div_le_div₀ hCnum_nn hnum_le hCden_pos hden_ge

private lemma negQuarterFbar_col_summable_and_tendsto {𝕜 : Type*} [NormedField 𝕜]
    {α β γ δ q : 𝕜} (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖)
    (hα : α ≠ 0) (hβ : β ≠ 0) (k : ℕ) :
    Summable (fun n : ℕ ↦ ‖negQuarterFbar α β γ δ q n k‖) ∧
      Tendsto (fun N : ℕ ↦ negQuarterFbar α β γ δ q N k) atTop (𝓝 0) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hqi : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  obtain ⟨hγ0, hδ0, _⟩ := norm_div_lt_one_of_norm_mul_lt habcd
  let C : ℕ → 𝕜 := fun n ↦
    -(α / β) * (q⁻¹) ^ n *
      ((1 - β * q ^ (n + k)) * (1 - (γ / α) * q ^ n) * (1 - (δ / β) * q ^ n) *
        (1 - (δ / α) * q ^ (2 * n)) * (1 - (δ / α) * q ^ (2 * n + 1)) /
        ((1 - γ * q ^ (n + k)) * (1 - δ * q ^ (2 * n + k)) * (1 - δ * q ^ (2 * n + k + 1)) *
          (1 - (γ * δ / (α * β * q)) * q ^ (2 * n)) *
          (1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1))))
  have hC_zero : Tendsto C atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ ↦ (q⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqi
    have hp1_sub : ∀ c : 𝕜, Tendsto (fun n : ℕ ↦ (q⁻¹) ^ n - c) atTop (𝓝 (-c)) := fun c ↦ by
      simpa using hp.sub tendsto_const_nhds
    have hp2_sub : ∀ c : 𝕜, Tendsto (fun n : ℕ ↦ (q⁻¹) ^ (2 * n) - c) atTop (𝓝 (-c)) := fun c ↦ by
      simpa using (hp.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)).sub
        tendsto_const_nhds
    have hp3 : Tendsto (fun n : ℕ ↦ -(α / β) * (q⁻¹) ^ (3 * n)) atTop (𝓝 0) := by
      simpa using (hp.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)).const_mul
        (-(α / β))
    have hrew : ∀ n : ℕ,
        C n = (-(α / β) * (q⁻¹) ^ (3 * n)) *
          ((((q⁻¹) ^ n - β * q ^ k) * ((q⁻¹) ^ n - γ / α) * ((q⁻¹) ^ n - δ / β) *
              ((q⁻¹) ^ (2 * n) - δ / α) * ((q⁻¹) ^ (2 * n) - δ * q / α)) /
            (((q⁻¹) ^ n - γ * q ^ k) * ((q⁻¹) ^ (2 * n) - δ * q ^ k) *
              ((q⁻¹) ^ (2 * n) - δ * q ^ (k + 1)) *
              ((q⁻¹) ^ (2 * n) - γ * δ / (α * β * q)) *
              ((q⁻¹) ^ (2 * n) - γ * δ / (α * β)))) := fun n ↦ by
      have hfac : ∀ (x : 𝕜) (m : ℕ), 1 - x * q ^ m = q ^ m * ((q⁻¹) ^ m - x) := fun x m ↦ by
        rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_comm x]
      have hfac_add : ∀ (x : 𝕜) (m r : ℕ),
          1 - x * q ^ (m + r) = q ^ m * ((q⁻¹) ^ m - x * q ^ r) := fun x m r ↦ by
        rw [add_comm m r, pow_add, ← mul_assoc, hfac]
      have hf5 : 1 - (δ / α) * q ^ (2 * n + 1) = q ^ (2 * n) * ((q⁻¹) ^ (2 * n) - δ * q / α) := by
        rw [hfac_add (δ / α) (2 * n) 1, pow_one, div_mul_eq_mul_div]
      have hd3 : 1 - δ * q ^ (2 * n + k + 1) =
          q ^ (2 * n) * ((q⁻¹) ^ (2 * n) - δ * q ^ (k + 1)) := by
        rw [add_assoc (2 * n) k 1, hfac_add]
      have hd5 : 1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1) =
          q ^ (2 * n) * ((q⁻¹) ^ (2 * n) - γ * δ / (α * β)) := by
        rw [show (γ * δ / (α * β * q)) * q ^ (2 * n + 1) = (γ * δ / (α * β)) * q ^ (2 * n) by
          rw [pow_succ']; field_simp [hα, hβ, hq0], hfac]
      dsimp only [C]
      rw [hfac_add β n k, hfac (γ / α) n, hfac (δ / β) n, hfac (δ / α) (2 * n), hf5,
        hfac_add γ n k, hfac_add δ (2 * n) k, hd3, hfac (γ * δ / (α * β * q)) (2 * n), hd5]
      have hnum_q : q ^ n * ((q⁻¹) ^ n - β * q ^ k) * (q ^ n * ((q⁻¹) ^ n - γ / α)) *
          (q ^ n * ((q⁻¹) ^ n - δ / β)) * (q ^ (2 * n) * ((q⁻¹) ^ (2 * n) - δ / α)) *
          (q ^ (2 * n) * ((q⁻¹) ^ (2 * n) - δ * q / α)) =
          q ^ (7 * n) * (((q⁻¹) ^ n - β * q ^ k) * ((q⁻¹) ^ n - γ / α) * ((q⁻¹) ^ n - δ / β) *
            ((q⁻¹) ^ (2 * n) - δ / α) * ((q⁻¹) ^ (2 * n) - δ * q / α)) := by
        have hq7 : q ^ n * q ^ n * q ^ n * q ^ (2 * n) * q ^ (2 * n) = q ^ (7 * n) := by
          simp only [← pow_add]; congr 1; omega
        rw [← hq7]; ring
      have hden_q :
          q ^ n * ((q⁻¹) ^ n - γ * q ^ k) * (q ^ (2 * n) * ((q⁻¹) ^ (2 * n) - δ * q ^ k)) *
            (q ^ (2 * n) * ((q⁻¹) ^ (2 * n) - δ * q ^ (k + 1))) *
            (q ^ (2 * n) * ((q⁻¹) ^ (2 * n) - γ * δ / (α * β * q))) *
            (q ^ (2 * n) * ((q⁻¹) ^ (2 * n) - γ * δ / (α * β))) =
          q ^ (7 * n) * (q ^ (2 * n) *
            (((q⁻¹) ^ n - γ * q ^ k) * ((q⁻¹) ^ (2 * n) - δ * q ^ k) *
              ((q⁻¹) ^ (2 * n) - δ * q ^ (k + 1)) * ((q⁻¹) ^ (2 * n) - γ * δ / (α * β * q)) *
              ((q⁻¹) ^ (2 * n) - γ * δ / (α * β)))) := by
        have hq9 : q ^ n * q ^ (2 * n) * q ^ (2 * n) * q ^ (2 * n) * q ^ (2 * n) =
            q ^ (7 * n) * q ^ (2 * n) := by
          simp only [← pow_add]; congr 1; omega
        rw [show q ^ (7 * n) * (q ^ (2 * n) * _) = (q ^ (7 * n) * q ^ (2 * n)) * _ from
          (mul_assoc _ _ _).symm, ← hq9]; ring
      rw [hnum_q, hden_q, mul_div_mul_left _ _ (pow_ne_zero (7 * n) hq0)]
      generalize ((q⁻¹) ^ n - β * q ^ k) * ((q⁻¹) ^ n - γ / α) * ((q⁻¹) ^ n - δ / β) *
        ((q⁻¹) ^ (2 * n) - δ / α) * ((q⁻¹) ^ (2 * n) - δ * q / α) = A
      generalize ((q⁻¹) ^ n - γ * q ^ k) * ((q⁻¹) ^ (2 * n) - δ * q ^ k) *
        ((q⁻¹) ^ (2 * n) - δ * q ^ (k + 1)) * ((q⁻¹) ^ (2 * n) - γ * δ / (α * β * q)) *
        ((q⁻¹) ^ (2 * n) - γ * δ / (α * β)) = D
      rw [show (q⁻¹) ^ (3 * n) = (q⁻¹) ^ n * (q ^ (2 * n))⁻¹ by
        rw [← inv_pow, ← pow_add, show 3 * n = n + 2 * n by omega],
        div_eq_mul_inv A (q ^ (2 * n) * D), mul_inv, div_eq_mul_inv A D]
      ring
    have hnum := ((((hp1_sub (β * q ^ k)).mul (hp1_sub (γ / α))).mul
      (hp1_sub (δ / β))).mul (hp2_sub (δ / α))).mul (hp2_sub (δ * q / α))
    have hden := ((((hp1_sub (γ * q ^ k)).mul (hp2_sub (δ * q ^ k))).mul
      (hp2_sub (δ * q ^ (k + 1)))).mul (hp2_sub (γ * δ / (α * β * q)))).mul
      (hp2_sub (γ * δ / (α * β)))
    have hden_ne : (-(γ * q ^ k)) * (-(δ * q ^ k)) * (-(δ * q ^ (k + 1))) *
        (-(γ * δ / (α * β * q))) * (-(γ * δ / (α * β))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (neg_ne_zero.mpr (mul_ne_zero hγ0 (pow_ne_zero k hq0)))
        (neg_ne_zero.mpr (mul_ne_zero hδ0 (pow_ne_zero k hq0))))
        (neg_ne_zero.mpr (mul_ne_zero hδ0 (pow_ne_zero (k + 1) hq0))))
        (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hγ0 hδ0)
          (mul_ne_zero (mul_ne_zero hα hβ) hq0))))
        (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hγ0 hδ0) (mul_ne_zero hα hβ)))
    have hlim := hp3.mul (hnum.div hden hden_ne)
    rw [zero_mul] at hlim
    exact hlim.congr fun n ↦ (hrew n).symm
  have hf : ∀ᶠ n : ℕ in atTop,
      negQuarterFbar α β γ δ q (n + 1) k = C n * negQuarterFbar α β γ δ q n k :=
    Eventually.of_forall fun n ↦ negQuarterFbar_succ α β γ δ q n k
  exact ⟨summable_norm_of_tendsto_factor_lt_one (by norm_num) hC_zero hf,
    tendsto_zero_of_tendsto_factor_lt_one (by norm_num) hC_zero hf⟩

/-- **Theorem 2 (Campbell, `arXiv:2602.14314v1`) — general normed-field algebraic form**:
for any complete normed field `𝕜`, any `q, α, β, γ, δ : 𝕜` with `1 < ‖q‖`, `‖α * β * q‖ < ‖γ * δ‖`,
`α ≠ 0`, `β ≠ 0`, and non-pole denominators `1 - γ q^m ≠ 0`, `1 - δ q^m ≠ 0`, the series
`(1 - δ)(γ δ - α β)(γ δ - α β q) ₃ϕ₂(α, β, q; γ, δ | q; q)` equals the accelerated `-1/4`
`q`-series. -/
theorem theoremnegquart_alg {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α β γ δ q : 𝕜} (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) :
    HasSum (fun n : ℕ ↦
      (-1 : 𝕜) ^ n * (q⁻¹) ^ (n.choose 2) *
        (TauCeti.qPochhammer (δ / α) (q ^ 2) n *
          TauCeti.qPochhammer (δ * q / α) (q ^ 2) n /
          (TauCeti.qPochhammer (δ * q) (q ^ 2) n *
            TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n *
            TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
            TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n)) *
        (TauCeti.qPochhammer β q n * TauCeti.qPochhammer (γ / α) q n *
          TauCeti.qPochhammer (δ / β) q n / TauCeti.qPochhammer γ q n) *
        negQuarterPolyAlg α β γ δ q n)
      ((1 - δ) * (γ * δ - α * β) * (γ * δ - α * β * q) *
        QCalculus.phi32 α β q γ δ q q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  obtain ⟨k₀, ρ, hρ0, hρ1, hbound⟩ :=
    exists_uniform_qPochhammer_step_bound hq habcd (r₁ := 0) (r₂ := 1) (s₁ := 1) (s₂ := 2)
      (by omega)
  obtain ⟨M, hM0, hR_le⟩ := norm_negQuarterRbar_le hq habcd hα hβ hδ
  have hF_col : ∀ k : ℕ, Summable (fun n : ℕ ↦ ‖negQuarterFbar α β γ δ q n k‖) ∧
      Tendsto (fun N : ℕ ↦ negQuarterFbar α β γ δ q N k) atTop (𝓝 0) := fun k ↦
    negQuarterFbar_col_summable_and_tendsto hq habcd hα hβ k
  obtain ⟨_, hG0_norm, hsum_wz⟩ := hasSum_wz_of_uniform_cert_and_ratio
    (isWZPair_negQuarterFbar hq habcd hα hβ hγ hδ) (fun k ↦ (hF_col k).2) hM0
    (fun n k ↦ by
      dsimp only [negQuarterGbar]; rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hR_le n k) (norm_nonneg _))
    (fun k _ ↦ (hF_col k).1) hρ0 hρ1
    (fun n k hk ↦ by
      obtain ⟨_, _, hstep⟩ := hbound n k hk
      simp only [zero_mul, one_mul, zero_add] at hstep
      rw [negQuarterFbar_k_succ α β γ δ q n k, norm_mul]
      exact mul_le_mul_of_nonneg_right hstep (norm_nonneg _))
  have hF0_eq : ∀ k : ℕ, negQuarterFbar α β γ δ q 0 k =
      (TauCeti.qPochhammer α q k * TauCeti.qPochhammer β q k /
        (TauCeti.qPochhammer γ q k * TauCeti.qPochhammer δ q k)) * q ^ k := fun k ↦ by
    simp only [negQuarterFbar, Nat.choose_zero_succ, pow_zero, mul_zero, mul_one, one_mul,
      TauCeti.qPochhammer_zero, div_one]; ring
  have hphi : (∑' k : ℕ, negQuarterFbar α β γ δ q 0 k) = QCalculus.phi32 α β q γ δ q q := by
    rw [phi32_self_eq_tsum α β γ δ hq]; exact tsum_congr hF0_eq
  have hG0_eq : ∀ n : ℕ,
      (-1 : 𝕜) ^ n * (q⁻¹) ^ (n.choose 2) *
          (TauCeti.qPochhammer (δ / α) (q ^ 2) n *
            TauCeti.qPochhammer (δ * q / α) (q ^ 2) n /
            (TauCeti.qPochhammer (δ * q) (q ^ 2) n *
              TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n *
              TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
              TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n)) *
          (TauCeti.qPochhammer β q n * TauCeti.qPochhammer (γ / α) q n *
            TauCeti.qPochhammer (δ / β) q n / TauCeti.qPochhammer γ q n) *
          negQuarterPolyAlg α β γ δ q n =
        ((1 - δ) * (γ * δ - α * β) * (γ * δ - α * β * q)) *
          negQuarterGbar α β γ δ q n 0 := fun n ↦ by
    obtain ⟨hg_n, _, _, _, _, hd_2n0⟩ := negQuarter_denom_ne_zero hq habcd hα hβ hγ hδ n 0
    simp only [add_zero] at hd_2n0
    have hshift := qPochhammer_two_mul_shift_negQuarter (γ := γ) (δ := δ) hα hβ hq0 n
    have hd_shift : TauCeti.qPochhammer δ q (2 * n) * (1 - δ * q ^ (2 * n)) =
        (1 - δ) * TauCeti.qPochhammer (δ * q) (q ^ 2) n *
          TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n := by
      rw [← TauCeti.qPochhammer_succ, QCalculus.qPochhammer_two_mul_add_one]
    have hda_shift : TauCeti.qPochhammer (δ / α) q (2 * n) =
        TauCeti.qPochhammer (δ / α) (q ^ 2) n *
          TauCeti.qPochhammer (δ * q / α) (q ^ 2) n := by
      rw [QCalculus.qPochhammer_two_mul, div_mul_eq_mul_div]
    have h1d_ne : 1 - δ ≠ 0 := by simpa only [pow_zero, mul_one] using hδ 0
    have hdq_ne : ∀ r : ℕ, TauCeti.qPochhammer (δ * q ^ r) (q ^ 2) n ≠ 0 := fun r ↦ by
      rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ hj; apply hδ (r + 2 * j)
      rw [pow_add, pow_mul, ← mul_assoc, hj, sub_self]
    have hdq1_ne : TauCeti.qPochhammer (δ * q) (q ^ 2) n ≠ 0 := by
      simpa only [pow_one] using hdq_ne 1
    have hdq2_ne : TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n ≠ 0 := hdq_ne 2
    have hgd1_ne : TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n ≠ 0 := by
      have hb := qPochhammer_div_ab_mul_pow_ne_zero hq habcd 1 2 n
      rwa [pow_one, div_mul_eq_mul_div] at hb
    have hgd2_ne : TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n ≠ 0 := by
      have hb := qPochhammer_div_ab_mul_pow_ne_zero hq habcd 2 2 n
      rwa [div_mul_eq_mul_div] at hb
    obtain ⟨_, _, _, hs1_0, hs2_0, _⟩ := negQuarter_denom_ne_zero hq habcd hα hβ hγ hδ 0 0
    simp only [mul_zero, pow_zero, mul_one] at hs1_0 hs2_0
    have hp1_ne : γ * δ - α * β ≠ 0 := fun h0 ↦ hs1_0 (by linear_combination -h0)
    have hp2_ne : γ * δ - α * β * q ≠ 0 := fun h0 ↦ hs2_0 (by linear_combination -h0)
    have hqn_ne : q ^ n ≠ 0 := pow_ne_zero n hq0
    set P0 : 𝕜 :=
      (-γ * δ ^ 2 * q * (q ^ n) ^ 4 + α * δ ^ 2 * q * (q ^ n) ^ 3 -
          α ^ 2 * δ * q * q ^ n + α ^ 2 * β * q) +
        (γ ^ 2 * δ ^ 2 * (q ^ n) ^ 5 + β * γ * δ ^ 2 * q * (q ^ n) ^ 5 +
          α * γ * δ ^ 2 * q * (q ^ n) ^ 4 - α * β * δ ^ 2 * q * (q ^ n) ^ 4 -
          α * β * γ * δ * (q ^ n) ^ 3 - α * β * γ * δ * q * (q ^ n) ^ 3) +
        (-γ ^ 2 * δ ^ 3 * (q ^ n) ^ 7 + α * β * γ * δ ^ 2 * (q ^ n) ^ 5)
    have hpoly : (α / β) ^ n * P0 = q ^ n * negQuarterPolyAlg α β γ δ q n := by
      dsimp only [P0, negQuarterPolyAlg]
      have habq_pow : q ^ n * (α / (β * q)) ^ n = (α / β) ^ n := by
        rw [← mul_pow]; congr 1; field_simp [hβ, hq0]
      have hp_pow : ∀ r : ℕ, q ^ (r * n) = (q ^ n) ^ r := fun r ↦ by rw [mul_comm, pow_mul]
      have hp_pow1 : ∀ r : ℕ, q ^ (r * n + 1) = (q ^ n) ^ r * q := fun r ↦ by rw [pow_succ, hp_pow]
      rw [hp_pow 3, hp_pow1 3, hp_pow 5, hp_pow1 4, pow_succ q n, hp_pow1 5, hp_pow 7,
        ← mul_assoc (q ^ n), habq_pow]; ring
    dsimp only [negQuarterGbar, negQuarterRbar, negQuarterFbar]
    simp only [pow_zero, mul_one, add_zero, TauCeti.qPochhammer_zero, div_one]
    rw [hda_shift]
    set pda := TauCeti.qPochhammer (δ / α) (q ^ 2) n * TauCeti.qPochhammer (δ * q / α) (q ^ 2) n
    set pnum := TauCeti.qPochhammer β q n * TauCeti.qPochhammer (γ / α) q n *
      TauCeti.qPochhammer (δ / β) q n
    set pref := (1 - δ) * (γ * δ - α * β) * (γ * δ - α * β * q)
    have hstep1 :
        pref * (P0 / (q ^ n * (α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n)) *
            (1 - δ * q ^ (2 * n))) * ((-1 : 𝕜) ^ n * (α / β) ^ n * (q⁻¹) ^ (n.choose 2) *
            (pnum * pda / (TauCeti.qPochhammer γ q n * TauCeti.qPochhammer δ q (2 * n) *
              TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n))))) =
          pref * ((-1 : 𝕜) ^ n * (q⁻¹) ^ (n.choose 2) * pda * pnum * ((α / β) ^ n * P0)) /
            (q ^ n * TauCeti.qPochhammer γ q n *
              (TauCeti.qPochhammer δ q (2 * n) * (1 - δ * q ^ (2 * n))) *
              (TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) *
                ((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n))))) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    symm
    rw [hstep1, hpoly, hd_shift, hshift]
    dsimp only [pda, pnum, pref]
    generalize negQuarterPolyAlg α β γ δ q n = Pn
    generalize (-1 : 𝕜) ^ n * (q⁻¹) ^ (n.choose 2) = sg
    generalize TauCeti.qPochhammer (δ / α) (q ^ 2) n = pda1
    generalize TauCeti.qPochhammer (δ * q / α) (q ^ 2) n = pda2
    generalize TauCeti.qPochhammer β q n = pb
    generalize TauCeti.qPochhammer (γ / α) q n = pga
    generalize TauCeti.qPochhammer (δ / β) q n = pdb
    generalize TauCeti.qPochhammer γ q n = pg at hg_n ⊢
    generalize TauCeti.qPochhammer (δ * q) (q ^ 2) n = pd1 at hdq1_ne ⊢
    generalize TauCeti.qPochhammer (δ * q ^ 2) (q ^ 2) n = pd2 at hdq2_ne ⊢
    generalize TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n = pgd1 at hgd1_ne ⊢
    generalize TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n = pgd2 at hgd2_ne ⊢
    generalize 1 - δ = c1 at h1d_ne ⊢
    generalize γ * δ - α * β = c2 at hp1_ne ⊢
    generalize γ * δ - α * β * q = c3 at hp2_ne ⊢
    generalize q ^ n = qn at hqn_ne ⊢
    field_simp [hqn_ne, hg_n, h1d_ne, hdq1_ne, hdq2_ne, hgd1_ne, hgd2_ne, hp1_ne, hp2_ne]
  have hsum_G0 : HasSum (fun n : ℕ ↦ negQuarterGbar α β γ δ q n 0)
      (QCalculus.phi32 α β q γ δ q q) := by
    rw [← hphi, hsum_wz.tsum_eq]; exact hG0_norm.of_norm.hasSum
  exact (hsum_G0.mul_left ((1 - δ) * (γ * δ - α * β) * (γ * δ - α * β * q))).congr_fun hG0_eq

/-- **Theorem 2 (real-parameter real-base specialization, Campbell `arXiv:2602.14314v1`)**:
for `1 < q : ℝ` and real parameters `a, b, c, d : ℝ` satisfying `|q^(a + b + 1) / q^(c + d)| < 1`,
`∀ m : ℕ, c + m ≠ 0`, and `∀ m : ℕ, d + m ≠ 0`, `theoremnegquart_alg` specializes directly to
`q^a, q^b, q^c, q^d`. -/
theorem theoremnegquart {a b c d q : ℝ} (hq : 1 < q)
    (hconv : |q ^ (a + b + 1) / q ^ (c + d)| < 1)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) :
    HasSum (fun n : ℕ ↦
      (-1 : ℝ) ^ n * q ^ (-(n.choose 2 : ℝ)) *
        (TauCeti.qPochhammer (q ^ (-a + d)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (-a + d + 1)) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ (d + 1)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (d + 2)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (-a - b + c + d + 1)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (-a - b + c + d + 2)) (q ^ 2) n)) *
        (TauCeti.qPochhammer (q ^ b) q n * TauCeti.qPochhammer (q ^ (-a + c)) q n *
          TauCeti.qPochhammer (q ^ (-b + d)) q n / TauCeti.qPochhammer (q ^ c) q n) *
        negQuarterPolyAlg (q ^ a) (q ^ b) (q ^ c) (q ^ d) q n)
      ((1 - q ^ d) * (q ^ (c + d) - q ^ (a + b)) * (q ^ (c + d) - q ^ (a + b + 1)) *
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
  have h := theoremnegquart_alg hq_norm habcd (Real.rpow_pos_of_pos hq_pos a).ne'
    (Real.rpow_pos_of_pos hq_pos b).ne' hqc hqd
  have e1 : q ^ a * q ^ b = q ^ (a + b) := (Real.rpow_add hq_pos a b).symm
  have e2 : q ^ c * q ^ d = q ^ (c + d) := (Real.rpow_add hq_pos c d).symm
  have e3 : q ^ a * q ^ b * q = q ^ (a + b + 1) := by rw [e1, ← Real.rpow_add_one hq_pos.ne']
  have e4 : q ^ d / q ^ a = q ^ (-a + d) := by rw [← Real.rpow_sub hq_pos]; ring_nf
  have e5 : q ^ d * q / q ^ a = q ^ (-a + d + 1) := by
    rw [← Real.rpow_add_one hq_pos.ne', ← Real.rpow_sub hq_pos]; ring_nf
  have e6 : q ^ d * q = q ^ (d + 1) := (Real.rpow_add_one hq_pos.ne' d).symm
  have e7 : q ^ d * q ^ 2 = q ^ (d + 2) := by
    rw [← Real.rpow_natCast q 2, ← Real.rpow_add hq_pos]; norm_num
  have e8 : q ^ c * q ^ d * q / (q ^ a * q ^ b) = q ^ (-a - b + c + d + 1) := by
    rw [e1, e2, ← Real.rpow_add_one hq_pos.ne', ← Real.rpow_sub hq_pos]; ring_nf
  have e9 : q ^ c * q ^ d * q ^ 2 / (q ^ a * q ^ b) = q ^ (-a - b + c + d + 2) := by
    rw [e1, e2, ← Real.rpow_natCast q 2, ← Real.rpow_add hq_pos, ← Real.rpow_sub hq_pos]; ring_nf
  have e10 : q ^ c / q ^ a = q ^ (-a + c) := by rw [← Real.rpow_sub hq_pos]; ring_nf
  have e11 : q ^ d / q ^ b = q ^ (-b + d) := by rw [← Real.rpow_sub hq_pos]; ring_nf
  rw [e4, e5, e6, e7, e8, e9, e10, e11, e3, e1, e2] at h
  refine h.congr_fun fun n ↦ ?_
  rw [show q ^ (-(n.choose 2 : ℝ)) = (q⁻¹) ^ (n.choose 2) by
    rw [Real.rpow_neg hq_pos.le, Real.rpow_natCast, inv_pow]]

/-- **Theorem 2 (complex-base specialization, Campbell `arXiv:2602.14314v1`)**:
for `q : ℂ` with `1 < ‖q‖`, real parameters `a, b, c, d : ℝ` with
`‖q ^ ((a + b + 1 : ℝ) : ℂ) / q ^ ((c + d : ℝ) : ℂ)‖ < 1` and non-pole denominators
`1 - q ^ (c : ℂ) * q ^ m ≠ 0`, `1 - q ^ (d : ℂ) * q ^ m ≠ 0`. -/
theorem theoremnegquart_complex {a b c d : ℝ} {q : ℂ} (hq : 1 < ‖q‖)
    (hconv : ‖q ^ ((a + b + 1 : ℝ) : ℂ) / q ^ ((c + d : ℝ) : ℂ)‖ < 1)
    (hc : ∀ m : ℕ, 1 - q ^ (c : ℂ) * q ^ m ≠ 0)
    (hd : ∀ m : ℕ, 1 - q ^ (d : ℂ) * q ^ m ≠ 0) :
    HasSum (fun n : ℕ ↦
      (-1 : ℂ) ^ n * q ^ ((-(n.choose 2 : ℝ) : ℂ)) *
        (TauCeti.qPochhammer (q ^ ((-a + d : ℝ) : ℂ)) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ ((-a + d + 1 : ℝ) : ℂ)) (q ^ 2) n /
          (TauCeti.qPochhammer (q ^ ((d + 1 : ℝ) : ℂ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ ((d + 2 : ℝ) : ℂ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ ((-a - b + c + d + 1 : ℝ) : ℂ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ ((-a - b + c + d + 2 : ℝ) : ℂ)) (q ^ 2) n)) *
        (TauCeti.qPochhammer (q ^ (b : ℂ)) q n *
          TauCeti.qPochhammer (q ^ ((-a + c : ℝ) : ℂ)) q n *
          TauCeti.qPochhammer (q ^ ((-b + d : ℝ) : ℂ)) q n /
          TauCeti.qPochhammer (q ^ (c : ℂ)) q n) *
        negQuarterPolyAlg (q ^ (a : ℂ)) (q ^ (b : ℂ)) (q ^ (c : ℂ)) (q ^ (d : ℂ)) q n)
      ((1 - q ^ (d : ℂ)) *
        (q ^ ((c + d : ℝ) : ℂ) - q ^ ((a + b : ℝ) : ℂ)) *
        (q ^ ((c + d : ℝ) : ℂ) - q ^ ((a + b + 1 : ℝ) : ℂ)) *
        QCalculus.phi32 (q ^ (a : ℂ)) (q ^ (b : ℂ)) q (q ^ (c : ℂ)) (q ^ (d : ℂ)) q q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hconv' : ‖q ^ ((a : ℂ) + b + 1) / q ^ ((c : ℂ) + d)‖ < 1 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using hconv
  obtain ⟨_, habcd⟩ := norm_cpow_mul_lt_of_div_lt_one hq hconv'
  have h := theoremnegquart_alg hq habcd (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)) hc hd
  have hadd : ∀ x y : ℝ, q ^ (x : ℂ) * q ^ (y : ℂ) = q ^ ((x + y : ℝ) : ℂ) := fun x y ↦ by
    rw [Complex.ofReal_add, Complex.cpow_add _ _ hq0]
  have hsub : ∀ x y : ℝ, q ^ (x : ℂ) / q ^ (y : ℂ) = q ^ ((-y + x : ℝ) : ℂ) := fun x y ↦ by
    rw [Complex.ofReal_add, Complex.ofReal_neg, add_comm, ← Complex.cpow_sub _ _ hq0]; rfl
  have hm1 : ∀ x : ℝ, q ^ (x : ℂ) * q = q ^ ((x + 1 : ℝ) : ℂ) := fun x ↦ by
    conv_lhs => rhs; rw [← Complex.cpow_one q, ← Complex.ofReal_one]
    exact hadd x 1
  have hm2 : ∀ x : ℝ, q ^ (x : ℂ) * q ^ 2 = q ^ ((x + 2 : ℝ) : ℂ) := fun x ↦ by
    conv_lhs => rhs; rw [← Complex.cpow_two q, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    exact hadd x 2
  have e3 : q ^ (a : ℂ) * q ^ (b : ℂ) * q = q ^ ((a + b + 1 : ℝ) : ℂ) := by rw [hadd a b, hm1]
  have e5 : q ^ (d : ℂ) * q / q ^ (a : ℂ) = q ^ ((-a + d + 1 : ℝ) : ℂ) := by
    rw [hm1 d, hsub]; congr 2; ring
  have e8 : q ^ (c : ℂ) * q ^ (d : ℂ) * q / (q ^ (a : ℂ) * q ^ (b : ℂ)) =
      q ^ ((-a - b + c + d + 1 : ℝ) : ℂ) := by
    rw [hadd c d, hm1 (c + d), hadd a b, hsub]; congr 2; ring
  have e9 : q ^ (c : ℂ) * q ^ (d : ℂ) * q ^ 2 / (q ^ (a : ℂ) * q ^ (b : ℂ)) =
      q ^ ((-a - b + c + d + 2 : ℝ) : ℂ) := by
    rw [hadd c d, hm2 (c + d), hadd a b, hsub]; congr 2; ring
  rw [hsub d a, e5, hm1 d, hm2 d, e8, e9, hsub c a, hsub d b, e3, hadd a b, hadd c d] at h
  refine h.congr_fun fun n ↦ ?_
  rw [show q ^ ((-(n.choose 2 : ℝ) : ℂ)) = (q⁻¹) ^ (n.choose 2) by
    rw [Complex.ofReal_natCast, Complex.cpow_neg, Complex.cpow_natCast, inv_pow]]

end TheoremNegQuarterQ

end Papers.arxiv_2602_14314
