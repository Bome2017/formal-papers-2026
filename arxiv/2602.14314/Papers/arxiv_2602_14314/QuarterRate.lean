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
# Multiparameter `q`-Analogues of Convergence Rate `+1/4` (Theorem 1)

This module formalizes under standard Lean axioms the general `+1/4` convergence-rate `q`-WZ
transformation from Section 4.1 of John M. Campbell's paper *"The
construction of $q$-analogues via $_3\phi_2$-series and $q$-difference equations"*
(`arXiv:2602.14314v1`):

1. **`EKHAD`-normalized `q`-WZ pair (`quarterFbar`, `quarterRbar`, `quarterGbar`)**:
   applying `EKHAD`-normalization to `F(n, k) = q^k (α, β; q)_k / (γ q^n, δ q^n; q)_k` yields a
   complete `q`-WZ pair on `1 < ‖q‖` whenever `‖α * β * q‖ < ‖γ * δ‖`.
2. **Theorem 1 (`theoremquarter_alg`, `theoremquarter`, `theoremquarter_complex`)**:
   proves the bilateral WZ summation identity over any complete normed field `𝕜` (`1 < ‖q‖`) and
   specializes it to real base `1 < q : ℝ` and complex base `q : ℂ` (`1 < ‖q‖`) with real
   parameters `a, b, c, d : ℝ`.

## Main declarations

* `Papers.arxiv_2602_14314.quarterPolyAlg`, `Papers.arxiv_2602_14314.quarterPolyAlg_def`.
* `Papers.arxiv_2602_14314.quarterFbar`, `Papers.arxiv_2602_14314.quarterRbar`,
  `Papers.arxiv_2602_14314.quarterGbar`.
* `Papers.arxiv_2602_14314.theoremquarter_alg`, `Papers.arxiv_2602_14314.theoremquarter`,
  `Papers.arxiv_2602_14314.theoremquarter_complex`.

## Source correspondence

* `qaccelerateV238.tex`:
  - `\label{theoremquarter}` (Theorem 1) and proof:
    `quarterPolyAlg`, `quarterFbar`, `quarterRbar`, `quarterGbar`, `theoremquarter_alg`,
    `theoremquarter`, `theoremquarter_complex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_14314

open Filter Finset
open scoped Topology

/-! ### Part 1: Theorem 1 (`q`-WZ Proof on `1 < ‖q‖`) -/

section TheoremQuarterQ

/-- The `q`-polynomial factor `p(n)` in Theorem 1 expressed in algebraic parameters
`α = q^a, β = q^b, γ = q^c, δ = q^d`. -/
def quarterPolyAlg {R : Type*} [CommRing R] (α β γ δ q : R) (n : ℕ) : R :=
  α * β * γ * q - α * β * γ * δ * q ^ n + α * β * δ * q -
    α * γ * δ * q ^ (n + 1) - β * γ * δ * q ^ (n + 1) + γ ^ 2 * δ ^ 2 * q ^ (3 * n)

theorem quarterPolyAlg_def {R : Type*} [CommRing R] (α β γ δ q : R) (n : ℕ) :
    quarterPolyAlg α β γ δ q n =
      α * β * γ * q - α * β * γ * δ * q ^ n + α * β * δ * q -
        α * γ * δ * q ^ (n + 1) - β * γ * δ * q ^ (n + 1) + γ ^ 2 * δ ^ 2 * q ^ (3 * n) :=
  rfl

/-- Normalized bivariate sequence `\overline{F}(n, k; q)` in the proof of Theorem 1. -/
noncomputable def quarterFbar {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) : 𝕜 :=
  q ^ k *
    (TauCeti.qPochhammer α q k * TauCeti.qPochhammer β q k /
      (TauCeti.qPochhammer (γ * q ^ n) q k * TauCeti.qPochhammer (δ * q ^ n) q k)) *
    (TauCeti.qPochhammer (γ / α) q n * TauCeti.qPochhammer (γ / β) q n *
      TauCeti.qPochhammer (δ / α) q n * TauCeti.qPochhammer (δ / β) q n /
      (TauCeti.qPochhammer γ q n * TauCeti.qPochhammer δ q n *
        TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n)))

/-- `q`-WZ rational certificate `\overline{R}(n, k; q)` in the proof of Theorem 1. -/
noncomputable def quarterRbar {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) : 𝕜 :=
  q ^ n * (q⁻¹) ^ k *
    (-α * β * γ * δ * q ^ (k + n) + α * β * γ * q + α * β * δ * q -
      α * γ * δ * q ^ (n + 1) - β * γ * δ * q ^ (n + 1) + γ ^ 2 * δ ^ 2 * q ^ (3 * n + k)) /
    ((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n)))

/-- Companion bivariate sequence
`\overline{G}(n, k; q) = \overline{R}(n, k; q) \overline{F}(n, k; q)`. -/
noncomputable def quarterGbar {𝕜 : Type*} [Field 𝕜] (α β γ δ q : 𝕜) (n k : ℕ) : 𝕜 :=
  quarterRbar α β γ δ q n k * quarterFbar α β γ δ q n k

private lemma qPochhammer_shift_one {R : Type*} [CommRing R] (x q : R) (k : ℕ) :
    (1 - x) * TauCeti.qPochhammer (x * q) q k = TauCeti.qPochhammer x q k * (1 - x * q ^ k) := by
  rw [← TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ]

private lemma qPochhammer_pow_succ_shift {R : Type*} [CommRing R] (x q : R) (n k : ℕ) :
    (1 - x * q ^ n) * TauCeti.qPochhammer (x * q ^ (n + 1)) q k =
      TauCeti.qPochhammer (x * q ^ n) q k * (1 - x * q ^ (n + k)) := by
  have hmul : x * q ^ (n + 1) = (x * q ^ n) * q := by rw [pow_succ]; ring
  have hpow : (x * q ^ n) * q ^ k = x * q ^ (n + k) := by rw [pow_add]; ring
  rw [hmul, qPochhammer_shift_one, hpow]

private lemma qPochhammer_two_mul_shift_quarter {𝕜 : Type*} [Field 𝕜] {α β γ δ q : 𝕜}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hq0 : q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) *
        ((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n))) =
      (α * β - γ * δ) * (α * β * q - γ * δ) *
        (TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
          TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n) := by
  have hx1 : (1 - (γ * δ / (α * β * q)) * q ^ (2 * n)) *
      (1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1)) =
      ((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n))) /
        (α ^ 2 * β ^ 2 * q) := by
    rw [pow_succ']
    field_simp [hα, hβ, hq0]
  have hx2 : (1 - γ * δ / (α * β * q)) * (1 - (γ * δ / (α * β * q)) * q) =
      ((α * β - γ * δ) * (α * β * q - γ * δ)) / (α ^ 2 * β ^ 2 * q) := by
    field_simp [hα, hβ, hq0]
  have hleft : TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n + 2) =
      TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) *
        ((1 - (γ * δ / (α * β * q)) * q ^ (2 * n)) *
          (1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1))) := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, mul_assoc]
  have hright : TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n + 2) =
      (1 - γ * δ / (α * β * q)) * (1 - (γ * δ / (α * β * q)) * q) *
        TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
          TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n := by
    have hadd : 2 * n + 2 = 2 + 2 * n := by omega
    rw [hadd, TauCeti.qPochhammer_add, QCalculus.qPochhammer_two_mul]
    have hq2 : (γ * δ / (α * β * q)) * q ^ 2 = γ * δ * q / (α * β) := by
      field_simp [hα, hβ, hq0]
    have hq3 : (γ * δ * q / (α * β)) * q = γ * δ * q ^ 2 / (α * β) := by
      field_simp [hα, hβ]
    rw [hq2, hq3, TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_one, mul_assoc]
    ring
  have heq := hleft.symm.trans hright
  rw [hx1, hx2] at heq
  have hden : α ^ 2 * β ^ 2 * q ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα)
    (pow_ne_zero 2 hβ)) hq0
  calc
    TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) *
        ((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n)))
        = (α ^ 2 * β ^ 2 * q) *
            (TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) *
              (((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n))) /
                (α ^ 2 * β ^ 2 * q))) := by
          field_simp [hden]
    _ = (α ^ 2 * β ^ 2 * q) *
          (((α * β - γ * δ) * (α * β * q - γ * δ)) / (α ^ 2 * β ^ 2 * q) *
            TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
              TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n) := by
          rw [heq]
    _ = (α * β - γ * δ) * (α * β * q - γ * δ) *
          (TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
            TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n) := by
          field_simp [hden]

private lemma quarter_denom_ne_zero {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) (n k : ℕ) :
    TauCeti.qPochhammer (γ * q ^ n) q k ≠ 0 ∧
      TauCeti.qPochhammer (δ * q ^ n) q k ≠ 0 ∧
      TauCeti.qPochhammer γ q n ≠ 0 ∧
      TauCeti.qPochhammer δ q n ≠ 0 ∧
      TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) ≠ 0 ∧
      α * β - γ * δ * q ^ (2 * n) ≠ 0 ∧
      α * β * q - γ * δ * q ^ (2 * n) ≠ 0 := by
  have hgn : TauCeti.qPochhammer (γ * q ^ n) q k ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro j _ hj
    apply hγ (n + j)
    rw [pow_add, ← mul_assoc, hj, sub_self]
  have hdn : TauCeti.qPochhammer (δ * q ^ n) q k ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro j _ hj
    apply hδ (n + j)
    rw [pow_add, ← mul_assoc, hj, sub_self]
  have hg : TauCeti.qPochhammer γ q n ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    exact fun j _ ↦ (sub_ne_zero.mp (hγ j)).symm
  have hd : TauCeti.qPochhammer δ q n ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    exact fun j _ ↦ (sub_ne_zero.mp (hδ j)).symm
  have h2n : TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) ≠ 0 := by
    simpa only [pow_zero, mul_one, pow_one] using
      qPochhammer_div_mul_pow_ne_zero hq habcd 0 1 (2 * n)
  have hsub1 : α * β - γ * δ * q ^ (2 * n) ≠ 0 := by
    intro h0
    have heq : ‖α * β‖ = ‖γ * δ * q ^ (2 * n)‖ := by rw [sub_eq_zero.mp h0]
    have hlt : ‖α * β‖ < ‖α * β * q‖ := by
      rw [norm_mul (α * β) q]
      exact lt_mul_of_one_lt_right (norm_pos_iff.mpr (mul_ne_zero hα hβ)) hq
    have hge : ‖γ * δ‖ ≤ ‖γ * δ * q ^ (2 * n)‖ := by
      rw [norm_mul (γ * δ), norm_pow]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hq.le)
    linarith
  have hsub2 : α * β * q - γ * δ * q ^ (2 * n) ≠ 0 := by
    intro h0
    have heq : ‖α * β * q‖ = ‖γ * δ * q ^ (2 * n)‖ := by rw [sub_eq_zero.mp h0]
    have hge : ‖γ * δ‖ ≤ ‖γ * δ * q ^ (2 * n)‖ := by
      rw [norm_mul (γ * δ), norm_pow]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hq.le)
    linarith
  exact ⟨hgn, hdn, hg, hd, h2n, hsub1, hsub2⟩

private lemma one_sub_gd_div_abq_ne_zero {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖) (hα : α ≠ 0) (hβ : β ≠ 0) (n : ℕ) :
    1 - (γ * δ / (α * β * q)) * q ^ (2 * n) ≠ 0 ∧
      1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1) ≠ 0 := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have h1 : 1 - (γ * δ / (α * β * q)) * q ^ (2 * n) ≠ 0 := by
    intro h0
    have hsub2 : α * β * q - γ * δ * q ^ (2 * n) ≠ 0 := by
      intro hs
      have heq : ‖α * β * q‖ = ‖γ * δ * q ^ (2 * n)‖ := by rw [sub_eq_zero.mp hs]
      have hge : ‖γ * δ‖ ≤ ‖γ * δ * q ^ (2 * n)‖ := by
        rw [norm_mul (γ * δ), norm_pow]
        exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hq.le)
      linarith
    apply hsub2
    field_simp [hα, hβ, hq0] at h0
    linear_combination h0
  have h2 : 1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1) ≠ 0 := by
    intro h0
    have hsub1 : α * β - γ * δ * q ^ (2 * n) ≠ 0 := by
      intro hs
      have heq : ‖α * β‖ = ‖γ * δ * q ^ (2 * n)‖ := by rw [sub_eq_zero.mp hs]
      have hlt : ‖α * β‖ < ‖α * β * q‖ := by
        rw [norm_mul (α * β) q]
        exact lt_mul_of_one_lt_right (norm_pos_iff.mpr (mul_ne_zero hα hβ)) hq
      have hge : ‖γ * δ‖ ≤ ‖γ * δ * q ^ (2 * n)‖ := by
        rw [norm_mul (γ * δ), norm_pow]
        exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hq.le)
      linarith
    apply hsub1
    rw [pow_succ'] at h0
    field_simp [hα, hβ, hq0] at h0
    linear_combination h0
  exact ⟨h1, h2⟩

private lemma quarterFbar_k_succ {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) (n k : ℕ) :
    quarterFbar α β γ δ q n (k + 1) =
      ((1 - α * q ^ k) * (1 - β * q ^ k) * q /
        ((1 - γ * q ^ (n + k)) * (1 - δ * q ^ (n + k)))) *
        quarterFbar α β γ δ q n k := by
  obtain ⟨hgn_k, hdn_k, hg_n, hd_n, h2n, _, _⟩ :=
    quarter_denom_ne_zero hq habcd hα hβ hγ hδ n k
  have hgn_nk : 1 - γ * q ^ (n + k) ≠ 0 := hγ (n + k)
  have hdn_nk : 1 - δ * q ^ (n + k) ≠ 0 := hδ (n + k)
  dsimp only [quarterFbar]
  rw [TauCeti.qPochhammer_succ α q k, TauCeti.qPochhammer_succ β q k,
    TauCeti.qPochhammer_succ (γ * q ^ n) q k, TauCeti.qPochhammer_succ (δ * q ^ n) q k,
    mul_assoc γ, ← pow_add, mul_assoc δ, ← pow_add, pow_succ q k]
  generalize TauCeti.qPochhammer α q k = pa
  generalize TauCeti.qPochhammer β q k = pb
  generalize TauCeti.qPochhammer (γ * q ^ n) q k = pgn
  generalize TauCeti.qPochhammer (δ * q ^ n) q k = pdn
  generalize TauCeti.qPochhammer (γ / α) q n = pga
  generalize TauCeti.qPochhammer (γ / β) q n = pgb
  generalize TauCeti.qPochhammer (δ / α) q n = pda
  generalize TauCeti.qPochhammer (δ / β) q n = pdb
  generalize TauCeti.qPochhammer γ q n = pg
  generalize TauCeti.qPochhammer δ q n = pd
  generalize TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) = p2n
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma quarterFbar_succ {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) (n k : ℕ) :
    quarterFbar α β γ δ q (n + 1) k =
      ((1 - (γ / α) * q ^ n) * (1 - (γ / β) * q ^ n) *
        (1 - (δ / α) * q ^ n) * (1 - (δ / β) * q ^ n) /
        ((1 - γ * q ^ (n + k)) * (1 - δ * q ^ (n + k)) *
          (1 - (γ * δ / (α * β * q)) * q ^ (2 * n)) *
          (1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1)))) *
        quarterFbar α β γ δ q n k := by
  have hgn_0 : 1 - γ * q ^ n ≠ 0 := hγ n
  have hdn_0 : 1 - δ * q ^ n ≠ 0 := hδ n
  have hp1 : TauCeti.qPochhammer (γ * q ^ (n + 1)) q k =
      TauCeti.qPochhammer (γ * q ^ n) q k * (1 - γ * q ^ (n + k)) / (1 - γ * q ^ n) :=
    (eq_div_iff hgn_0).mpr (by rw [mul_comm _ (1 - γ * q ^ n), qPochhammer_pow_succ_shift])
  have hp2 : TauCeti.qPochhammer (δ * q ^ (n + 1)) q k =
      TauCeti.qPochhammer (δ * q ^ n) q k * (1 - δ * q ^ (n + k)) / (1 - δ * q ^ n) :=
    (eq_div_iff hdn_0).mpr (by rw [mul_comm _ (1 - δ * q ^ n), qPochhammer_pow_succ_shift])
  dsimp only [quarterFbar]
  rw [hp1, hp2, TauCeti.qPochhammer_succ γ q n, TauCeti.qPochhammer_succ δ q n,
    show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    TauCeti.qPochhammer_succ (γ * δ / (α * β * q)) q (2 * n + 1),
    TauCeti.qPochhammer_succ (γ * δ / (α * β * q)) q (2 * n),
    TauCeti.qPochhammer_succ (γ / α) q n, TauCeti.qPochhammer_succ (γ / β) q n,
    TauCeti.qPochhammer_succ (δ / α) q n, TauCeti.qPochhammer_succ (δ / β) q n]
  generalize TauCeti.qPochhammer α q k = pa
  generalize TauCeti.qPochhammer β q k = pb
  generalize TauCeti.qPochhammer (γ * q ^ n) q k = pgn
  generalize TauCeti.qPochhammer (δ * q ^ n) q k = pdn
  generalize TauCeti.qPochhammer (γ / α) q n = pga
  generalize TauCeti.qPochhammer (γ / β) q n = pgb
  generalize TauCeti.qPochhammer (δ / α) q n = pda
  generalize TauCeti.qPochhammer (δ / β) q n = pdb
  generalize TauCeti.qPochhammer γ q n = pg
  generalize TauCeti.qPochhammer δ q n = pd
  generalize TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) = p2n
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  calc
    q ^ k * (pa * pb * (pgn⁻¹ * (1 - γ * q ^ (n + k))⁻¹ * (1 - γ * q ^ n) *
        (pdn⁻¹ * (1 - δ * q ^ (n + k))⁻¹ * (1 - δ * q ^ n)))) *
      (pga * (1 - γ * α⁻¹ * q ^ n) * (pgb * (1 - γ * β⁻¹ * q ^ n)) *
        (pda * (1 - δ * α⁻¹ * q ^ n)) * (pdb * (1 - δ * β⁻¹ * q ^ n)) *
        (pg⁻¹ * (1 - γ * q ^ n)⁻¹ * (pd⁻¹ * (1 - δ * q ^ n)⁻¹) *
          (p2n⁻¹ * (1 - γ * δ * (α⁻¹ * β⁻¹ * q⁻¹) * q ^ (2 * n))⁻¹ *
            (1 - γ * δ * (α⁻¹ * β⁻¹ * q⁻¹) * q ^ (2 * n + 1))⁻¹)))
        = ((1 - γ * q ^ n) * (1 - γ * q ^ n)⁻¹) * ((1 - δ * q ^ n) * (1 - δ * q ^ n)⁻¹) *
            ((1 - γ * α⁻¹ * q ^ n) * (1 - γ * β⁻¹ * q ^ n) * (1 - δ * α⁻¹ * q ^ n) *
              (1 - δ * β⁻¹ * q ^ n) * ((1 - γ * q ^ (n + k))⁻¹ * (1 - δ * q ^ (n + k))⁻¹ *
                (1 - γ * δ * (α⁻¹ * β⁻¹ * q⁻¹) * q ^ (2 * n))⁻¹ *
                (1 - γ * δ * (α⁻¹ * β⁻¹ * q⁻¹) * q ^ (2 * n + 1))⁻¹) *
              (q ^ k * (pa * pb * (pgn⁻¹ * pdn⁻¹)) *
                (pga * pgb * pda * pdb * (pg⁻¹ * pd⁻¹ * p2n⁻¹)))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hgn_0, mul_inv_cancel₀ hdn_0, one_mul, one_mul]

private lemma isWZPair_quarterFbar {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) :
    IsWZPair (quarterFbar α β γ δ q) (quarterGbar α β γ δ q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  rw [isWZPair_iff]
  intro n k
  obtain ⟨_, _, _, _, _, hsub1, hsub2⟩ := quarter_denom_ne_zero hq habcd hα hβ hγ hδ n k
  obtain ⟨h1, h2⟩ := one_sub_gd_div_abq_ne_zero hq habcd hα hβ n
  have hgn_nk : 1 - γ * q ^ (n + k) ≠ 0 := hγ (n + k)
  have hdn_nk : 1 - δ * q ^ (n + k) ≠ 0 := hδ (n + k)
  have hF_step := quarterFbar_succ (α := α) (β := β) (q := q) hγ hδ n k
  have hF_k1 := quarterFbar_k_succ hq habcd hα hβ hγ hδ n k
  have hF_step_frac : ((1 - (γ / α) * q ^ n) * (1 - (γ / β) * q ^ n) *
      (1 - (δ / α) * q ^ n) * (1 - (δ / β) * q ^ n) /
      ((1 - γ * q ^ (n + k)) * (1 - δ * q ^ (n + k)) *
        (1 - (γ * δ / (α * β * q)) * q ^ (2 * n)) *
        (1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1)))) - 1 =
      (quarterRbar α β γ δ q n (k + 1) *
        ((1 - α * q ^ k) * (1 - β * q ^ k) * q /
          ((1 - γ * q ^ (n + k)) * (1 - δ * q ^ (n + k)))) -
        quarterRbar α β γ δ q n k) := by
    dsimp only [quarterRbar]
    have hq_exp1 : q ^ (k + 1 + n) = q ^ k * q ^ n * q := by
      rw [show k + 1 + n = (k + n) + 1 by omega, pow_succ, pow_add]
    have hq_exp2 : q ^ (3 * n + (k + 1)) = (q ^ n) ^ 3 * q ^ k * q := by
      rw [show 3 * n + (k + 1) = (3 * n + k) + 1 by omega, pow_succ, pow_add,
        mul_comm 3 n, pow_mul]
    have hq_nk : q ^ (n + k) = q ^ n * q ^ k := pow_add q n k
    have hq_kn : q ^ (k + n) = q ^ k * q ^ n := pow_add q k n
    have hq_2n : q ^ (2 * n) = (q ^ n) ^ 2 := by rw [mul_comm, pow_mul]
    have hq_3n : q ^ (3 * n + k) = (q ^ n) ^ 3 * q ^ k := by rw [pow_add, mul_comm 3 n, pow_mul]
    have hq_2n1 : q ^ (2 * n + 1) = (q ^ n) ^ 2 * q := by rw [pow_succ, hq_2n]
    have hq_n1 : q ^ (n + 1) = q ^ n * q := pow_succ q n
    have hinv_k : (q⁻¹) ^ k = (q ^ k)⁻¹ := inv_pow q k
    have hinv_k1 : (q⁻¹) ^ (k + 1) = ((q ^ k) * q)⁻¹ := by rw [inv_pow, pow_succ]
    rw [hq_nk] at hgn_nk hdn_nk
    rw [hq_2n] at hsub1 hsub2
    rw [hq_exp1, hq_exp2, hinv_k1, hinv_k, hq_nk, hq_kn, hq_2n, hq_3n, hq_2n1, hq_n1]
    have hqn_ne : q ^ n ≠ 0 := pow_ne_zero n hq0
    have hqk_ne : q ^ k ≠ 0 := pow_ne_zero k hq0
    generalize q ^ n = N at hqn_ne hsub1 hsub2 hgn_nk hdn_nk ⊢
    generalize q ^ k = K at hqk_ne hgn_nk hdn_nk ⊢
    have hs1 : 1 - (γ * δ / (α * β * q)) * N ^ 2 = (α * β * q - γ * δ * N ^ 2) / (α * β * q) := by
      field_simp [hα, hβ, hq0]
    have hs2 : 1 - (γ * δ / (α * β * q)) * (N ^ 2 * q) = (α * β - γ * δ * N ^ 2) / (α * β) := by
      field_simp [hα, hβ, hq0]
    have hsnum : (1 - (γ / α) * N) * (1 - (γ / β) * N) * (1 - (δ / α) * N) * (1 - (δ / β) * N) =
        ((α - γ * N) * (β - γ * N) * (α - δ * N) * (β - δ * N)) / (α ^ 2 * β ^ 2) := by
      field_simp [hα, hβ]
    rw [hs1, hs2, hsnum]
    have hdenL : (1 - γ * (N * K)) * (1 - δ * (N * K)) *
        (α * β - γ * δ * N ^ 2) * (α * β * q - γ * δ * N ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hgn_nk hdn_nk) hsub1) hsub2
    have hL : ((α - γ * N) * (β - γ * N) * (α - δ * N) * (β - δ * N)) / (α ^ 2 * β ^ 2) /
        ((1 - γ * (N * K)) * (1 - δ * (N * K)) * ((α * β * q - γ * δ * N ^ 2) / (α * β * q)) *
          ((α * β - γ * δ * N ^ 2) / (α * β))) - 1 =
        (q * ((α - γ * N) * (β - γ * N) * (α - δ * N) * (β - δ * N)) -
          (1 - γ * (N * K)) * (1 - δ * (N * K)) * (α * β - γ * δ * N ^ 2) *
            (α * β * q - γ * δ * N ^ 2)) /
          ((1 - γ * (N * K)) * (1 - δ * (N * K)) * (α * β - γ * δ * N ^ 2) *
            (α * β * q - γ * δ * N ^ 2)) := by
      have habq : α * β * q ≠ 0 := mul_ne_zero (mul_ne_zero hα hβ) hq0
      have hab : α * β ≠ 0 := mul_ne_zero hα hβ
      have hab2 : α ^ 2 * β ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 2 hβ)
      have hsimp : ((α - γ * N) * (β - γ * N) * (α - δ * N) * (β - δ * N)) / (α ^ 2 * β ^ 2) /
          ((1 - γ * (N * K)) * (1 - δ * (N * K)) * ((α * β * q - γ * δ * N ^ 2) / (α * β * q)) *
            ((α * β - γ * δ * N ^ 2) / (α * β))) =
          q * ((α - γ * N) * (β - γ * N) * (α - δ * N) * (β - δ * N)) /
            ((1 - γ * (N * K)) * (1 - δ * (N * K)) * (α * β - γ * δ * N ^ 2) *
              (α * β * q - γ * δ * N ^ 2)) := by
        rw [div_div, div_eq_div_iff (mul_ne_zero hab2 (mul_ne_zero (mul_ne_zero
          (mul_ne_zero hgn_nk hdn_nk) (div_ne_zero hsub2 habq)) (div_ne_zero hsub1 hab))) hdenL]
        rw [show (α - γ * N) * (β - γ * N) * (α - δ * N) * (β - δ * N) *
            ((1 - γ * (N * K)) * (1 - δ * (N * K)) * (α * β - γ * δ * N ^ 2) *
              (α * β * q - γ * δ * N ^ 2)) =
            (α - γ * N) * (β - γ * N) * (α - δ * N) * (β - δ * N) *
              ((1 - γ * (N * K)) * (1 - δ * (N * K)) *
                ((α * β * q - γ * δ * N ^ 2) / (α * β * q) * (α * β * q)) *
                ((α * β - γ * δ * N ^ 2) / (α * β) * (α * β))) by
            rw [div_mul_cancel₀ _ habq, div_mul_cancel₀ _ hab]; ring]; ring
      rw [hsimp]
      exact div_sub_one hdenL |>.trans (by ring)
    have hR : (N * (K * q)⁻¹ *
          (-α * β * γ * δ * (K * N * q) + α * β * γ * q + α * β * δ * q -
            α * γ * δ * (N * q) - β * γ * δ * (N * q) + γ ^ 2 * δ ^ 2 * (N ^ 3 * K * q)) /
          ((α * β - γ * δ * N ^ 2) * (α * β * q - γ * δ * N ^ 2)) *
          ((1 - α * K) * (1 - β * K) * q / ((1 - γ * (N * K)) * (1 - δ * (N * K)))) -
        N * K⁻¹ *
          (-α * β * γ * δ * (K * N) + α * β * γ * q + α * β * δ * q -
            α * γ * δ * (N * q) - β * γ * δ * (N * q) + γ ^ 2 * δ ^ 2 * (N ^ 3 * K)) /
          ((α * β - γ * δ * N ^ 2) * (α * β * q - γ * δ * N ^ 2))) =
        (N * (-α * β * γ * δ * (K * N * q) + α * β * γ * q + α * β * δ * q -
            α * γ * δ * (N * q) - β * γ * δ * (N * q) + γ ^ 2 * δ ^ 2 * (N ^ 3 * K * q)) *
            ((1 - α * K) * (1 - β * K)) -
          N * (1 - γ * (N * K)) * (1 - δ * (N * K)) *
            (-α * β * γ * δ * (K * N) + α * β * γ * q + α * β * δ * q -
              α * γ * δ * (N * q) - β * γ * δ * (N * q) + γ ^ 2 * δ ^ 2 * (N ^ 3 * K))) /
          (K * ((1 - γ * (N * K)) * (1 - δ * (N * K)) * (α * β - γ * δ * N ^ 2) *
            (α * β * q - γ * δ * N ^ 2))) := by
      have hden34 : (α * β - γ * δ * N ^ 2) * (α * β * q - γ * δ * N ^ 2) ≠ 0 :=
        mul_ne_zero hsub1 hsub2
      have hden12 : (1 - γ * (N * K)) * (1 - δ * (N * K)) ≠ 0 := mul_ne_zero hgn_nk hdn_nk
      have hk_den : K * ((1 - γ * (N * K)) * (1 - δ * (N * K)) * (α * β - γ * δ * N ^ 2) *
          (α * β * q - γ * δ * N ^ 2)) ≠ 0 := by
        rw [mul_assoc _ (α * β - γ * δ * N ^ 2) (α * β * q - γ * δ * N ^ 2)]
        exact mul_ne_zero hqk_ne (mul_ne_zero hden12 hden34)
      generalize (-α * β * γ * δ * (K * N * q) + α * β * γ * q + α * β * δ * q -
        α * γ * δ * (N * q) - β * γ * δ * (N * q) + γ ^ 2 * δ ^ 2 * (N ^ 3 * K * q)) = P1
      generalize (-α * β * γ * δ * (K * N) + α * β * γ * q + α * β * δ * q -
        α * γ * δ * (N * q) - β * γ * δ * (N * q) + γ ^ 2 * δ ^ 2 * (N ^ 3 * K)) = P2
      have hterm1 : N * (K * q)⁻¹ * P1 / ((α * β - γ * δ * N ^ 2) * (α * β * q - γ * δ * N ^ 2)) *
          ((1 - α * K) * (1 - β * K) * q / ((1 - γ * (N * K)) * (1 - δ * (N * K)))) =
          N * P1 * ((1 - α * K) * (1 - β * K)) /
            (K * ((1 - γ * (N * K)) * (1 - δ * (N * K)) * (α * β - γ * δ * N ^ 2) *
              (α * β * q - γ * δ * N ^ 2))) := by
        rw [mul_inv, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hden34 hden12) hk_den,
          show N * (K⁻¹ * q⁻¹) * P1 * ((1 - α * K) * (1 - β * K) * q) *
            (K * ((1 - γ * (N * K)) * (1 - δ * (N * K)) * (α * β - γ * δ * N ^ 2) *
              (α * β * q - γ * δ * N ^ 2))) =
            N * (K * K⁻¹) * (q * q⁻¹) * P1 * ((1 - α * K) * (1 - β * K)) *
            ((α * β - γ * δ * N ^ 2) * (α * β * q - γ * δ * N ^ 2) *
              ((1 - γ * (N * K)) * (1 - δ * (N * K)))) by ring,
          mul_inv_cancel₀ hqk_ne, mul_inv_cancel₀ hq0, mul_one, mul_one]
      have hterm2 : N * K⁻¹ * P2 / ((α * β - γ * δ * N ^ 2) * (α * β * q - γ * δ * N ^ 2)) =
          N * (1 - γ * (N * K)) * (1 - δ * (N * K)) * P2 /
            (K * ((1 - γ * (N * K)) * (1 - δ * (N * K)) * (α * β - γ * δ * N ^ 2) *
              (α * β * q - γ * δ * N ^ 2))) := by
        rw [div_eq_div_iff hden34 hk_den,
          show N * K⁻¹ * P2 * (K * ((1 - γ * (N * K)) * (1 - δ * (N * K)) *
              (α * β - γ * δ * N ^ 2) * (α * β * q - γ * δ * N ^ 2))) =
            N * (K * K⁻¹) * P2 * ((1 - γ * (N * K)) * (1 - δ * (N * K)) *
              (α * β - γ * δ * N ^ 2) * (α * β * q - γ * δ * N ^ 2)) by ring,
          mul_inv_cancel₀ hqk_ne, mul_one]; ring
      rw [hterm1, hterm2, ← div_sub_div_same]
    rw [hL, hR, div_eq_div_iff hdenL (mul_ne_zero hqk_ne hdenL)]
    ring
  dsimp only [quarterGbar]
  rw [hF_step, hF_k1]
  calc
    ((1 - (γ / α) * q ^ n) * (1 - (γ / β) * q ^ n) *
      (1 - (δ / α) * q ^ n) * (1 - (δ / β) * q ^ n) /
      ((1 - γ * q ^ (n + k)) * (1 - δ * q ^ (n + k)) *
        (1 - (γ * δ / (α * β * q)) * q ^ (2 * n)) *
        (1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1)))) *
        quarterFbar α β γ δ q n k - quarterFbar α β γ δ q n k
        = (((1 - (γ / α) * q ^ n) * (1 - (γ / β) * q ^ n) *
            (1 - (δ / α) * q ^ n) * (1 - (δ / β) * q ^ n) /
            ((1 - γ * q ^ (n + k)) * (1 - δ * q ^ (n + k)) *
              (1 - (γ * δ / (α * β * q)) * q ^ (2 * n)) *
              (1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1)))) - 1) *
            quarterFbar α β γ δ q n k := by ring
    _ = (quarterRbar α β γ δ q n (k + 1) *
          ((1 - α * q ^ k) * (1 - β * q ^ k) * q /
            ((1 - γ * q ^ (n + k)) * (1 - δ * q ^ (n + k)))) -
          quarterRbar α β γ δ q n k) * quarterFbar α β γ δ q n k := by rw [hF_step_frac]
    _ = _ := by ring

private lemma norm_quarterRbar_le {𝕜 : Type*} [NormedField 𝕜] {α β γ δ q : 𝕜}
    (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n k : ℕ, ‖quarterRbar α β γ δ q n k‖ ≤ M := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hqi : ‖q⁻¹‖ ≤ 1 := by rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ hq).le
  have hgd_pos : 0 < ‖γ * δ‖ - ‖α * β * q‖ := sub_pos.mpr habcd
  have hgd_pos0 : 0 < ‖γ * δ‖ - ‖α * β‖ := by
    have hlt : ‖α * β‖ < ‖α * β * q‖ := by
      rw [norm_mul (α * β) q]
      exact lt_mul_of_one_lt_right (norm_pos_iff.mpr (mul_ne_zero hα hβ)) hq
    linarith
  set Cnum : ℝ := ‖α * β * γ * δ‖ + ‖α * β * γ * q‖ + ‖α * β * δ * q‖ +
    ‖α * γ * δ * q‖ + ‖β * γ * δ * q‖ + ‖γ ^ 2 * δ ^ 2‖
  set Cden : ℝ := (‖γ * δ‖ - ‖α * β‖) * (‖γ * δ‖ - ‖α * β * q‖)
  have hCden_pos : 0 < Cden := mul_pos hgd_pos0 hgd_pos
  have hCnum_nn : 0 ≤ Cnum := by dsimp only [Cnum]; positivity
  refine ⟨Cnum / Cden, div_nonneg hCnum_nn hCden_pos.le, fun n k ↦ ?_⟩
  have hrew : quarterRbar α β γ δ q n k =
      (-α * β * γ * δ * (q⁻¹) ^ (2 * n) + α * β * γ * q * (q⁻¹) ^ (3 * n + k) +
        α * β * δ * q * (q⁻¹) ^ (3 * n + k) - α * γ * δ * q * (q⁻¹) ^ (2 * n + k) -
        β * γ * δ * q * (q⁻¹) ^ (2 * n + k) + γ ^ 2 * δ ^ 2) /
      ((α * β * (q⁻¹) ^ (2 * n) - γ * δ) * (α * β * q * (q⁻¹) ^ (2 * n) - γ * δ)) := by
    dsimp only [quarterRbar]
    have hq_nz : ∀ m : ℕ, q ^ m ≠ 0 := fun m ↦ pow_ne_zero m hq0
    have h1 : α * β - γ * δ * q ^ (2 * n) = q ^ (2 * n) * (α * β * (q⁻¹) ^ (2 * n) - γ * δ) := by
      rw [mul_sub, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_one,
        mul_comm (γ * δ)]
    have h2 : α * β * q - γ * δ * q ^ (2 * n) =
        q ^ (2 * n) * (α * β * q * (q⁻¹) ^ (2 * n) - γ * δ) := by
      rw [mul_sub, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_one,
        mul_comm (γ * δ)]
    rw [h1, h2]
    have hqi_mul : ∀ m : ℕ, q ^ m * (q⁻¹) ^ m = 1 := fun m ↦ by
      rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
    have ht1 : q ^ n * (q⁻¹) ^ k * q ^ (k + n) = q ^ (2 * n) * q ^ (2 * n) * (q⁻¹) ^ (2 * n) := by
      calc
        q ^ n * (q⁻¹) ^ k * q ^ (k + n)
            = q ^ n * (q ^ k * (q⁻¹) ^ k) * q ^ n := by rw [pow_add q k n]; ring
        _ = q ^ n * q ^ n := by rw [hqi_mul k, mul_one]
        _ = q ^ (2 * n) := by rw [← pow_add, show n + n = 2 * n by omega]
        _ = q ^ (2 * n) * (q ^ (2 * n) * (q⁻¹) ^ (2 * n)) := by rw [hqi_mul (2 * n), mul_one]
        _ = q ^ (2 * n) * q ^ (2 * n) * (q⁻¹) ^ (2 * n) := by ring
    have ht2 : q ^ n * (q⁻¹) ^ k = q ^ (2 * n) * q ^ (2 * n) * (q⁻¹) ^ (3 * n + k) := by
      calc
        q ^ n * (q⁻¹) ^ k
            = q ^ n * (q ^ (3 * n) * (q⁻¹) ^ (3 * n)) * (q⁻¹) ^ k := by
              rw [hqi_mul (3 * n), mul_one]
        _ = (q ^ n * q ^ (3 * n)) * ((q⁻¹) ^ (3 * n) * (q⁻¹) ^ k) := by ring
        _ = q ^ (2 * n) * q ^ (2 * n) * (q⁻¹) ^ (3 * n + k) := by
              rw [← pow_add, ← pow_add, ← pow_add, show n + 3 * n = 2 * n + 2 * n by omega]
    have ht3 : q ^ n * (q⁻¹) ^ k * q ^ (n + 1) =
        q ^ (2 * n) * q ^ (2 * n) * (q * (q⁻¹) ^ (2 * n + k)) := by
      calc
        q ^ n * (q⁻¹) ^ k * q ^ (n + 1)
            = (q ^ n * q ^ n) * (q ^ (2 * n) * (q⁻¹) ^ (2 * n)) * (q⁻¹) ^ k * q := by
              rw [hqi_mul (2 * n), mul_one, pow_succ]; ring
        _ = q ^ (2 * n) * q ^ (2 * n) * (q * ((q⁻¹) ^ (2 * n) * (q⁻¹) ^ k)) := by
              rw [← pow_add q n n, show n + n = 2 * n by omega]; ring
        _ = q ^ (2 * n) * q ^ (2 * n) * (q * (q⁻¹) ^ (2 * n + k)) := by rw [pow_add]
    have ht4 : q ^ n * (q⁻¹) ^ k * q ^ (3 * n + k) = q ^ (2 * n) * q ^ (2 * n) := by
      calc
        q ^ n * (q⁻¹) ^ k * q ^ (3 * n + k)
            = (q ^ n * q ^ (3 * n)) * (q ^ k * (q⁻¹) ^ k) := by rw [pow_add q (3 * n) k]; ring
        _ = q ^ (2 * n) * q ^ (2 * n) := by
            rw [hqi_mul k, mul_one, ← pow_add, ← pow_add, show n + 3 * n = 2 * n + 2 * n by omega]
    have hnum_eq : q ^ n * (q⁻¹) ^ k *
        (-α * β * γ * δ * q ^ (k + n) + α * β * γ * q + α * β * δ * q -
          α * γ * δ * q ^ (n + 1) - β * γ * δ * q ^ (n + 1) + γ ^ 2 * δ ^ 2 * q ^ (3 * n + k)) =
        (q ^ (2 * n) * q ^ (2 * n)) *
          (-α * β * γ * δ * (q⁻¹) ^ (2 * n) + α * β * γ * q * (q⁻¹) ^ (3 * n + k) +
            α * β * δ * q * (q⁻¹) ^ (3 * n + k) - α * γ * δ * q * (q⁻¹) ^ (2 * n + k) -
            β * γ * δ * q * (q⁻¹) ^ (2 * n + k) + γ ^ 2 * δ ^ 2) := by
      calc
        q ^ n * (q⁻¹) ^ k *
            (-α * β * γ * δ * q ^ (k + n) + α * β * γ * q + α * β * δ * q -
              α * γ * δ * q ^ (n + 1) - β * γ * δ * q ^ (n + 1) +
              γ ^ 2 * δ ^ 2 * q ^ (3 * n + k))
            = -α * β * γ * δ * (q ^ n * (q⁻¹) ^ k * q ^ (k + n)) +
                α * β * γ * q * (q ^ n * (q⁻¹) ^ k) +
                α * β * δ * q * (q ^ n * (q⁻¹) ^ k) -
                α * γ * δ * (q ^ n * (q⁻¹) ^ k * q ^ (n + 1)) -
                β * γ * δ * (q ^ n * (q⁻¹) ^ k * q ^ (n + 1)) +
                γ ^ 2 * δ ^ 2 * (q ^ n * (q⁻¹) ^ k * q ^ (3 * n + k)) := by ring
        _ = _ := by rw [ht4, ht3, ht1, ht2]; ring
    rw [hnum_eq, mul_assoc (q ^ (2 * n)) _ (q ^ (2 * n) * _),
      mul_left_comm (α * β * (q⁻¹) ^ (2 * n) - γ * δ) (q ^ (2 * n)),
      ← mul_assoc (q ^ (2 * n)) (q ^ (2 * n)),
      mul_div_mul_left _ _ (mul_ne_zero (hq_nz (2 * n)) (hq_nz (2 * n)))]
  rw [hrew, norm_div]
  have hpow_le : ∀ m : ℕ, ‖(q⁻¹) ^ m‖ ≤ 1 := fun m ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hqi
  have hnum_le : ‖-α * β * γ * δ * (q⁻¹) ^ (2 * n) + α * β * γ * q * (q⁻¹) ^ (3 * n + k) +
      α * β * δ * q * (q⁻¹) ^ (3 * n + k) - α * γ * δ * q * (q⁻¹) ^ (2 * n + k) -
      β * γ * δ * q * (q⁻¹) ^ (2 * n + k) + γ ^ 2 * δ ^ 2‖ ≤ Cnum := by
    have htri := norm_add_le
      (-α * β * γ * δ * (q⁻¹) ^ (2 * n) + α * β * γ * q * (q⁻¹) ^ (3 * n + k) +
        α * β * δ * q * (q⁻¹) ^ (3 * n + k) - α * γ * δ * q * (q⁻¹) ^ (2 * n + k) -
        β * γ * δ * q * (q⁻¹) ^ (2 * n + k)) (γ ^ 2 * δ ^ 2)
    have htri2 := norm_sub_le
      (-α * β * γ * δ * (q⁻¹) ^ (2 * n) + α * β * γ * q * (q⁻¹) ^ (3 * n + k) +
        α * β * δ * q * (q⁻¹) ^ (3 * n + k) - α * γ * δ * q * (q⁻¹) ^ (2 * n + k))
      (β * γ * δ * q * (q⁻¹) ^ (2 * n + k))
    have htri3 := norm_sub_le
      (-α * β * γ * δ * (q⁻¹) ^ (2 * n) + α * β * γ * q * (q⁻¹) ^ (3 * n + k) +
        α * β * δ * q * (q⁻¹) ^ (3 * n + k))
      (α * γ * δ * q * (q⁻¹) ^ (2 * n + k))
    have htri4 := norm_add_le
      (-α * β * γ * δ * (q⁻¹) ^ (2 * n) + α * β * γ * q * (q⁻¹) ^ (3 * n + k))
      (α * β * δ * q * (q⁻¹) ^ (3 * n + k))
    have htri5 := norm_add_le
      (-α * β * γ * δ * (q⁻¹) ^ (2 * n)) (α * β * γ * q * (q⁻¹) ^ (3 * n + k))
    have ha1 : ‖-α * β * γ * δ * (q⁻¹) ^ (2 * n)‖ ≤ ‖α * β * γ * δ‖ := by
      have hn : ‖-α * β * γ * δ‖ = ‖α * β * γ * δ‖ := by
        rw [show -α * β * γ * δ = -(α * β * γ * δ) by ring, norm_neg]
      rw [norm_mul, hn]
      exact mul_le_of_le_one_right (norm_nonneg _) (hpow_le _)
    have ha2 : ‖α * β * γ * q * (q⁻¹) ^ (3 * n + k)‖ ≤ ‖α * β * γ * q‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hpow_le _)
    have ha3 : ‖α * β * δ * q * (q⁻¹) ^ (3 * n + k)‖ ≤ ‖α * β * δ * q‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hpow_le _)
    have ha4 : ‖α * γ * δ * q * (q⁻¹) ^ (2 * n + k)‖ ≤ ‖α * γ * δ * q‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hpow_le _)
    have ha5 : ‖β * γ * δ * q * (q⁻¹) ^ (2 * n + k)‖ ≤ ‖β * γ * δ * q‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hpow_le _)
    dsimp only [Cnum]
    linarith
  have hden_ge : Cden ≤
      ‖(α * β * (q⁻¹) ^ (2 * n) - γ * δ) * (α * β * q * (q⁻¹) ^ (2 * n) - γ * δ)‖ := by
    have hd1 : ‖γ * δ‖ - ‖α * β‖ ≤ ‖α * β * (q⁻¹) ^ (2 * n) - γ * δ‖ := by
      have ht := norm_sub_norm_le (γ * δ) (α * β * (q⁻¹) ^ (2 * n))
      rw [norm_sub_rev, norm_mul (α * β)] at ht
      have hmul : ‖α * β‖ * ‖(q⁻¹) ^ (2 * n)‖ ≤ ‖α * β‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (hpow_le _)
      linarith
    have hd2 : ‖γ * δ‖ - ‖α * β * q‖ ≤ ‖α * β * q * (q⁻¹) ^ (2 * n) - γ * δ‖ := by
      have ht := norm_sub_norm_le (γ * δ) (α * β * q * (q⁻¹) ^ (2 * n))
      rw [norm_sub_rev, norm_mul (α * β * q)] at ht
      have hmul : ‖α * β * q‖ * ‖(q⁻¹) ^ (2 * n)‖ ≤ ‖α * β * q‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (hpow_le _)
      linarith
    rw [norm_mul]
    exact mul_le_mul hd1 hd2 hgd_pos.le (norm_nonneg _)
  exact div_le_div₀ hCnum_nn hnum_le hCden_pos hden_ge

private lemma quarterFbar_col_summable_and_tendsto {𝕜 : Type*} [NormedField 𝕜]
    {α β γ δ q : 𝕜} (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) (k : ℕ) :
    Summable (fun n : ℕ ↦ ‖quarterFbar α β γ δ q n k‖) ∧
      Tendsto (fun N : ℕ ↦ quarterFbar α β γ δ q N k) atTop (𝓝 0) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hqi : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  obtain ⟨hγ0, hδ0, _⟩ := norm_div_lt_one_of_norm_mul_lt habcd
  let C : ℕ → 𝕜 := fun n ↦
    (1 - (γ / α) * q ^ n) * (1 - (γ / β) * q ^ n) *
      (1 - (δ / α) * q ^ n) * (1 - (δ / β) * q ^ n) /
      ((1 - γ * q ^ (n + k)) * (1 - δ * q ^ (n + k)) *
        (1 - (γ * δ / (α * β * q)) * q ^ (2 * n)) *
        (1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1)))
  have hC_zero : Tendsto C atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ ↦ (q⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqi
    have hp2 : Tendsto (fun n : ℕ ↦ (q⁻¹) ^ (2 * n)) atTop (𝓝 0) :=
      hp.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
    have hrew : ∀ᶠ n : ℕ in atTop,
        C n = (q⁻¹) ^ (2 * n) *
          ((((q⁻¹) ^ n - γ / α) * ((q⁻¹) ^ n - γ / β) *
            ((q⁻¹) ^ n - δ / α) * ((q⁻¹) ^ n - δ / β)) /
            (((q⁻¹) ^ n - γ * q ^ k) * ((q⁻¹) ^ n - δ * q ^ k) *
              ((q⁻¹) ^ (2 * n) - γ * δ / (α * β * q)) *
              ((q⁻¹) ^ (2 * n) - γ * δ / (α * β)))) := by
      refine Eventually.of_forall fun n ↦ ?_
      have hfac : ∀ (x : 𝕜) (m : ℕ), 1 - x * q ^ m = q ^ m * ((q⁻¹) ^ m - x) := fun x m ↦ by
        rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_comm x]
      have hqn_ne : q ^ n ≠ 0 := pow_ne_zero n hq0
      have hq2n : q ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) hq0
      have hq_nk : 1 - γ * q ^ (n + k) = q ^ n * ((q⁻¹) ^ n - γ * q ^ k) := by
        calc
          1 - γ * q ^ (n + k) = q ^ n * (q⁻¹) ^ n - γ * (q ^ n * q ^ k) := by
            rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow, pow_add]
          _ = q ^ n * ((q⁻¹) ^ n - γ * q ^ k) := by ring
      have hq_dnk : 1 - δ * q ^ (n + k) = q ^ n * ((q⁻¹) ^ n - δ * q ^ k) := by
        calc
          1 - δ * q ^ (n + k) = q ^ n * (q⁻¹) ^ n - δ * (q ^ n * q ^ k) := by
            rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow, pow_add]
          _ = q ^ n * ((q⁻¹) ^ n - δ * q ^ k) := by ring
      have hq_2n1 : 1 - (γ * δ / (α * β * q)) * q ^ (2 * n + 1) =
          q ^ (2 * n) * ((q⁻¹) ^ (2 * n) - γ * δ / (α * β)) := by
        have hm : (γ * δ / (α * β * q)) * q ^ (2 * n + 1) = (γ * δ / (α * β)) * q ^ (2 * n) := by
          rw [pow_succ']; field_simp [hα, hβ, hq0]
        rw [hm, hfac]
      dsimp only [C]
      rw [hfac (γ / α) n, hfac (γ / β) n, hfac (δ / α) n, hfac (δ / β) n,
        hq_nk, hq_dnk, hfac (γ * δ / (α * β * q)) (2 * n), hq_2n1]
      have hq4n : q ^ n * q ^ n * q ^ n * q ^ n = (q ^ (2 * n)) ^ 2 := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_mul]; congr 1; omega
      have hq2n_eq : q ^ n * q ^ n = q ^ (2 * n) := by
        rw [← pow_add]; congr 1; omega
      have hinv2n : (q⁻¹) ^ (2 * n) = (q ^ (2 * n))⁻¹ := inv_pow q (2 * n)
      calc
        q ^ n * ((q⁻¹) ^ n - γ / α) * (q ^ n * ((q⁻¹) ^ n - γ / β)) *
              (q ^ n * ((q⁻¹) ^ n - δ / α)) * (q ^ n * ((q⁻¹) ^ n - δ / β)) /
            (q ^ n * ((q⁻¹) ^ n - γ * q ^ k) * (q ^ n * ((q⁻¹) ^ n - δ * q ^ k)) *
              (q ^ (2 * n) * ((q⁻¹) ^ (2 * n) - γ * δ / (α * β * q))) *
              (q ^ (2 * n) * ((q⁻¹) ^ (2 * n) - γ * δ / (α * β))))
            = ((q ^ (2 * n)) ^ 2 *
                (((q⁻¹) ^ n - γ / α) * ((q⁻¹) ^ n - γ / β) *
                  ((q⁻¹) ^ n - δ / α) * ((q⁻¹) ^ n - δ / β))) /
                ((q ^ (2 * n)) ^ 2 * (q ^ (2 * n) *
                  (((q⁻¹) ^ n - γ * q ^ k) * ((q⁻¹) ^ n - δ * q ^ k) *
                    ((q⁻¹) ^ (2 * n) - γ * δ / (α * β * q)) *
                    ((q⁻¹) ^ (2 * n) - γ * δ / (α * β))))) := by
              rw [← hq4n, ← hq2n_eq]; ring
        _ = (q ^ (2 * n))⁻¹ *
              ((((q⁻¹) ^ n - γ / α) * ((q⁻¹) ^ n - γ / β) *
                ((q⁻¹) ^ n - δ / α) * ((q⁻¹) ^ n - δ / β)) /
                (((q⁻¹) ^ n - γ * q ^ k) * ((q⁻¹) ^ n - δ * q ^ k) *
                  ((q⁻¹) ^ (2 * n) - γ * δ / (α * β * q)) *
                  ((q⁻¹) ^ (2 * n) - γ * δ / (α * β)))) := by
            rw [mul_div_mul_left _ _ (pow_ne_zero 2 hq2n)]
            generalize ((q⁻¹) ^ n - γ / α) * ((q⁻¹) ^ n - γ / β) *
              ((q⁻¹) ^ n - δ / α) * ((q⁻¹) ^ n - δ / β) = A
            generalize ((q⁻¹) ^ n - γ * q ^ k) * ((q⁻¹) ^ n - δ * q ^ k) *
              ((q⁻¹) ^ (2 * n) - γ * δ / (α * β * q)) *
              ((q⁻¹) ^ (2 * n) - γ * δ / (α * β)) = D
            rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv A D]; ring
        _ = _ := by rw [hinv2n]
    have hnum : Tendsto (fun n : ℕ ↦
        ((q⁻¹) ^ n - γ / α) * ((q⁻¹) ^ n - γ / β) *
          ((q⁻¹) ^ n - δ / α) * ((q⁻¹) ^ n - δ / β)) atTop
        (𝓝 ((0 - γ / α) * (0 - γ / β) * (0 - δ / α) * (0 - δ / β))) :=
      (((hp.sub tendsto_const_nhds).mul (hp.sub tendsto_const_nhds)).mul
        (hp.sub tendsto_const_nhds)).mul (hp.sub tendsto_const_nhds)
    have hden_ne : ((0 - γ * q ^ k) * (0 - δ * q ^ k) *
        (0 - γ * δ / (α * β * q)) * (0 - γ * δ / (α * β))) ≠ 0 := by
      simp only [zero_sub]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hγ0
        (pow_ne_zero k hq0)))
        (neg_ne_zero.mpr (mul_ne_zero hδ0 (pow_ne_zero k hq0))))
        (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hγ0 hδ0)
          (mul_ne_zero (mul_ne_zero hα hβ) hq0))))
        (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hγ0 hδ0) (mul_ne_zero hα hβ)))
    have hden : Tendsto (fun n : ℕ ↦
        ((q⁻¹) ^ n - γ * q ^ k) * ((q⁻¹) ^ n - δ * q ^ k) *
          ((q⁻¹) ^ (2 * n) - γ * δ / (α * β * q)) *
          ((q⁻¹) ^ (2 * n) - γ * δ / (α * β))) atTop
        (𝓝 ((0 - γ * q ^ k) * (0 - δ * q ^ k) *
          (0 - γ * δ / (α * β * q)) * (0 - γ * δ / (α * β)))) :=
      (((hp.sub tendsto_const_nhds).mul (hp.sub tendsto_const_nhds)).mul
        (hp2.sub tendsto_const_nhds)).mul (hp2.sub tendsto_const_nhds)
    have hlim := hp2.mul (hnum.div hden hden_ne)
    rw [zero_mul] at hlim
    exact hlim.congr' (hrew.mono fun _ h ↦ h.symm)
  have hf : ∀ᶠ n : ℕ in atTop,
      quarterFbar α β γ δ q (n + 1) k = C n * quarterFbar α β γ δ q n k :=
    Eventually.of_forall fun n ↦ quarterFbar_succ hγ hδ n k
  exact ⟨summable_norm_of_tendsto_factor_lt_one (by norm_num) hC_zero hf,
    tendsto_zero_of_tendsto_factor_lt_one (by norm_num) hC_zero hf⟩

/-- **Theorem 1 (Campbell, `arXiv:2602.14314v1`) — general normed-field algebraic form**:
for any complete normed field `𝕜`, any `q, α, β, γ, δ : 𝕜` with `1 < ‖q‖`,
`‖α * β * q‖ < ‖γ * δ‖`, `α ≠ 0`, `β ≠ 0`, and non-pole denominators `1 - γ q^m ≠ 0`,
`1 - δ q^m ≠ 0`, the series `(α β - γ δ)(α β q - γ δ) ₃ϕ₂(α, β, q; γ, δ | q; q)` equals the
accelerated `+1/4` `q`-series. -/
theorem theoremquarter_alg {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α β γ δ q : 𝕜} (hq : 1 < ‖q‖) (habcd : ‖α * β * q‖ < ‖γ * δ‖)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : ∀ m : ℕ, 1 - γ * q ^ m ≠ 0) (hδ : ∀ m : ℕ, 1 - δ * q ^ m ≠ 0) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (γ / α) q n * TauCeti.qPochhammer (γ / β) q n *
          TauCeti.qPochhammer (δ / α) q n * TauCeti.qPochhammer (δ / β) q n /
          (TauCeti.qPochhammer γ q n * TauCeti.qPochhammer δ q n *
            TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
            TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n)) *
        quarterPolyAlg α β γ δ q n)
      ((α * β - γ * δ) * (α * β * q - γ * δ) * QCalculus.phi32 α β q γ δ q q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  obtain ⟨k₀, ρ, hρ0, hρ1, hbound⟩ :=
    exists_uniform_qPochhammer_step_bound hq habcd (r₁ := 0) (r₂ := 0) (s₁ := 1) (s₂ := 1)
      (by omega)
  obtain ⟨M, hM0, hR_le⟩ := norm_quarterRbar_le hq habcd hα hβ
  have hF_col : ∀ k : ℕ, Summable (fun n : ℕ ↦ ‖quarterFbar α β γ δ q n k‖) ∧
      Tendsto (fun N : ℕ ↦ quarterFbar α β γ δ q N k) atTop (𝓝 0) := fun k ↦
    quarterFbar_col_summable_and_tendsto hq habcd hα hβ hγ hδ k
  have hwz := hasSum_wz_of_uniform_cert_and_ratio
    (isWZPair_quarterFbar hq habcd hα hβ hγ hδ)
    (fun k ↦ (hF_col k).2) hM0
    (fun n k ↦ by
      dsimp only [quarterGbar]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hR_le n k) (norm_nonneg _))
    (fun k _ ↦ (hF_col k).1) hρ0 hρ1
    (fun n k hk ↦ by
      obtain ⟨_, _, hstep⟩ := hbound n k hk
      simp only [zero_mul, one_mul, zero_add] at hstep
      rw [quarterFbar_k_succ hq habcd hα hβ hγ hδ n k, norm_mul]
      exact mul_le_mul_of_nonneg_right hstep (norm_nonneg _))
  obtain ⟨_, hG0_norm, hsum_wz⟩ := hwz
  have hF0_eq : ∀ k : ℕ, quarterFbar α β γ δ q 0 k =
      (TauCeti.qPochhammer α q k * TauCeti.qPochhammer β q k /
        (TauCeti.qPochhammer γ q k * TauCeti.qPochhammer δ q k)) * q ^ k := fun k ↦ by
    simp only [quarterFbar, pow_zero, mul_zero, mul_one, TauCeti.qPochhammer_zero, div_one]; ring
  have hphi : (∑' k : ℕ, quarterFbar α β γ δ q 0 k) = QCalculus.phi32 α β q γ δ q q := by
    rw [phi32_self_eq_tsum α β γ δ hq]
    exact tsum_congr hF0_eq
  have hG0_eq : ∀ n : ℕ,
      q ^ n *
          (TauCeti.qPochhammer (γ / α) q n * TauCeti.qPochhammer (γ / β) q n *
            TauCeti.qPochhammer (δ / α) q n * TauCeti.qPochhammer (δ / β) q n /
            (TauCeti.qPochhammer γ q n * TauCeti.qPochhammer δ q n *
              TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
              TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n)) *
          quarterPolyAlg α β γ δ q n =
      ((α * β - γ * δ) * (α * β * q - γ * δ)) * quarterGbar α β γ δ q n 0 := fun n ↦ by
    obtain ⟨_, _, hg_n, hd_n, h2n, hsub1, hsub2⟩ :=
      quarter_denom_ne_zero hq habcd hα hβ hγ hδ n 0
    have hshift := qPochhammer_two_mul_shift_quarter (γ := γ) (δ := δ) hα hβ hq0 n
    have hden_q2 : TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
        TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n ≠ 0 := by
      have h1 : TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n ≠ 0 := by
        have hb := qPochhammer_div_ab_mul_pow_ne_zero hq habcd 1 2 n
        rw [pow_one, div_mul_eq_mul_div] at hb; exact hb
      have h2 : TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n ≠ 0 := by
        have hb := qPochhammer_div_ab_mul_pow_ne_zero hq habcd 2 2 n
        rw [div_mul_eq_mul_div] at hb; exact hb
      exact mul_ne_zero h1 h2
    have hpref_ne : (α * β - γ * δ) * (α * β * q - γ * δ) ≠ 0 := by
      rw [mul_ne_zero_iff]
      obtain ⟨_, _, _, _, _, hs1, hs2⟩ := quarter_denom_ne_zero hq habcd hα hβ hγ hδ 0 0
      simp only [mul_zero, pow_zero, mul_one] at hs1 hs2
      exact ⟨hs1, hs2⟩
    have hpoly : -α * β * γ * δ * q ^ (0 + n) + α * β * γ * q + α * β * δ * q -
        α * γ * δ * q ^ (n + 1) - β * γ * δ * q ^ (n + 1) + γ ^ 2 * δ ^ 2 * q ^ (3 * n + 0) =
        quarterPolyAlg α β γ δ q n := by
      dsimp only [quarterPolyAlg]
      simp only [zero_add, add_zero]
      ring
    dsimp only [quarterGbar, quarterRbar, quarterFbar]
    simp only [pow_zero, mul_one, one_mul, TauCeti.qPochhammer_zero, div_one, hpoly]
    symm
    calc
      (α * β - γ * δ) * (α * β * q - γ * δ) *
          (q ^ n * quarterPolyAlg α β γ δ q n /
            ((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n))) *
            (TauCeti.qPochhammer (γ / α) q n * TauCeti.qPochhammer (γ / β) q n *
              TauCeti.qPochhammer (δ / α) q n * TauCeti.qPochhammer (δ / β) q n /
              (TauCeti.qPochhammer γ q n * TauCeti.qPochhammer δ q n *
                TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n))))
          = ((α * β - γ * δ) * (α * β * q - γ * δ)) * q ^ n *
              (TauCeti.qPochhammer (γ / α) q n * TauCeti.qPochhammer (γ / β) q n *
                TauCeti.qPochhammer (δ / α) q n * TauCeti.qPochhammer (δ / β) q n) *
              quarterPolyAlg α β γ δ q n /
              (TauCeti.qPochhammer γ q n * TauCeti.qPochhammer δ q n *
                (TauCeti.qPochhammer (γ * δ / (α * β * q)) q (2 * n) *
                  ((α * β - γ * δ * q ^ (2 * n)) * (α * β * q - γ * δ * q ^ (2 * n))))) := by
            field_simp [hg_n, hd_n, h2n, hsub1, hsub2]
      _ = ((α * β - γ * δ) * (α * β * q - γ * δ)) * q ^ n *
            (TauCeti.qPochhammer (γ / α) q n * TauCeti.qPochhammer (γ / β) q n *
              TauCeti.qPochhammer (δ / α) q n * TauCeti.qPochhammer (δ / β) q n) *
            quarterPolyAlg α β γ δ q n /
            (TauCeti.qPochhammer γ q n * TauCeti.qPochhammer δ q n *
              ((α * β - γ * δ) * (α * β * q - γ * δ) *
                (TauCeti.qPochhammer (γ * δ * q / (α * β)) (q ^ 2) n *
                  TauCeti.qPochhammer (γ * δ * q ^ 2 / (α * β)) (q ^ 2) n))) := by
            rw [hshift]
      _ = _ := by
            have hp1 := left_ne_zero_of_mul hpref_ne
            have hp2 := right_ne_zero_of_mul hpref_ne
            have hd1 := left_ne_zero_of_mul hden_q2
            have hd2 := right_ne_zero_of_mul hden_q2
            field_simp [hg_n, hd_n, hd1, hd2, hp1, hp2]
  have hsum_G0 : HasSum (fun n : ℕ ↦ quarterGbar α β γ δ q n 0)
      (QCalculus.phi32 α β q γ δ q q) := by
    rw [← hphi, hsum_wz.tsum_eq]
    exact hG0_norm.of_norm.hasSum
  exact (hsum_G0.mul_left ((α * β - γ * δ) * (α * β * q - γ * δ))).congr_fun hG0_eq

/-- **Theorem 1 (real-parameter real-base specialization, Campbell `arXiv:2602.14314v1`)**:
for `1 < q : ℝ` and real parameters `a, b, c, d : ℝ` satisfying `|q^(a + b + 1) / q^(c + d)| < 1`
and `∀ m : ℕ, c + m ≠ 0 ∧ d + m ≠ 0`, `theoremquarter_alg` specializes directly to `q^a, q^b,
q^c, q^d`. -/
theorem theoremquarter {a b c d q : ℝ} (hq : 1 < q)
    (hconv : |q ^ (a + b + 1) / q ^ (c + d)| < 1)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ (-a + c)) q n * TauCeti.qPochhammer (q ^ (-b + c)) q n *
          TauCeti.qPochhammer (q ^ (-a + d)) q n * TauCeti.qPochhammer (q ^ (-b + d)) q n /
          (TauCeti.qPochhammer (q ^ c) q n * TauCeti.qPochhammer (q ^ d) q n *
            TauCeti.qPochhammer (q ^ (-a - b + c + d + 1)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (-a - b + c + d + 2)) (q ^ 2) n)) *
        quarterPolyAlg (q ^ a) (q ^ b) (q ^ c) (q ^ d) q n)
      ((q ^ (a + b) - q ^ (c + d)) * (q ^ (a + b + 1) - q ^ (c + d)) *
        QCalculus.phi32 (q ^ a) (q ^ b) q (q ^ c) (q ^ d) q q) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq_norm : 1 < ‖q‖ := by rwa [Real.norm_eq_abs, abs_of_pos hq_pos]
  obtain ⟨_, habcd⟩ := abs_rpow_mul_lt_of_div_lt_one hq hconv
  have hqa : q ^ a ≠ 0 := (Real.rpow_pos_of_pos hq_pos a).ne'
  have hqb : q ^ b ≠ 0 := (Real.rpow_pos_of_pos hq_pos b).ne'
  have rpow_ne_one_of_ne_zero : ∀ {x : ℝ}, x ≠ 0 → q ^ x ≠ 1 := fun {x} hx hp ↦ by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact (Real.rpow_lt_one_of_one_lt_of_neg hq hlt).ne hp
    · exact (Real.one_lt_rpow hq hgt).ne' hp
  have hqc : ∀ m : ℕ, 1 - q ^ c * q ^ m ≠ 0 := fun m hm ↦ by
    have hpow : q ^ (c + (m : ℝ)) = 1 := by
      rw [Real.rpow_add hq_pos, Real.rpow_natCast]
      linear_combination -hm
    exact rpow_ne_one_of_ne_zero (hc m) hpow
  have hqd : ∀ m : ℕ, 1 - q ^ d * q ^ m ≠ 0 := fun m hm ↦ by
    have hpow : q ^ (d + (m : ℝ)) = 1 := by
      rw [Real.rpow_add hq_pos, Real.rpow_natCast]
      linear_combination -hm
    exact rpow_ne_one_of_ne_zero (hd m) hpow
  have h := theoremquarter_alg hq_norm habcd hqa hqb hqc hqd
  have e1 : q ^ a * q ^ b = q ^ (a + b) := (Real.rpow_add hq_pos a b).symm
  have e2 : q ^ c * q ^ d = q ^ (c + d) := (Real.rpow_add hq_pos c d).symm
  have e3 : q ^ a * q ^ b * q = q ^ (a + b + 1) := by
    rw [e1, ← Real.rpow_add_one hq_pos.ne']
  have e4 : q ^ c / q ^ a = q ^ (-a + c) := by
    rw [← Real.rpow_sub hq_pos]; ring_nf
  have e5 : q ^ c / q ^ b = q ^ (-b + c) := by
    rw [← Real.rpow_sub hq_pos]; ring_nf
  have e6 : q ^ d / q ^ a = q ^ (-a + d) := by
    rw [← Real.rpow_sub hq_pos]; ring_nf
  have e7 : q ^ d / q ^ b = q ^ (-b + d) := by
    rw [← Real.rpow_sub hq_pos]; ring_nf
  have e8 : q ^ c * q ^ d * q / (q ^ a * q ^ b) = q ^ (-a - b + c + d + 1) := by
    rw [e1, e2, ← Real.rpow_add_one hq_pos.ne', ← Real.rpow_sub hq_pos]; ring_nf
  have e9 : q ^ c * q ^ d * q ^ 2 / (q ^ a * q ^ b) = q ^ (-a - b + c + d + 2) := by
    rw [e1, e2, ← Real.rpow_natCast q 2, ← Real.rpow_add hq_pos, ← Real.rpow_sub hq_pos]; ring_nf
  rw [e4, e5, e6, e7, e8, e9, e3, e1, e2] at h
  exact h

/-- **Theorem 1 (complex-base specialization, Campbell `arXiv:2602.14314v1`)**:
for `q : ℂ` with `1 < ‖q‖`, real parameters `a, b, c, d : ℝ` with `‖q ^ ((a + b + 1 : ℝ) : ℂ) /
q ^ ((c + d : ℝ) : ℂ)‖ < 1` and non-pole denominators `1 - q ^ (c : ℂ) * q ^ m ≠ 0`,
`1 - q ^ (d : ℂ) * q ^ m ≠ 0`. -/
theorem theoremquarter_complex {a b c d : ℝ} {q : ℂ} (hq : 1 < ‖q‖)
    (hconv : ‖q ^ ((a + b + 1 : ℝ) : ℂ) / q ^ ((c + d : ℝ) : ℂ)‖ < 1)
    (hc : ∀ m : ℕ, 1 - q ^ (c : ℂ) * q ^ m ≠ 0)
    (hd : ∀ m : ℕ, 1 - q ^ (d : ℂ) * q ^ m ≠ 0) :
    HasSum (fun n : ℕ ↦
      q ^ n *
        (TauCeti.qPochhammer (q ^ ((-a + c : ℝ) : ℂ)) q n *
          TauCeti.qPochhammer (q ^ ((-b + c : ℝ) : ℂ)) q n *
          TauCeti.qPochhammer (q ^ ((-a + d : ℝ) : ℂ)) q n *
          TauCeti.qPochhammer (q ^ ((-b + d : ℝ) : ℂ)) q n /
          (TauCeti.qPochhammer (q ^ (c : ℂ)) q n * TauCeti.qPochhammer (q ^ (d : ℂ)) q n *
            TauCeti.qPochhammer (q ^ ((-a - b + c + d + 1 : ℝ) : ℂ)) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ ((-a - b + c + d + 2 : ℝ) : ℂ)) (q ^ 2) n)) *
        quarterPolyAlg (q ^ (a : ℂ)) (q ^ (b : ℂ)) (q ^ (c : ℂ)) (q ^ (d : ℂ)) q n)
      ((q ^ ((a + b : ℝ) : ℂ) - q ^ ((c + d : ℝ) : ℂ)) *
        (q ^ ((a + b + 1 : ℝ) : ℂ) - q ^ ((c + d : ℝ) : ℂ)) *
        QCalculus.phi32 (q ^ (a : ℂ)) (q ^ (b : ℂ)) q (q ^ (c : ℂ)) (q ^ (d : ℂ)) q q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hconv' : ‖q ^ ((a : ℂ) + b + 1) / q ^ ((c : ℂ) + d)‖ < 1 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using hconv
  obtain ⟨_, habcd⟩ := norm_cpow_mul_lt_of_div_lt_one hq hconv'
  have h := theoremquarter_alg hq habcd (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)) hc hd
  have hadd : ∀ x y : ℝ, q ^ (x : ℂ) * q ^ (y : ℂ) = q ^ ((x + y : ℝ) : ℂ) := fun x y ↦ by
    rw [Complex.ofReal_add, Complex.cpow_add _ _ hq0]
  have hsub : ∀ x y : ℝ, q ^ (x : ℂ) / q ^ (y : ℂ) = q ^ ((-y + x : ℝ) : ℂ) := fun x y ↦ by
    rw [Complex.ofReal_add, Complex.ofReal_neg, add_comm, ← Complex.cpow_sub _ _ hq0]; rfl
  have e3 : q ^ (a : ℂ) * q ^ (b : ℂ) * q = q ^ ((a + b + 1 : ℝ) : ℂ) := by
    calc
      q ^ (a : ℂ) * q ^ (b : ℂ) * q = q ^ ((a + b : ℝ) : ℂ) * q ^ ((1 : ℝ) : ℂ) := by
        rw [hadd a b, Complex.ofReal_one, Complex.cpow_one]
      _ = q ^ ((a + b + 1 : ℝ) : ℂ) := hadd (a + b) 1
  have e8 : q ^ (c : ℂ) * q ^ (d : ℂ) * q / (q ^ (a : ℂ) * q ^ (b : ℂ)) =
      q ^ ((-a - b + c + d + 1 : ℝ) : ℂ) := by
    have hnum : q ^ (c : ℂ) * q ^ (d : ℂ) * q = q ^ ((c + d + 1 : ℝ) : ℂ) := by
      calc
        q ^ (c : ℂ) * q ^ (d : ℂ) * q = q ^ ((c + d : ℝ) : ℂ) * q ^ ((1 : ℝ) : ℂ) := by
          rw [hadd c d, Complex.ofReal_one, Complex.cpow_one]
        _ = q ^ ((c + d + 1 : ℝ) : ℂ) := hadd (c + d) 1
    rw [hnum, hadd a b, hsub]
    congr 2; ring
  have e9 : q ^ (c : ℂ) * q ^ (d : ℂ) * q ^ 2 / (q ^ (a : ℂ) * q ^ (b : ℂ)) =
      q ^ ((-a - b + c + d + 2 : ℝ) : ℂ) := by
    have hnum : q ^ (c : ℂ) * q ^ (d : ℂ) * q ^ 2 = q ^ ((c + d + 2 : ℝ) : ℂ) := by
      calc
        q ^ (c : ℂ) * q ^ (d : ℂ) * q ^ 2 = q ^ ((c + d : ℝ) : ℂ) * q ^ ((2 : ℝ) : ℂ) := by
          rw [hadd c d, show ((2 : ℝ) : ℂ) = 2 by norm_num, Complex.cpow_two]
        _ = q ^ ((c + d + 2 : ℝ) : ℂ) := hadd (c + d) 2
    rw [hnum, hadd a b, hsub]
    congr 2; ring
  rw [hsub c a, hsub c b, hsub d a, hsub d b, e8, e9, e3, hadd a b, hadd c d] at h
  exact h

end TheoremQuarterQ

end Papers.arxiv_2602_14314
