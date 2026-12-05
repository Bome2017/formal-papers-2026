module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho, "Counterexamples to a
   dimension-free variant of Erdős's diameter conjecture for separated distances",
   arXiv:2604.15305v2, https://arxiv.org/abs/2604.15305v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.ZetaValues

/-!
# One-Frequency Fourier Perturbation, Concavity, and Gap Monotonicity

This module formalizes Section 3 and the concavity threshold of Remark 10 (Section 5) from
Boon Suan Ho's note on `arXiv:2604.15305v2` (`erdos670_dcg_submission.tex`):

- **Perturbation parameters and folded weights** (`eps0`, `epsStar`, `pertCoeff`, `foldedWeight`,
  `foldedWeight_pos`): the sequence `c_1 = 1 - ε`, `c_j = 1 / j^2` (`j ≥ 3` odd), folded modulo
  odd `m = 2 N + 1` into weights `W_r > 0` (`1 ≤ r ≤ N`).
- **Closed-form Fourier profile (Proposition 5, `prop:explicit-distances`)** (`seriesF`, `profileH`,
  `profileHClosed`, `profileG`, `hasSum_seriesF`, `profileH_eq_closed`, `profileH_grid_eq_sum`):
  evaluation of `H(θ) = ∑_{odd j ≥ 1} c_j (1 - cos(j θ)) = π θ / 4 - ε (1 - cos θ)` on `[0, π]`
  via `hasSum_one_div_nat_pow_mul_cos` and `hasSum_zeta_two`, together with the discrete folding
  identity at `θ = 2π s / m`.
- **Strict monotonicity and strict concavity (Lemma 6, `lem:monotone-concave`)**
  (`profileG_strictMonoOn`, `profileG_strictConcaveOn`): strict monotonicity on `(0, π]` and
  strict concavity on `(0, π)` of `G(θ) = √(H(θ))` for every `0 < ε ≤ ε_*`, covering both the
  baseline choice `ε = 1/8` and the optimal threshold `ε_* = (π / 16)(π - √(π^2 - 4))`.
- **Gap monotonicity (Corollary 7, `cor:smallest-gap`)** (`profileG_grid_strictMono`,
  `profileG_grid_gap_strictAnti`, `profileG_grid_smallest_gap`): strict monotonicity and strictly
  decreasing forward differences of `d_s = G(2π s / m)`, showing that `d_N - d_{N-1}` is the
  minimum separation among `1 ≤ s < t ≤ N`.

## Source correspondence

- `erdos670_dcg_submission.tex` (`arXiv:2604.15305v2`):
  - Section 3 definitions (Equation (3), `eq:Wr`):
    `Papers.arxiv_2604_15305.eps0`, `Papers.arxiv_2604_15305.pertCoeff`,
    `Papers.arxiv_2604_15305.foldedWeight`, `Papers.arxiv_2604_15305.foldedWeight_pos`.
  - Proposition 5 (`prop:explicit-distances`, Equation (4) `eq:ds-grid`,
    Equation (5) `eq:H-explicit`):
    `Papers.arxiv_2604_15305.seriesF`, `Papers.arxiv_2604_15305.profileH`,
    `Papers.arxiv_2604_15305.profileHClosed`, `Papers.arxiv_2604_15305.profileG`,
    `Papers.arxiv_2604_15305.hasSum_seriesF`,
    `Papers.arxiv_2604_15305.profileH_eq_closed`,
    `Papers.arxiv_2604_15305.profileH_grid_eq_sum`.
  - Lemma 6 (`lem:monotone-concave`, Equation (6) `eq:G-second`):
    `Papers.arxiv_2604_15305.profileG_strictMonoOn`,
    `Papers.arxiv_2604_15305.profileG_strictConcaveOn`.
  - Corollary 7 (`cor:smallest-gap`):
    `Papers.arxiv_2604_15305.profileG_grid_strictMono`,
    `Papers.arxiv_2604_15305.profileG_grid_gap_strictAnti`,
    `Papers.arxiv_2604_15305.profileG_grid_smallest_gap`.
  - Remark 10 (Section 5):
    `Papers.arxiv_2604_15305.epsStar`, `Papers.arxiv_2604_15305.eps0_le_epsStar`,
    `Papers.arxiv_2604_15305.profileG_strictConcaveOn`.
-/

public section

namespace Papers.arxiv_2604_15305

open Real Filter Finset Set

/-! ### 1. Perturbation Parameter Bounds and Folded Weights -/

/-- Baseline perturbation parameter `ε = 1 / 8`. -/
@[expose] noncomputable def eps0 : ℝ := 1 / 8

/-- Definitional unfolding of `eps0`. -/
lemma eps0_def : eps0 = 1 / 8 := rfl

/-- Critical one-frequency concavity threshold `ε_* = (π / 16) * (π - √(π^2 - 4))`. -/
@[expose] noncomputable def epsStar : ℝ :=
  Real.pi / 16 * (Real.pi - Real.sqrt (Real.pi ^ 2 - 4))

/-- Definitional unfolding of `epsStar`. -/
lemma epsStar_def :
    epsStar = Real.pi / 16 * (Real.pi - Real.sqrt (Real.pi ^ 2 - 4)) := rfl

lemma eps0_pos : 0 < eps0 := by rw [eps0_def]; norm_num

lemma epsStar_pos : 0 < epsStar := by
  rw [epsStar_def]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsq : Real.sqrt (Real.pi ^ 2 - 4) < Real.pi := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  have hsub : 0 < Real.pi - Real.sqrt (Real.pi ^ 2 - 4) := sub_pos.mpr hsq
  positivity

lemma eps0_le_epsStar : eps0 ≤ epsStar := by
  rw [eps0_def, epsStar_def]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi0 : 0 < Real.pi := by positivity
  have hbound : Real.sqrt (Real.pi ^ 2 - 4) ≤ Real.pi - 2 / Real.pi := by
    rw [Real.sqrt_le_iff]
    refine ⟨?_, ?_⟩
    · have h1 : 2 / Real.pi < Real.pi := by
        rw [div_lt_iff₀ hpi0]
        nlinarith
      linarith
    · have hsq : (Real.pi - 2 / Real.pi) ^ 2 = Real.pi ^ 2 - 4 + (2 / Real.pi) ^ 2 := by
        field_simp
        ring
      rw [hsq]
      nlinarith [sq_nonneg (2 / Real.pi)]
  have hmul : 2 ≤ Real.pi * (Real.pi - Real.sqrt (Real.pi ^ 2 - 4)) := by
    have h1 : Real.pi * (Real.pi - (Real.pi - 2 / Real.pi)) = 2 := by
      field_simp
      ring
    have h2 : Real.pi * (Real.pi - (Real.pi - 2 / Real.pi)) ≤
        Real.pi * (Real.pi - Real.sqrt (Real.pi ^ 2 - 4)) := by
      nlinarith
    linarith
  linarith

lemma epsStar_lt_pi_div_four : epsStar < Real.pi / 4 := by
  rw [epsStar_def]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsqrt_nonneg : 0 ≤ Real.sqrt (Real.pi ^ 2 - 4) := Real.sqrt_nonneg _
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  nlinarith

private lemma eps_quad_nonneg {ε : ℝ} (hε : ε ≤ epsStar) :
    0 ≤ 4 * ε ^ 2 - Real.pi ^ 2 / 2 * ε + Real.pi ^ 2 / 16 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  let s : ℝ := Real.sqrt (Real.pi ^ 2 - 4)
  have hs2 : s ^ 2 = Real.pi ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  let epsStar2 : ℝ := Real.pi / 16 * (Real.pi + s)
  have hlt : epsStar < epsStar2 := by
    rw [epsStar_def]
    have hspos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
    have hpi0 : 0 < Real.pi := by positivity
    dsimp [epsStar2]
    nlinarith
  have h1 : ε - epsStar ≤ 0 := sub_nonpos.mpr hε
  have h2 : ε - epsStar2 ≤ 0 := sub_nonpos.mpr (hε.trans hlt.le)
  have hprod : 0 ≤ 4 * (ε - epsStar) * (ε - epsStar2) :=
    mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h1) h2
  have hfac : 4 * (ε - epsStar) * (ε - epsStar2) =
      4 * ε ^ 2 - Real.pi ^ 2 / 2 * ε + Real.pi ^ 2 / 16 := by
    rw [epsStar_def]
    dsimp [epsStar2]
    calc
      4 * (ε - Real.pi / 16 * (Real.pi - s)) * (ε - Real.pi / 16 * (Real.pi + s))
          = 4 * ε ^ 2 - Real.pi ^ 2 / 2 * ε + Real.pi ^ 2 / 64 * (Real.pi ^ 2 - s ^ 2) := by
            ring
      _ = 4 * ε ^ 2 - Real.pi ^ 2 / 2 * ε + Real.pi ^ 2 / 64 * 4 := by
            rw [hs2]; ring
      _ = 4 * ε ^ 2 - Real.pi ^ 2 / 2 * ε + Real.pi ^ 2 / 16 := by ring
  linarith

/-- Fourier coefficients `c_j`: `c_1 = 1 - ε`, `c_j = 1 / j^2` for odd `j ≥ 3`, and `0` for
even `j`. -/
@[expose] noncomputable def pertCoeff (ε : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then 1 - ε else if Odd j then 1 / (j : ℝ) ^ 2 else 0

lemma pertCoeff_def (ε : ℝ) (j : ℕ) :
    pertCoeff ε j = if j = 1 then 1 - ε else if Odd j then 1 / (j : ℝ) ^ 2 else 0 := rfl

@[simp, grind =]
lemma pertCoeff_one (ε : ℝ) : pertCoeff ε 1 = 1 - ε := by simp [pertCoeff_def]

lemma pertCoeff_odd_of_ne_one (ε : ℝ) {j : ℕ} (hj : Odd j) (hj1 : j ≠ 1) :
    pertCoeff ε j = 1 / (j : ℝ) ^ 2 := by
  simp [pertCoeff_def, hj, hj1]

lemma pertCoeff_even (ε : ℝ) {j : ℕ} (hj : Even j) : pertCoeff ε j = 0 := by
  have hj1 : j ≠ 1 := fun h ↦ by subst h; exact Nat.not_even_one hj
  simp [pertCoeff_def, hj1, Nat.not_odd_iff_even.mpr hj]

lemma pertCoeff_nonneg {ε : ℝ} (hε : ε ≤ 1) (j : ℕ) : 0 ≤ pertCoeff ε j := by
  rw [pertCoeff_def]
  split_ifs <;> linarith [one_div_nonneg.mpr (sq_nonneg (j : ℝ))]

lemma pertCoeff_pos {ε : ℝ} (hε : ε < 1) {j : ℕ} (hj : Odd j) : 0 < pertCoeff ε j := by
  rw [pertCoeff_def]
  split_ifs with h1
  · linarith
  · have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Odd.pos hj)
    positivity

lemma summable_pertCoeff (ε : ℝ) : Summable (pertCoeff ε) := by
  have hbase : Summable (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ) ^ 2) := hasSum_zeta_two.summable
  have hsub : Summable (fun j : ℕ ↦ if Odd j then (1 : ℝ) / (j : ℝ) ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
      (fun j ↦ by split_ifs <;> [exact le_rfl; positivity]) hbase
  have heq : pertCoeff ε = Function.update (fun j : ℕ ↦ if Odd j then 1 / (j : ℝ) ^ 2 else 0)
      1 (1 - ε) := by
    ext j
    rcases eq_or_ne j 1 with rfl | hne
    · simp [pertCoeff_def]
    · simp [pertCoeff_def, Function.update, hne]
  rw [heq]
  exact hsub.update 1 (1 - ε)

/-- Folded weights `W_r = ∑_{odd j ≥ 1, j ≡ ±r (mod m)} c_j` for `r ∈ {1, ..., N}`. -/
@[expose] noncomputable def foldedWeight (ε : ℝ) (m r : ℕ) : ℝ :=
  ∑' j : ℕ, if Odd j ∧ ((j : ZMod m) = (r : ZMod m) ∨ (j : ZMod m) = -(r : ZMod m)) then
    pertCoeff ε j else 0

lemma foldedWeight_def (ε : ℝ) (m r : ℕ) :
    foldedWeight ε m r =
      ∑' j : ℕ, if Odd j ∧ ((j : ZMod m) = (r : ZMod m) ∨ (j : ZMod m) = -(r : ZMod m)) then
        pertCoeff ε j else 0 := rfl

lemma foldedWeight_nonneg {ε : ℝ} (hε : ε ≤ 1) (m r : ℕ) : 0 ≤ foldedWeight ε m r := by
  rw [foldedWeight_def]
  refine tsum_nonneg fun j ↦ ?_
  split_ifs
  · exact pertCoeff_nonneg hε j
  · exact le_rfl

/-- Positivity of `W_r` for odd `m` and `1 ≤ r ≤ (m - 1) / 2` when `ε < 1`. -/
theorem foldedWeight_pos {ε : ℝ} (hε : ε < 1) {m r : ℕ} (hm : Odd m)
    (hr1 : 1 ≤ r) (hr2 : r ≤ (m - 1) / 2) : 0 < foldedWeight ε m r := by
  rw [foldedWeight_def]
  have hsum : Summable (fun j : ℕ ↦
      if Odd j ∧ ((j : ZMod m) = (r : ZMod m) ∨ (j : ZMod m) = -(r : ZMod m)) then
        pertCoeff ε j else 0) := by
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (summable_pertCoeff ε)
    · split_ifs
      · exact pertCoeff_nonneg hε.le j
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact pertCoeff_nonneg hε.le j
  have hterm_nonneg : ∀ j : ℕ, 0 ≤
      if Odd j ∧ ((j : ZMod m) = (r : ZMod m) ∨ (j : ZMod m) = -(r : ZMod m)) then
        pertCoeff ε j else 0 := by
    intro j
    split_ifs
    · exact pertCoeff_nonneg hε.le j
    · exact le_rfl
  rcases Nat.even_or_odd r with hr_even | hr_odd
  · have hm_gt : r < m := by omega
    have hj_odd : Odd (m - r) := by
      rcases hm with ⟨k, rfl⟩
      rcases hr_even with ⟨t, rfl⟩
      exact ⟨k - t, by omega⟩
    have hj_mod : ((m - r : ℕ) : ZMod m) = -(r : ZMod m) := by
      rw [Nat.cast_sub hm_gt.le, ZMod.natCast_self, zero_sub]
    refine hsum.tsum_pos hterm_nonneg (m - r) ?_
    simp only [hj_odd, hj_mod, or_true, and_self, ↓reduceIte]
    exact pertCoeff_pos hε hj_odd
  · refine hsum.tsum_pos hterm_nonneg r ?_
    simp only [hr_odd, true_or, and_self, ↓reduceIte]
    exact pertCoeff_pos hε hr_odd

/-! ### 2. Closed-Form Fourier Series Evaluation (Proposition 5, `prop:explicit-distances`) -/

/-- Auxiliary Fourier cosine series `F(θ) = ∑_{k ≥ 1} (1 - cos(k θ)) / k^2`. -/
@[expose] noncomputable def seriesF (θ : ℝ) : ℝ :=
  ∑' k : ℕ, (1 - Real.cos ((k : ℝ) * θ)) / (k : ℝ) ^ 2

lemma seriesF_def (θ : ℝ) :
    seriesF θ = ∑' k : ℕ, (1 - Real.cos ((k : ℝ) * θ)) / (k : ℝ) ^ 2 := rfl

/-- Exact evaluation `F(θ) = π θ / 2 - θ^2 / 4` for `θ ∈ [0, 2π]`. -/
theorem hasSum_seriesF {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2pi : θ ≤ 2 * Real.pi) :
    HasSum (fun k : ℕ ↦ (1 - Real.cos ((k : ℝ) * θ)) / (k : ℝ) ^ 2)
      (Real.pi * θ / 2 - θ ^ 2 / 4) := by
  have hx : θ / (2 * Real.pi) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hθ0 (by positivity), div_le_one_of_le₀ hθ2pi (by positivity)⟩
  have h1 := hasSum_zeta_two
  have h2 := hasSum_one_div_nat_pow_mul_cos one_ne_zero hx
  have hsub := h1.sub h2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  convert hsub using 1
  · ext k
    by_cases hk : k = 0
    · subst hk; simp
    · have harg : 2 * Real.pi * (k : ℝ) * (θ / (2 * Real.pi)) = (k : ℝ) * θ := by
        field_simp
      rw [mul_one, harg]
      ring
  · have hbern : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval
        (θ / (2 * Real.pi)) =
        (θ / (2 * Real.pi)) ^ 2 - θ / (2 * Real.pi) + 6⁻¹ := by
      simp [Polynomial.bernoulli_def, Finset.sum_range_succ]
      ring
    rw [hbern]
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.factorial_two, Nat.cast_ofNat]
    field_simp
    ring

lemma seriesF_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2pi : θ ≤ 2 * Real.pi) :
    seriesF θ = Real.pi * θ / 2 - θ ^ 2 / 4 :=
  (hasSum_seriesF hθ0 hθ2pi).tsum_eq

/-- Continuous Fourier series `H(θ) = ∑_{odd j ≥ 1} c_j (1 - cos(j θ))`. -/
@[expose] noncomputable def profileH (ε θ : ℝ) : ℝ :=
  ∑' j : ℕ, pertCoeff ε j * (1 - Real.cos ((j : ℝ) * θ))

lemma profileH_def (ε θ : ℝ) :
    profileH ε θ = ∑' j : ℕ, pertCoeff ε j * (1 - Real.cos ((j : ℝ) * θ)) := rfl

lemma summable_profileH_term (ε θ : ℝ) :
    Summable (fun j : ℕ ↦ pertCoeff ε j * (1 - Real.cos ((j : ℝ) * θ))) := by
  have hbound : Summable (fun j : ℕ ↦ 2 * |pertCoeff ε j|) :=
    (summable_pertCoeff ε).abs.mul_left 2
  refine Summable.of_norm_bounded hbound fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hcos : |1 - Real.cos ((j : ℝ) * θ)| ≤ 2 := by
    have := abs_cos_le_one ((j : ℝ) * θ)
    rw [abs_le] at this ⊢
    constructor <;> linarith
  calc
    |pertCoeff ε j| * |1 - Real.cos ((j : ℝ) * θ)|
        ≤ |pertCoeff ε j| * 2 := mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
    _ = 2 * |pertCoeff ε j| := mul_comm _ _

/-- Closed-form polynomial-trigonometric counterpart `HClosed(θ) = π θ / 4 - ε (1 - cos θ)`. -/
@[expose] noncomputable def profileHClosed (ε θ : ℝ) : ℝ :=
  Real.pi * θ / 4 - ε * (1 - Real.cos θ)

lemma profileHClosed_def (ε θ : ℝ) :
    profileHClosed ε θ = Real.pi * θ / 4 - ε * (1 - Real.cos θ) := rfl

/-- Square-root profile `G(θ) = √(H(θ))`. -/
@[expose] noncomputable def profileG (ε θ : ℝ) : ℝ :=
  Real.sqrt (profileH ε θ)

lemma profileG_def (ε θ : ℝ) : profileG ε θ = Real.sqrt (profileH ε θ) := rfl

private lemma hasSum_odd_base {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    HasSum (fun j : ℕ ↦ if Odd j then (1 - Real.cos ((j : ℝ) * θ)) / (j : ℝ) ^ 2 else 0)
      (Real.pi * θ / 4) := by
  have hθ2pi : θ ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have h2θ0 : 0 ≤ 2 * θ := by linarith
  have h2θ2pi : 2 * θ ≤ 2 * Real.pi := by linarith
  have hf := hasSum_seriesF hθ0 hθ2pi
  have hf2 := hasSum_seriesF h2θ0 h2θ2pi
  let f : ℕ → ℝ := fun k ↦ (1 - Real.cos ((k : ℝ) * θ)) / (k : ℝ) ^ 2
  have hfe : HasSum (fun k : ℕ ↦ f (2 * k))
      ((1 / 4 : ℝ) * (Real.pi * (2 * θ) / 2 - (2 * θ) ^ 2 / 4)) := by
    convert hf2.mul_left (1 / 4 : ℝ) using 1
    ext k
    dsimp only [f]
    push_cast
    have hmul : (2 * (k : ℝ)) * θ = (k : ℝ) * (2 * θ) := by ring
    rw [hmul]
    ring
  have hsumm_o : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hf.summable.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hsum_split := (hfe.summable.hasSum.even_add_odd hsumm_o.hasSum).tsum_eq
  have hfo_val : ∑' k : ℕ, f (2 * k + 1) = Real.pi * θ / 4 := by
    have h1 : ∑' k : ℕ, f k = Real.pi * θ / 2 - θ ^ 2 / 4 := hf.tsum_eq
    have h2 : ∑' k : ℕ, f (2 * k) = (1 / 4 : ℝ) * (Real.pi * (2 * θ) / 2 - (2 * θ) ^ 2 / 4) :=
      hfe.tsum_eq
    linarith
  have hfo : HasSum (fun k : ℕ ↦ f (2 * k + 1)) (Real.pi * θ / 4) :=
    hfo_val ▸ hsumm_o.hasSum
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun k₁ k₂ h ↦ by
    dsimp only at h
    omega
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro j hj
    rw [Set.mem_range] at hj
    rcases Nat.even_or_odd j with hev | ⟨k, rfl⟩
    · simp [Nat.not_odd_iff_even.mpr hev]
    · exact (hj ⟨k, rfl⟩).elim
  · convert hfo using 1
    ext k
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    simp [f, hodd]

/-- Explicit closed form for `H`: for all `ε` and `θ ∈ [0, π]`,
`H(θ) = π θ / 4 - ε (1 - cos θ)`. -/
theorem profileH_eq_closed (ε : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    profileH ε θ = profileHClosed ε θ := by
  rw [profileH_def, profileHClosed_def]
  have h1 := hasSum_odd_base hθ0 hθpi
  have h2 : HasSum (fun j : ℕ ↦ if j = 1 then -ε * (1 - Real.cos θ) else 0)
      (-ε * (1 - Real.cos θ)) :=
    hasSum_ite_eq 1 _
  have hadd := h1.add h2
  convert hadd.tsum_eq using 1
  · congr 1
    ext j
    rcases eq_or_ne j 1 with rfl | hj1
    · simp [pertCoeff_def]; ring
    · simp only [pertCoeff_def, hj1, ↓reduceIte, add_zero]
      split_ifs <;> ring
  · ring

private lemma cos_two_pi_mul_div_eq_of_zmod {m r j s : ℕ} [NeZero m]
    (h : (j : ZMod m) = (r : ZMod m) ∨ (j : ZMod m) = -(r : ZMod m)) :
    Real.cos (2 * Real.pi * (r : ℝ) * (s : ℝ) / (m : ℝ)) =
      Real.cos ((j : ℝ) * (2 * Real.pi * (s : ℝ) / (m : ℝ))) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hdvd : ∀ a b : ℤ, (a : ZMod m) = (b : ZMod m) → ∃ k : ℤ, a = b + k * (m : ℤ) := by
    intro a b hab
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
    rcases hab with ⟨k, hk⟩
    exact ⟨-k, by linarith⟩
  rcases h with h | h
  · have h' : ((j : ℤ) : ZMod m) = ((r : ℤ) : ZMod m) := by simpa using h
    rcases hdvd _ _ h' with ⟨k, hk⟩
    have hreal : (j : ℝ) = (r : ℝ) + (k : ℝ) * (m : ℝ) := by exact_mod_cast hk
    have harg : (j : ℝ) * (2 * Real.pi * (s : ℝ) / (m : ℝ)) =
        2 * Real.pi * (r : ℝ) * (s : ℝ) / (m : ℝ) +
          ((k * (s : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hreal]
      push_cast
      field_simp
    rw [harg, Real.cos_add_int_mul_two_pi]
  · have h' : ((j : ℤ) : ZMod m) = ((-(r : ℤ) : ℤ) : ZMod m) := by simpa using h
    rcases hdvd _ _ h' with ⟨k, hk⟩
    have hreal : (j : ℝ) = -(r : ℝ) + (k : ℝ) * (m : ℝ) := by exact_mod_cast hk
    have harg : (j : ℝ) * (2 * Real.pi * (s : ℝ) / (m : ℝ)) =
        -(2 * Real.pi * (r : ℝ) * (s : ℝ) / (m : ℝ)) +
          ((k * (s : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hreal]
      push_cast
      field_simp
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- Discrete folding identity: for odd `m = 2 * N + 1` and every `s : ℕ`,
`∑_{r=1}^N W_r (1 - cos(2π r s / m)) = H(2π s / m)`. -/
theorem profileH_grid_eq_sum (ε : ℝ) {m N : ℕ} (hm : m = 2 * N + 1) (s : ℕ) :
    ∑ r ∈ Finset.Icc 1 N,
        foldedWeight ε m r * (1 - Real.cos (2 * Real.pi * (r : ℝ) * (s : ℝ) / (m : ℝ))) =
      profileH ε (2 * Real.pi * (s : ℝ) / (m : ℝ)) := by
  have : NeZero m := ⟨by omega⟩
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  set θ : ℝ := 2 * Real.pi * (s : ℝ) / (m : ℝ)
  have hterm : ∀ r ∈ Finset.Icc 1 N,
      foldedWeight ε m r * (1 - Real.cos (2 * Real.pi * (r : ℝ) * (s : ℝ) / (m : ℝ))) =
        ∑' j : ℕ, if Odd j ∧ ((j : ZMod m) = (r : ZMod m) ∨ (j : ZMod m) = -(r : ZMod m)) then
          pertCoeff ε j * (1 - Real.cos ((j : ℝ) * θ)) else 0 := by
    intro r _
    rw [foldedWeight_def, ← tsum_mul_right]
    congr 1
    ext j
    split_ifs with hj
    · rw [cos_two_pi_mul_div_eq_of_zmod hj.2]
    · simp
  rw [Finset.sum_congr rfl hterm]
  have hsumm_r : ∀ r ∈ Finset.Icc 1 N, Summable (fun j : ℕ ↦
      if Odd j ∧ ((j : ZMod m) = (r : ZMod m) ∨ (j : ZMod m) = -(r : ZMod m)) then
        pertCoeff ε j * (1 - Real.cos ((j : ℝ) * θ)) else 0) := by
    intro r _
    refine Summable.of_norm_bounded (summable_profileH_term ε θ).norm fun j ↦ ?_
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  rw [← Summable.tsum_finsetSum hsumm_r]
  rw [profileH_def]
  congr 1
  ext j
  by_cases hj_odd : Odd j
  · by_cases hj0 : (j : ZMod m) = 0
    · have hdvd : m ∣ j := (ZMod.natCast_eq_zero_iff j m).mp hj0
      rcases hdvd with ⟨k, rfl⟩
      have hcos : Real.cos (((m * k : ℕ) : ℝ) * θ) = 1 := by
        have harg : ((m * k : ℕ) : ℝ) * θ = ((k * s : ℕ) : ℝ) * (2 * Real.pi) := by
          dsimp [θ]; push_cast; field_simp
        rw [harg]
        simpa using Real.cos_nat_mul_two_pi (k * s)
      have hsum0 : (∑ r ∈ Finset.Icc 1 N,
          if Odd (m * k) ∧
              (((m * k : ℕ) : ZMod m) = (r : ZMod m) ∨ ((m * k : ℕ) : ZMod m) = -(r : ZMod m))
          then pertCoeff ε (m * k) * (1 - Real.cos (((m * k : ℕ) : ℝ) * θ)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [Finset.mem_Icc] at hr
        rw [hj0]
        have hr_ne : (r : ZMod m) ≠ 0 := by
          rw [ne_eq, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt hr.1 (by omega)
        have hnr_ne : -(r : ZMod m) ≠ 0 := neg_ne_zero.mpr hr_ne
        simp [hr_ne.symm, hnr_ne.symm]
      rw [hsum0, hcos, sub_self, mul_zero]
    · have : NeZero (j : ZMod m) := ⟨hj0⟩
      let v : ℕ := (j : ZMod m).val
      let r0 : ℕ := min v (m - v)
      have hv_pos : 0 < v := Nat.pos_of_ne_zero (by rwa [ne_eq, ZMod.val_eq_zero])
      have hv_lt : v < m := ZMod.val_lt _
      have hr0_mem : r0 ∈ Finset.Icc 1 N := by
        rw [Finset.mem_Icc]
        dsimp [r0]
        omega
      have hr0_zmod : (j : ZMod m) = (r0 : ZMod m) ∨ (j : ZMod m) = -(r0 : ZMod m) := by
        dsimp [r0, v]
        rcases le_total (j : ZMod m).val (m - (j : ZMod m).val) with hle | hle
        · rw [min_eq_left hle]
          exact Or.inl (ZMod.natCast_zmod_val _).symm
        · rw [min_eq_right hle]
          refine Or.inr ?_
          rw [Nat.cast_sub hv_lt.le, ZMod.natCast_self, zero_sub, neg_neg, ZMod.natCast_zmod_val]
      have huniq : ∀ r ∈ Finset.Icc 1 N,
          ((j : ZMod m) = (r : ZMod m) ∨ (j : ZMod m) = -(r : ZMod m)) ↔ r = r0 := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        refine ⟨fun hrz ↦ ?_, fun hre ↦ hre ▸ hr0_zmod⟩
        have hlt_r : r < m := by omega
        have hlt_r0 : r0 < m := by rw [Finset.mem_Icc] at hr0_mem; omega
        rcases hrz with hrz | hrz <;> rcases hr0_zmod with hr0z | hr0z
        · have heq : (r : ZMod m) = (r0 : ZMod m) := hrz.symm.trans hr0z
          have hv1 : (r : ZMod m).val = r := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_r]
          have hv2 : (r0 : ZMod m).val = r0 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_r0]
          rw [← hv1, ← hv2, heq]
        · have heq : ((r + r0 : ℕ) : ZMod m) = 0 := by
            push_cast
            rw [← hrz, hr0z, neg_add_cancel]
          have hdvd : m ∣ r + r0 := (ZMod.natCast_eq_zero_iff _ _).mp heq
          have hpos : 0 < r + r0 := by rw [Finset.mem_Icc] at hr0_mem; omega
          have hle_sum : r + r0 < m := by rw [Finset.mem_Icc] at hr0_mem; omega
          exact (Nat.not_dvd_of_pos_of_lt hpos hle_sum hdvd).elim
        · have heq : ((r + r0 : ℕ) : ZMod m) = 0 := by
            push_cast
            have : (r : ZMod m) = -(r0 : ZMod m) := by rw [← neg_neg (r : ZMod m), ← hrz, hr0z]
            rw [this, neg_add_cancel]
          have hdvd : m ∣ r + r0 := (ZMod.natCast_eq_zero_iff _ _).mp heq
          have hpos : 0 < r + r0 := by rw [Finset.mem_Icc] at hr0_mem; omega
          have hle_sum : r + r0 < m := by rw [Finset.mem_Icc] at hr0_mem; omega
          exact (Nat.not_dvd_of_pos_of_lt hpos hle_sum hdvd).elim
        · have heq : (r : ZMod m) = (r0 : ZMod m) := neg_inj.mp (hrz.symm.trans hr0z)
          have hv1 : (r : ZMod m).val = r := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_r]
          have hv2 : (r0 : ZMod m).val = r0 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_r0]
          rw [← hv1, ← hv2, heq]
      rw [Finset.sum_eq_single r0]
      · simp [hj_odd, hr0_zmod]
      · intro r hr hne
        have hnot : ¬ ((j : ZMod m) = (r : ZMod m) ∨ (j : ZMod m) = -(r : ZMod m)) := by
          rw [huniq r hr]; exact hne
        simp [hnot]
      · intro hnot
        exact (hnot hr0_mem).elim
  · have hev : Even j := Nat.not_odd_iff_even.mp hj_odd
    rw [pertCoeff_even ε hev, zero_mul]
    exact Finset.sum_eq_zero fun r _ ↦ by simp [hj_odd]

/-! ### 3. Monotonicity, Strict Concavity (Lemma 6, `lem:monotone-concave`), and Smallest Gap -/

lemma hasDerivAt_profileHClosed (ε θ : ℝ) :
    HasDerivAt (profileHClosed ε) (Real.pi / 4 - ε * Real.sin θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 4) (Real.pi / 4) θ := by
    have hm := (hasDerivAt_id' θ).const_mul Real.pi
    exact (hm.div_const 4).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ ε * (1 - Real.cos t)) (ε * Real.sin θ) θ := by
    have hcos : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin θ) θ := by
      simpa using (Real.hasDerivAt_cos θ).const_sub (1 : ℝ)
    simpa using hcos.const_mul ε
  convert h1.sub h2 using 1
  ext t
  rfl

lemma profileHClosed_pos_of_pos {ε θ : ℝ} (hε : |ε| < Real.pi / 4) (hθ : 0 < θ) :
    0 < profileHClosed ε θ := by
  have hmono : StrictMono (profileHClosed ε) := by
    refine strictMono_of_deriv_pos fun t ↦ ?_
    rw [(hasDerivAt_profileHClosed ε t).deriv]
    have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
    have hmul : |ε * Real.sin t| ≤ |ε| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hsin
    have hlt : ε * Real.sin t < Real.pi / 4 := (le_abs_self _).trans_lt (hmul.trans_lt hε)
    linarith
  have h0 : profileHClosed ε 0 = 0 := by simp [profileHClosed_def]
  rw [← h0]
  exact hmono hθ

lemma profileH_pos_of_mem_Ioc {ε θ : ℝ} (hε : |ε| < Real.pi / 4) (hθ : θ ∈ Set.Ioc 0 Real.pi) :
    0 < profileH ε θ := by
  rw [profileH_eq_closed ε hθ.1.le hθ.2]
  exact profileHClosed_pos_of_pos hε hθ.1

/-- For every `|ε| < π / 4`, `G` is strictly increasing on `(0, π]` (and hence on `(0, π)`). -/
theorem profileG_strictMonoOn {ε : ℝ} (hε : |ε| < Real.pi / 4) :
    StrictMonoOn (profileG ε) (Set.Ioc 0 Real.pi) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [profileG_def, profileG_def,
    profileH_eq_closed ε hθ₁.1.le hθ₁.2, profileH_eq_closed ε hθ₂.1.le hθ₂.2]
  have hpos1 : 0 < profileHClosed ε θ₁ := profileHClosed_pos_of_pos hε hθ₁.1
  have hmono : StrictMono (profileHClosed ε) := by
    refine strictMono_of_deriv_pos fun t ↦ ?_
    rw [(hasDerivAt_profileHClosed ε t).deriv]
    have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
    have hmul : |ε * Real.sin t| ≤ |ε| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hsin
    have hlt' : ε * Real.sin t < Real.pi / 4 := (le_abs_self _).trans_lt (hmul.trans_lt hε)
    linarith
  exact Real.sqrt_lt_sqrt hpos1.le (hmono hlt)

/-- First derivative of `t ↦ √(profileHClosed ε t)` at `θ > 0` when `|ε| < π / 4`. -/
theorem hasDerivAt_profileGClosed {ε θ : ℝ} (hε : |ε| < Real.pi / 4) (hθ : 0 < θ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (profileHClosed ε t))
      ((Real.pi / 4 - ε * Real.sin θ) / (2 * Real.sqrt (profileHClosed ε θ))) θ := by
  have hpos := profileHClosed_pos_of_pos hε hθ
  have hsqrt := (hasDerivAt_profileHClosed ε θ).sqrt hpos.ne'
  convert hsqrt using 1

private lemma one_frequency_numerator_neg {ε θ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ epsStar)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    2 * profileHClosed ε θ * (-ε * Real.cos θ) - (Real.pi / 4 - ε * Real.sin θ) ^ 2 < 0 := by
  let f : ℝ → ℝ := fun t ↦
    2 * (Real.pi / 4) * ε * (Real.sin t - t * Real.cos t) - ε ^ 2 * (1 - Real.cos t) ^ 2
  have hf_eq : ∀ t : ℝ,
      2 * profileHClosed ε t * (-ε * Real.cos t) - (Real.pi / 4 - ε * Real.sin t) ^ 2 =
        -(Real.pi / 4) ^ 2 + f t := by
    intro t
    rw [profileHClosed_def]
    dsimp [f]
    have hcs : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    linear_combination -ε ^ 2 * hcs
  rw [hf_eq θ]
  have hε_lt : |ε| < Real.pi / 4 :=
    abs_lt.mpr ⟨by linarith [Real.pi_pos], hε.trans_lt epsStar_lt_pi_div_four⟩
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (2 * ε * Real.sin t * profileHClosed ε t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.sin u - u * Real.cos u) (t * Real.sin t) t := by
      have hs := Real.hasDerivAt_sin t
      have hc := (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
      have hsub : HasDerivAt (fun u : ℝ ↦ Real.sin u - u * Real.cos u)
          (Real.cos t - (1 * Real.cos t + t * (-Real.sin t))) t :=
        (hs.sub hc).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      exact hsub.congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 - Real.cos u) ^ 2)
        (2 * (1 - Real.cos t) * Real.sin t) t := by
      have hsub : HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u) (Real.sin t) t := by
        simpa using (Real.hasDerivAt_cos t).const_sub (1 : ℝ)
      exact ((hsub.pow 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    convert (h1.const_mul (2 * (Real.pi / 4) * ε)).sub (h2.const_mul (ε ^ 2)) using 1
    rw [profileHClosed_def]
    ring
  have hf_mono : StrictMonoOn f (Set.Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) ?_ ?_
    · exact ((Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).const_mul _ |>.sub
        (((continuous_const.sub Real.continuous_cos).pow 2).const_mul _)).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf_deriv t).deriv]
      have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
      have hH : 0 < profileHClosed ε t := profileHClosed_pos_of_pos hε_lt ht.1
      positivity
  have hf_lt : f θ < f Real.pi :=
    hf_mono (Set.Ioo_subset_Icc_self hθ) (Set.right_mem_Icc.mpr Real.pi_pos.le) hθ.2
  have hf_pi : -(Real.pi / 4) ^ 2 + f Real.pi =
      -(4 * ε ^ 2 - Real.pi ^ 2 / 2 * ε + Real.pi ^ 2 / 16) := by
    dsimp [f]
    simp only [Real.sin_pi, Real.cos_pi]
    ring
  have hquad := eps_quad_nonneg hε
  linarith

/-- For every `0 < ε ≤ ε_*` (in particular `ε = 1 / 8`), `G` is strictly concave on `(0, π)`. -/
theorem profileG_strictConcaveOn {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ epsStar) :
    StrictConcaveOn ℝ (Set.Ioo 0 Real.pi) (profileG ε) := by
  have hε_lt : |ε| < Real.pi / 4 :=
    abs_lt.mpr ⟨by linarith [Real.pi_pos], hε.trans_lt epsStar_lt_pi_div_four⟩
  let g0 : ℝ → ℝ := fun t ↦ Real.sqrt (profileHClosed ε t)
  have hg0_conc : StrictConcaveOn ℝ (Set.Ioo 0 Real.pi) g0 := by
    refine strictConcaveOn_of_deriv2_neg' (convex_Ioo 0 Real.pi) ?_ ?_
    · exact (Continuous.sqrt (by
        change Continuous fun t : ℝ ↦ Real.pi * t / 4 - ε * (1 - Real.cos t)
        fun_prop)).continuousOn
    · intro θ hθ
      let g1 : ℝ → ℝ := fun t ↦
        (Real.pi / 4 - ε * Real.sin t) / (2 * Real.sqrt (profileHClosed ε t))
      have heq_on : Set.EqOn (deriv g0) g1 (Set.Ioo 0 Real.pi) := fun t ht ↦
        (hasDerivAt_profileGClosed hε_lt ht.1).deriv
      have hev : deriv g0 =ᶠ[nhds θ] g1 :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hθ) heq_on
      have hHpos : 0 < profileHClosed ε θ := profileHClosed_pos_of_pos hε_lt hθ.1
      have hsqrt_pos : 0 < Real.sqrt (profileHClosed ε θ) := Real.sqrt_pos.mpr hHpos
      have hnum_deriv : HasDerivAt (fun t : ℝ ↦ Real.pi / 4 - ε * Real.sin t)
          (-ε * Real.cos θ) θ := by
        have hs := (Real.hasDerivAt_sin θ).const_mul ε
        convert hs.const_sub (Real.pi / 4) using 1
        ring
      have hden_deriv : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt (profileHClosed ε t))
          ((Real.pi / 4 - ε * Real.sin θ) / Real.sqrt (profileHClosed ε θ)) θ := by
        have hsqrt := (hasDerivAt_profileHClosed ε θ).sqrt hHpos.ne'
        convert hsqrt.const_mul 2 using 1
        ring
      have hg1_deriv : HasDerivAt g1
          ((2 * profileHClosed ε θ * (-ε * Real.cos θ) - (Real.pi / 4 - ε * Real.sin θ) ^ 2) /
            (4 * profileHClosed ε θ * Real.sqrt (profileHClosed ε θ))) θ := by
        have hdiv := hnum_deriv.div hden_deriv (by positivity)
        convert hdiv using 1
        have hsq : Real.sqrt (profileHClosed ε θ) ^ 2 = profileHClosed ε θ :=
          Real.sq_sqrt hHpos.le
        field_simp
        rw [hsq]
        ring
      have hderiv2 : deriv^[2] g0 θ =
          (2 * profileHClosed ε θ * (-ε * Real.cos θ) - (Real.pi / 4 - ε * Real.sin θ) ^ 2) /
            (4 * profileHClosed ε θ * Real.sqrt (profileHClosed ε θ)) := by
        change deriv (deriv g0) θ = _
        rw [hev.deriv_eq, hg1_deriv.deriv]
      rw [hderiv2]
      exact div_neg_of_neg_of_pos (one_frequency_numerator_neg hε0 hε hθ) (by positivity)
  refine hg0_conc.congr fun θ hθ ↦ ?_
  dsimp only [g0]
  rw [profileG_def, profileH_eq_closed ε hθ.1.le hθ.2.le]

lemma profileG_grid_mem_Ioo {m N s : ℕ} (hm : m = 2 * N + 1) (hs1 : 1 ≤ s) (hs2 : s ≤ N) :
    2 * Real.pi * (s : ℝ) / (m : ℝ) ∈ Set.Ioo 0 Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  constructor
  · exact div_pos (mul_pos (mul_pos (by norm_num) hpi) (by exact_mod_cast hs1)) hm_pos
  · rw [div_lt_iff₀ hm_pos]
    have hle : (2 * s : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 * s < m)
    nlinarith

/-- For `|ε| < π / 4` (in particular `0 < ε ≤ ε_*`) and `m = 2 * N + 1`, the grid sequence
`s ↦ G(2π s / m)` is strictly increasing on `1 ≤ s ≤ N`. -/
theorem profileG_grid_strictMono {ε : ℝ} (hε : |ε| < Real.pi / 4) {m N s t : ℕ}
    (hm : m = 2 * N + 1) (hs1 : 1 ≤ s) (ht2 : t ≤ N) (hst : s < t) :
    profileG ε (2 * Real.pi * (s : ℝ) / (m : ℝ)) <
      profileG ε (2 * Real.pi * (t : ℝ) / (m : ℝ)) := by
  have hs_mem := profileG_grid_mem_Ioo hm hs1 (hst.le.trans ht2)
  have ht_mem := profileG_grid_mem_Ioo hm (hs1.trans hst.le) ht2
  refine profileG_strictMonoOn hε (Set.Ioo_subset_Ioc_self hs_mem)
    (Set.Ioo_subset_Ioc_self ht_mem) ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hst) (by positivity))
    hm_pos

/-- For `0 < ε ≤ ε_*`, `m = 2 * N + 1`, and `1 ≤ s` with `s + 2 ≤ N`, the forward differences
satisfy `G(θ_{s+1}) - G(θ_s) > G(θ_{s+2}) - G(θ_{s+1})`. -/
theorem profileG_grid_gap_strictAnti {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ epsStar) {m N s : ℕ}
    (hm : m = 2 * N + 1) (hs1 : 1 ≤ s) (hs2 : s + 2 ≤ N) :
    profileG ε (2 * Real.pi * ((s + 2 : ℕ) : ℝ) / (m : ℝ)) -
        profileG ε (2 * Real.pi * ((s + 1 : ℕ) : ℝ) / (m : ℝ)) <
      profileG ε (2 * Real.pi * ((s + 1 : ℕ) : ℝ) / (m : ℝ)) -
        profileG ε (2 * Real.pi * (s : ℝ) / (m : ℝ)) := by
  have hx := profileG_grid_mem_Ioo hm hs1 (by omega : s ≤ N)
  have hz := profileG_grid_mem_Ioo hm (by omega : 1 ≤ s + 2) hs2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hne : 2 * Real.pi * (s : ℝ) / (m : ℝ) ≠ 2 * Real.pi * ((s + 2 : ℕ) : ℝ) / (m : ℝ) := by
    apply ne_of_lt
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast (by omega : s < s + 2))
      (by positivity)) hm_pos
  have hmid : (1 / 2 : ℝ) * (2 * Real.pi * (s : ℝ) / (m : ℝ)) +
      (1 / 2 : ℝ) * (2 * Real.pi * ((s + 2 : ℕ) : ℝ) / (m : ℝ)) =
      2 * Real.pi * ((s + 1 : ℕ) : ℝ) / (m : ℝ) := by
    push_cast
    ring
  have hconc := (profileG_strictConcaveOn hε0 hε).2 hx hz hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  rw [hmid] at hconc
  linarith

/-- For `0 < ε ≤ ε_*`, `m = 2 * N + 1`, and `2 ≤ N`, the minimum gap between distinct values
`d_s` and `d_t` (`1 ≤ s < t ≤ N`) is `d_N - d_{N-1}`. -/
theorem profileG_grid_smallest_gap {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ epsStar) {m N : ℕ}
    (hm : m = 2 * N + 1) (hN : 2 ≤ N) {s t : ℕ} (hs1 : 1 ≤ s) (hst : s < t) (ht2 : t ≤ N) :
    profileG ε (2 * Real.pi * (N : ℝ) / (m : ℝ)) -
        profileG ε (2 * Real.pi * ((N - 1 : ℕ) : ℝ) / (m : ℝ)) ≤
      profileG ε (2 * Real.pi * (t : ℝ) / (m : ℝ)) -
        profileG ε (2 * Real.pi * (s : ℝ) / (m : ℝ)) := by
  have hadj : ∀ k : ℕ, 1 ≤ k → k ≤ N - 1 →
      profileG ε (2 * Real.pi * (N : ℝ) / (m : ℝ)) -
        profileG ε (2 * Real.pi * ((N - 1 : ℕ) : ℝ) / (m : ℝ)) ≤
      profileG ε (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (m : ℝ)) -
        profileG ε (2 * Real.pi * (k : ℝ) / (m : ℝ)) := by
    intro k hk1 hk2
    obtain ⟨d, hd⟩ : ∃ d : ℕ, k + d = N - 1 := ⟨N - 1 - k, by omega⟩
    induction d generalizing k with
    | zero =>
      have hk_eq : k = N - 1 := by omega
      have hN_eq : N - 1 + 1 = N := by omega
      subst hk_eq
      rw [hN_eq]
    | succ d ih =>
      have hstep := profileG_grid_gap_strictAnti hε0 hε hm hk1 (by omega : k + 2 ≤ N)
      have hih := ih (k + 1) (by omega) (by omega) (by omega)
      linarith
  have h1 := hadj s hs1 (by omega)
  have h2 : profileG ε (2 * Real.pi * ((s + 1 : ℕ) : ℝ) / (m : ℝ)) ≤
      profileG ε (2 * Real.pi * (t : ℝ) / (m : ℝ)) := by
    rcases eq_or_lt_of_le (by omega : s + 1 ≤ t) with heq | hlt
    · rw [heq]
    · exact (profileG_grid_strictMono
        (abs_lt.mpr ⟨by linarith [Real.pi_pos], hε.trans_lt epsStar_lt_pi_div_four⟩) hm
        (by omega) ht2 hlt).le
  linarith

end Papers.arxiv_2604_15305
