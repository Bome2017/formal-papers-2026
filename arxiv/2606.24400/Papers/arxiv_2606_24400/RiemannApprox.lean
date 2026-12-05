module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Møller Nielsen, "Improved asymptotic
   upper bound on the $n$-queens completion threshold", arXiv:2606.24400 (v1),
   https://arxiv.org/abs/2606.24400v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Riemann Approximation and Section 3.3 Integrals

Formalization of the Riemann-sum comparison estimates, exact piecewise-linear integrals, and
asymptotic weight functional $f(t \mid \alpha)$ in Hugo Møller Nielsen, *Improved asymptotic upper
bound on the $n$-queens completion threshold* (`arXiv:2606.24400v1`,
`qc_ub.tex`), under standard Lean axioms.

## Main declarations

- **Discrete sum vs. `intervalIntegral` bounds**:
  `sum_Ico_le_mul_integral_add_of_monotoneOn`, `sum_Ico_le_mul_integral_add_of_antitoneOn`,
  `sum_Icc_le_mul_integral_add_of_monotoneOn`, `sum_Icc_le_mul_integral_add_of_antitoneOn`.
- **Piecewise-linear integral evaluations**: `integral_row_piece`, `integral_diag_piece`,
  `integral_antidiag_hat_piece`, `integral_antidiag_A_part1`,
  `integral_antidiag_A_part1_shift`, `integral_antidiag_A_part2_shift`,
  `integral_antidiag_A_shift_add`.
- **Asymptotic weight functional $f(t \mid \alpha)$**: `nielsenWeightFn`,
  `nielsenWeightFn_eq_expanded`, `continuous_nielsenWeightFn`, `nielsenWeightFn_eval_target_le`,
  `nielsenWeightFn_eval_target_lt`, `nielsenWeightFn_eval_target`.

## Source correspondence

- Section 3.3 (`qc_ub.tex:3786–3832`): `integral_row_piece`, `integral_diag_piece`,
  `integral_antidiag_hat_piece`, `integral_antidiag_A_part1`, `integral_antidiag_A_shift_add`,
  `nielsenWeightFn`, `nielsenWeightFn_eq_expanded`, `continuous_nielsenWeightFn`,
  `nielsenWeightFn_eval_target`.

## Formalization Notes

None for the integrals and functional in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_24400

open Set MeasureTheory intervalIntegral

/-! ## Discrete Sum vs `intervalIntegral` Comparison Lemmas -/

private lemma integral_comp_sub_div_le {f : ℝ → ℝ} {a b : ℕ} {c L u v : ℝ}
    (hab : a ≤ b) (hL : 0 < L)
    (ha : u ≤ ((a : ℝ) - c) / L) (hb : ((b : ℝ) - c) / L ≤ v)
    (hnonneg : ∀ x ∈ Set.Icc u v, 0 ≤ f x)
    (hint : IntervalIntegrable f volume u v) :
    ∫ t in (a : ℝ)..(b : ℝ), f ((t - c) / L) ≤ L * ∫ x in u..v, f x := by
  have hcomp :
      ∫ t in (a : ℝ)..(b : ℝ), f ((t - c) / L) =
        L * ∫ x in (((a : ℝ) - c) / L)..(((b : ℝ) - c) / L), f x := by
    have hsub : ∀ t : ℝ, (t - c) / L = t / L - c / L := fun t ↦ sub_div t c L
    simp_rw [hsub]
    rw [intervalIntegral.integral_comp_div_sub f hL.ne' (c / L), smul_eq_mul,
      ← sub_div (a : ℝ) c L, ← sub_div (b : ℝ) c L]
  rw [hcomp]
  have hab_real : ((a : ℝ) - c) / L ≤ ((b : ℝ) - c) / L := by gcongr
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioc u v)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hnonneg x (Set.Ioc_subset_Icc_self hx)
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval ha hab_real hb hae hint) hL.le

/-- Upper bound on a monotone Riemann sum over `Finset.Ico a b` by the scaled interval integral
plus a single pointwise upper bound `M`. -/
theorem sum_Ico_le_mul_integral_add_of_monotoneOn
    {f : ℝ → ℝ} {a b : ℕ} {c L u v M : ℝ}
    (hab : a ≤ b) (hL : 0 < L) (huv : u ≤ v)
    (hmem : ∀ i ∈ Finset.Ico a b, (((i : ℝ) - c) / L) ∈ Set.Icc u v)
    (hmono : MonotoneOn f (Set.Icc u v))
    (hnonneg : ∀ x ∈ Set.Icc u v, 0 ≤ f x)
    (hbound : ∀ x ∈ Set.Icc u v, f x ≤ M) :
    ∑ i ∈ Finset.Ico a b, f (((i : ℝ) - c) / L) ≤ L * (∫ x in u..v, f x) + M := by
  have hM : 0 ≤ M :=
    (hnonneg u (Set.left_mem_Icc.mpr huv)).trans (hbound u (Set.left_mem_Icc.mpr huv))
  have hint : IntervalIntegrable f volume u v :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
      ((hmono.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
  rcases hab.eq_or_lt with rfl | hlt
  · simp only [Finset.Ico_self, Finset.sum_empty]
    have hint_nonneg : 0 ≤ ∫ x in u..v, f x :=
      intervalIntegral.integral_nonneg huv fun x hx ↦ hnonneg x hx
    positivity
  · set b' : ℕ := b - 1
    have hb'_eq : b' + 1 = b := Nat.sub_add_cancel (Nat.one_le_of_lt hlt)
    have hab' : a ≤ b' := Nat.le_sub_one_of_lt hlt
    have ha_mem : (((a : ℝ) - c) / L) ∈ Set.Icc u v :=
      hmem a (Finset.left_mem_Ico.mpr hlt)
    have hb'_mem : (((b' : ℝ) - c) / L) ∈ Set.Icc u v :=
      hmem b' (Finset.mem_Ico.mpr ⟨hab', Nat.sub_lt (Nat.zero_lt_of_lt hlt) Nat.one_pos⟩)
    have hsplit :
        ∑ i ∈ Finset.Ico a b, f (((i : ℝ) - c) / L) =
          (∑ i ∈ Finset.Ico a b', f (((i : ℝ) - c) / L)) + f (((b' : ℝ) - c) / L) := by
      rw [← hb'_eq, Finset.sum_Ico_succ_top hab']
    have hg_mem : ∀ t ∈ Set.Icc (a : ℝ) (b' : ℝ), (t - c) / L ∈ Set.Icc u v := by
      intro t ht
      refine ⟨ha_mem.1.trans ?_, le_trans ?_ hb'_mem.2⟩
      · exact div_le_div_of_nonneg_right (sub_le_sub_right ht.1 c) hL.le
      · exact div_le_div_of_nonneg_right (sub_le_sub_right ht.2 c) hL.le
    have hg_mono : MonotoneOn (fun t : ℝ ↦ f ((t - c) / L)) (Set.Icc (a : ℝ) (b' : ℝ)) := by
      intro t₁ ht₁ t₂ ht₂ ht₁₂
      exact hmono (hg_mem t₁ ht₁) (hg_mem t₂ ht₂)
        (div_le_div_of_nonneg_right (sub_le_sub_right ht₁₂ c) hL.le)
    have hsum_le :
        ∑ i ∈ Finset.Ico a b', f (((i : ℝ) - c) / L) ≤
          ∫ t in (a : ℝ)..(b' : ℝ), f ((t - c) / L) :=
      MonotoneOn.sum_le_integral_Ico hab' hg_mono
    have hint_le :
        ∫ t in (a : ℝ)..(b' : ℝ), f ((t - c) / L) ≤ L * ∫ x in u..v, f x :=
      integral_comp_sub_div_le hab' hL ha_mem.1 hb'_mem.2 hnonneg hint
    rw [hsplit]
    exact add_le_add (hsum_le.trans hint_le) (hbound _ hb'_mem)

/-- Upper bound on an antitone Riemann sum over `Finset.Ico a b` by the scaled interval integral
plus a single pointwise upper bound `M`. -/
theorem sum_Ico_le_mul_integral_add_of_antitoneOn
    {f : ℝ → ℝ} {a b : ℕ} {c L u v M : ℝ}
    (hab : a ≤ b) (hL : 0 < L) (huv : u ≤ v)
    (hmem : ∀ i ∈ Finset.Ico a b, (((i : ℝ) - c) / L) ∈ Set.Icc u v)
    (hanti : AntitoneOn f (Set.Icc u v))
    (hnonneg : ∀ x ∈ Set.Icc u v, 0 ≤ f x)
    (hbound : ∀ x ∈ Set.Icc u v, f x ≤ M) :
    ∑ i ∈ Finset.Ico a b, f (((i : ℝ) - c) / L) ≤ L * (∫ x in u..v, f x) + M := by
  have hM : 0 ≤ M :=
    (hnonneg u (Set.left_mem_Icc.mpr huv)).trans (hbound u (Set.left_mem_Icc.mpr huv))
  have hint : IntervalIntegrable f volume u v :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
      ((hanti.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
  rcases hab.eq_or_lt with rfl | hlt
  · simp only [Finset.Ico_self, Finset.sum_empty]
    have hint_nonneg : 0 ≤ ∫ x in u..v, f x :=
      intervalIntegral.integral_nonneg huv fun x hx ↦ hnonneg x hx
    positivity
  · set b' : ℕ := b - 1
    have hb'_eq : b' + 1 = b := Nat.sub_add_cancel (Nat.one_le_of_lt hlt)
    have hab' : a ≤ b' := Nat.le_sub_one_of_lt hlt
    have ha_mem : (((a : ℝ) - c) / L) ∈ Set.Icc u v :=
      hmem a (Finset.left_mem_Ico.mpr hlt)
    have hb'_mem : (((b' : ℝ) - c) / L) ∈ Set.Icc u v :=
      hmem b' (Finset.mem_Ico.mpr ⟨hab', Nat.sub_lt (Nat.zero_lt_of_lt hlt) Nat.one_pos⟩)
    have hsplit :
        ∑ i ∈ Finset.Ico a b, f (((i : ℝ) - c) / L) =
          f (((a : ℝ) - c) / L) + ∑ k ∈ Finset.Ico a b', f (((↑(k + 1) : ℝ) - c) / L) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt, ← hb'_eq]
      congr 1
      simpa only [add_comm] using
        (Finset.sum_Ico_add (fun i : ℕ ↦ f (((i : ℝ) - c) / L)) a b' 1).symm
    have hg_mem : ∀ t ∈ Set.Icc (a : ℝ) (b' : ℝ), (t - c) / L ∈ Set.Icc u v := by
      intro t ht
      refine ⟨ha_mem.1.trans ?_, le_trans ?_ hb'_mem.2⟩
      · exact div_le_div_of_nonneg_right (sub_le_sub_right ht.1 c) hL.le
      · exact div_le_div_of_nonneg_right (sub_le_sub_right ht.2 c) hL.le
    have hg_anti : AntitoneOn (fun t : ℝ ↦ f ((t - c) / L)) (Set.Icc (a : ℝ) (b' : ℝ)) := by
      intro t₁ ht₁ t₂ ht₂ ht₁₂
      exact hanti (hg_mem t₁ ht₁) (hg_mem t₂ ht₂)
        (div_le_div_of_nonneg_right (sub_le_sub_right ht₁₂ c) hL.le)
    have hsum_le :
        ∑ k ∈ Finset.Ico a b', f (((↑(k + 1) : ℝ) - c) / L) ≤
          ∫ t in (a : ℝ)..(b' : ℝ), f ((t - c) / L) :=
      AntitoneOn.sum_le_integral_Ico hab' hg_anti
    have hint_le :
        ∫ t in (a : ℝ)..(b' : ℝ), f ((t - c) / L) ≤ L * ∫ x in u..v, f x :=
      integral_comp_sub_div_le hab' hL ha_mem.1 hb'_mem.2 hnonneg hint
    rw [hsplit, add_comm]
    exact add_le_add (hsum_le.trans hint_le) (hbound _ ha_mem)

/-- Closed integer-interval `Finset.Icc a b` variant of
`sum_Ico_le_mul_integral_add_of_monotoneOn`. -/
theorem sum_Icc_le_mul_integral_add_of_monotoneOn
    {f : ℝ → ℝ} {a b : ℕ} {c L u v M : ℝ}
    (hab : a ≤ b) (hL : 0 < L) (huv : u ≤ v)
    (hmem : ∀ i ∈ Finset.Icc a b, (((i : ℝ) - c) / L) ∈ Set.Icc u v)
    (hmono : MonotoneOn f (Set.Icc u v))
    (hnonneg : ∀ x ∈ Set.Icc u v, 0 ≤ f x)
    (hbound : ∀ x ∈ Set.Icc u v, f x ≤ M) :
    ∑ i ∈ Finset.Icc a b, f (((i : ℝ) - c) / L) ≤ L * (∫ x in u..v, f x) + M := by
  rw [← Finset.Ico_succ_right_eq_Icc]
  refine sum_Ico_le_mul_integral_add_of_monotoneOn (Nat.le_succ_of_le hab) hL huv ?_ hmono
    hnonneg hbound
  intro i hi
  exact hmem i (Finset.Ico_succ_right_eq_Icc a b ▸ hi)

/-- Closed integer-interval `Finset.Icc a b` variant of
`sum_Ico_le_mul_integral_add_of_antitoneOn`. -/
theorem sum_Icc_le_mul_integral_add_of_antitoneOn
    {f : ℝ → ℝ} {a b : ℕ} {c L u v M : ℝ}
    (hab : a ≤ b) (hL : 0 < L) (huv : u ≤ v)
    (hmem : ∀ i ∈ Finset.Icc a b, (((i : ℝ) - c) / L) ∈ Set.Icc u v)
    (hanti : AntitoneOn f (Set.Icc u v))
    (hnonneg : ∀ x ∈ Set.Icc u v, 0 ≤ f x)
    (hbound : ∀ x ∈ Set.Icc u v, f x ≤ M) :
    ∑ i ∈ Finset.Icc a b, f (((i : ℝ) - c) / L) ≤ L * (∫ x in u..v, f x) + M := by
  rw [← Finset.Ico_succ_right_eq_Icc]
  refine sum_Ico_le_mul_integral_add_of_antitoneOn (Nat.le_succ_of_le hab) hL huv ?_ hanti
    hnonneg hbound
  intro i hi
  exact hmem i (Finset.Ico_succ_right_eq_Icc a b ▸ hi)

/-! ## Exact Section 3.3 Integrals -/

private lemma integral_affine_of_le {a b u v : ℝ} (huv : u ≤ v) :
    ∫ x in u..v, (a * x + b) = a / 2 * (v ^ 2 - u ^ 2) + b * (v - u) := by
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun y : ℝ ↦ a / 2 * y ^ 2 + b * y) (a * x + b) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ a / 2 * y ^ 2) (a / 2 * (2 * x)) x :=
      (HasDerivAt.const_mul (a / 2) (hasDerivAt_pow 2 x)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ b * y) b x := hasDerivAt_const_mul b
    exact (h1.add h2).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ ↦ a * x + b) volume u v :=
    ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable u v
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
    (fun x hx ↦ (hderiv x (Set.uIcc_of_le huv ▸ hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x (Set.uIcc_of_le huv ▸ Set.Ioo_subset_Icc_self hx)) hint]
  ring

private lemma integral_abs_linear_sub {a b u v : ℝ} (ha : 0 < a)
    (hu : a * u ≤ b) (hv : b ≤ a * v) :
    ∫ x in u..v, |a * x - b| = ((b - a * u) ^ 2 + (a * v - b) ^ 2) / (2 * a) := by
  set r : ℝ := b / a
  have hur : u ≤ r := (le_div_iff₀ ha).mpr (by linarith)
  have hrv : r ≤ v := (div_le_iff₀ ha).mpr (by linarith)
  have hcont : Continuous (fun x : ℝ ↦ |a * x - b|) :=
    ((continuous_const.mul continuous_id).sub continuous_const).abs
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) u r) (hcont.intervalIntegrable (μ := volume) r v)
  rw [← hadd]
  have hleft : ∫ x in u..r, |a * x - b| = ∫ x in u..r, ((-a) * x + b) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hur] at hx
    have hle : a * x - b ≤ 0 := by
      have : a * x ≤ a * r := mul_le_mul_of_nonneg_left hx.2 ha.le
      have har : a * r = b := mul_div_cancel₀ b ha.ne'
      linarith
    rw [abs_of_nonpos hle]
    ring
  have hright : ∫ x in r..v, |a * x - b| = ∫ x in r..v, (a * x + (-b)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hrv] at hx
    have hge : 0 ≤ a * x - b := by
      have : a * r ≤ a * x := mul_le_mul_of_nonneg_left hx.1 ha.le
      have har : a * r = b := mul_div_cancel₀ b ha.ne'
      linarith
    rw [abs_of_nonneg hge]
    ring
  rw [hleft, hright, integral_affine_of_le hur, integral_affine_of_le hrv]
  dsimp only [r]
  field_simp [ha.ne']
  ring

/-- Exact integral of the linear row and column weight profile on `[0, (1 - t) / 4]`. -/
theorem integral_row_piece (t α : ℝ) (ht : t ≤ 1) :
    ∫ x in (0 : ℝ)..((1 - t) / 4), (-α * x + α * ((1 - t) / 4)) = α * (1 - t) ^ 2 / 32 := by
  have hle : (0 : ℝ) ≤ (1 - t) / 4 := by linarith
  rw [integral_affine_of_le hle]
  ring

/-- Exact integral of the linear main-diagonal weight profile `1 - α * x` on `[t / 2, 1 / α]`. -/
theorem integral_diag_piece (t α : ℝ) (hα : 0 < α) (ht : t / 2 ≤ 1 / α) :
    ∫ x in (t / 2)..(1 / α), (1 - α * x) = 1 / (2 * α) - t / 2 + α * t ^ 2 / 8 := by
  have hfun : ∀ x : ℝ, 1 - α * x = (-α) * x + 1 := fun x ↦ by ring
  simp_rw [hfun]
  rw [integral_affine_of_le ht]
  field_simp [hα.ne']
  ring

/-- Exact integral of the rising linear anti-diagonal hat profile `1 + α * x - α` on
`[1 - 1 / α, 1]`. -/
theorem integral_antidiag_hat_piece (α : ℝ) (hα : 0 < α) :
    ∫ x in (1 - 1 / α)..(1 : ℝ), (1 + α * x - α) = 1 / (2 * α) := by
  have hle : 1 - 1 / α ≤ 1 := by
    have : 0 < 1 / α := one_div_pos.mpr hα
    linarith
  have hfun : ∀ x : ℝ, 1 + α * x - α = α * x + (1 - α) := fun x ↦ by ring
  simp_rw [hfun]
  rw [integral_affine_of_le hle]
  field_simp [hα.ne']
  ring

/-- Exact unshifted anti-diagonal first-half integral of `|3 * x - m|` on `[0, m / 2]`. -/
theorem integral_antidiag_A_part1 (m : ℝ) (hm : 0 ≤ m) :
    ∫ x in (0 : ℝ)..(m / 2), |3 * x - m| = 5 * m ^ 2 / 24 := by
  rw [integral_abs_linear_sub (by norm_num) (by linarith) (by linarith)]
  ring

/-- Exact `+1`-shifted anti-diagonal `A` first-half integral for `3ℓ - (m + 1)`. -/
theorem integral_antidiag_A_part1_shift (m : ℝ) (hm : 2 ≤ m) :
    ∫ x in (0 : ℝ)..(m / 2), |3 * x - (m + 1)| = ((m + 1) ^ 2 + (m / 2 - 1) ^ 2) / 6 := by
  rw [integral_abs_linear_sub (by norm_num) (by linarith) (by linarith)]
  ring

/-- Exact `+1`-shifted anti-diagonal `A` second-half integral for `3ℓ - (2m + 1)`. -/
theorem integral_antidiag_A_part2_shift (m : ℝ) (hm : 2 ≤ m) :
    ∫ x in (m / 2)..m, |3 * x - (2 * m + 1)| = ((m / 2 + 1) ^ 2 + (m - 1) ^ 2) / 6 := by
  rw [integral_abs_linear_sub (by norm_num) (by linarith) (by linarith)]
  ring

/-- Combined `+1`-shifted anti-diagonal `A` integral identity. -/
theorem integral_antidiag_A_shift_add (m : ℝ) (hm : 2 ≤ m) :
    (∫ x in (0 : ℝ)..(m / 2), |3 * x - (m + 1)|) +
        (∫ x in (m / 2)..m, |3 * x - (2 * m + 1)|) =
      5 * m ^ 2 / 12 + 2 / 3 := by
  rw [integral_antidiag_A_part1_shift m hm, integral_antidiag_A_part2_shift m hm]
  ring

/-! ## Asymptotic Weight Functional `nielsenWeightFn` and Target Evaluation -/

/-- Asymptotic total-weight coefficient `f(t | α)` governing the `(n - 1)`-scaled sum of line
weights across rows, columns, diagonals, and antidiagonals. -/
noncomputable def nielsenWeightFn (t α : ℝ) : ℝ :=
  α / 4 * (1 - t) ^ 2 + (1 / α - t + α * t ^ 2 / 4) +
    (5 * α ^ 2 * t ^ 2 - 12 * α * t + 12) / (12 * α)

theorem nielsenWeightFn_def :
    nielsenWeightFn = fun t α ↦
      α / 4 * (1 - t) ^ 2 + (1 / α - t + α * t ^ 2 / 4) +
        (5 * α ^ 2 * t ^ 2 - 12 * α * t + 12) / (12 * α) := by rfl

@[simp, grind =]
theorem nielsenWeightFn_apply (t α : ℝ) :
    nielsenWeightFn t α =
      α / 4 * (1 - t) ^ 2 + (1 / α - t + α * t ^ 2 / 4) +
        (5 * α ^ 2 * t ^ 2 - 12 * α * t + 12) / (12 * α) := by rfl

/-- Expanded form of `nielsenWeightFn` matching the line-family integral decomposition when
`α ≠ 0`. -/
theorem nielsenWeightFn_eq_expanded (t α : ℝ) (hα : α ≠ 0) :
    nielsenWeightFn t α =
      α / 4 * (1 - t) ^ 2 + (1 / α - t + α * t ^ 2 / 4) + (5 * α * t ^ 2 / 12 - t + 1 / α) := by
  rw [nielsenWeightFn_apply]
  field_simp [hα]

/-- `nielsenWeightFn t α` is continuous in `t` for every fixed `α`. -/
theorem continuous_nielsenWeightFn (α : ℝ) : Continuous (fun t ↦ nielsenWeightFn t α) := by
  simp only [nielsenWeightFn_def]
  fun_prop

/-- Numerical upper bound `f(0.216 | 3.29) ≤ 0.78379`. -/
theorem nielsenWeightFn_eval_target_le :
    nielsenWeightFn (216 / 1000) (329 / 100) ≤ 78379 / 100000 := by
  rw [nielsenWeightFn_apply]
  norm_num

/-- Strict gap `f(0.216 | 3.29) < 1 - 0.216`. -/
theorem nielsenWeightFn_eval_target_lt :
    nielsenWeightFn (216 / 1000) (329 / 100) < 1 - (216 / 1000 : ℝ) := by
  linarith [nielsenWeightFn_eval_target_le]

/-- Combined target evaluation of `nielsenWeightFn` at `t = 0.216` and `α = 3.29`. -/
theorem nielsenWeightFn_eval_target :
    nielsenWeightFn (216 / 1000) (329 / 100) ≤ 78379 / 100000 ∧
      nielsenWeightFn (216 / 1000) (329 / 100) < 1 - (216 / 1000 : ℝ) :=
  ⟨nielsenWeightFn_eval_target_le, nielsenWeightFn_eval_target_lt⟩

end Papers.arxiv_2606_24400
