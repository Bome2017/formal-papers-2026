module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Yang, Yaping Mao, "Complete Resolution
   of the Butler-Costello-Graham Conjecture on Monochromatic Constellations", arXiv:2604.02115,
   https://arxiv.org/abs/2604.02115. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Uniform Residue-Class Riemann Sums on `[0, 1]`

This module formalizes Subsection 3.1 of Yang and Mao (arXiv:2604.02115) on uniform
residue-class Riemann sums for Lipschitz functions on `[0, 1]`, together with sup-norm and
Lipschitz closure helpers on `[0, 1]` and `[0, 1]^2` used in the discrete-to-continuous transfer,
proved under standard Lean axioms.

## Main declarations

- `residueSampleIndices`: integers `m ∈ {1, ..., n}` satisfying `m % D = r`.
- `residueRiemannSum`: residue-class Riemann sum `∑_{m ∈ residueSampleIndices D n r} f (m / n)`.
- `supNormOnIcc`: supremum norm of `|f|` on `Set.Icc 0 1`.
- `abs_integral_sub_div_mul_residueRiemannSum_le`: quantitative Voronoi-cell error bound for
  `(∫ t in 0..1, f t) - (D / n) * residueRiemannSum D n r f`.
- `abs_residueRiemannSum_sub_div_mul_integral_le`,
  `abs_residueRiemannSum_sub_div_mul_integral_le_of_bound`, `residueRiemannSum_uniform_bound`,
  `residueRiemannSum_isBigOWith`, `residueRiemannSum_isBigO`: uniform `O_f(1)` residue-class
  Riemann sum estimates, and `abs_card_residueSampleIndices_sub_div_le`.
- `lipschitzOnWith_const_add`, `lipschitzOnWith_const_sub`, `lipschitzOnWith_const_mul`,
  `lipschitzOnWith_div_const`, `lipschitzOnWith_mul_of_bounded`, `lipschitzOnWith_prod_finset`,
  `lipschitzOnWith_comp_convexComb`, `lipschitzOnWith_fst_section`,
  `lipschitzOnWith_integral_fst`: algebraic, composition, and integral Lipschitz helpers on
  `[0, 1]` and `[0, 1]^2`.

## Source correspondence

- `residueSampleIndices`, `residueRiemannSum`: sampling set `Y_r` and sum `T_r(f)` in
  Subsection 3.1 of `Ramsey_Minimal_Graphs.tex`.
- `abs_integral_sub_div_mul_residueRiemannSum_le`: Lemma `lem:Riemann`, equation
  `eq:Riemann-precise`.
- `abs_residueRiemannSum_sub_div_mul_integral_le`, `residueRiemannSum_uniform_bound`,
  `residueRiemannSum_isBigO`: Lemma `lem:Riemann`, equation `eq:Riemann-main`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_02115

open MeasureTheory Filter

/-! ### Sampling points and residue-class Riemann sums -/

/-- Indices `m ∈ {1, ..., n}` in the residue class `m ≡ r [MOD D]`. -/
@[expose] def residueSampleIndices (D n r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun m ↦ m % D = r)

theorem residueSampleIndices_def (D n r : ℕ) :
    residueSampleIndices D n r = (Finset.Icc 1 n).filter (fun m ↦ m % D = r) := rfl

@[simp]
theorem mem_residueSampleIndices_iff {D n r m : ℕ} :
    m ∈ residueSampleIndices D n r ↔ 1 ≤ m ∧ m ≤ n ∧ m % D = r := by
  simp [residueSampleIndices, and_assoc]

theorem residueSampleIndices_card_le (D n r : ℕ) :
    (residueSampleIndices D n r).card ≤ n := by
  calc
    (residueSampleIndices D n r).card ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ = n := by simp

theorem div_mem_Icc_of_mem_residueSampleIndices {D n r m : ℕ}
    (hm : m ∈ residueSampleIndices D n r) :
    ((m : ℝ) / n) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mem_residueSampleIndices_iff] at hm
  have hn1 : 1 ≤ n := hm.1.trans hm.2.1
  have hn : 0 < (n : ℝ) := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hn]
  exact_mod_cast hm.2.1

/-- Residue-class Riemann sum `∑_{1 ≤ m ≤ n, m % D = r} f (m / n)`. -/
@[expose] noncomputable def residueRiemannSum (D n r : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ m ∈ residueSampleIndices D n r, f ((m : ℝ) / n)

theorem residueRiemannSum_def (D n r : ℕ) (f : ℝ → ℝ) :
    residueRiemannSum D n r f = ∑ m ∈ residueSampleIndices D n r, f ((m : ℝ) / n) := rfl

@[simp]
theorem residueRiemannSum_zero_right (D r : ℕ) (f : ℝ → ℝ) :
    residueRiemannSum D 0 r f = 0 := by
  have h : residueSampleIndices D 0 r = ∅ := by
    ext m
    simp only [mem_residueSampleIndices_iff, Finset.notMem_empty, iff_false]
    omega
  simp [residueRiemannSum, h]

@[simp]
theorem residueRiemannSum_const_one (D n r : ℕ) :
    residueRiemannSum D n r (fun _ ↦ 1) = ((residueSampleIndices D n r).card : ℝ) := by
  simp [residueRiemannSum]

theorem abs_residueRiemannSum_le {D n r : ℕ} {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M) :
    |residueRiemannSum D n r f| ≤ ((residueSampleIndices D n r).card : ℝ) * M := by
  rw [residueRiemannSum_def]
  calc
    |∑ m ∈ residueSampleIndices D n r, f ((m : ℝ) / n)|
      ≤ ∑ m ∈ residueSampleIndices D n r, |f ((m : ℝ) / n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ residueSampleIndices D n r, M := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        exact hM _ (div_mem_Icc_of_mem_residueSampleIndices hm)
    _ = ((residueSampleIndices D n r).card : ℝ) * M := by simp

/-! ### Supremum norm on `[0, 1]` -/

/-- The supremum norm of `|f|` on the closed unit interval `[0, 1]`. -/
@[expose] noncomputable def supNormOnIcc (f : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |f t|) '' Set.Icc 0 1)

theorem supNormOnIcc_def (f : ℝ → ℝ) :
    supNormOnIcc f = sSup ((fun t ↦ |f t|) '' Set.Icc 0 1) := rfl

theorem supNormOnIcc_nonneg (f : ℝ → ℝ) : 0 ≤ supNormOnIcc f := by
  rw [supNormOnIcc_def]
  by_cases hbdd : BddAbove ((fun t ↦ |f t|) '' Set.Icc (0 : ℝ) 1)
  · have hmem : |f 0| ∈ (fun t ↦ |f t|) '' Set.Icc (0 : ℝ) 1 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    exact le_trans (abs_nonneg (f 0)) (le_csSup hbdd hmem)
  · rw [csSup_of_not_bddAbove hbdd, Real.sSup_empty]

theorem bddAbove_abs_image_Icc_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    BddAbove ((fun t ↦ |f t|) '' Set.Icc 0 1) :=
  (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove

theorem abs_le_supNormOnIcc_of_bddAbove {f : ℝ → ℝ}
    (hbdd : BddAbove ((fun t ↦ |f t|) '' Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |f t| ≤ supNormOnIcc f :=
  le_csSup hbdd ⟨t, ht, rfl⟩

theorem abs_le_supNormOnIcc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |f t| ≤ supNormOnIcc f :=
  abs_le_supNormOnIcc_of_bddAbove (bddAbove_abs_image_Icc_of_continuousOn hf) ht

theorem abs_le_supNormOnIcc_of_lipschitzOn {L : NNReal} {f : ℝ → ℝ}
    (hf : LipschitzOnWith L f (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |f t| ≤ supNormOnIcc f :=
  abs_le_supNormOnIcc hf.continuousOn ht

theorem supNormOnIcc_le_of_forall {f : ℝ → ℝ} {M : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M) :
    supNormOnIcc f ≤ M := by
  rw [supNormOnIcc_def]
  refine csSup_le ⟨|f 0|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

@[simp]
theorem supNormOnIcc_const (c : ℝ) : supNormOnIcc (fun _ ↦ c) = |c| := by
  refine le_antisymm (supNormOnIcc_le_of_forall fun _ _ ↦ le_rfl) ?_
  exact abs_le_supNormOnIcc continuousOn_const ⟨le_rfl, zero_le_one⟩

/-! ### Structure of residue-class sampling indices -/

private def firstResidue (D r : ℕ) : ℕ :=
  if r = 0 then D else r

private theorem firstResidue_pos {D r : ℕ} (hD : 0 < D) : 0 < firstResidue D r := by
  unfold firstResidue
  split_ifs with hr
  · exact hD
  · exact Nat.pos_of_ne_zero hr

private theorem firstResidue_le {D r : ℕ} (hr : r < D) : firstResidue D r ≤ D := by
  unfold firstResidue
  split_ifs
  · exact le_rfl
  · exact hr.le

private theorem firstResidue_mod {D r : ℕ} (hr : r < D) : firstResidue D r % D = r := by
  unfold firstResidue
  split_ifs with hr0
  · simp [hr0]
  · exact Nat.mod_eq_of_lt hr

private theorem pos_and_mod_eq_iff {D r m : ℕ} (hD : 0 < D) (hr : r < D) :
    (1 ≤ m ∧ m % D = r) ↔ ∃ j : ℕ, m = firstResidue D r + D * j := by
  constructor
  · rintro ⟨hm1, hmod⟩
    have hdiv := Nat.div_add_mod m D
    by_cases hr0 : r = 0
    · subst hr0
      have hdm : D ∣ m := Nat.dvd_of_mod_eq_zero hmod
      have hq : 0 < m / D := Nat.div_pos (Nat.le_of_dvd hm1 hdm) hD
      refine ⟨m / D - 1, ?_⟩
      have hmul : D * (m / D) = m := by omega
      have hfr : firstResidue D 0 = D := by simp [firstResidue]
      rw [hfr]
      calc
        m = D * (m / D) := hmul.symm
        _ = D * (1 + (m / D - 1)) := by congr 1; omega
        _ = D + D * (m / D - 1) := by ring
    · refine ⟨m / D, ?_⟩
      have hfr : firstResidue D r = r := by simp [firstResidue, hr0]
      rw [hfr]
      omega
  · rintro ⟨j, rfl⟩
    refine ⟨?_, ?_⟩
    · have := firstResidue_pos (r := r) hD
      omega
    · rw [Nat.add_mul_mod_self_left, firstResidue_mod hr]

private def residueSampleCount (D n r : ℕ) : ℕ :=
  if n < firstResidue D r then 0 else (n - firstResidue D r) / D + 1

private theorem firstResidue_add_mul_le_iff {D n r j : ℕ} (hD : 0 < D) :
    firstResidue D r + D * j ≤ n ↔ j < residueSampleCount D n r := by
  unfold residueSampleCount
  split_ifs with hlt
  · constructor
    · intro h; omega
    · intro h; exact absurd h (Nat.not_lt_zero _)
  · have hm : firstResidue D r ≤ n := Nat.le_of_not_lt hlt
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hD, mul_comm]
    omega

private theorem residueSampleIndices_eq_image {D n r : ℕ} (hD : 0 < D) (hr : r < D) :
    residueSampleIndices D n r =
      (Finset.range (residueSampleCount D n r)).image (fun j ↦ firstResidue D r + D * j) := by
  ext m
  rw [mem_residueSampleIndices_iff, Finset.mem_image]
  constructor
  · rintro ⟨hm1, hmn, hmod⟩
    obtain ⟨j, rfl⟩ := (pos_and_mod_eq_iff hD hr).1 ⟨hm1, hmod⟩
    refine ⟨j, Finset.mem_range.2 ((firstResidue_add_mul_le_iff hD).1 hmn), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    have hle : firstResidue D r + D * j ≤ n :=
      (firstResidue_add_mul_le_iff hD).2 (Finset.mem_range.1 hj)
    have hpm := (pos_and_mod_eq_iff hD hr).2 ⟨j, rfl⟩
    exact ⟨hpm.1, hle, hpm.2⟩

private theorem add_mul_injective {D : ℕ} (hD : 0 < D) (m₀ : ℕ) :
    Function.Injective (fun j ↦ m₀ + D * j) := by
  intro j₁ j₂ h
  exact Nat.mul_left_cancel hD (Nat.add_left_cancel h)

private theorem residueRiemannSum_eq_range {D n r : ℕ} (hD : 0 < D) (hr : r < D) (f : ℝ → ℝ) :
    residueRiemannSum D n r f =
      ∑ j ∈ Finset.range (residueSampleCount D n r),
        f (((firstResidue D r + D * j : ℕ) : ℝ) / n) := by
  rw [residueRiemannSum_def, residueSampleIndices_eq_image hD hr,
    Finset.sum_image (fun _ _ _ _ h ↦ add_mul_injective hD _ h)]

/-! ### Integral and Voronoi helper bounds -/

private theorem abs_integral_Icc_le_supNormOnIcc {L : NNReal} {f : ℝ → ℝ}
    (hf : LipschitzOnWith L f (Set.Icc 0 1)) :
    |∫ t in (0 : ℝ)..1, f t| ≤ supNormOnIcc f := by
  have hcont : ContinuousOn f (Set.Icc 0 1) := hf.continuousOn
  have hint : IntervalIntegrable (fun t ↦ |f t|) volume 0 1 :=
    hcont.abs.intervalIntegrable_of_Icc zero_le_one
  calc
    |∫ t in (0 : ℝ)..1, f t| ≤ ∫ t in (0 : ℝ)..1, |f t| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, supNormOnIcc f := by
      refine intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
        fun t ht ↦ abs_le_supNormOnIcc hcont ht
    _ = supNormOnIcc f := by simp

private theorem integral_abs_sub_le_half {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, |t - y₀| ≤ (1 : ℝ) / 2 := by
  have hy0 : 0 ≤ y₀ := hy₀.1
  have hy1 : y₀ ≤ 1 := hy₀.2
  have hint1 : IntervalIntegrable (fun t ↦ |t - y₀|) volume 0 y₀ :=
    (continuous_id.sub continuous_const).abs.intervalIntegrable 0 y₀
  have hint2 : IntervalIntegrable (fun t ↦ |t - y₀|) volume y₀ 1 :=
    (continuous_id.sub continuous_const).abs.intervalIntegrable y₀ 1
  have hleft : ∫ t in (0 : ℝ)..y₀, |t - y₀| = y₀ ^ 2 / 2 := by
    have hcongr : ∫ t in (0 : ℝ)..y₀, |t - y₀| = ∫ t in (0 : ℝ)..y₀, (y₀ - t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hy0] at ht
      rw [abs_of_nonpos (sub_nonpos.2 ht.2), neg_sub]
    have hid0 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 y₀ :=
      continuous_id.intervalIntegrable 0 y₀
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hid0]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_id]
    ring
  have hright : ∫ t in y₀..1, |t - y₀| = (1 - y₀) ^ 2 / 2 := by
    have hcongr : ∫ t in y₀..1, |t - y₀| = ∫ t in y₀..1, (t - y₀) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hy1] at ht
      exact abs_of_nonneg (sub_nonneg.2 ht.1)
    have hid1 : IntervalIntegrable (fun t : ℝ ↦ t) volume y₀ 1 :=
      continuous_id.intervalIntegrable y₀ 1
    rw [hcongr, intervalIntegral.integral_sub hid1 intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hleft, hright]
  nlinarith

private theorem voronoi_case_ge_two {D n r : ℕ} (hD : 0 < D) (hn : 0 < n) (hr : r < D)
    (hN2 : 2 ≤ residueSampleCount D n r) {L : NNReal} {f : ℝ → ℝ}
    (hf : LipschitzOnWith L f (Set.Icc 0 1)) :
    |(∫ t in (0 : ℝ)..1, f t) - ((D : ℝ) / n) * residueRiemannSum D n r f| ≤
      ((L : ℝ) + supNormOnIcc f) * ((D : ℝ) / n) := by
  set N := residueSampleCount D n r
  set m₀ := firstResidue D r
  set δ : ℝ := (D : ℝ) / n
  set M : ℝ := supNormOnIcc f
  have hn_pos : (0 : ℝ) < n := by positivity
  have hD_pos : (0 : ℝ) < D := by positivity
  have hM_nonneg : 0 ≤ M := supNormOnIcc_nonneg f
  have hm₀_pos : 0 < m₀ := firstResidue_pos hD
  have hm₀_le_D : m₀ ≤ D := firstResidue_le hr
  have hm₀_le_n : m₀ ≤ n := by
    by_contra hlt
    have h0 : residueSampleCount D n r = 0 := by
      simp [residueSampleCount, m₀, Nat.lt_of_not_ge hlt]
    change N = 0 at h0
    omega
  have hN_eq : N = (n - m₀) / D + 1 := by
    change residueSampleCount D n r = (n - m₀) / D + 1
    simp [residueSampleCount, m₀, Nat.not_lt.2 hm₀_le_n]
  let y : ℕ → ℝ := fun j ↦ ((m₀ + D * j : ℕ) : ℝ) / n
  let m : ℕ → ℝ := fun j ↦
    if j = 0 then 0 else if j < N then (y (j - 1) + y j) / 2 else 1
  have hm_zero : m 0 = 0 := rfl
  have hm_N : m N = 1 := by
    have hN0 : N ≠ 0 := by omega
    simp [m, hN0]
  have hy_step : ∀ j : ℕ, y (j + 1) - y j = δ := by
    intro j
    simp only [y, δ, Nat.cast_add, Nat.cast_mul]
    ring
  have hy0_pos : 0 < y 0 := by
    simp only [y, mul_zero, add_zero]
    positivity
  have hy0_le_δ : y 0 ≤ δ := by
    simp only [y, δ, mul_zero, add_zero]
    gcongr
  have hy_last_le_one : y (N - 1) ≤ 1 := by
    have hmul := Nat.mul_div_le (n - m₀) D
    have hle : m₀ + D * (N - 1) ≤ n := by
      rw [hN_eq, Nat.add_sub_cancel]
      omega
    rw [show y (N - 1) = ((m₀ + D * (N - 1) : ℕ) : ℝ) / n from rfl, div_le_one hn_pos]
    exact_mod_cast hle
  have h_one_sub_hy_last : 1 - y (N - 1) < δ := by
    have hlt_mul : n - m₀ < D * N := by
      rw [hN_eq]
      exact Nat.lt_mul_div_succ (n - m₀) hD
    have hlt : n < m₀ + D * (N - 1) + D := by
      have hDN : D * N = D * (N - 1) + D := by
        calc
          D * N = D * ((N - 1) + 1) := by congr 1; omega
          _ = D * (N - 1) + D := by ring
      omega
    have hlt_real : (n : ℝ) < ((m₀ + D * (N - 1) : ℕ) : ℝ) + D := by exact_mod_cast hlt
    have hsub : 1 - y (N - 1) = ((n : ℝ) - ((m₀ + D * (N - 1) : ℕ) : ℝ)) / n := by
      simp only [y]
      field_simp
    rw [hsub]
    exact div_lt_div_of_pos_right (by linarith) hn_pos
  have hy_mem_Icc : ∀ j < N, y j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j hj
    have hj_le : j ≤ N - 1 := Nat.le_pred_of_lt hj
    have hyj_le : y j ≤ y (N - 1) := by
      simp only [y]
      gcongr
    exact ⟨by simp only [y]; positivity, hyj_le.trans hy_last_le_one⟩
  have hm_le_y : ∀ j < N, m j ≤ y j := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      simpa [hm_zero] using hy0_pos.le
    · simp only [m, hj0, ↓reduceIte, hj]
      have hprev : y (j - 1) < y j := by
        have hstep := hy_step (j - 1)
        have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
        rw [hj1] at hstep
        linarith
      linarith
  have hy_le_m_succ : ∀ j < N, y j ≤ m (j + 1) := by
    intro j hj
    by_cases hsucc : j + 1 < N
    · have hj1_ne : j + 1 ≠ 0 := Nat.succ_ne_zero j
      simp only [m, hj1_ne, ↓reduceIte, hsucc, Nat.add_sub_cancel]
      have hstep := hy_step j
      linarith
    · have hj_last : j + 1 = N := by omega
      rw [hj_last, hm_N]
      exact (hy_mem_Icc j hj).2
  have hm_nonneg : ∀ j ≤ N, 0 ≤ m j := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hm_N]; exact zero_le_one
    · by_cases hj0 : j = 0
      · subst hj0; rw [hm_zero]
      · simp only [m, hj0, ↓reduceIte, hlt]
        have h1 : 0 ≤ y (j - 1) := by simp only [y]; positivity
        have h2 : 0 ≤ y j := by simp only [y]; positivity
        linarith
  have hm_le_one : ∀ j ≤ N, m j ≤ 1 := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [hm_N]
    · by_cases hj0 : j = 0
      · subst hj0; rw [hm_zero]; exact zero_le_one
      · simp only [m, hj0, ↓reduceIte, hlt]
        have h1 : y (j - 1) ≤ 1 := (hy_mem_Icc (j - 1) (by omega)).2
        have h2 : y j ≤ 1 := (hy_mem_Icc j hlt).2
        linarith
  have hm_mono : ∀ j < N, m j ≤ m (j + 1) := fun j hj ↦ (hm_le_y j hj).trans (hy_le_m_succ j hj)
  have ht_dist : ∀ j < N, ∀ t ∈ Set.Icc (m j) (m (j + 1)), |t - y j| ≤ δ := by
    intro j hj t ht
    have hlow : y j - m j ≤ δ := by
      by_cases hj0 : j = 0
      · subst hj0
        simpa [hm_zero] using hy0_le_δ
      · simp only [m, hj0, ↓reduceIte, hj]
        have hstep := hy_step (j - 1)
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] at hstep
        linarith
    have hhigh : m (j + 1) - y j ≤ δ := by
      by_cases hsucc : j + 1 < N
      · simp only [m, Nat.succ_ne_zero, ↓reduceIte, hsucc, Nat.add_sub_cancel]
        have hstep := hy_step j
        linarith
      · have hj_last : j = N - 1 := by omega
        have hN_pos : j + 1 = N := by omega
        rw [hN_pos, hm_N, hj_last]
        exact h_one_sub_hy_last.le
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hcell_dev : ∀ j < N,
      |(m (j + 1) - m j) - δ| ≤
        (if j = 0 then δ / 2 else 0) + (if j = N - 1 then δ / 2 else 0) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      have h1lt : 1 < N := by omega
      have hN1ne : 0 ≠ N - 1 := by omega
      simp only [hm_zero, sub_zero, m, Nat.succ_ne_zero, ↓reduceIte, h1lt, hN1ne, add_zero]
      have hy1 : y 1 = y 0 + δ := by linarith [hy_step 0]
      rw [hy1]
      have : |(y 0 + (y 0 + δ)) / 2 - δ| = |y 0 - δ / 2| := by ring_nf
      rw [this, abs_le]
      constructor <;> linarith [hy0_pos, hy0_le_δ]
    · by_cases hlast : j = N - 1
      · subst hlast
        have hN1_lt : N - 1 < N := by omega
        have hN_eq' : N - 1 + 1 = N := by omega
        rw [hN_eq', hm_N]
        simp only [hj0, ↓reduceIte, m, hN1_lt, show N - 1 - 1 = N - 2 by omega]
        have hprev : y (N - 2) = y (N - 1) - δ := by
          have hstep := hy_step (N - 2)
          have h21 : N - 2 + 1 = N - 1 := by omega
          rw [h21] at hstep
          linarith
        rw [hprev]
        have : |1 - (y (N - 1) - δ + y (N - 1)) / 2 - δ| = |(1 - y (N - 1)) - δ / 2| := by
          ring_nf
        rw [this, abs_le]
        constructor <;> linarith [hy_last_le_one, h_one_sub_hy_last]
      · have hsucc : j + 1 < N := by omega
        simp only [hj0, hlast, ↓reduceIte, add_zero, m, Nat.succ_ne_zero, hsucc, hj,
          Nat.add_sub_cancel]
        have h1 : y (j + 1) = y j + δ := by linarith [hy_step j]
        have h2 : y (j - 1) = y j - δ := by
          have hstep := hy_step (j - 1)
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] at hstep
          linarith
        rw [h1, h2]
        have : ((y j + (y j + δ)) / 2 - (y j - δ + y j) / 2) - δ = 0 := by ring
        rw [this, abs_zero]
  have hsum_dev : ∑ j ∈ Finset.range N, |(m (j + 1) - m j) - δ| ≤ δ := by
    calc
      ∑ j ∈ Finset.range N, |(m (j + 1) - m j) - δ|
        ≤ ∑ j ∈ Finset.range N,
            ((if j = 0 then δ / 2 else 0) + (if j = N - 1 then δ / 2 else 0)) :=
          Finset.sum_le_sum fun j hj ↦ hcell_dev j (Finset.mem_range.1 hj)
      _ = (∑ j ∈ Finset.range N, if j = 0 then δ / 2 else 0) +
            (∑ j ∈ Finset.range N, if j = N - 1 then δ / 2 else 0) := Finset.sum_add_distrib
      _ = δ / 2 + δ / 2 := by
          rw [Finset.sum_ite_eq' (Finset.range N) 0 (fun _ ↦ δ / 2),
            Finset.sum_ite_eq' (Finset.range N) (N - 1) (fun _ ↦ δ / 2)]
          have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.2 (by omega)
          have hlast_mem : N - 1 ∈ Finset.range N := Finset.mem_range.2 (by omega)
          simp [h0_mem, hlast_mem]
      _ = δ := by ring
  have hcont : ContinuousOn f (Set.Icc 0 1) := hf.continuousOn
  have hsub_Icc : ∀ j < N, Set.Icc (m j) (m (j + 1)) ⊆ Set.Icc 0 1 := by
    intro j hj t ht
    exact ⟨(hm_nonneg j (by omega)).trans ht.1, ht.2.trans (hm_le_one (j + 1) (by omega))⟩
  have hint_sub : ∀ j < N, IntervalIntegrable f volume (m j) (m (j + 1)) := by
    intro j hj
    exact (hcont.mono (hsub_Icc j hj)).intervalIntegrable_of_Icc (hm_mono j hj)
  have hint_split :
      (∫ t in (0 : ℝ)..1, f t) = ∑ j ∈ Finset.range N, ∫ t in m j..m (j + 1), f t := by
    rw [← hm_zero, ← hm_N]
    exact (intervalIntegral.sum_integral_adjacent_intervals hint_sub).symm
  have hRiem : residueRiemannSum D n r f = ∑ j ∈ Finset.range N, f (y j) :=
    residueRiemannSum_eq_range hD hr f
  have hstep1 :
      |(∫ t in (0 : ℝ)..1, f t) - ∑ j ∈ Finset.range N, (m (j + 1) - m j) * f (y j)| ≤
        (L : ℝ) * δ := by
    rw [hint_split, ← Finset.sum_sub_distrib]
    calc
      |∑ j ∈ Finset.range N, ((∫ t in m j..m (j + 1), f t) - (m (j + 1) - m j) * f (y j))|
        ≤ ∑ j ∈ Finset.range N, |(∫ t in m j..m (j + 1), f t) - (m (j + 1) - m j) * f (y j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range N, (m (j + 1) - m j) * ((L : ℝ) * δ) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hconst : (m (j + 1) - m j) * f (y j) = ∫ _t in m j..m (j + 1), f (y j) := by
            simp [intervalIntegral.integral_const]
          rw [hconst, ← intervalIntegral.integral_sub (hint_sub j hj) intervalIntegrable_const]
          have hint_abs : IntervalIntegrable (fun t ↦ |f t - f (y j)|) volume (m j) (m (j + 1)) :=
            ((hcont.mono (hsub_Icc j hj)).sub continuousOn_const).abs.intervalIntegrable_of_Icc
              (hm_mono j hj)
          calc
            |∫ t in m j..m (j + 1), (f t - f (y j))|
              ≤ ∫ t in m j..m (j + 1), |f t - f (y j)| :=
                intervalIntegral.abs_integral_le_integral_abs (hm_mono j hj)
            _ ≤ ∫ _t in m j..m (j + 1), (L : ℝ) * δ := by
                refine intervalIntegral.integral_mono_on (hm_mono j hj) hint_abs
                  intervalIntegrable_const fun t ht ↦ ?_
                have hdist : dist (f t) (f (y j)) ≤ (L : ℝ) * dist t (y j) :=
                  hf.dist_le_mul t (hsub_Icc j hj ht) (y j) (hy_mem_Icc j hj)
                rw [Real.dist_eq, Real.dist_eq] at hdist
                exact hdist.trans (mul_le_mul_of_nonneg_left (ht_dist j hj t ht) L.coe_nonneg)
            _ = (m (j + 1) - m j) * ((L : ℝ) * δ) := by simp; ring
      _ = (∑ j ∈ Finset.range N, (m (j + 1) - m j)) * ((L : ℝ) * δ) :=
          (Finset.sum_mul _ _ _).symm
      _ = (m N - m 0) * ((L : ℝ) * δ) := by rw [Finset.sum_range_sub m N]
      _ = (L : ℝ) * δ := by rw [hm_N, hm_zero, sub_zero, one_mul]
  have hstep2 :
      |∑ j ∈ Finset.range N, (m (j + 1) - m j) * f (y j) - δ * residueRiemannSum D n r f| ≤
        M * δ := by
    rw [hRiem, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      |∑ j ∈ Finset.range N, ((m (j + 1) - m j) * f (y j) - δ * f (y j))|
        ≤ ∑ j ∈ Finset.range N, |(m (j + 1) - m j) * f (y j) - δ * f (y j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range N, |(m (j + 1) - m j) - δ| * M := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [← sub_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le_supNormOnIcc hcont (hy_mem_Icc j hj))
            (abs_nonneg _)
      _ = (∑ j ∈ Finset.range N, |(m (j + 1) - m j) - δ|) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ δ * M := mul_le_mul_of_nonneg_right hsum_dev hM_nonneg
      _ = M * δ := mul_comm δ M
  have hsplit :
      (∫ t in (0 : ℝ)..1, f t) - δ * residueRiemannSum D n r f =
        ((∫ t in (0 : ℝ)..1, f t) - ∑ j ∈ Finset.range N, (m (j + 1) - m j) * f (y j)) +
          (∑ j ∈ Finset.range N, (m (j + 1) - m j) * f (y j) - δ * residueRiemannSum D n r f) := by
    ring
  rw [hsplit]
  calc
    |((∫ t in (0 : ℝ)..1, f t) - ∑ j ∈ Finset.range N, (m (j + 1) - m j) * f (y j)) +
        (∑ j ∈ Finset.range N, (m (j + 1) - m j) * f (y j) - δ * residueRiemannSum D n r f)|
      ≤ |(∫ t in (0 : ℝ)..1, f t) - ∑ j ∈ Finset.range N, (m (j + 1) - m j) * f (y j)| +
          |∑ j ∈ Finset.range N, (m (j + 1) - m j) * f (y j) - δ * residueRiemannSum D n r f| :=
        abs_add_le _ _
    _ ≤ (L : ℝ) * δ + M * δ := add_le_add hstep1 hstep2
    _ = ((L : ℝ) + M) * δ := (add_mul _ _ _).symm

/-! ### Main residue-class Riemann sum estimates -/

/-- Quantitative uniform residue-class Riemann sum error bound on `[0, 1]`. -/
theorem abs_integral_sub_div_mul_residueRiemannSum_le {D n r : ℕ} (hD : 0 < D) (hn : 0 < n)
    (hr : r < D) {L : NNReal} {f : ℝ → ℝ} (hf : LipschitzOnWith L f (Set.Icc 0 1)) :
    |(∫ t in (0 : ℝ)..1, f t) - ((D : ℝ) / n) * residueRiemannSum D n r f| ≤
      ((L : ℝ) + supNormOnIcc f) * ((D : ℝ) / n) := by
  set N := residueSampleCount D n r
  set m₀ := firstResidue D r
  set δ : ℝ := (D : ℝ) / n
  set M : ℝ := supNormOnIcc f
  have hn_pos : (0 : ℝ) < n := by positivity
  have hM_nonneg : 0 ≤ M := supNormOnIcc_nonneg f
  have hLM_nonneg : 0 ≤ (L : ℝ) + M := add_nonneg L.coe_nonneg hM_nonneg
  by_cases hN0 : N = 0
  · have hn_lt_m₀ : n < m₀ := by
      by_contra hge
      have h0 : residueSampleCount D n r = 0 := hN0
      unfold residueSampleCount at h0
      simp only [show ¬(n < firstResidue D r) from hge, ↓reduceIte] at h0
      exact Nat.succ_ne_zero _ h0
    have hn_lt_D : (n : ℝ) < D := by exact_mod_cast hn_lt_m₀.trans_le (firstResidue_le hr)
    have h_gt_one : 1 < δ := (one_lt_div hn_pos).2 hn_lt_D
    have hRiem0 : residueRiemannSum D n r f = 0 := by
      rw [residueRiemannSum_eq_range hD hr f, show residueSampleCount D n r = 0 from hN0]
      simp
    rw [hRiem0, mul_zero, sub_zero]
    calc
      |∫ t in (0 : ℝ)..1, f t| ≤ M := abs_integral_Icc_le_supNormOnIcc hf
      _ ≤ ((L : ℝ) + M) * 1 := by linarith [L.coe_nonneg]
      _ ≤ ((L : ℝ) + M) * δ := mul_le_mul_of_nonneg_left h_gt_one.le hLM_nonneg
  · by_cases hN1 : N = 1
    · have hm₀_le_n : m₀ ≤ n := by
        by_contra hlt
        have h1 : residueSampleCount D n r = 1 := hN1
        unfold residueSampleCount at h1
        simp only [show n < firstResidue D r from Nat.lt_of_not_ge hlt, ↓reduceIte] at h1
        exact Nat.zero_ne_add_one 0 h1
      have hdiv0 : (n - m₀) / D = 0 := by
        have h1 : residueSampleCount D n r = 1 := hN1
        unfold residueSampleCount at h1
        simp only [show ¬(n < firstResidue D r) from Nat.not_lt.2 hm₀_le_n, ↓reduceIte] at h1
        change (n - m₀) / D + 1 = 1 at h1
        omega
      have hn_lt_2D : (n : ℝ) < 2 * D := by
        have hsub_lt : n - m₀ < D := (Nat.div_eq_zero_iff.1 hdiv0).resolve_left hD.ne'
        have hm₀_le_D : m₀ ≤ D := firstResidue_le hr
        have hnat : n < 2 * D := by omega
        exact_mod_cast hnat
      have hδ_half : (1 : ℝ) / 2 ≤ δ := by
        have : (1 : ℝ) / 2 < δ := by
          rw [div_lt_div_iff₀ (by norm_num) hn_pos]
          linarith
        exact this.le
      let y₀ : ℝ := (m₀ : ℝ) / n
      have hy₀_mem : y₀ ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, (div_le_one hn_pos).2 ?_⟩
        exact_mod_cast hm₀_le_n
      have hRiem1 : residueRiemannSum D n r f = f y₀ := by
        rw [residueRiemannSum_eq_range hD hr f, show residueSampleCount D n r = 1 from hN1]
        simp [y₀, m₀]
      rw [hRiem1]
      have hsplit :
          (∫ t in (0 : ℝ)..1, f t) - δ * f y₀ =
            (∫ t in (0 : ℝ)..1, (f t - f y₀)) + (1 - δ) * f y₀ := by
        rw [intervalIntegral.integral_sub (hf.continuousOn.intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const]
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
        ring
      have hint_abs : IntervalIntegrable (fun t ↦ |f t - f y₀|) volume 0 1 :=
        ((hf.continuousOn.sub continuousOn_const).abs).intervalIntegrable_of_Icc zero_le_one
      have hint_dist : IntervalIntegrable (fun t ↦ (L : ℝ) * |t - y₀|) volume 0 1 :=
        (continuous_const.mul (continuous_id.sub continuous_const).abs).intervalIntegrable 0 1
      have hterm1 : |∫ t in (0 : ℝ)..1, (f t - f y₀)| ≤ (L : ℝ) * δ := by
        calc
          |∫ t in (0 : ℝ)..1, (f t - f y₀)| ≤ ∫ t in (0 : ℝ)..1, |f t - f y₀| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
          _ ≤ ∫ t in (0 : ℝ)..1, (L : ℝ) * |t - y₀| := by
            refine intervalIntegral.integral_mono_on zero_le_one hint_abs hint_dist fun t ht ↦ ?_
            have hdist := hf.dist_le_mul t ht y₀ hy₀_mem
            simpa only [Real.dist_eq] using hdist
          _ = (L : ℝ) * ∫ t in (0 : ℝ)..1, |t - y₀| := intervalIntegral.integral_const_mul _ _
          _ ≤ (L : ℝ) * (1 / 2) :=
            mul_le_mul_of_nonneg_left (integral_abs_sub_le_half hy₀_mem) L.coe_nonneg
          _ ≤ (L : ℝ) * δ := mul_le_mul_of_nonneg_left hδ_half L.coe_nonneg
      have hterm2 : |(1 - δ) * f y₀| ≤ M * δ := by
        rw [abs_mul]
        have h1δ : |1 - δ| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
        calc
          |1 - δ| * |f y₀| ≤ δ * M :=
            mul_le_mul h1δ (abs_le_supNormOnIcc hf.continuousOn hy₀_mem) (abs_nonneg _)
              (by linarith)
          _ = M * δ := mul_comm δ M
      rw [hsplit]
      calc
        |(∫ t in (0 : ℝ)..1, (f t - f y₀)) + (1 - δ) * f y₀|
          ≤ |∫ t in (0 : ℝ)..1, (f t - f y₀)| + |(1 - δ) * f y₀| := abs_add_le _ _
        _ ≤ (L : ℝ) * δ + M * δ := add_le_add hterm1 hterm2
        _ = ((L : ℝ) + M) * δ := (add_mul _ _ _).symm
    · have hN2 : 2 ≤ N := by omega
      exact voronoi_case_ge_two hD hn hr hN2 hf

/-- Rescaled residue-class Riemann sum error bound on `[0, 1]`, uniform in `n` and `r`. -/
theorem abs_residueRiemannSum_sub_div_mul_integral_le {D n r : ℕ} (hD : 0 < D) (hn : 0 < n)
    (hr : r < D) {L : NNReal} {f : ℝ → ℝ} (hf : LipschitzOnWith L f (Set.Icc 0 1)) :
    |residueRiemannSum D n r f - ((n : ℝ) / D) * (∫ t in (0 : ℝ)..1, f t)| ≤
      (L : ℝ) + supNormOnIcc f := by
  have hD_pos : (0 : ℝ) < D := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hscale_nonneg : 0 ≤ (n : ℝ) / D := by positivity
  have hid :
      residueRiemannSum D n r f - ((n : ℝ) / D) * (∫ t in (0 : ℝ)..1, f t) =
        -((n : ℝ) / D) *
          ((∫ t in (0 : ℝ)..1, f t) - ((D : ℝ) / n) * residueRiemannSum D n r f) := by
    field_simp
    ring
  rw [hid, abs_mul, abs_neg, abs_of_nonneg hscale_nonneg]
  calc
    ((n : ℝ) / D) * |(∫ t in (0 : ℝ)..1, f t) - ((D : ℝ) / n) * residueRiemannSum D n r f|
      ≤ ((n : ℝ) / D) * (((L : ℝ) + supNormOnIcc f) * ((D : ℝ) / n)) :=
        mul_le_mul_of_nonneg_left
          (abs_integral_sub_div_mul_residueRiemannSum_le hD hn hr hf) hscale_nonneg
    _ = (L : ℝ) + supNormOnIcc f := by field_simp

/-- Rescaled residue-class Riemann sum error bound using an explicit uniform bound `|f t| ≤ M` on
`[0, 1]`. -/
theorem abs_residueRiemannSum_sub_div_mul_integral_le_of_bound {D n r : ℕ} (hD : 0 < D)
    (hn : 0 < n) (hr : r < D) {L : NNReal} {f : ℝ → ℝ} {M : ℝ}
    (hf : LipschitzOnWith L f (Set.Icc 0 1)) (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M) :
    |residueRiemannSum D n r f - ((n : ℝ) / D) * (∫ t in (0 : ℝ)..1, f t)| ≤ (L : ℝ) + M :=
  (abs_residueRiemannSum_sub_div_mul_integral_le hD hn hr hf).trans
    (add_le_add_right (supNormOnIcc_le_of_forall hM) _)

/-- Uniform `O_f(1)` bound for the residue-class Riemann sum over all `n ≥ 1` and `r < D`. -/
theorem residueRiemannSum_uniform_bound {D : ℕ} (hD : 0 < D) {L : NNReal} {f : ℝ → ℝ}
    (hf : LipschitzOnWith L f (Set.Icc 0 1)) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ r : ℕ, r < D →
      |residueRiemannSum D n r f - ((n : ℝ) / D) * (∫ t in (0 : ℝ)..1, f t)| ≤ C :=
  ⟨(L : ℝ) + supNormOnIcc f,
    fun _ hn _ hr ↦ abs_residueRiemannSum_sub_div_mul_integral_le hD hn hr hf⟩

/-- Asymptotic `IsBigOWith` version of the residue-class Riemann sum estimate with constant
`(L : ℝ) + supNormOnIcc f` independent of `r`. -/
theorem residueRiemannSum_isBigOWith {D r : ℕ} (hD : 0 < D) (hr : r < D) {L : NNReal} {f : ℝ → ℝ}
    (hf : LipschitzOnWith L f (Set.Icc 0 1)) :
    Asymptotics.IsBigOWith ((L : ℝ) + supNormOnIcc f) atTop
      (fun n : ℕ ↦ residueRiemannSum D n r f - ((n : ℝ) / D) * (∫ t in (0 : ℝ)..1, f t))
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigOWith.of_bound ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [Real.norm_eq_abs, norm_one, mul_one] using
    abs_residueRiemannSum_sub_div_mul_integral_le hD hn hr hf

/-- Asymptotic `=O[atTop] 1` version of the residue-class Riemann sum estimate. -/
theorem residueRiemannSum_isBigO {D r : ℕ} (hD : 0 < D) (hr : r < D) {L : NNReal} {f : ℝ → ℝ}
    (hf : LipschitzOnWith L f (Set.Icc 0 1)) :
    (fun n : ℕ ↦ residueRiemannSum D n r f - ((n : ℝ) / D) * (∫ t in (0 : ℝ)..1, f t))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  (residueRiemannSum_isBigOWith hD hr hf).isBigO

/-- Uniform bound `|(residueSampleIndices D n r).card - n / D| ≤ 1` on the residue-class sample
count. -/
theorem abs_card_residueSampleIndices_sub_div_le {D n r : ℕ} (hD : 0 < D) (hr : r < D) :
    |((residueSampleIndices D n r).card : ℝ) - (n : ℝ) / D| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : residueSampleIndices D 0 r = ∅ := by
      ext m
      simp only [mem_residueSampleIndices_iff, Finset.notMem_empty, iff_false]
      omega
    simp [hempty]
  · have hconst : LipschitzOnWith (0 : NNReal) (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1) :=
      (LipschitzWith.const (1 : ℝ)).lipschitzOnWith
    have h := abs_residueRiemannSum_sub_div_mul_integral_le hD hn hr hconst
    simpa using h

/-! ### Lipschitz helpers on `[0, 1]` and `[0, 1]^2` -/

/-- Adding a constant on the left preserves `LipschitzOnWith` with the same constant. -/
theorem lipschitzOnWith_const_add {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {f : α → ℝ} {K : NNReal} (c : ℝ) (hf : LipschitzOnWith K f s) :
    LipschitzOnWith K (fun x ↦ c + f x) s := by
  simpa only [zero_add] using ((LipschitzWith.const c).lipschitzOnWith (s := s)).add hf

/-- Subtracting from a constant preserves `LipschitzOnWith` with the same constant. -/
theorem lipschitzOnWith_const_sub {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {f : α → ℝ} {K : NNReal} (c : ℝ) (hf : LipschitzOnWith K f s) :
    LipschitzOnWith K (fun x ↦ c - f x) s := by
  simpa only [zero_add] using ((LipschitzWith.const c).lipschitzOnWith (s := s)).sub hf

/-- Scalar multiplication by `c` scales the Lipschitz constant by `‖c‖₊`. -/
theorem lipschitzOnWith_const_mul {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {f : α → ℝ} {K : NNReal} (c : ℝ) (hf : LipschitzOnWith K f s) :
    LipschitzOnWith (‖c‖₊ * K) (fun x ↦ c * f x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul]
  calc
    |c| * |f x - f y| ≤ |c| * ((K : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hf.dist_le_mul x hx y hy)
        (abs_nonneg c)
    _ = ((‖c‖₊ * K : NNReal) : ℝ) * dist x y := by
      simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_assoc]

/-- Division by a constant `c` scales the Lipschitz constant by `‖c⁻¹‖₊`. -/
theorem lipschitzOnWith_div_const {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {f : α → ℝ} {K : NNReal} (c : ℝ) (hf : LipschitzOnWith K f s) :
    LipschitzOnWith (‖c⁻¹‖₊ * K) (fun x ↦ f x / c) s := by
  simpa only [div_eq_mul_inv, mul_comm] using lipschitzOnWith_const_mul c⁻¹ hf

/-- Product of two Lipschitz and uniformly bounded functions on `s` is Lipschitz on `s`. -/
theorem lipschitzOnWith_mul_of_bounded {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {f g : α → ℝ} {Kf Kg Bf Bg : NNReal}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s)
    (hbf : ∀ x ∈ s, |f x| ≤ (Bf : ℝ)) (hbg : ∀ x ∈ s, |g x| ≤ (Bg : ℝ)) :
    LipschitzOnWith (Bf * Kg + Bg * Kf) (fun x ↦ f x * g x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq]
  have hid : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [hid]
  have h1 : |f x * (g x - g y)| ≤ (Bf : ℝ) * ((Kg : ℝ) * dist x y) := by
    rw [abs_mul]
    exact mul_le_mul (hbf x hx) (by simpa only [Real.dist_eq] using hg.dist_le_mul x hx y hy)
      (abs_nonneg _) Bf.coe_nonneg
  have h2 : |(f x - f y) * g y| ≤ (Bg : ℝ) * ((Kf : ℝ) * dist x y) := by
    rw [abs_mul, mul_comm |f x - f y|]
    exact mul_le_mul (hbg y hy) (by simpa only [Real.dist_eq] using hf.dist_le_mul x hx y hy)
      (abs_nonneg _) Bg.coe_nonneg
  calc
    |f x * (g x - g y) + (f x - f y) * g y|
      ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ ≤ (Bf : ℝ) * ((Kg : ℝ) * dist x y) + (Bg : ℝ) * ((Kf : ℝ) * dist x y) := add_le_add h1 h2
    _ = ((Bf * Kg + Bg * Kf : NNReal) : ℝ) * dist x y := by
        simp only [NNReal.coe_add, NNReal.coe_mul]
        ring

/-- Product of two Lipschitz functions bounded in `[-1, 1]` on `s` has constant `Kf + Kg`. -/
theorem lipschitzOnWith_mul_of_abs_le_one {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {f g : α → ℝ} {Kf Kg : NNReal}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s)
    (hbf : ∀ x ∈ s, |f x| ≤ 1) (hbg : ∀ x ∈ s, |g x| ≤ 1) :
    LipschitzOnWith (Kf + Kg) (fun x ↦ f x * g x) s := by
  have hmul := lipschitzOnWith_mul_of_bounded (Bf := 1) (Bg := 1) hf hg
    (by simpa using hbf) (by simpa using hbg)
  simpa only [one_mul, add_comm] using hmul

/-- A finite product of functions bounded by `1` in absolute value on `s` is bounded by `1`. -/
theorem abs_finset_prod_le_one {α ι : Type*} {s : Set α} (t : Finset ι)
    {f : ι → α → ℝ} (hb : ∀ i ∈ t, ∀ x ∈ s, |f i x| ≤ 1) {x : α} (hx : x ∈ s) :
    |∏ i ∈ t, f i x| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) (fun i hi ↦ hb i hi x hx)

/-- Finite product of Lipschitz functions bounded by `1` in absolute value on `s`. -/
theorem lipschitzOnWith_prod_finset_of_abs_le_one {α ι : Type*} [PseudoMetricSpace α]
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ} {K : ι → NNReal}
    (hf : ∀ i ∈ t, LipschitzOnWith (K i) (f i) s)
    (hb : ∀ i ∈ t, ∀ x ∈ s, |f i x| ≤ 1) :
    LipschitzOnWith (∑ i ∈ t, K i) (fun x ↦ ∏ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction with
  | empty =>
      simpa only [Finset.sum_empty, Finset.prod_empty] using
        ((LipschitzWith.const (1 : ℝ)).lipschitzOnWith (s := s))
  | insert a u ha ih =>
      have hfa : LipschitzOnWith (K a) (f a) s := hf a (Finset.mem_insert_self a u)
      have hfu : LipschitzOnWith (∑ i ∈ u, K i) (fun x ↦ ∏ i ∈ u, f i x) s :=
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
      have hba : ∀ x ∈ s, |f a x| ≤ 1 := hb a (Finset.mem_insert_self a u)
      have hbu : ∀ x ∈ s, |∏ i ∈ u, f i x| ≤ 1 :=
        fun x hx ↦ abs_finset_prod_le_one u (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)) hx
      simpa only [Finset.sum_insert ha, Finset.prod_insert ha] using
        lipschitzOnWith_mul_of_abs_le_one hfa hfu hba hbu

/-- Finite product of Lipschitz functions taking values in `[-1, 1]` on `s`. -/
theorem lipschitzOnWith_prod_finset {α ι : Type*} [PseudoMetricSpace α] {s : Set α}
    (t : Finset ι) {f : ι → α → ℝ} {K : ι → NNReal}
    (hf : ∀ i ∈ t, LipschitzOnWith (K i) (f i) s)
    (hb : ∀ i ∈ t, ∀ x ∈ s, f i x ∈ Set.Icc (-1 : ℝ) 1) :
    LipschitzOnWith (∑ i ∈ t, K i) (fun x ↦ ∏ i ∈ t, f i x) s :=
  lipschitzOnWith_prod_finset_of_abs_le_one t hf fun i hi x hx ↦ abs_le.2 (hb i hi x hx)

/-- Finite sum of Lipschitz functions on `s` has Lipschitz constant `∑ i ∈ t, K i`. -/
theorem lipschitzOnWith_sum_finset {α ι : Type*} [PseudoMetricSpace α] {s : Set α}
    (t : Finset ι) {f : ι → α → ℝ} {K : ι → NNReal}
    (hf : ∀ i ∈ t, LipschitzOnWith (K i) (f i) s) :
    LipschitzOnWith (∑ i ∈ t, K i) (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction with
  | empty =>
      simpa only [Finset.sum_empty] using
        ((LipschitzWith.const (0 : ℝ)).lipschitzOnWith (s := s))
  | insert a u ha ih =>
      have hfa : LipschitzOnWith (K a) (f a) s := hf a (Finset.mem_insert_self a u)
      have hfu : LipschitzOnWith (∑ i ∈ u, K i) (fun x ↦ ∑ i ∈ u, f i x) s :=
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      simpa only [Finset.sum_insert ha] using hfa.add hfu

/-- Convex combinations of elements of `[0, 1]` remain in `[0, 1]`. -/
theorem convexComb_mem_Icc {q x y : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (1 - q) * x + q * y ∈ Set.Icc (0 : ℝ) 1 := by
  have h1q : 0 ≤ 1 - q := sub_nonneg.2 hq.2
  refine ⟨by nlinarith [hq.1, hx.1, hy.1], by nlinarith [hq.1, hq.2, hx.2, hy.2]⟩

/-- The convex combination map `(x, y) ↦ (1 - q) * x + q * y` is `1`-Lipschitz for `q ∈ [0, 1]`.
-/
theorem lipschitzWith_convexComb {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    LipschitzWith 1 (fun p : ℝ × ℝ ↦ (1 - q) * p.1 + q * p.2) := by
  refine LipschitzWith.mk_one fun p₁ p₂ ↦ ?_
  rw [Real.dist_eq]
  have hid : ((1 - q) * p₁.1 + q * p₁.2) - ((1 - q) * p₂.1 + q * p₂.2) =
      (1 - q) * (p₁.1 - p₂.1) + q * (p₁.2 - p₂.2) := by ring
  rw [hid]
  have h1q : 0 ≤ 1 - q := sub_nonneg.2 hq.2
  calc
    |(1 - q) * (p₁.1 - p₂.1) + q * (p₁.2 - p₂.2)|
      ≤ |(1 - q) * (p₁.1 - p₂.1)| + |q * (p₁.2 - p₂.2)| := abs_add_le _ _
    _ = (1 - q) * |p₁.1 - p₂.1| + q * |p₁.2 - p₂.2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1q, abs_of_nonneg hq.1]
    _ ≤ (1 - q) * dist p₁ p₂ + q * dist p₁ p₂ := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left (le_max_left _ _) h1q
        · exact mul_le_mul_of_nonneg_left (le_max_right _ _) hq.1
    _ = dist p₁ p₂ := by ring

/-- Precomposing an `L`-Lipschitz function on `[0, 1]` with `(x, y) ↦ (1 - q) * x + q * y` gives an
`L`-Lipschitz function on `[0, 1]^2`. -/
theorem lipschitzOnWith_comp_convexComb {b : ℝ → ℝ} {L : NNReal}
    (hb : LipschitzOnWith L b (Set.Icc 0 1)) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    LipschitzOnWith L (fun p : ℝ × ℝ ↦ b ((1 - q) * p.1 + q * p.2))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  have hcomb :
      LipschitzOnWith 1 (fun p : ℝ × ℝ ↦ (1 - q) * p.1 + q * p.2)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    (lipschitzWith_convexComb hq).lipschitzOnWith
  simpa only [mul_one, Function.comp_def] using
    hb.comp hcomb (fun _ hp ↦ convexComb_mem_Icc hq (Set.mem_prod.1 hp).1 (Set.mem_prod.1 hp).2)

/-- Fixing the second coordinate `y ∈ [0, 1]` of a `C`-Lipschitz map on `[0, 1]^2` yields a
`C`-Lipschitz map on `[0, 1]`. -/
theorem lipschitzOnWith_fst_section {H : ℝ × ℝ → ℝ} {C : NNReal}
    (hH : LipschitzOnWith C H (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    LipschitzOnWith C (fun x ↦ H (x, y)) (Set.Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  have hdist := hH.dist_le_mul (x₁, y) ⟨hx₁, hy⟩ (x₂, y) ⟨hx₂, hy⟩
  simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdist

/-- Fixing the first coordinate `x ∈ [0, 1]` of a `C`-Lipschitz map on `[0, 1]^2` yields a
`C`-Lipschitz map on `[0, 1]`. -/
theorem lipschitzOnWith_snd_section {H : ℝ × ℝ → ℝ} {C : NNReal}
    (hH : LipschitzOnWith C H (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    LipschitzOnWith C (fun y ↦ H (x, y)) (Set.Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  have hdist := hH.dist_le_mul (x, y₁) ⟨hx, hy₁⟩ (x, y₂) ⟨hx, hy₂⟩
  simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hdist

/-- Integrating a `C`-Lipschitz function on `[0, 1]^2` over its first coordinate preserves the
Lipschitz constant `C` on `[0, 1]`. -/
theorem lipschitzOnWith_integral_fst {H : ℝ × ℝ → ℝ} {C : NNReal}
    (hH : LipschitzOnWith C H (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :
    LipschitzOnWith C (fun y ↦ ∫ x in (0 : ℝ)..1, H (x, y)) (Set.Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  have hc1 : ContinuousOn (fun x ↦ H (x, y₁)) (Set.Icc 0 1) :=
    (lipschitzOnWith_fst_section hH hy₁).continuousOn
  have hc2 : ContinuousOn (fun x ↦ H (x, y₂)) (Set.Icc 0 1) :=
    (lipschitzOnWith_fst_section hH hy₂).continuousOn
  have hi1 : IntervalIntegrable (fun x ↦ H (x, y₁)) volume 0 1 :=
    hc1.intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun x ↦ H (x, y₂)) volume 0 1 :=
    hc2.intervalIntegrable_of_Icc zero_le_one
  have hiabs : IntervalIntegrable (fun x ↦ |H (x, y₁) - H (x, y₂)|) volume 0 1 :=
    (hc1.sub hc2).abs.intervalIntegrable_of_Icc zero_le_one
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
  calc
    |∫ x in (0 : ℝ)..1, (H (x, y₁) - H (x, y₂))|
      ≤ ∫ x in (0 : ℝ)..1, |H (x, y₁) - H (x, y₂)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _x in (0 : ℝ)..1, (C : ℝ) * dist y₁ y₂ := by
        refine intervalIntegral.integral_mono_on zero_le_one hiabs
          intervalIntegrable_const fun x hx ↦ ?_
        have hdist := (lipschitzOnWith_snd_section hH hx).dist_le_mul y₁ hy₁ y₂ hy₂
        simpa only [Real.dist_eq] using hdist
    _ = (C : ℝ) * dist y₁ y₂ := by simp

/-- Integrating a `C`-Lipschitz function on `[0, 1]^2` over its second coordinate preserves the
Lipschitz constant `C` on `[0, 1]`. -/
theorem lipschitzOnWith_integral_snd {H : ℝ × ℝ → ℝ} {C : NNReal}
    (hH : LipschitzOnWith C H (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :
    LipschitzOnWith C (fun x ↦ ∫ y in (0 : ℝ)..1, H (x, y)) (Set.Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  have hc1 : ContinuousOn (fun y ↦ H (x₁, y)) (Set.Icc 0 1) :=
    (lipschitzOnWith_snd_section hH hx₁).continuousOn
  have hc2 : ContinuousOn (fun y ↦ H (x₂, y)) (Set.Icc 0 1) :=
    (lipschitzOnWith_snd_section hH hx₂).continuousOn
  have hi1 : IntervalIntegrable (fun y ↦ H (x₁, y)) volume 0 1 :=
    hc1.intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun y ↦ H (x₂, y)) volume 0 1 :=
    hc2.intervalIntegrable_of_Icc zero_le_one
  have hiabs : IntervalIntegrable (fun y ↦ |H (x₁, y) - H (x₂, y)|) volume 0 1 :=
    (hc1.sub hc2).abs.intervalIntegrable_of_Icc zero_le_one
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
  calc
    |∫ y in (0 : ℝ)..1, (H (x₁, y) - H (x₂, y))|
      ≤ ∫ y in (0 : ℝ)..1, |H (x₁, y) - H (x₂, y)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _y in (0 : ℝ)..1, (C : ℝ) * dist x₁ x₂ := by
        refine intervalIntegral.integral_mono_on zero_le_one hiabs
          intervalIntegrable_const fun y hy ↦ ?_
        have hdist := (lipschitzOnWith_fst_section hH hy).dist_le_mul x₁ hx₁ x₂ hx₂
        simpa only [Real.dist_eq] using hdist
    _ = (C : ℝ) * dist x₁ x₂ := by simp

end Papers.arxiv_2604_02115
