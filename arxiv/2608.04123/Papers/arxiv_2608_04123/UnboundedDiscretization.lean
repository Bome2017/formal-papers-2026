module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yiqi Tian and Bo Zeng, "A Primal Perspective on Distributionally Robust Optimization: An
Investigation on Modeling and Solution Strategies", arXiv:2608.04123 (2026-08-04),
https://arxiv.org/abs/2608.04123. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Finite-Support Approximation of Unbounded Expectations

Lean 4 formalization of Section 3.3 Theorem 3 (`\label{thm:discretize_unbounded}`), Appendix A.3
(`\label{app:proof-thm3}`), and the finite-sample-space remark of Yiqi Tian and Bo Zeng, *A Primal
Perspective on Distributionally Robust Optimization: An Investigation on Modeling and Solution
Strategies*, `arXiv:2608.04123`.

## Main declarations

In namespace `Papers.«arxiv-2608.04123»`:
- `discretize_unbounded_finite_support`: general measurable-space version of Theorem 3 constructing
  exact `Fin n` finite-support point and weight sequences whose weighted averages converge to
  `∫ x, h x ∂P`.
- `discretize_unbounded_finiteProbMeasure`: measure-level corollary using
  `MeasureTheory.finiteProbMeasure`.
- `discretize_unbounded_euclidean`: specialization to `EuclideanSpace ℝ (Fin d)`.
- `discretize_finite_support_exact`: exact finite-support representation on finite sample spaces.

## Source correspondence

- `\label{thm:discretize_unbounded}`, `\label{app:proof-thm3}`:
  `discretize_unbounded_finite_support`, `discretize_unbounded_finiteProbMeasure`,
  `discretize_unbounded_euclidean`, `discretize_finite_support_exact`.

## Scope notes

- Re-indexes Appendix A.3's $2 m^2$ cells at truncation level $m(n) = \lfloor\sqrt{n / 2}\rfloor$
  ($2 m(n)^2 \le n$) to obtain exact `Fin n` support and weight sequences for every $n \ge 1$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2608_04123

/-! ### 5. Section 3.3 and Appendix A.3: Finite-Support Discretization of Expectations -/

section DiscretizeUnbounded

private noncomputable def gridInterval (m k : ℕ) : Set ℝ :=
  if k = 0 then Set.Icc (-(m : ℝ)) (-(m : ℝ) + 1 / (m : ℝ))
  else Set.Ioc (-(m : ℝ) + (k : ℝ) / (m : ℝ)) (-(m : ℝ) + ((k : ℝ) + 1) / (m : ℝ))

private lemma measurableSet_gridInterval (m k : ℕ) : MeasurableSet (gridInterval m k) := by
  dsimp [gridInterval]; split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

private lemma gridInterval_bounds {m k : ℕ} {y : ℝ} (hy : y ∈ gridInterval m k) :
    -(m : ℝ) + (k : ℝ) / (m : ℝ) ≤ y ∧ y ≤ -(m : ℝ) + ((k : ℝ) + 1) / (m : ℝ) := by
  dsimp [gridInterval] at hy; split_ifs at hy with hk
  · subst hk; simpa using hy
  · exact ⟨hy.1.le, hy.2⟩

private lemma abs_sub_le_of_mem_gridInterval {m k : ℕ} {x y : ℝ}
    (hx : x ∈ gridInterval m k) (hy : y ∈ gridInterval m k) : |x - y| ≤ 1 / (m : ℝ) := by
  obtain ⟨hx1, hx2⟩ := gridInterval_bounds hx
  obtain ⟨hy1, hy2⟩ := gridInterval_bounds hy
  rw [add_div] at hx2 hy2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma disjoint_gridInterval {m j k : ℕ} (hm : 1 ≤ m) (hjk : j ≠ k) :
    Disjoint (gridInterval m j) (gridInterval m k) := by
  wlog hlt : j < k generalizing j k
  · exact (this hjk.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
  refine Set.disjoint_left.mpr fun y hyj hyk ↦ ?_
  have hk0 : k ≠ 0 := (Nat.zero_lt_of_lt hlt).ne'
  have hyj_hi : y ≤ -(m : ℝ) + ((j : ℝ) + 1) / (m : ℝ) := (gridInterval_bounds hyj).2
  simp only [gridInterval, hk0, ↓reduceIte] at hyk
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hstep : ((j : ℝ) + 1) / (m : ℝ) ≤ (k : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hm_pos.le
  linarith [hyk.1]

private lemma mem_biUnion_gridInterval_iff {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    (∃ k : Fin (2 * m * m), y ∈ gridInterval m k.val) ↔ |y| ≤ (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨k, hk⟩
    obtain ⟨hlo, hhi⟩ := gridInterval_bounds hk
    have hk_nn : (0 : ℝ) ≤ (k.val : ℝ) / (m : ℝ) := by positivity
    have hk_hi : ((k.val : ℝ) + 1) / (m : ℝ) ≤ 2 * (m : ℝ) := by
      rw [div_le_iff₀ hm_pos]
      have hcast : ((k.val : ℝ) + 1) ≤ 2 * (m : ℝ) * (m : ℝ) := by exact_mod_cast k.isLt
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨hylo, hyhi⟩ := abs_le.mp hy
    by_cases hfirst : y ≤ -(m : ℝ) + 1 / (m : ℝ)
    · exact ⟨⟨0, by positivity⟩, by dsimp [gridInterval]; exact ⟨hylo, hfirst⟩⟩
    · push Not at hfirst
      set z : ℝ := (y + (m : ℝ)) * (m : ℝ)
      have hz_gt_one : 1 < z := by
        calc (1 : ℝ) = (1 / (m : ℝ)) * (m : ℝ) := by have := hm_pos.ne'; field_simp
          _ < (y + (m : ℝ)) * (m : ℝ) := mul_lt_mul_of_pos_right (by linarith) hm_pos
      have hz_le_top : z ≤ ((2 * m * m : ℕ) : ℝ) := by
        calc z ≤ (2 * (m : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hm_pos.le
          _ = ((2 * m * m : ℕ) : ℝ) := by push_cast; ring
      have hceil_gt_one : 1 < Nat.ceil z := by
        by_contra hle1; push Not at hle1
        linarith [(Nat.le_ceil z).trans (by exact_mod_cast hle1 : (Nat.ceil z : ℝ) ≤ 1)]
      have hceil_le : Nat.ceil z ≤ 2 * m * m := Nat.ceil_le.mpr hz_le_top
      let k : ℕ := Nat.ceil z - 1
      have hk_ne : k ≠ 0 := by omega
      have hk_succ : k + 1 = Nat.ceil z := by omega
      refine ⟨⟨k, by omega⟩, ?_⟩
      simp only [gridInterval, hk_ne, ↓reduceIte]
      have hkz : (k : ℝ) < z := Nat.lt_ceil.mp (by omega : k < Nat.ceil z)
      have hzk : z ≤ ((k + 1 : ℕ) : ℝ) := hk_succ ▸ Nat.le_ceil z
      exact ⟨by linarith [(div_lt_iff₀ hm_pos).mpr hkz],
        by linarith [(le_div_iff₀ hm_pos).mpr (by simpa [Nat.cast_add] using hzk)]⟩

private lemma exists_trunc_grid_approx {Ξ : Type*} [MeasurableSpace Ξ] {𝒜 : Set Ξ}
    (h𝒜 : MeasurableSet 𝒜) {h : Ξ → ℝ} (hh : Measurable h) {P : Measure Ξ}
    [IsProbabilityMeasure P] (hint : Integrable h P) {m : ℕ} (hm : 1 ≤ m)
    (hTm_pos : 0 < P.real {x ∈ 𝒜 | |h x| ≤ (m : ℝ)}) :
    ∃ (rep : Fin (2 * m * m) → Ξ) (u : Fin (2 * m * m) → ℝ),
      (∀ k, rep k ∈ 𝒜) ∧ (∀ k, |h (rep k)| ≤ (m : ℝ)) ∧ MeasureTheory.IsWeightVec u ∧
      |∫ x in {x ∈ 𝒜 | |h x| ≤ (m : ℝ)}, h x ∂P -
        P.real {x ∈ 𝒜 | |h x| ≤ (m : ℝ)} * (∑ k : Fin (2 * m * m), u k * h (rep k))| ≤
          1 / (m : ℝ) := by
  classical
  set Tm : Set Ξ := {x ∈ 𝒜 | |h x| ≤ (m : ℝ)}
  have hTm_ne : Tm.Nonempty := by
    by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he; simp [he] at hTm_pos
  let a₀ : Ξ := hTm_ne.some
  have ha₀_Tm : a₀ ∈ Tm := hTm_ne.some_mem
  let B (k : Fin (2 * m * m)) : Set Ξ := {x ∈ 𝒜 | h x ∈ gridInterval m k.val}
  have hB_meas (k : Fin (2 * m * m)) : MeasurableSet (B k) :=
    h𝒜.inter (hh (measurableSet_gridInterval m k.val))
  have hB_disj : PairwiseDisjoint (Finset.univ : Finset (Fin (2 * m * m))) B :=
    fun _ _ _ _ hjk ↦ Set.disjoint_left.mpr fun _ hxj hxk ↦
      Set.disjoint_left.mp (disjoint_gridInterval hm (Fin.val_ne_of_ne hjk)) hxj.2 hxk.2
  have hB_union : (⋃ k ∈ (Finset.univ : Finset (Fin (2 * m * m))), B k) = Tm := by
    ext x; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, B, Tm, Set.mem_sep_iff]
    exact ⟨fun ⟨k, hx𝒜, hxk⟩ ↦ ⟨hx𝒜, (mem_biUnion_gridInterval_iff hm (h x)).mp ⟨k, hxk⟩⟩,
      fun ⟨hx𝒜, hxle⟩ ↦
        let ⟨k, hxk⟩ := (mem_biUnion_gridInterval_iff hm (h x)).mpr hxle; ⟨k, hx𝒜, hxk⟩⟩
  have hne_B (k : Fin (2 * m * m)) (hpos : 0 < P.real (B k)) : (B k).Nonempty := by
    by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he; simp [he] at hpos
  let rep (k : Fin (2 * m * m)) : Ξ :=
    if hpos : 0 < P.real (B k) then (hne_B k hpos).some else a₀
  let u (k : Fin (2 * m * m)) : ℝ := P.real (B k) / P.real Tm
  have hsum_B : ∑ k : Fin (2 * m * m), P.real (B k) = P.real Tm := by
    rw [← measureReal_biUnion_finset hB_disj (fun k _ ↦ hB_meas k), hB_union]
  have hu_wv : MeasureTheory.IsWeightVec u := MeasureTheory.isWeightVec_iff u |>.mpr
    ⟨fun _ ↦ div_nonneg measureReal_nonneg hTm_pos.le,
      by dsimp [u]; rw [← Finset.sum_div, hsum_B, div_self hTm_pos.ne']⟩
  have hcell_err (k : Fin (2 * m * m)) :
      |∫ x in B k, h x ∂P - P.real (B k) * h (rep k)| ≤ (1 / (m : ℝ)) * P.real (B k) := by
    by_cases hpos : 0 < P.real (B k)
    · have hrep_B : rep k ∈ B k := by
        simp only [rep, hpos, ↓reduceDIte]; exact (hne_B k hpos).some_mem
      rw [show P.real (B k) * h (rep k) = ∫ _ in B k, h (rep k) ∂P by
        rw [setIntegral_const, smul_eq_mul], ← integral_sub hint.integrableOn integrableOn_const]
      calc |∫ x in B k, (h x - h (rep k)) ∂P|
          ≤ ∫ x in B k, |h x - h (rep k)| ∂P := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun x ↦ h x - h (rep k)) (μ := P.restrict (B k))
        _ ≤ ∫ _ in B k, (1 / (m : ℝ)) ∂P :=
            setIntegral_mono_on (hint.integrableOn.sub integrableOn_const).abs integrableOn_const
              (hB_meas k) fun x hx ↦ abs_sub_le_of_mem_gridInterval hx.2 hrep_B.2
        _ = (1 / (m : ℝ)) * P.real (B k) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    · have hzero : P.real (B k) = 0 := le_antisymm (not_lt.mp hpos) measureReal_nonneg
      simp [hzero, Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff (s := B k)).mp hzero)]
  have hint_Tm_eq : ∫ x in Tm, h x ∂P = ∑ k : Fin (2 * m * m), ∫ x in B k, h x ∂P := by
    rw [← hB_union, integral_biUnion_finset Finset.univ (fun k _ ↦ hB_meas k) hB_disj
      (fun _ _ ↦ hint.integrableOn)]
  have hscaled_sum : P.real Tm * (∑ k : Fin (2 * m * m), u k * h (rep k)) =
      ∑ k : Fin (2 * m * m), P.real (B k) * h (rep k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [u]; have := hTm_pos.ne'; field_simp
  have hTm_le_one : P.real Tm ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  refine ⟨rep, u,
    fun k ↦ by dsimp [rep]; split_ifs with hp; exacts [(hne_B k hp).some_mem.1, ha₀_Tm.1],
    fun k ↦ by
      dsimp [rep]; split_ifs with hp
      · exact (mem_biUnion_gridInterval_iff hm _).mp ⟨k, (hne_B k hp).some_mem.2⟩
      · exact ha₀_Tm.2,
    hu_wv, ?_⟩
  rw [hint_Tm_eq, hscaled_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hcell_err k).trans
    (by rw [← Finset.mul_sum, hsum_B]; exact (mul_le_mul_of_nonneg_left hTm_le_one
      (by positivity)).trans_eq (mul_one _)))

private lemma exists_level_discretization {Ξ : Type*} [MeasurableSpace Ξ] {𝒜 : Set Ξ}
    (h𝒜 : MeasurableSet 𝒜) {h : Ξ → ℝ} (hh : Measurable h) {P : Measure Ξ}
    [IsProbabilityMeasure P] (hP : P 𝒜ᶜ = 0) (hint : Integrable h P)
    {m : ℕ} (hm : 1 ≤ m) (hTm_pos : 0 < P.real {x ∈ 𝒜 | |h x| ≤ (m : ℝ)}) :
    ∃ (rep : Fin (2 * m * m) → Ξ) (u : Fin (2 * m * m) → ℝ),
      (∀ k, rep k ∈ 𝒜) ∧ MeasureTheory.IsWeightVec u ∧
      |∫ x, h x ∂P - ∑ k : Fin (2 * m * m), u k * h (rep k)| ≤
        2 * (∫ x in 𝒜 \ {x ∈ 𝒜 | |h x| ≤ (m : ℝ)}, |h x| ∂P) + 1 / (m : ℝ) := by
  obtain ⟨rep, u, hrep_𝒜, hrep_abs, hu_wv, herr_trunc⟩ :=
    exists_trunc_grid_approx h𝒜 hh hint hm hTm_pos
  set Tm : Set Ξ := {x ∈ 𝒜 | |h x| ≤ (m : ℝ)}
  have hTm_meas : MeasurableSet Tm :=
    h𝒜.inter (measurableSet_le (continuous_abs.measurable.comp hh) measurable_const)
  have hdiff_meas : MeasurableSet (𝒜 \ Tm) := h𝒜.diff hTm_meas
  have hTm_union : Tm ∪ (𝒜 \ Tm) = 𝒜 := Set.union_sdiff_cancel fun _ hx ↦ hx.1
  have hTm_le_one : P.real Tm ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hP_𝒜_real : P.real 𝒜 = 1 := by
    have htot : P.real 𝒜 + P.real 𝒜ᶜ = 1 := by
      rw [← measureReal_union (Disjoint.symm disjoint_compl_left) h𝒜.compl,
        Set.union_compl_self, probReal_univ]
    have hc0 : P.real 𝒜ᶜ = 0 := by simp [Measure.real, hP]
    linarith
  have hdiff_real : 1 - P.real Tm = P.real (𝒜 \ Tm) := by
    have hsum : P.real Tm + P.real (𝒜 \ Tm) = P.real 𝒜 := by
      rw [← measureReal_union disjoint_sdiff_self_right hdiff_meas, hTm_union]
    linarith
  have hint_split : ∫ x, h x ∂P = ∫ x in Tm, h x ∂P + ∫ x in 𝒜 \ Tm, h x ∂P := by
    have h𝒜_int : ∫ x, h x ∂P = ∫ x in 𝒜, h x ∂P := by
      rw [← integral_add_compl h𝒜 hint, Measure.restrict_eq_zero.mpr hP, integral_zero_measure,
        add_zero]
    have hunion_int := setIntegral_union (f := h) (μ := P) disjoint_sdiff_self_right hdiff_meas
      hint.integrableOn hint.integrableOn
    rw [hTm_union] at hunion_int
    exact h𝒜_int.trans hunion_int
  obtain ⟨hu_nn, hu_sum⟩ := MeasureTheory.isWeightVec_iff u |>.mp hu_wv
  have hsum_abs_le : |∑ k : Fin (2 * m * m), u k * h (rep k)| ≤ (m : ℝ) := by
    calc |∑ k : Fin (2 * m * m), u k * h (rep k)|
        ≤ ∑ k : Fin (2 * m * m), |u k * h (rep k)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (2 * m * m), u k * |h (rep k)| :=
          Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hu_nn k)]
      _ ≤ ∑ k : Fin (2 * m * m), u k * (m : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hrep_abs k) (hu_nn k)
      _ = (m : ℝ) := by rw [← Finset.sum_mul, hu_sum, one_mul]
  have htail_mass_err :
      |(1 - P.real Tm) * (∑ k : Fin (2 * m * m), u k * h (rep k))| ≤ ∫ x in 𝒜 \ Tm, |h x| ∂P := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hTm_le_one), hdiff_real]
    calc P.real (𝒜 \ Tm) * |∑ k : Fin (2 * m * m), u k * h (rep k)|
        ≤ P.real (𝒜 \ Tm) * (m : ℝ) := mul_le_mul_of_nonneg_left hsum_abs_le measureReal_nonneg
      _ = ∫ _ in 𝒜 \ Tm, (m : ℝ) ∂P := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in 𝒜 \ Tm, |h x| ∂P :=
          setIntegral_mono_on integrableOn_const hint.abs.integrableOn hdiff_meas fun x hx ↦
            le_of_lt (not_le.mp fun hle ↦ hx.2 ⟨hx.1, hle⟩)
  have htail_int_err : |∫ x in 𝒜 \ Tm, h x ∂P| ≤ ∫ x in 𝒜 \ Tm, |h x| ∂P := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (f := h) (μ := P.restrict (𝒜 \ Tm))
  refine ⟨rep, u, hrep_𝒜, hu_wv, ?_⟩
  rw [show ∫ x, h x ∂P - ∑ k : Fin (2 * m * m), u k * h (rep k) =
    (∫ x in Tm, h x ∂P - P.real Tm * ∑ k : Fin (2 * m * m), u k * h (rep k)) +
      (∫ x in 𝒜 \ Tm, h x ∂P - (1 - P.real Tm) * ∑ k : Fin (2 * m * m), u k * h (rep k)) by
    rw [hint_split]; ring]
  exact (abs_add_le _ _).trans ((add_le_add herr_trunc ((abs_sub _ _).trans
    (add_le_add htail_int_err htail_mass_err))).trans_eq (by ring))

private lemma tendsto_tail_setIntegral_zero {Ξ : Type*} [MeasurableSpace Ξ] {𝒜 : Set Ξ}
    (h𝒜 : MeasurableSet 𝒜) {h : Ξ → ℝ} (hh : Measurable h) {P : Measure Ξ}
    (hint : Integrable h P) :
    Tendsto (fun m : ℕ ↦ ∫ x in 𝒜 \ {x ∈ 𝒜 | |h x| ≤ (m : ℝ)}, |h x| ∂P) atTop (𝓝 0) := by
  have hh_abs : Measurable fun x ↦ |h x| := continuous_abs.measurable.comp hh
  let S (m : ℕ) : Set Ξ := 𝒜 \ {x ∈ 𝒜 | |h x| ≤ (m : ℝ)}
  have hS_meas (m : ℕ) : MeasurableSet (S m) :=
    h𝒜.diff (h𝒜.inter (measurableSet_le hh_abs measurable_const))
  change Tendsto (fun m : ℕ ↦ ∫ x in S m, |h x| ∂P) atTop (𝓝 0)
  simp_rw [show ∀ m, (∫ x in S m, |h x| ∂P) = ∫ x, (S m).indicator (fun y ↦ |h y|) x ∂P from
    fun m ↦ (integral_indicator (hS_meas m)).symm]
  have hlim : Tendsto (fun m : ℕ ↦ ∫ x, (S m).indicator (fun y ↦ |h y|) x ∂P)
      atTop (𝓝 (∫ _ : Ξ, (0 : ℝ) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ |h x|)
      (fun m ↦ (hh_abs.indicator (hS_meas m)).aestronglyMeasurable) hint.abs
      (fun m ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ S m
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (abs_nonneg _)]
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact abs_nonneg _)
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' <| eventually_atTop.mpr
        ⟨Nat.ceil |h x|, fun m hm ↦ ((Set.indicator_of_notMem (s := S m) fun hxS ↦
          hxS.2 ⟨hxS.1, (Nat.le_ceil |h x|).trans (by exact_mod_cast hm)⟩)
          (fun y ↦ |h y|)).symm⟩)
  rwa [integral_zero] at hlim

private lemma tendsto_nat_sqrt_div_two : Tendsto (fun n : ℕ ↦ Nat.sqrt (n / 2)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * (b * b), fun _ hn ↦
    Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le zero_lt_two).mpr (by linarith))⟩

private lemma sum_fin_pad_zero {M N : ℕ} (hMN : M ≤ N) (f : Fin M → ℝ) :
    (∑ k : Fin N, if hk : k.val < M then f ⟨k.val, hk⟩ else 0) = ∑ j : Fin M, f j := by
  have hfilt : (∑ k : Fin N, if hk : k.val < M then f ⟨k.val, hk⟩ else 0) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < M),
        if hk : k.val < M then f ⟨k.val, hk⟩ else 0 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [hk, ↓reduceDIte]).symm
  rw [hfilt]; symm
  refine Finset.sum_bij (fun (j : Fin M) _ ↦ (⟨j.val, lt_of_lt_of_le j.isLt hMN⟩ : Fin N))
    (fun j _ ↦ by simp [j.isLt])
    (fun (i : Fin M) _ (j : Fin M) _ hij ↦ Fin.ext (by simpa using congrArg Fin.val hij))
    (fun k hk ↦ ?_) (fun j _ ↦ by simp [j.isLt])
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact ⟨⟨k.val, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- **Theorem 3 (Finite-support representation of an expected value,
`\label{thm:discretize_unbounded}`)**: discrete `Fin n` sums converge to `∫ x, h x ∂P`. -/
theorem discretize_unbounded_finite_support {Ξ : Type*} [MeasurableSpace Ξ] {𝒜 : Set Ξ}
    (h𝒜 : MeasurableSet 𝒜) {h : Ξ → ℝ} (hh : Measurable h) {P : Measure Ξ}
    [IsProbabilityMeasure P] (hP : P 𝒜ᶜ = 0) (hint : Integrable h P) :
    ∃ (a : ∀ n, Fin n → Ξ) (w : ∀ n, Fin n → ℝ),
      (∀ n (k : Fin n), a n k ∈ 𝒜) ∧ (∀ n, 1 ≤ n → MeasureTheory.IsWeightVec (w n)) ∧
      Tendsto (fun n ↦ ∑ k : Fin n, w n k * h (a n k)) atTop (𝓝 (∫ x, h x ∂P)) ∧
      Tendsto (fun n ↦ |∫ x, h x ∂P - ∑ k : Fin n, w n k * h (a n k)|) atTop (𝓝 0) := by
  classical
  have hh_abs : Measurable fun x ↦ |h x| := continuous_abs.measurable.comp hh
  have h𝒜_ne : 𝒜.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact zero_ne_one (hP.symm.trans (by simp [hempty, IsProbabilityMeasure.measure_univ (μ := P)]))
  let a₀ : Ξ := h𝒜_ne.some
  have ha₀ : a₀ ∈ 𝒜 := h𝒜_ne.some_mem
  let Tm (m : ℕ) : Set Ξ := {x ∈ 𝒜 | |h x| ≤ (m : ℝ)}
  let tailErr (m : ℕ) : ℝ := ∫ x in 𝒜 \ Tm m, |h x| ∂P
  have htail_tendsto : Tendsto tailErr atTop (𝓝 0) := tendsto_tail_setIntegral_zero h𝒜 hh hint
  have hev_pos : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ 0 < P.real (Tm m) := by
    filter_upwards [eventually_ge_atTop 1,
      htail_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm hlt
    have hdiff_meas : MeasurableSet (𝒜 \ Tm m) :=
      h𝒜.diff (h𝒜.inter (measurableSet_le hh_abs measurable_const))
    have hP_𝒜_real : P.real 𝒜 = 1 := by
      have htot : P.real 𝒜 + P.real 𝒜ᶜ = 1 := by
        rw [← measureReal_union (Disjoint.symm disjoint_compl_left) h𝒜.compl,
          Set.union_compl_self, probReal_univ]
      have hc0 : P.real 𝒜ᶜ = 0 := by simp [Measure.real, hP]
      linarith
    have hsum_real : P.real (Tm m) + P.real (𝒜 \ Tm m) = 1 := by
      rw [← measureReal_union disjoint_sdiff_self_right hdiff_meas,
        Set.union_sdiff_cancel (fun _ hx ↦ hx.1 : Tm m ⊆ 𝒜), hP_𝒜_real]
    have hdiff_le : P.real (𝒜 \ Tm m) ≤ tailErr m := by
      rw [show P.real (𝒜 \ Tm m) = ∫ _ in 𝒜 \ Tm m, (1 : ℝ) ∂P by
        rw [setIntegral_const, smul_eq_mul, mul_one]]
      exact setIntegral_mono_on integrableOn_const hint.abs.integrableOn hdiff_meas fun x hx ↦
        (by exact_mod_cast hm : (1 : ℝ) ≤ (m : ℝ)).trans
          (le_of_lt (not_le.mp fun hle ↦ hx.2 ⟨hx.1, hle⟩))
    exact ⟨hm, by linarith⟩
  let Good (m : ℕ) : Prop := 1 ≤ m ∧ 0 < P.real (Tm m)
  let a (n : ℕ) (k : Fin n) : Ξ :=
    if hg : Good (Nat.sqrt (n / 2)) then
      if hk : k.val < 2 * Nat.sqrt (n / 2) * Nat.sqrt (n / 2) then
        (exists_level_discretization h𝒜 hh hP hint hg.1 hg.2).choose ⟨k.val, hk⟩
      else a₀
    else a₀
  let w (n : ℕ) (k : Fin n) : ℝ :=
    if hg : Good (Nat.sqrt (n / 2)) then
      if hk : k.val < 2 * Nat.sqrt (n / 2) * Nat.sqrt (n / 2) then
        (exists_level_discretization h𝒜 hh hP hint hg.1 hg.2).choose_spec.choose ⟨k.val, hk⟩
      else 0
    else if k.val = 0 then 1 else 0
  have h2m_le (n : ℕ) : 2 * Nat.sqrt (n / 2) * Nat.sqrt (n / 2) ≤ n :=
    (Nat.mul_assoc _ _ _).trans_le
      ((Nat.mul_le_mul_left 2 (Nat.sqrt_le (n / 2))).trans (Nat.mul_div_le n 2))
  have ha_mem (n : ℕ) (k : Fin n) : a n k ∈ 𝒜 := by
    dsimp [a]; split_ifs with hg hk
    · exact (exists_level_discretization h𝒜 hh hP hint hg.1 hg.2).choose_spec.choose_spec.1
        ⟨k.val, hk⟩
    · exact ha₀
    · exact ha₀
  have hw_wv (n : ℕ) (hn : 1 ≤ n) : MeasureTheory.IsWeightVec (w n) := by
    rw [MeasureTheory.isWeightVec_iff]
    by_cases hg : Good (Nat.sqrt (n / 2))
    · obtain ⟨hu_nn, hu_sum⟩ := MeasureTheory.isWeightVec_iff _ |>.mp
        (exists_level_discretization h𝒜 hh hP hint hg.1 hg.2).choose_spec.choose_spec.2.1
      refine ⟨fun k ↦ by
        simp only [w, hg, ↓reduceDIte]; split_ifs with hk; exacts [hu_nn ⟨k.val, hk⟩, le_rfl], ?_⟩
      have hsimp : (∑ k : Fin n, w n k) =
          ∑ k : Fin n, if hk : k.val < 2 * Nat.sqrt (n / 2) * Nat.sqrt (n / 2) then
            (exists_level_discretization h𝒜 hh hP hint hg.1 hg.2).choose_spec.choose ⟨k.val, hk⟩
          else 0 := Finset.sum_congr rfl fun _ _ ↦ by simp only [w, hg, ↓reduceDIte]
      exact hsimp.trans ((sum_fin_pad_zero (h2m_le n) _).trans hu_sum)
    · refine ⟨fun k ↦ by simp only [w, hg, ↓reduceDIte]; split_ifs <;> norm_num, ?_⟩
      let k0 : Fin n := ⟨0, by omega⟩
      rw [Finset.sum_eq_single k0 (fun k _ hk0 ↦ by
        have hval : k.val ≠ 0 := fun hv ↦ hk0 (Fin.ext hv); simp [w, hg, hval])
        (fun hk0_abs ↦ absurd (Finset.mem_univ k0) hk0_abs)]
      simp [w, k0, hg]
  have herr_tendsto :
      Tendsto (fun n ↦ |∫ x, h x ∂P - ∑ k : Fin n, w n k * h (a n k)|) atTop (𝓝 0) := by
    let upper (m : ℕ) : ℝ := 2 * tailErr m + 1 / (m : ℝ)
    have hupper_m : Tendsto upper atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ 2 * tailErr m) atTop (𝓝 0) := by
        simpa using htail_tendsto.const_mul 2
      rw [show (0 : ℝ) = 0 + 0 by norm_num]
      exact h1.add tendsto_one_div_atTop_nhds_zero_nat
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      (hupper_m.comp tendsto_nat_sqrt_div_two)
    filter_upwards [tendsto_nat_sqrt_div_two.eventually hev_pos] with n hg
    have hg' : Good (Nat.sqrt (n / 2)) := hg
    let u_n := (exists_level_discretization h𝒜 hh hP hint hg'.1 hg'.2).choose_spec.choose
    let r_n := (exists_level_discretization h𝒜 hh hP hint hg'.1 hg'.2).choose
    have hpad : (∑ k : Fin n, w n k * h (a n k)) =
        ∑ k : Fin n, if hk : k.val < 2 * Nat.sqrt (n / 2) * Nat.sqrt (n / 2) then
          u_n ⟨k.val, hk⟩ * h (r_n ⟨k.val, hk⟩) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        simp only [w, a, hg', ↓reduceDIte]; split_ifs with hk; exacts [rfl, zero_mul _]
    rw [hpad.trans (sum_fin_pad_zero (h2m_le n) (fun j ↦ u_n j * h (r_n j)))]
    exact (exists_level_discretization h𝒜 hh hP hint hg'.1 hg'.2).choose_spec.choose_spec.2.2
  have hlim_sum : Tendsto (fun n ↦ ∑ k : Fin n, w n k * h (a n k)) atTop (𝓝 (∫ x, h x ∂P)) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [herr_tendsto.eventually (gt_mem_nhds hε)] with n hn
      rwa [Real.dist_eq, abs_sub_comm]
  exact ⟨a, w, ha_mem, hw_wv, hlim_sum, herr_tendsto⟩

/-- Measure-level corollary of Theorem 3 (`\label{thm:discretize_unbounded}`) using
`MeasureTheory.finiteProbMeasure`. -/
theorem discretize_unbounded_finiteProbMeasure {Ξ : Type*} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] {𝒜 : Set Ξ} (h𝒜 : MeasurableSet 𝒜) {h : Ξ → ℝ}
    (hh : Measurable h) {P : Measure Ξ} [IsProbabilityMeasure P] (hP : P 𝒜ᶜ = 0)
    (hint : Integrable h P) :
    ∃ (a : ∀ n, Fin n → Ξ) (w : ∀ n, Fin n → ℝ),
      (∀ n (k : Fin n), a n k ∈ 𝒜) ∧ (∀ n, 1 ≤ n → MeasureTheory.IsWeightVec (w n)) ∧
      Tendsto (fun n ↦ ∫ x, h x ∂MeasureTheory.finiteProbMeasure (a n) (w n))
        atTop (𝓝 (∫ x, h x ∂P)) := by
  obtain ⟨a, w, ha, hw, hlim, _⟩ := discretize_unbounded_finite_support h𝒜 hh hP hint
  refine ⟨a, w, ha, hw, hlim.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [MeasureTheory.integral_finiteProbMeasure (a n)
    ((MeasureTheory.isWeightVec_iff _ |>.mp (hw n hn)).1) h]
  simp [smul_eq_mul]

/-- Euclidean `ℝᵈ` specialization of Theorem 3 (`\label{thm:discretize_unbounded}`). -/
theorem discretize_unbounded_euclidean {d : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒜 : MeasurableSet 𝒜) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Measurable h)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hP : P 𝒜ᶜ = 0)
    (hint : Integrable h P) :
    ∃ (a : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)) (w : ∀ n, Fin n → ℝ),
      (∀ n (k : Fin n), a n k ∈ 𝒜) ∧ (∀ n, 1 ≤ n → MeasureTheory.IsWeightVec (w n)) ∧
      Tendsto (fun n ↦ ∑ k : Fin n, w n k * h (a n k)) atTop (𝓝 (∫ x, h x ∂P)) ∧
      Tendsto (fun n ↦ |∫ x, h x ∂P - ∑ k : Fin n, w n k * h (a n k)|) atTop (𝓝 0) :=
  discretize_unbounded_finite_support h𝒜 hh hP hint

end DiscretizeUnbounded

/-- Remark following Theorem 3: on a finite sample space with measurable singletons, every
probability measure supported on `𝒜` already matches its expectation exactly by a finite sum. -/
theorem discretize_finite_support_exact {Ξ : Type*} [Fintype Ξ] [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] {𝒜 : Set Ξ} {h : Ξ → ℝ} {P : Measure Ξ} [IsProbabilityMeasure P]
    (hP : P 𝒜ᶜ = 0) :
    (∀ a, a ∉ 𝒜 → P.real {a} = 0) ∧
      (∑ a : Ξ, P.real {a} = 1) ∧
      ∫ a, h a ∂P = ∑ a : Ξ, P.real {a} * h a := by
  refine ⟨fun a ha ↦ ?_, ?_, ?_⟩
  · have hzero : P {a} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ha) hP
    simp [Measure.real, hzero]
  · simp [probReal_univ]
  · rw [integral_fintype (μ := P) (f := h) Integrable.of_finite]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [smul_eq_mul]

end Papers.arxiv_2608_04123
