module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kozdoba, Shie Mannor, "How Deep Are
   Deep GPs, Really? A Sharp Threshold and a Non-Gaussian Limit for Compositional GPs",
   arXiv:2606.08218 (v1), https://arxiv.org/abs/2606.08218. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08218.JointChain

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Topology.Constructions.Pi

/-!
# Errata Disproofs, Higher-Order Asymptotics, and Intended-Domain Witnesses

This module proves:

1. **Formal counterexamples for all three source discrepancies** (`README.md#formalization-notes`):
   - `not_posSemidef_corrMatrix_n3` / `not_posSemidef_corrMatrix_ge3`: explicit positive vector
     `u ∈ (0, ∞)^{C(n, 2)}` (`n ≥ 3`) for which `corrMatrix r u` has a negative quadratic form
     `-2/5 < 0` (`main.tex:644` claims `R(u)` is positive definite everywhere on
     `(0, ∞)^{C(n, 2)}`).
   - `volume_realizableSqDist_three_one_eq_zero` /
     `not_ac_volume_of_supported_realizableSqDist_three_one`: for `n = 3, d = 1`, the realizable
     pairwise squared-distance set has Lebesgue measure `0` in `PairIdx 3 → ℝ` (`main.tex:272-280,
     644` treats `(0, ∞)^{C(n, 2)}` as the state space with a strictly positive joint density).
   - `syncDiagonalLaw`, `invariant_syncDiagonalLaw`, `syncDiagonalLaw_ne_stationaryPositionLaw`,
     `not_unique_invariant_gpPositionKernel`: an invariant probability measure on `(ℝ^d)^n`
     concentrated on the collapsed diagonal (`n ≥ 2`), refuting unqualified uniqueness on all
     of `(ℝ^d)^n` (`main.tex:271`).
2. **Higher-order asymptotics** (`rem:sync_d_scaling`, `eq:deficit_asymptotic`):
   - `abs_digamma_sub_log_add_inv_le` and `isBigO_digamma_half_sub_log_sub_inv`:
     `ψ(d / 2) = log (d / 2) - 1 / d + O(1 / d ^ 2)` (`rem:sync_d_scaling`).
   - `tendsto_alphaLambda_div_two_mul_one_sub_sq` and
     `tendsto_log_deficit_sub_log_two_mul_one_sub_sq`: `α(λ) / (2 * (1 - λ ^ 2)) → 1` and
     `log (λ ^ 2 * α(λ)) - log (2 * (1 - λ ^ 2)) → 0` as `λ ↑ 1` (`eq:deficit_asymptotic`).
3. **Intended-domain non-vacuity witnesses**:
   - `half_lt_criticalRadiusOne`, `criticalRadiusOne_lt_one`: `1 / 2 < r_c(1) < 1`.
   - `ae_injective_pi_stdGaussian`: independent `stdGaussian (ℝ^d)` initial configurations are
     a.s. pairwise distinct for `1 ≤ d`.
   - Concrete supercritical (`d = 1, r = 1`) and subcritical (`d = 2, n = 3, r = 1 / 2`)
     `IsGPCompositionChain` instantiations firing `thm_sync_v_convergence_d_isGPCompositionChain`,
     `thm_sync_Z_convergence`, `stationaryPositionLaw_not_gaussian`, and
     `stationaryPositionLaw_pair_subcrit_moments`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix Kronecker RealInnerProductSpace Topology

namespace Papers.arxiv_2606_08218

/-! ### 1. Formal Disproofs of the Three Errata in `main.tex:271-280, 644` -/

/-- Explicit positive pairwise squared-distance vector on `PairIdx n` (`n ≥ 3`) violating the
Euclidean triangle inequality so that `corrMatrix r u` fails to be positive semidefinite:
`u_{01} = u_{02} = 2 r^2 log (10 / 9)` and `u_{st} = 2 r^2 log 10` otherwise. -/
def nonPosDefSqDist (r : ℝ) {n : ℕ} (p : PairIdx n) : ℝ :=
  if p.1.1.1 = 0 ∧ p.1.2.1 = 1 then 2 * r ^ 2 * Real.log (10 / 9)
  else if p.1.1.1 = 0 ∧ p.1.2.1 = 2 then 2 * r ^ 2 * Real.log (10 / 9)
  else 2 * r ^ 2 * Real.log 10

theorem nonPosDefSqDist_pos {r : ℝ} (hr : 0 < r) {n : ℕ} (p : PairIdx n) :
    0 < nonPosDefSqDist r p := by
  have hlog1 : 0 < Real.log (10 / 9 : ℝ) := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
  dsimp only [nonPosDefSqDist]
  split_ifs <;> positivity

private lemma exp_neg_nonPosDef_div {r : ℝ} (hr : 0 < r) (c : ℝ) (hc : 0 < c) :
    Real.exp (-(2 * r ^ 2 * Real.log c) / (2 * r ^ 2)) = c⁻¹ := by
  have h2r : 2 * r ^ 2 ≠ 0 := by positivity
  rw [neg_div, show (2 * r ^ 2 * Real.log c) / (2 * r ^ 2) = Real.log c by field_simp [h2r],
    Real.exp_neg, Real.exp_log hc]

private lemma corrMatrix_nonPosDef_entries {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 3 ≤ n) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let R := corrMatrix r (nonPosDefSqDist r (n := n))
    R i0 i0 = 1 ∧ R i1 i1 = 1 ∧ R i2 i2 = 1 ∧
    R i0 i1 = 9 / 10 ∧ R i1 i0 = 9 / 10 ∧
    R i0 i2 = 9 / 10 ∧ R i2 i0 = 9 / 10 ∧
    R i1 i2 = 1 / 10 ∧ R i2 i1 = 1 / 10 := by
  intro i0 i1 i2 R
  have h01 : i0 < i1 := Fin.mk_lt_mk.mpr (by decide)
  have h02 : i0 < i2 := Fin.mk_lt_mk.mpr (by decide)
  have h12 : i1 < i2 := Fin.mk_lt_mk.mpr (by decide)
  have hR01 : R i0 i1 = 9 / 10 := by
    rw [show R = corrMatrix r (nonPosDefSqDist r (n := n)) from rfl, corrMatrix_lt r _ h01]
    have hval : nonPosDefSqDist r ⟨(i0, i1), h01⟩ = 2 * r ^ 2 * Real.log (10 / 9) := by
      simp [nonPosDefSqDist, i0, i1]
    rw [hval, exp_neg_nonPosDef_div hr (10 / 9) (by norm_num)]
    norm_num
  have hR02 : R i0 i2 = 9 / 10 := by
    rw [show R = corrMatrix r (nonPosDefSqDist r (n := n)) from rfl, corrMatrix_lt r _ h02]
    have hval : nonPosDefSqDist r ⟨(i0, i2), h02⟩ = 2 * r ^ 2 * Real.log (10 / 9) := by
      simp [nonPosDefSqDist, i0, i2]
    rw [hval, exp_neg_nonPosDef_div hr (10 / 9) (by norm_num)]
    norm_num
  have hR12 : R i1 i2 = 1 / 10 := by
    rw [show R = corrMatrix r (nonPosDefSqDist r (n := n)) from rfl, corrMatrix_lt r _ h12]
    have hval : nonPosDefSqDist r ⟨(i1, i2), h12⟩ = 2 * r ^ 2 * Real.log 10 := by
      simp [nonPosDefSqDist, i1, i2]
    rw [hval, exp_neg_nonPosDef_div hr 10 (by norm_num)]
    norm_num
  refine ⟨corrMatrix_diag _ _ _, corrMatrix_diag _ _ _, corrMatrix_diag _ _ _,
    hR01, (corrMatrix_symm _ _ _ _).trans hR01,
    hR02, (corrMatrix_symm _ _ _ _).trans hR02,
    hR12, (corrMatrix_symm _ _ _ _).trans hR12⟩

/-- **Erratum 1 counterexample (`main.tex:644`, general `n ≥ 3`)**: for every `r > 0` and
`n ≥ 3`, there exists a strictly positive `u : PairIdx n → ℝ` such that `corrMatrix r u` is not
positive semidefinite (hence not positive definite). -/
theorem not_posSemidef_corrMatrix_ge3 {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 3 ≤ n) :
    ∃ u : PairIdx n → ℝ,
      (∀ p : PairIdx n, 0 < u p) ∧
      ¬ (corrMatrix r u).PosSemidef ∧ ¬ (corrMatrix r u).PosDef := by
  refine ⟨nonPosDefSqDist r, fun p ↦ nonPosDefSqDist_pos hr p, ?_⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let x : Fin n → ℝ := fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 ∨ i.1 = 2 then -1 else 0
  let R := corrMatrix r (nonPosDefSqDist r (n := n))
  let S : Finset (Fin n) := {i0, i1, i2}
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hx0 : x i0 = 1 := by simp [x, i0]
  have hx1 : x i1 = -1 := by simp [x, i1]
  have hx2 : x i2 = -1 := by simp [x, i2]
  have hx_out : ∀ i : Fin n, i ∉ S → x i = 0 := fun i hi ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hne0 : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
    have hne1 : i.1 ≠ 1 := fun h ↦ hi.2.1 (Fin.ext h)
    have hne2 : i.1 ≠ 2 := fun h ↦ hi.2.2 (Fin.ext h)
    simp [x, hne0, hne1, hne2]
  have hsum_row (i : Fin n) : (∑ j : Fin n, R i j * x j) =
      R i i0 * x i0 + R i i1 * x i1 + R i i2 * x i2 := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hx_out j hj]]
    rw [Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton, add_assoc]
  have hquad : x ⬝ᵥ R *ᵥ x = -(2 / 5 : ℝ) := by
    rw [dotProduct]
    simp_rw [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [hx_out i hi]]
    rw [Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp_rw [hsum_row]
    obtain ⟨h00, h11, h22, h01e, h10e, h02e, h20e, h12e, h21e⟩ :=
      corrMatrix_nonPosDef_entries hr hn
    rw [hx0, hx1, hx2]
    dsimp only [R, i0, i1, i2]
    rw [h00, h11, h22, h01e, h10e, h02e, h20e, h12e, h21e]
    norm_num
  have hnot_psd : ¬ R.PosSemidef := fun hpsd ↦ by
    have h0 := hpsd.dotProduct_mulVec_nonneg x
    rw [star_trivial, hquad] at h0
    norm_num at h0
  exact ⟨hnot_psd, fun hpd ↦ hnot_psd hpd.posSemidef⟩

/-- Specialization of `not_posSemidef_corrMatrix_ge3` to `n = 3`. -/
theorem not_posSemidef_corrMatrix_n3 {r : ℝ} (hr : 0 < r) :
    ∃ u : PairIdx 3 → ℝ,
      (∀ p : PairIdx 3, 0 < u p) ∧
      ¬ (corrMatrix r u).PosSemidef ∧ ¬ (corrMatrix r u).PosDef :=
  not_posSemidef_corrMatrix_ge3 hr le_rfl

/-- **Erratum 2 counterexample (`main.tex:272-280, 644`, `n = 3, d = 1`)**: the set of realizable
pairwise squared-distance vectors for 3 points in `ℝ^1` is contained in a quadratic hypersurface
and therefore has Lebesgue measure zero in `PairIdx 3 → ℝ`. -/
theorem volume_realizableSqDist_three_one_eq_zero :
    (volume : Measure (PairIdx 3 → ℝ))
      (Set.range (fun z : DistinctConfig 3 1 ↦ pairwiseSqDist z.1)) = 0 := by
  let p01 : PairIdx 3 := ⟨(0, 1), by decide⟩
  let p02 : PairIdx 3 := ⟨(0, 2), by decide⟩
  let p12 : PairIdx 3 := ⟨(1, 2), by decide⟩
  let triEqSet : Set (PairIdx 3 → ℝ) :=
    {u | (u p02 - u p01 - u p12) ^ 2 = 4 * u p01 * u p12}
  have hsub : Set.range (fun z : DistinctConfig 3 1 ↦ pairwiseSqDist z.1) ⊆ triEqSet := by
    rintro u ⟨z, rfl⟩
    let a : ℝ := z.1 0 0 - z.1 1 0
    let b : ℝ := z.1 1 0 - z.1 2 0
    have hnorm (s t : Fin 3) : ‖z.1 s - z.1 t‖ ^ 2 = (z.1 s 0 - z.1 t 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp
    have h01 : pairwiseSqDist z.1 p01 = a ^ 2 := by
      rw [pairwiseSqDist_apply]; exact hnorm 0 1
    have h12 : pairwiseSqDist z.1 p12 = b ^ 2 := by
      rw [pairwiseSqDist_apply]; exact hnorm 1 2
    have h02 : pairwiseSqDist z.1 p02 = (a + b) ^ 2 := by
      rw [pairwiseSqDist_apply, hnorm 0 2]
      have hab : z.1 0 0 - z.1 2 0 = a + b := by dsimp only [a, b]; ring
      rw [hab]
    change (pairwiseSqDist z.1 p02 - pairwiseSqDist z.1 p01 - pairwiseSqDist z.1 p12) ^ 2 =
      4 * pairwiseSqDist z.1 p01 * pairwiseSqDist z.1 p12
    rw [h01, h12, h02]
    ring
  have hclosed : IsClosed triEqSet := by
    refine isClosed_eq ?_ ?_
    · exact (((continuous_apply p02).sub (continuous_apply p01)).sub
        (continuous_apply p12)).pow 2
    · exact (continuous_const.mul (continuous_apply p01)).mul (continuous_apply p12)
  let eqv3 : Fin 3 ≃ PairIdx 3 :=
    { toFun := ![p02, p01, p12]
      invFun := fun p ↦ if p = p02 then 0 else if p = p01 then 1 else 2
      left_inv := by decide
      right_inv := by decide }
  let e_fwd : (Fin 3 → ℝ) ≃ᵐ (PairIdx 3 → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : PairIdx 3 ↦ ℝ) eqv3
  have hvol_fwd : MeasurePreserving e_fwd volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : PairIdx 3 ↦ ℝ) eqv3
  have hvol_tri : MeasurePreserving (TauCeti.finThreeArrow (β := ℝ)) volume
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) :=
    TauCeti.measurePreserving_finThreeArrow (volume : Measure ℝ)
  have he_p02 (c : ℝ) (q : ℝ × ℝ) :
      e_fwd (TauCeti.finThreeArrow.symm (c, q)) p02 = c := by
    have h0 : p02 = eqv3 0 := rfl
    rw [h0, MeasurableEquiv.piCongrLeft_apply_apply, TauCeti.finThreeArrow_symm_apply]
    rfl
  have he_p01 (c : ℝ) (q : ℝ × ℝ) :
      e_fwd (TauCeti.finThreeArrow.symm (c, q)) p01 = q.1 := by
    have h1 : p01 = eqv3 1 := rfl
    rw [h1, MeasurableEquiv.piCongrLeft_apply_apply, TauCeti.finThreeArrow_symm_apply]
    rfl
  have he_p12 (c : ℝ) (q : ℝ × ℝ) :
      e_fwd (TauCeti.finThreeArrow.symm (c, q)) p12 = q.2 := by
    have h2 : p12 = eqv3 2 := rfl
    rw [h2, MeasurableEquiv.piCongrLeft_apply_apply, TauCeti.finThreeArrow_symm_apply]
    rfl
  let S₃ : Set (ℝ × ℝ × ℝ) := TauCeti.finThreeArrow.symm ⁻¹' (e_fwd ⁻¹' triEqSet)
  have hS₃_meas : MeasurableSet S₃ :=
    (hclosed.measurableSet.preimage e_fwd.measurable).preimage TauCeti.finThreeArrow.symm.measurable
  have hS₃_null : ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) S₃ = 0 := by
    rw [Measure.prod_apply_symm hS₃_meas]
    have hfib : ∀ q : ℝ × ℝ,
        (volume : Measure ℝ) ((fun c : ℝ ↦ (c, q)) ⁻¹' S₃) = 0 := fun q ↦ by
      let A : ℝ := q.1 + q.2
      let B : ℝ := 4 * q.1 * q.2
      have hslice_sub : (fun c : ℝ ↦ (c, q)) ⁻¹' S₃ ⊆
          ({A + Real.sqrt B, A - Real.sqrt B} : Set ℝ) := by
        intro c hc
        change (e_fwd (TauCeti.finThreeArrow.symm (c, q)) p02 -
            e_fwd (TauCeti.finThreeArrow.symm (c, q)) p01 -
            e_fwd (TauCeti.finThreeArrow.symm (c, q)) p12) ^ 2 =
          4 * e_fwd (TauCeti.finThreeArrow.symm (c, q)) p01 *
            e_fwd (TauCeti.finThreeArrow.symm (c, q)) p12 at hc
        rw [he_p02, he_p01, he_p12] at hc
        have hsq : (c - A) ^ 2 = B := by simpa [A, B, sub_sub] using hc
        have habs : |c - A| = Real.sqrt B := by
          rw [← Real.sqrt_sq_eq_abs, hsq]
        simp only [mem_insert_iff, mem_singleton_iff]
        rcases abs_eq (Real.sqrt_nonneg B) |>.mp habs with hpos | hneg
        · left; linarith
        · right; linarith
      refine le_antisymm ((measure_mono hslice_sub).trans_eq ?_) bot_le
      exact measure_union_null Real.volume_singleton Real.volume_singleton
    simp_rw [hfib, lintegral_zero]
  have htri_null : (volume : Measure (PairIdx 3 → ℝ)) triEqSet = 0 := by
    rw [← hvol_fwd.measure_preimage_equiv triEqSet,
      ← (hvol_tri.symm TauCeti.finThreeArrow).measure_preimage_equiv (e_fwd ⁻¹' triEqSet)]
    exact hS₃_null
  exact le_antisymm ((measure_mono hsub).trans_eq htri_null) bot_le

/-- No probability measure giving full measure to the realizable squared-distance set for
`n = 3, d = 1` can be absolutely continuous with respect to Lebesgue measure on `PairIdx 3 → ℝ`
(refuting the existence of a joint Lebesgue density on `(0, ∞)^{C(3, 2)}` in
`main.tex:272-280, 644`). -/
theorem not_ac_volume_of_supported_realizableSqDist_three_one
    {μ : Measure (PairIdx 3 → ℝ)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Set.range (fun z : DistinctConfig 3 1 ↦ pairwiseSqDist z.1)) :
    ¬ (μ ≪ volume) := by
  intro hac
  set S : Set (PairIdx 3 → ℝ) := Set.range (fun z : DistinctConfig 3 1 ↦ pairwiseSqDist z.1)
  have h0 : μ S = 0 := hac volume_realizableSqDist_three_one_eq_zero
  have hc : μ Sᶜ = 0 := ae_iff.mp hμ
  have h1 : (1 : ℝ≥0∞) ≤ 0 := by
    calc
      (1 : ℝ≥0∞) = μ univ := measure_univ.symm
      _ = μ (S ∪ Sᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ S + μ Sᶜ := measure_union_le S Sᶜ
      _ = 0 := by rw [h0, hc, add_zero]
  exact one_ne_zero (le_antisymm h1 bot_le)

/-- Diagonal probability law on `(ℝ^d)^n` concentrated on constant configurations `(x, ..., x)`
with `x ~ 𝒩(0, I_d)`. -/
def syncDiagonalLaw (n d : ℕ) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x _ ↦ x)

theorem syncDiagonalLaw_def (n d : ℕ) :
    syncDiagonalLaw n d =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x _ ↦ x) := by
  rfl

private lemma measurable_diagEmbed (n d : ℕ) :
    Measurable (fun (x : EuclideanSpace ℝ (Fin d)) (_ : Fin n) ↦ x) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_id

instance instIsProbabilityMeasure_syncDiagonalLaw (n d : ℕ) :
    IsProbabilityMeasure (syncDiagonalLaw n d) := by
  rw [syncDiagonalLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_diagEmbed n d).aemeasurable).mpr
    inferInstance

private lemma corrMatrix_zero_eq_one (r : ℝ) {n : ℕ} (s t : Fin n) :
    corrMatrix r (0 : PairIdx n → ℝ) s t = 1 := by
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · simp [corrMatrix_lt r _ hlt]
  · simp
  · simp [corrMatrix_gt r _ hgt]

private lemma corrMatrix_zero_posSemidef (r : ℝ) (n : ℕ) :
    (corrMatrix r (0 : PairIdx n → ℝ)).PosSemidef := by
  have hmat : corrMatrix r (0 : PairIdx n → ℝ) =
      Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) := by
    ext s t
    rw [corrMatrix_zero_eq_one, Matrix.vecMulVec_apply, one_mul]
  rw [hmat]
  simpa using Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin n ↦ (1 : ℝ))

/-- At zero pairwise distances, the multi-point GP step law `gpStepLaw r 0` coincides with the
collapsed diagonal Gaussian law `syncDiagonalLaw n d`. -/
theorem gpStepLaw_zero_eq_syncDiagonalLaw (r : ℝ) (n d : ℕ) :
    gpStepLaw r (n := n) (d := d) (0 : PairIdx n → ℝ) = syncDiagonalLaw n d := by
  have hjoint : (jointCovMatrix r d (0 : PairIdx n → ℝ)).PosSemidef :=
    (corrMatrix_zero_posSemidef r n).kronecker Matrix.PosSemidef.one
  let μ₀ : Measure (EuclideanSpace ℝ (Fin n × Fin d)) :=
    multivariateGaussian 0 (jointCovMatrix r d (0 : PairIdx n → ℝ))
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun x ↦ (gpConfigEquiv n d).symm (fun _ ↦ x)
  have hf_meas : Measurable f :=
    (gpConfigEquiv n d).symm.measurable.comp (measurable_diagEmbed n d)
  let μ₁ : Measure (EuclideanSpace ℝ (Fin n × Fin d)) :=
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map f
  have _ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
  have hμ_eq : μ₀ = μ₁ := by
    refine Measure.ext_of_charFun (funext fun η ↦ ?_)
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k ↦ ∑ s : Fin n, η (s, k)
    have hquad : η.ofLp ⬝ᵥ (jointCovMatrix r d (0 : PairIdx n → ℝ)) *ᵥ η.ofLp = ‖v‖ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, jointCovMatrix_apply, corrMatrix_zero_eq_one,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type]
      have hrow (k : Fin d) :
          (∑ a : Fin n, ∑ b : Fin d, if k = b then η.ofLp (a, b) else 0) =
            ∑ a : Fin n, η.ofLp (a, k) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp
      simp_rw [hrow]
      rw [Finset.sum_comm, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_mul, sq]
    have hcf0 : MeasureTheory.charFun μ₀ η =
        Complex.exp (-((‖v‖ ^ 2 : ℝ) : ℂ) / 2) := by
      rw [ProbabilityTheory.charFun_multivariateGaussian hjoint, inner_zero_right,
        Complex.ofReal_zero, zero_mul, zero_sub, hquad, neg_div]
    have hinner (x : EuclideanSpace ℝ (Fin d)) : ⟪f x, η⟫ = ⟪x, v⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, f,
        gpConfigEquiv_symm_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_mul]
    have hcf1 : MeasureTheory.charFun μ₁ η =
        Complex.exp (-((‖v‖ ^ 2 : ℝ) : ℂ) / 2) := by
      rw [MeasureTheory.charFun_apply, integral_map hf_meas.aemeasurable (by fun_prop)]
      simp_rw [hinner, ← MeasureTheory.charFun_apply, ProbabilityTheory.charFun_stdGaussian,
        Complex.ofReal_pow]
    exact hcf0.trans hcf1.symm
  have hmap := congrArg (Measure.map (gpConfigEquiv n d)) hμ_eq
  rw [← gpStepLaw_def] at hmap
  rw [hmap, syncDiagonalLaw_def, Measure.map_map (gpConfigEquiv n d).measurable hf_meas]
  refine Measure.map_congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply, f]
  exact (gpConfigEquiv n d).apply_symm_apply _

/-- **Erratum 3 counterexample (`main.tex:271`)**: `syncDiagonalLaw n d` is invariant under
`gpPositionKernel r n d` for every `r : ℝ`, `n d : ℕ`. -/
theorem invariant_syncDiagonalLaw (r : ℝ) (n d : ℕ) :
    (gpPositionKernel r n d).Invariant (syncDiagonalLaw n d) := by
  rw [ProbabilityTheory.Kernel.Invariant, syncDiagonalLaw_def]
  change ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x _ ↦ x)).bind
      (gpPositionKernel r n d) = _
  rw [Measure.bind_map (measurable_diagEmbed n d).aemeasurable
    (gpPositionKernel r n d).measurable.aemeasurable]
  have hconst : (fun x : EuclideanSpace ℝ (Fin d) ↦
      gpPositionKernel r n d (fun _ : Fin n ↦ x)) =
      fun _ ↦ syncDiagonalLaw n d := by
    funext x
    have hp0 : pairwiseSqDist (fun _ : Fin n ↦ x) = (0 : PairIdx n → ℝ) := by
      ext p; simp [pairwiseSqDist_apply]
    rw [gpPositionKernel_apply, hp0, gpStepLaw_zero_eq_syncDiagonalLaw]
  rw [hconst, Measure.bind_const, measure_univ, one_smul, syncDiagonalLaw_def]

/-- For `n ≥ 2`, `1 ≤ d`, and `0 < r`, `syncDiagonalLaw n d` is distinct from
`stationaryPositionLaw r n d`. -/
theorem syncDiagonalLaw_ne_stationaryPositionLaw {r : ℝ} {n d : ℕ} (hr0 : 0 < r)
    (hn : 2 ≤ n) (hd : 1 ≤ d) :
    syncDiagonalLaw n d ≠ stationaryPositionLaw r n d := by
  intro heq
  have hae_stat : ∀ᵐ z ∂(stationaryPositionLaw r n d), Function.Injective z :=
    stationaryPositionLaw_ae_injective hr0 n hd
  rw [← heq] at hae_stat
  have hzero : (syncDiagonalLaw n d) {z | Function.Injective z} = 0 := by
    rw [syncDiagonalLaw_def, Measure.map_apply (measurable_diagEmbed n d)
      (TauCeti.isOpen_setOf_injective (X := EuclideanSpace ℝ (Fin d)) (κ := Fin n)).measurableSet]
    have hemp : (fun (x : EuclideanSpace ℝ (Fin d)) (_ : Fin n) ↦ x) ⁻¹'
        {z | Function.Injective z} = ∅ := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hinj
      have h01 : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := hinj rfl
      simp [Fin.ext_iff] at h01
    rw [hemp, measure_empty]
  have h1 : (syncDiagonalLaw n d) {z | Function.Injective z} = 1 := by
    have hc := ae_iff.mp hae_stat
    have huniv := measure_univ (μ := syncDiagonalLaw n d)
    have hset : {z | Function.Injective z}ᶜ = {z : Fin n → EuclideanSpace ℝ (Fin d) |
        ¬ Function.Injective z} := rfl
    have hsplit := measure_add_measure_compl (μ := syncDiagonalLaw n d)
      (TauCeti.isOpen_setOf_injective (X := EuclideanSpace ℝ (Fin d)) (κ := Fin n)).measurableSet
    rw [hset, hc, add_zero, huniv] at hsplit
    exact hsplit
  rw [hzero] at h1
  exact zero_ne_one h1

/-- Combined non-uniqueness refutation of unqualified uniqueness on `(ℝ^d)^n` (`main.tex:271`):
for `0 < r < r_c(d)`, `2 ≤ n`, `1 ≤ d`, both `stationaryPositionLaw r n d` and
`syncDiagonalLaw n d` are invariant probability measures of `gpPositionKernel r n d`, and they
are distinct. -/
theorem not_unique_invariant_gpPositionKernel {r : ℝ} {n d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ∃ π₀ : Measure (Fin n → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure π₀ ∧
      (gpPositionKernel r n d).Invariant π₀ ∧
      (gpPositionKernel r n d).Invariant (stationaryPositionLaw r n d) ∧
      π₀ ≠ stationaryPositionLaw r n d :=
  ⟨syncDiagonalLaw n d, inferInstance, invariant_syncDiagonalLaw r n d,
    invariant_stationaryPositionLaw hr0 hr1 hn hd,
    syncDiagonalLaw_ne_stationaryPositionLaw hr0 hn hd⟩

/-! ### 2. Second-Order Digamma Expansion and Near-Critical Asymptotics -/

/-- Second-order digamma error bound (`rem:sync_d_scaling`):
`|ψ(d / 2) - (log (d / 2) - 1 / d)| ≤ 8 / d ^ 2` for every `1 ≤ d`. -/
theorem abs_digamma_sub_log_add_inv_le {d : ℕ} (hd : 1 ≤ d) :
    |Real.digamma ((d : ℝ) / 2) - (Real.log ((d : ℝ) / 2) - 1 / (d : ℝ))| ≤
      8 / (d : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let x : ℝ := (d : ℝ) / 2
  have hx : 0 < x := half_pos hd_pos
  have harg : |(x : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]
    linarith [Real.pi_pos]
  have hbound := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
    Real.pi_div_two_pos (by linarith [Real.pi_pos]) harg
  have hre_eq : (Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹) =
      ((Real.digamma x - Real.log x + 1 / (d : ℝ) : ℝ) : ℂ) := by
    rw [Complex.digamma_ofReal, ← Complex.ofReal_log hx.le]
    have h2x : (2 * (x : ℂ))⁻¹ = ((1 / (d : ℝ) : ℝ) : ℂ) := by
      push_cast [x]; field_simp [hd_pos.ne']
    rw [h2x]
    push_cast
    ring
  have hnorm_lhs : ‖Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹‖ =
      |Real.digamma x - (Real.log x - 1 / (d : ℝ))| := by
    rw [hre_eq, Complex.norm_real, Real.norm_eq_abs]
    congr 1
    ring
  have hrhs_eq : 2 / ((1 - Real.cos (Real.pi / 2)) ^ 3 * ‖(x : ℂ)‖ ^ 2) = 8 / (d : ℝ) ^ 2 := by
    rw [Real.cos_pi_div_two, Complex.norm_real, Real.norm_of_nonneg hx.le]
    dsimp only [x]
    field_simp [hd_pos.ne']
    ring
  rw [hnorm_lhs, hrhs_eq] at hbound
  exact hbound

/-- Big-O formulation of `rem:sync_d_scaling`: `ψ(d / 2) - (log (d / 2) - 1 / d) = O(1 / d^2)`
as `d → ∞`. -/
theorem isBigO_digamma_half_sub_log_sub_inv :
    (fun d : ℕ ↦ Real.digamma ((d : ℝ) / 2) - (Real.log ((d : ℝ) / 2) - 1 / (d : ℝ)))
      =O[atTop] (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 8 ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ 1 / (d : ℝ) ^ 2 by positivity), mul_one_div]
  exact abs_digamma_sub_log_add_inv_le hd

/-- Near-critical scaling (`eq:deficit_asymptotic`): `α(λ) / (2 * (1 - λ ^ 2)) → 1` as
`λ ↑ 1`. -/
theorem tendsto_alphaLambda_div_two_mul_one_sub_sq :
    Tendsto (fun lam : ℝ ↦ alphaLambda lam / (2 * (1 - lam ^ 2)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have hev_Ioo : ∀ᶠ lam : ℝ in nhdsWithin 1 (Set.Iio 1), lam ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
      lam h0 h1 using ⟨h0, h1⟩
  have hev_small : ∀ᶠ lam : ℝ in nhdsWithin 1 (Set.Iio 1), alphaLambda lam ≤ 2 :=
    tendsto_alphaLambda_nhdsWithin_one.eventually (eventually_le_nhds (by norm_num))
  have hdiff_half :
      Tendsto (fun lam : ℝ ↦ (1 - lam ^ 2) / alphaLambda lam)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 2)) := by
    have hzero : Tendsto (fun lam : ℝ ↦ alphaLambda lam / 3)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      simpa only [zero_div] using tendsto_alphaLambda_nhdsWithin_one.div_const 3
    have hbound : Tendsto (fun lam : ℝ ↦ (1 - lam ^ 2) / alphaLambda lam - 1 / 2)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [hev_Ioo, hev_small] with lam ⟨h0, h1⟩ hle
      obtain ⟨hα0, hαeq⟩ := alphaLambda_spec h0 h1
      set α : ℝ := alphaLambda lam
      have hx_le : ‖(-α : ℂ)‖ / (3 + 1 : ℕ) ≤ 1 / 2 := by
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hα0.le]
        norm_num
        linarith
      have hcexp := Complex.exp_bound' (x := (-α : ℂ)) (n := 3) hx_le
      have hexp_eq :
          Complex.exp (-α : ℂ) - ∑ m ∈ Finset.range 3, (-α : ℂ) ^ m / m.factorial =
            ((Real.exp (-α) - (1 - α + α ^ 2 / 2) : ℝ) : ℂ) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
          ← Complex.ofReal_neg, ← Complex.ofReal_exp]
        push_cast
        norm_num [Nat.factorial]
        ring
      have hnorm_rhs : ‖(-α : ℂ)‖ ^ 3 / (3 : ℕ).factorial * 2 = α ^ 3 / 3 := by
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hα0.le]
        norm_num [Nat.factorial]
        ring
      rw [hexp_eq, hnorm_rhs, Complex.norm_real, Real.norm_eq_abs] at hcexp
      have hlam_eq : (1 - lam ^ 2) / α - 1 / 2 =
          (Real.exp (-α) - (1 - α + α ^ 2 / 2)) / α ^ 2 := by
        rw [alphaRatio_def] at hαeq
        rw [← hαeq]
        field_simp [hα0.ne']
        ring
      rw [Real.norm_eq_abs, hlam_eq, abs_div, abs_of_pos (sq_pos_of_pos hα0)]
      refine (div_le_div_of_nonneg_right hcexp (sq_nonneg α)).trans_eq ?_
      field_simp [hα0.ne']
    have hhalf : Tendsto (fun lam : ℝ ↦ (1 - lam ^ 2) / alphaLambda lam - 1 / 2 + 1 / 2)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 2)) := by
      simpa only [zero_add] using hbound.add_const (1 / 2)
    exact hhalf.congr fun lam ↦ sub_add_cancel _ _
  have hinv : Tendsto (fun lam : ℝ ↦ ((1 - lam ^ 2) / alphaLambda lam)⁻¹ / 2)
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 / 2 : ℝ)⁻¹ / 2)) :=
    (hdiff_half.inv₀ (by norm_num)).div_const 2
  have hlim_one : ((1 / 2 : ℝ)⁻¹ / 2) = 1 := by norm_num
  rw [hlim_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [hev_Ioo] with lam ⟨h0, h1⟩
  have hα0 := (alphaLambda_spec h0 h1).1
  have hne : 1 - lam ^ 2 ≠ 0 := by nlinarith
  field_simp [hα0.ne', hne]

/-- Near-critical logarithmic deficit equivalence (`eq:deficit_asymptotic`):
`log (λ ^ 2 * α(λ)) - log (2 * (1 - λ ^ 2)) → 0` as `λ ↑ 1`. -/
theorem tendsto_log_deficit_sub_log_two_mul_one_sub_sq :
    Tendsto
      (fun lam : ℝ ↦ Real.log (lam ^ 2 * alphaLambda lam) - Real.log (2 * (1 - lam ^ 2)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hev_Ioo : ∀ᶠ lam : ℝ in nhdsWithin 1 (Set.Iio 1), lam ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
      lam h0 h1 using ⟨h0, h1⟩
  have hsq : Tendsto (fun lam : ℝ ↦ lam ^ 2) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    simpa using ((continuous_pow 2).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun lam : ℝ ↦ lam ^ 2 * (alphaLambda lam / (2 * (1 - lam ^ 2))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    simpa only [mul_one] using hsq.mul tendsto_alphaLambda_div_two_mul_one_sub_sq
  have hlog : Tendsto
      (fun lam : ℝ ↦ Real.log (lam ^ 2 * (alphaLambda lam / (2 * (1 - lam ^ 2)))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hprod
  refine hlog.congr' ?_
  filter_upwards [hev_Ioo] with lam ⟨h0, h1⟩
  have hα0 := (alphaLambda_spec h0 h1).1
  have h1lam : 0 < 1 - lam ^ 2 := by nlinarith
  rw [show lam ^ 2 * (alphaLambda lam / (2 * (1 - lam ^ 2))) =
      (lam ^ 2 * alphaLambda lam) / (2 * (1 - lam ^ 2)) by ring,
    Real.log_div (mul_pos (sq_pos_of_pos h0) hα0).ne' (mul_pos two_pos h1lam).ne']

/-! ### 3. Threshold Bounds and Concrete Intended-Domain Witnesses -/

/-- Quantitative lower bound `1 / 2 < r_c(1)` (`criticalRadiusOne ≈ 0.5298`). -/
theorem half_lt_criticalRadiusOne : (1 / 2 : ℝ) < criticalRadiusOne := by
  have hexp_cubed : (Real.exp (2 / 3 : ℝ)) ^ 3 < (2 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
    have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]
    have hpow : Real.exp 1 ^ 2 < (2.7182818286 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by decide)
    linarith [show (2.7182818286 : ℝ) ^ 2 < 8 by norm_num]
  have hexp_two_thirds : Real.exp (2 / 3 : ℝ) < 2 := by
    by_contra hge
    push Not at hge
    have h3 : (2 : ℝ) ^ 3 ≤ (Real.exp (2 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ zero_le_two hge 3
    linarith
  have hexp_gamma : Real.exp Real.eulerMascheroniConstant < 2 :=
    (Real.exp_lt_exp.mpr Real.eulerMascheroniConstant_lt_two_thirds).trans hexp_two_thirds
  have hsq : (1 / 2 : ℝ) ^ 2 < criticalRadiusOne ^ 2 := by
    rw [criticalRadiusOne_def]
    simp_rw [div_pow, one_pow, mul_pow, Real.sq_sqrt zero_le_two, sq, ← Real.exp_add, add_halves]
    exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
  exact (sq_lt_sq₀ (by norm_num) criticalRadiusOne_pos.le).mp hsq

/-- Quantitative upper bound `r_c(1) < 1`. -/
theorem criticalRadiusOne_lt_one : criticalRadiusOne < 1 := by
  have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hexp_gamma : (3 / 2 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
    hexp_half.trans_lt (Real.exp_lt_exp.mpr Real.one_half_lt_eulerMascheroniConstant)
  have hsq : criticalRadiusOne ^ 2 < 1 ^ 2 := by
    rw [criticalRadiusOne_def]
    simp_rw [div_pow, one_pow, mul_pow, Real.sq_sqrt zero_le_two, sq, ← Real.exp_add, add_halves]
    exact div_lt_one (by positivity) |>.mpr (by linarith)
  exact (sq_lt_sq₀ criticalRadiusOne_pos.le zero_le_one).mp hsq

/-- For every `1 ≤ d`, `1 / 2 < criticalRadius d`. -/
theorem half_lt_criticalRadius {d : ℕ} (hd : 1 ≤ d) : (1 / 2 : ℝ) < criticalRadius d := by
  rcases eq_or_lt_of_le hd with rfl | hgt
  · rw [criticalRadius_one_eq]; exact half_lt_criticalRadiusOne
  · exact (half_lt_criticalRadiusOne.trans_eq criticalRadius_one_eq.symm).trans
      (strictMonoOn_criticalRadius (by simp) (by simp [hd]) hgt)

/-- Independent standard Gaussian configurations in `(ℝ^d)^n` (`1 ≤ d`) are almost surely
pairwise distinct (`Function.Injective`). -/
theorem ae_injective_pi_stdGaussian (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))),
      Function.Injective z := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ₀ : Measure E := ProbabilityTheory.stdGaussian E
  let ν : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ μ₀
  have hμ₀_ac : μ₀ ≪ volume := by
    dsimp only [μ₀]
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hvol_zero : (volume : Measure E) ({0} : Set E) = 0 := by
    have hne_top : (⊥ : Submodule ℝ E) ≠ ⊤ := by
      intro hbot
      let i0 : Fin d := ⟨0, hd⟩
      let e0 : E := EuclideanSpace.single i0 (1 : ℝ)
      have h0 : e0 ∈ (⊥ : Submodule ℝ E) := hbot ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at h0
      have hc := congrArg (fun v : E ↦ v i0) h0
      simp [e0, EuclideanSpace.single] at hc
    simpa using Measure.addHaar_submodule (volume : Measure E) ⊥ hne_top
  have hμ₀_sing (x : E) : μ₀ {x} = 0 := by
    refine hμ₀_ac ?_
    have hpre : (fun u : E ↦ -x + u) ⁻¹' {0} = {x} := by
      ext u
      simp [eq_comm]
    rw [← hpre, measure_preimage_add volume (-x) {0}]
    exact hvol_zero
  have hpair_null (s t : Fin n) (hst : s ≠ t) :
      ν {z : Fin n → E | z s = z t} = 0 := by
    have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ μ₀) hst
    let diag : Set (E × E) := {p : E × E | p.1 = p.2}
    have hdiag_meas : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
    have hpre : (fun z : Fin n → E ↦ (z s, z t)) ⁻¹' diag = {z : Fin n → E | z s = z t} := rfl
    rw [← hpre, hmp.measure_preimage hdiag_meas.nullMeasurableSet, Measure.prod_apply hdiag_meas]
    have hfib : ∀ x : E, μ₀ (Prod.mk x ⁻¹' diag) = 0 := fun x ↦ by
      have hset : Prod.mk x ⁻¹' diag = {x} := by
        ext y
        simp [diag, eq_comm]
      rw [hset]
      exact hμ₀_sing x
    simp_rw [hfib, lintegral_zero]
  have hcompl :
      {z : Fin n → E | ¬ Function.Injective z} =
        ⋃ (s : Fin n) (t : Fin n) (_ : s ≠ t), {z : Fin n → E | z s = z t} := by
    ext z
    simp [Function.Injective, not_forall, and_comm]
  rw [ae_iff, hcompl, measure_iUnion_null_iff]
  intro s
  rw [measure_iUnion_null_iff]
  intro t
  rw [measure_iUnion_null_iff]
  exact hpair_null s t

/-- **Supercritical intended-domain witness (`d = 1, n = 2, r = 1 > r_c(1)`)**:
explicit `IsGPCompositionChain` realization from `exists_isGPCompositionChain_of_vectorGP`
whose pairwise squared distances converge a.s. to `0` at negative exponential rate
`criticalRate 1 1 < 0`. -/
theorem supercritical_chain_witness_d1 :
    let ν : Measure (Fin 2 → EuclideanSpace ℝ (Fin 1)) :=
      Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℕ → Ω → (Fin 2 → EuclideanSpace ℝ (Fin 1))),
      IsGPCompositionChain 1 2 1 ν P Z ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun i ↦ ‖Z i ω 0 - Z i ω 1‖ ^ 2) atTop (nhds 0) ∧
        Filter.limsup (fun i : ℕ ↦ (((i : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (‖Z i ω 0 - Z i ω 1‖ ^ 2)))
          atTop ≤ (criticalRate 1 1 : EReal)) ∧
      criticalRate 1 1 < 0 := by
  intro ν
  obtain ⟨Ω, mΩ, P, _, Z, _, _, hZ, _⟩ :=
    exists_isGPCompositionChain_of_vectorGP zero_lt_one 2 1 ν
  have hrc : criticalRadius 1 < 1 := by
    rw [criticalRadius_one_eq]; exact criticalRadiusOne_lt_one
  have hres := (thm_sync_v_convergence_d_isGPCompositionChain (r := 1) (n := 2) (d := 1)
    le_rfl hZ (by decide : (0 : Fin 2) ≠ 1)).1 hrc
  exact ⟨Ω, mΩ, P, inferInstance, Z, hZ, hres⟩

/-- **Subcritical intended-domain witness (`d = 2, n = 3, r = 1 / 2 < r_c(2)`)**:
explicit `IsGPCompositionChain` realization starting from independent `𝒩(0, I_2)` coordinates
whose hypotheses fire `thm_sync_Z_convergence`, `stationaryPositionLaw_not_gaussian`,
`stationaryPositionLaw_pair_subcrit_moments`, and `thm_sync_v_convergence_d_isGPCompositionChain`
Part (ii). -/
theorem subcritical_chain_witness_d2_n3 :
    let r : ℝ := 1 / 2
    let d : ℕ := 2
    let n : ℕ := 3
    let lam : ℝ := r / criticalRadius d
    let ν : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun _ : Fin n ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℕ → Ω → (Fin n → EuclideanSpace ℝ (Fin d))) (u₀ : RealizableSqDist n d),
      IsGPCompositionChain r n d ν P Z ∧
      (∀ i : ℕ, 1 ≤ i →
        MeasureTheory.tvDist (P.map (Z i)) (stationaryPositionLaw r n d) ≤
          MeasureTheory.tvDist (P.map (fun ω ↦ stepDistMap n d u₀ (Z (i - 1) ω)))
            (stationaryPairwiseDistLaw r n d)) ∧
      Tendsto (fun i : ℕ ↦ MeasureTheory.tvDist (P.map (Z i)) (stationaryPositionLaw r n d))
        atTop (nhds 0) ∧
      ¬ ProbabilityTheory.IsGaussian (stationaryPositionLaw r n d) ∧
      lam ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∫ w, Real.log (‖w 0 - w 1‖ ^ 2) ∂(stationaryPositionLaw r n d) ≤
        Real.digamma ((d : ℝ) / 2) + 2 * Real.log 2 + Real.log (lam ^ 2 * alphaLambda lam) ∧
      (stationaryPositionLaw r n d).map (fun w ↦ (w 0, w 1)) ≠
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      (∀ᵐ ω ∂P, ¬ Tendsto (fun i ↦ ‖Z i ω 0 - Z i ω 1‖ ^ 2) atTop (nhds 0)) := by
  intro r d n lam ν
  have hr0 : 0 < r := by norm_num [r]
  have hr1 : r < criticalRadius d := half_lt_criticalRadius (by decide : 1 ≤ d)
  have hν : ∀ᵐ z ∂ν, Function.Injective z := ae_injective_pi_stdGaussian n (by decide : 1 ≤ d)
  obtain ⟨u₀⟩ := nonempty_realizableSqDist (n := n) (d := d) (by decide)
  obtain ⟨Ω, mΩ, P, _, Z, _, _, hZ, _⟩ :=
    exists_isGPCompositionChain_of_vectorGP hr0 n d ν
  have hZconv := thm_sync_Z_convergence hr0 hr1 (by decide) (by decide) hν u₀ hZ
  have hng := stationaryPositionLaw_not_gaussian hr0 hr1 (by decide : 2 ≤ n) (by decide : 1 ≤ d)
  have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hr0 (criticalRadius_pos d), (div_lt_one (criticalRadius_pos d)).mpr hr1⟩
  have hr_eq : lam * criticalRadius d = r := div_mul_cancel₀ r (criticalRadius_pos d).ne'
  have hmom := stationaryPositionLaw_pair_subcrit_moments (n := n) (d := d)
    (by decide) (by decide) hlam (by decide : (0 : Fin n) ≠ 1)
  rw [hr_eq] at hmom
  have hne01 : ∀ᵐ z ∂ν, z 0 ≠ z 1 := hν.mono fun z hz ↦ hz.ne (by decide)
  have hv := (thm_sync_v_convergence_d_isGPCompositionChain (r := r) (n := n) (d := d)
    (by decide) hZ (by decide : (0 : Fin n) ≠ 1)).2 hr0 hr1 hne01
  exact ⟨Ω, mΩ, P, inferInstance, Z, u₀, hZ, hZconv.2.2.2.2.2.2.2.2.2.1,
    hZconv.2.2.2.2.2.2.2.2.2.2, hng.2.2, hlam, hmom.2.1, hmom.2.2.2, hv.1⟩

end Papers.arxiv_2606_08218
