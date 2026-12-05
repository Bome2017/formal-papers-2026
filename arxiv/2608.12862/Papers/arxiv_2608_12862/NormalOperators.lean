module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Yang, C. A. Morales, "Topological
   shadowing for linear operators", arXiv:2608.12862 (v1), https://arxiv.org/abs/2608.12862v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12862.Defs
public import Papers.arxiv_2608_12862.LinearIsometry
public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.DiagonalMeasure
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic

/-!
# Normal Operators with Topological Shadowing on Complex Hilbert Spaces

This module proves that every invertible normal bounded linear operator `T` on a complex Hilbert
space `H` has a closed bounded-orbit subspace `boundedOrbitSet T.toEquiv`, and consequently has
trivial nonwandering set `nonwanderingSet (T : H → H) = {0}` whenever `T` has the topological
shadowing property.

## Main declarations

- `Papers.arxiv_2608_12862.isClosed_boundedOrbitSet_of_isStarNormal`: for an invertible normal
  operator `T : H ≃L[ℂ] H`, the two-sided bounded-orbit locus `boundedOrbitSet T.toEquiv` equals
  the fixed locus of the spectral projection onto the unit circle in `spectrum ℂ (T : H →L[ℂ] H)`
  and is therefore closed.
- `Papers.arxiv_2608_12862.normal_nonwanderingSet_eq_singleton_zero`: if an invertible normal
  operator `T : H ≃L[ℂ] H` has the topological shadowing property, then its nonwandering set is
  `{0}`.

## Source correspondence

Corresponds to Section 3 of
`topological_shadowing_for_linear_operators_arxiv1.tex`
(`arXiv:2608.12862v1`):
- `\label{c-2}` (Theorem C): `Papers.arxiv_2608_12862.isClosed_boundedOrbitSet_of_isStarNormal`
  and `Papers.arxiv_2608_12862.normal_nonwanderingSet_eq_singleton_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12862

open Dynamics Filter MeasureTheory Metric Set TauCeti Topology

private lemma zero_not_mem_spectrum_coe {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (T : H ≃L[ℂ] H) :
    (0 : ℂ) ∉ spectrum ℂ (T : H →L[ℂ] H) := by
  rw [spectrum.mem_iff, not_not]
  refine ⟨⟨-(T : H →L[ℂ] H), -(T.symm : H →L[ℂ] H), ?_, ?_⟩, ?_⟩ <;>
    ext x <;> simp

private noncomputable def invSpecMap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H ≃L[ℂ] H) : C(spectrum ℂ (T : H →L[ℂ] H), ℂ) where
  toFun z := (z : ℂ)⁻¹
  continuous_toFun := continuous_subtype_val.inv₀ fun z hz ↦
    zero_not_mem_spectrum_coe T (hz ▸ z.2)

private lemma invSpecMap_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H ≃L[ℂ] H) (z : spectrum ℂ (T : H →L[ℂ] H)) :
    invSpecMap T z = (z : ℂ)⁻¹ :=
  rfl

private lemma borelCalculus_invSpecMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H ≃L[ℂ] H)
    [IsStarNormal (T : H →L[ℂ] H)] :
    (T : H →L[ℂ] H).borelCalculus (BoundedBorelFunction.ofContinuousMap (invSpecMap T)) =
      (T.symm : H →L[ℂ] H) := by
  let a : H →L[ℂ] H := (T : H →L[ℂ] H)
  let fId : BoundedBorelFunction (spectrum ℂ a) :=
    BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ a))
  let fInv : BoundedBorelFunction (spectrum ℂ a) :=
    BoundedBorelFunction.ofContinuousMap (invSpecMap T)
  have hmul : fId * fInv = 1 := by
    ext z
    have hz : (z : ℂ) ≠ 0 := fun h0 ↦ zero_not_mem_spectrum_coe T (h0 ▸ z.2)
    dsimp only [fId, fInv]
    rw [BoundedBorelFunction.mul_apply, BoundedBorelFunction.ofContinuousMap_apply,
      BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
      ContinuousMap.id_apply, invSpecMap_apply, BoundedBorelFunction.one_apply,
      mul_inv_cancel₀ hz]
  have ha_inv : a * a.borelCalculus fInv = 1 := by
    have hid : a.borelCalculus fId = a := a.borelCalculus_restrict_id
    calc a * a.borelCalculus fInv
        = a.borelCalculus fId * a.borelCalculus fInv := by rw [hid]
      _ = a.borelCalculus (fId * fInv) := (map_mul _ _ _).symm
      _ = a.borelCalculus 1 := by rw [hmul]
      _ = 1 := map_one _
  have hba : (T.symm : H →L[ℂ] H) * a = 1 := by
    ext x
    simp [a]
  calc a.borelCalculus fInv
      = 1 * a.borelCalculus fInv := (one_mul _).symm
    _ = ((T.symm : H →L[ℂ] H) * a) * a.borelCalculus fInv := by rw [hba]
    _ = (T.symm : H →L[ℂ] H) * (a * a.borelCalculus fInv) := mul_assoc _ _ _
    _ = (T.symm : H →L[ℂ] H) * 1 := by rw [ha_inv]
    _ = (T.symm : H →L[ℂ] H) := mul_one _

private lemma diagMeasure_eq_zero_of_norm_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (a : H →L[ℂ] H) [IsStarNormal a] (x : H)
    (f : BoundedBorelFunction (spectrum ℂ a)) {S : Set (spectrum ℂ a)} (hSm : MeasurableSet S)
    (r : ℝ) {M : ℝ} (hr : 1 < r) (hS : ∀ z ∈ S, r ≤ ‖f z‖)
    (hbound : ∀ n : ℕ, ‖a.borelCalculus (f ^ n) x‖ ≤ M) :
    a.diagMeasure x S = 0 := by
  let μ : Measure (spectrum ℂ a) := a.diagMeasure x
  have hle : ∀ n : ℕ, μ.real S * (r ^ 2) ^ n ≤ M ^ 2 := by
    intro n
    let g : spectrum ℂ a → ℝ := fun z ↦ ‖(f ^ n) z‖ ^ 2
    have hg_meas : Measurable g := (f ^ n).measurable.norm.pow_const 2
    have hg_bdd : ∀ z, ‖g z‖ ≤ ‖f ^ n‖ ^ 2 := fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((f ^ n).norm_coe_le_norm z) 2
    have hg_int : Integrable g μ :=
      Integrable.of_bound hg_meas.aestronglyMeasurable (‖f ^ n‖ ^ 2) (.of_forall hg_bdd)
    have hconst_int : IntegrableOn (fun _ : spectrum ℂ a ↦ (r ^ n) ^ 2) S μ :=
      integrableOn_const
    have hpt : ∀ z ∈ S, (r ^ n) ^ 2 ≤ g z := fun z hz ↦ by
      dsimp only [g]
      rw [BoundedBorelFunction.coe_pow, Pi.pow_apply, norm_pow]
      exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hr.le) n)
        (pow_le_pow_left₀ (zero_le_one.trans hr.le) (hS z hz) n) 2
    have h1 : μ.real S * (r ^ 2) ^ n = ∫ _ in S, (r ^ n) ^ 2 ∂μ := by
      rw [setIntegral_const, smul_eq_mul, ← pow_mul, ← pow_mul, mul_comm 2 n]
    have h2 : ∫ _ in S, (r ^ n) ^ 2 ∂μ ≤ ∫ z in S, g z ∂μ :=
      setIntegral_mono_on hconst_int hg_int.integrableOn hSm hpt
    have h3 : ∫ z in S, g z ∂μ ≤ ∫ z, g z ∂μ :=
      setIntegral_le_integral hg_int (.of_forall fun z ↦ sq_nonneg _)
    have h4 : ∫ z, g z ∂μ = ‖a.borelCalculus (f ^ n) x‖ ^ 2 :=
      (a.norm_sq_borelCalculus_apply (f ^ n) x).symm
    have h5 : ‖a.borelCalculus (f ^ n) x‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hbound n) 2
    linarith
  have hr2 : 1 < r ^ 2 := one_lt_pow₀ hr (by decide)
  have hreal0 : μ.real S = 0 := by
    by_contra hne
    have hpos : 0 < μ.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    have htend : Tendsto (fun n : ℕ ↦ μ.real S * (r ^ 2) ^ n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hr2).const_mul_atTop hpos
    obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (M ^ 2)).exists
    linarith [hle n]
  exact (measureReal_eq_zero_iff (measure_ne_top μ S)).mp hreal0

private lemma norm_borelCalculus_pow_of_proj_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (a : H →L[ℂ] H) [IsStarNormal a]
    (B : Set (spectrum ℂ a)) (hB : MeasurableSet B)
    (f : BoundedBorelFunction (spectrum ℂ a)) (hf : ∀ z ∈ B, ‖f z‖ = 1)
    (m : ℕ) (x : H) (hx : a.spectralPVM.proj B hB x = x) :
    ‖(a.borelCalculus f ^ m) x‖ ≤ ‖x‖ := by
  let χB : BoundedBorelFunction (spectrum ℂ a) := BoundedBorelFunction.indicator B hB 1
  have hcomp : (a.borelCalculus f ^ m) x = a.borelCalculus (f ^ m * χB) x := by
    calc (a.borelCalculus f ^ m) x
        = a.borelCalculus (f ^ m) (a.spectralPVM.proj B hB x) := by rw [map_pow, hx]
      _ = a.borelCalculus (f ^ m) (a.borelCalculus χB x) := by rw [← a.borelCalculus_indicator hB]
      _ = (a.borelCalculus (f ^ m) * a.borelCalculus χB) x := rfl
      _ = a.borelCalculus (f ^ m * χB) x := by rw [← map_mul]
  rw [hcomp]
  have hbd : ∀ z : spectrum ℂ a, ‖(f ^ m * χB) z‖ ≤ 1 := fun z ↦ by
    dsimp only [χB]
    rw [BoundedBorelFunction.mul_apply, BoundedBorelFunction.coe_pow, Pi.pow_apply,
      BoundedBorelFunction.indicator_apply, BoundedBorelFunction.coe_one]
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one, norm_pow, hf z hz, one_pow]
    · rw [Set.indicator_of_notMem hz, mul_zero, norm_zero]
      exact zero_le_one
  exact (a.norm_borelCalculus_apply_le zero_le_one hbd x).trans_eq (one_mul ‖x‖)

private lemma coe_toEquiv_zpow_apply {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (L : X ≃L[𝕜] X) (n : ℤ) (x : X) :
    (L.toEquiv ^ n) x = (L ^ n) x := by
  let φ : (X ≃L[𝕜] X) →* (X ≃ X) :=
    { toFun := fun Q ↦ Q.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact DFunLike.congr_fun (map_zpow φ L n).symm x

private lemma cle_pow_apply_eq_clm_pow_apply {𝕜 X : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] (L : X ≃L[𝕜] X) (m : ℕ) (x : X) :
    (L ^ m) x = ((L : X →L[𝕜] X) ^ m) x := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change L ((L ^ k) x) = ((L : X →L[𝕜] X) * ((L : X →L[𝕜] X) ^ k)) x
    rw [mul_apply_eq_comp, ← ih]
    rfl

private lemma cle_zpow_natCast_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H ≃L[ℂ] H) (m : ℕ) (x : H) :
    (T ^ (m : ℤ)) x = ((T : H →L[ℂ] H) ^ m) x := by
  rw [zpow_natCast, cle_pow_apply_eq_clm_pow_apply]

private lemma cle_zpow_neg_natCast_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H ≃L[ℂ] H) (m : ℕ) (x : H) :
    (T ^ (- (m : ℤ))) x = ((T.symm : H →L[ℂ] H) ^ m) x := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  change (T.symm ^ m) x = ((T.symm : H →L[ℂ] H) ^ m) x
  rw [cle_pow_apply_eq_clm_pow_apply]

/-- For an invertible normal bounded linear operator `T` on a complex Hilbert space `H`, the
two-sided bounded-orbit set `boundedOrbitSet T.toEquiv` is closed in `H`. -/
theorem isClosed_boundedOrbitSet_of_isStarNormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H ≃L[ℂ] H) [IsStarNormal (T : H →L[ℂ] H)] :
    IsClosed (boundedOrbitSet T.toEquiv) := by
  let a : H →L[ℂ] H := (T : H →L[ℂ] H)
  let B : Set (spectrum ℂ a) := {z : spectrum ℂ a | ‖(z : ℂ)‖ = 1}
  have hB_closed : IsClosed B :=
    isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const
  have hB : MeasurableSet B := hB_closed.measurableSet
  let Q : H →L[ℂ] H := a.spectralPVM.proj B hB
  let fId : BoundedBorelFunction (spectrum ℂ a) :=
    BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ a))
  let fInv : BoundedBorelFunction (spectrum ℂ a) :=
    BoundedBorelFunction.ofContinuousMap (invSpecMap T)
  have hfa : a.borelCalculus fId = a := a.borelCalculus_restrict_id
  have hfb : a.borelCalculus fInv = (T.symm : H →L[ℂ] H) := borelCalculus_invSpecMap T
  have hchar : ∀ x : H, x ∈ boundedOrbitSet T.toEquiv ↔ Q x = x := by
    intro x
    constructor
    · intro hx
      rw [mem_boundedOrbitSet_iff] at hx
      obtain ⟨M₀, hM₀⟩ := Metric.isBounded_iff_subset_closedBall (0 : H) |>.mp hx
      let M : ℝ := max M₀ 0
      have hM : ∀ n : ℤ, ‖(T ^ n) x‖ ≤ M := fun n ↦ by
        have hmem := hM₀ ⟨n, rfl⟩
        dsimp only at hmem
        rw [Metric.mem_closedBall, dist_zero_right, coe_toEquiv_zpow_apply] at hmem
        exact hmem.trans (le_max_left _ _)
      have ha_bound : ∀ n : ℕ, ‖a.borelCalculus (fId ^ n) x‖ ≤ M := fun n ↦ by
        rw [map_pow, hfa, ← cle_zpow_natCast_apply]
        exact hM (n : ℤ)
      have hb_bound : ∀ n : ℕ, ‖a.borelCalculus (fInv ^ n) x‖ ≤ M := fun n ↦ by
        rw [map_pow, hfb, ← cle_zpow_neg_natCast_apply]
        exact hM (- (n : ℤ))
      let Sgt : ℕ → Set (spectrum ℂ a) := fun k ↦ {z | 1 + 1 / ((k : ℝ) + 1) ≤ ‖(z : ℂ)‖}
      let Slt : ℕ → Set (spectrum ℂ a) := fun k ↦ {z | ‖(z : ℂ)‖ ≤ 1 - 1 / ((k : ℝ) + 2)}
      have hSgt_null : ∀ k : ℕ, a.diagMeasure x (Sgt k) = 0 := fun k ↦ by
        have hSm : MeasurableSet (Sgt k) :=
          (isClosed_le continuous_const
            (continuous_norm.comp continuous_subtype_val)).measurableSet
        refine diagMeasure_eq_zero_of_norm_ge a x fId hSm (1 + 1 / ((k : ℝ) + 1))
          (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
          (fun z hz ↦ ?_) ha_bound
        dsimp only [fId]
        rw [BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
          ContinuousMap.id_apply]
        exact hz
      have hSlt_null : ∀ k : ℕ, a.diagMeasure x (Slt k) = 0 := fun k ↦ by
        have hSm : MeasurableSet (Slt k) :=
          (isClosed_le (continuous_norm.comp continuous_subtype_val)
            continuous_const).measurableSet
        let s : ℝ := 1 - 1 / ((k : ℝ) + 2)
        have hs_pos : 0 < s := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
          have hdiv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) hk2
          dsimp [s]
          linarith
        have hs_lt1 : s < 1 := by
          have hdiv : 0 < 1 / ((k : ℝ) + 2) := by positivity
          dsimp [s]
          linarith
        refine diagMeasure_eq_zero_of_norm_ge a x fInv hSm s⁻¹ (one_lt_inv₀ hs_pos |>.mpr hs_lt1)
          (fun z hz ↦ ?_) hb_bound
        have hz_ne : (z : ℂ) ≠ 0 := fun h0 ↦ zero_not_mem_spectrum_coe T (h0 ▸ z.2)
        have hz_pos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr hz_ne
        dsimp only [fInv]
        rw [BoundedBorelFunction.ofContinuousMap_apply, invSpecMap_apply, norm_inv]
        exact inv_anti₀ hz_pos hz
      have hBc_sub : Bᶜ ⊆ (⋃ k : ℕ, Sgt k) ∪ (⋃ k : ℕ, Slt k) := by
        intro z hz
        rw [mem_compl_iff] at hz
        change ‖(z : ℂ)‖ ≠ 1 at hz
        rcases lt_or_gt_of_ne hz with hlt | hgt
        · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          refine Or.inr (mem_iUnion.mpr ⟨k, ?_⟩)
          have hk' : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
            one_div_lt_one_div_of_lt (by positivity) (by linarith)
          change ‖(z : ℂ)‖ ≤ 1 - 1 / ((k : ℝ) + 2)
          linarith
        · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
          refine Or.inl (mem_iUnion.mpr ⟨k, ?_⟩)
          change 1 + 1 / ((k : ℝ) + 1) ≤ ‖(z : ℂ)‖
          linarith
      have hBc_zero : a.diagMeasure x Bᶜ = 0 := by
        refine le_antisymm ?_ bot_le
        calc a.diagMeasure x Bᶜ
            ≤ a.diagMeasure x ((⋃ k : ℕ, Sgt k) ∪ (⋃ k : ℕ, Slt k)) :=
              measure_mono hBc_sub
          _ ≤ a.diagMeasure x (⋃ k : ℕ, Sgt k) + a.diagMeasure x (⋃ k : ℕ, Slt k) :=
              measure_union_le _ _
          _ = 0 + 0 := by rw [measure_iUnion_null hSgt_null, measure_iUnion_null hSlt_null]
          _ = 0 := zero_add 0
      have hnorm : ‖(ContinuousLinearMap.id ℂ H - Q) x‖ ^ 2 = 0 := by
        rw [← a.spectralPVM.proj_compl B hB, a.spectralPVM.norm_sq_proj_apply,
          a.spectralPVM_diag, hBc_zero, ENNReal.toReal_zero]
      have hsub0 : (ContinuousLinearMap.id ℂ H - Q) x = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff]
        exact hnorm
      change x - Q x = 0 at hsub0
      exact (sub_eq_zero.mp hsub0).symm
    · intro hQx
      rw [mem_boundedOrbitSet_iff, Metric.isBounded_iff_subset_closedBall (0 : H)]
      refine ⟨‖x‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [Metric.mem_closedBall, dist_zero_right, coe_toEquiv_zpow_apply]
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
      · rw [cle_zpow_natCast_apply]
        change ‖(a ^ m) x‖ ≤ ‖x‖
        rw [← hfa]
        refine norm_borelCalculus_pow_of_proj_eq a B hB fId (fun z hz ↦ ?_) m x hQx
        dsimp only [fId]
        rw [BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
          ContinuousMap.id_apply]
        exact hz
      · rw [cle_zpow_neg_natCast_apply, ← hfb]
        refine norm_borelCalculus_pow_of_proj_eq a B hB fInv (fun z hz ↦ ?_) m x hQx
        dsimp only [fInv]
        rw [BoundedBorelFunction.ofContinuousMap_apply, invSpecMap_apply, norm_inv]
        have hz1 : ‖(z : ℂ)‖ = 1 := hz
        rw [hz1, inv_one]
  have heq : boundedOrbitSet T.toEquiv = {x : H | Q x = x} := by
    ext x
    exact hchar x
  rw [heq]
  exact isClosed_eq Q.continuous continuous_id

/-- If an invertible normal bounded linear operator `T : H ≃L[ℂ] H` on a complex Hilbert space has
the topological shadowing property, then its nonwandering set `nonwanderingSet (T : H → H)` equals
`{0}`. -/
theorem normal_nonwanderingSet_eq_singleton_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H ≃L[ℂ] H) [IsStarNormal (T : H →L[ℂ] H)]
    (hs : HasTopologicalShadowing T.toEquiv) :
    nonwanderingSet (T : H → H) = {0} := by
  have hbot : boundedOrbitSubmodule (𝕜 := ℂ) T = ⊥ :=
    boundedOrbitSubmodule_eq_bot_of_hasTopologicalShadowing hs
      (isClosed_boundedOrbitSet_of_isStarNormal T)
  have hEc_zero : ∀ w : H, w ∈ boundedOrbitSet T.toEquiv → w = 0 := fun w hw ↦ by
    have hw' : w ∈ boundedOrbitSubmodule (𝕜 := ℂ) T := mem_boundedOrbitSubmodule_iff.mpr hw
    rwa [hbot, Submodule.mem_bot] at hw'
  ext x
  rw [mem_singleton_iff]
  constructor
  · intro hx
    have hnorm_lt : ∀ r : ℝ, 0 < r → ‖x‖ < 2 * r := by
      intro r hr
      obtain ⟨δ, hδ⟩ := (hasTopologicalShadowing_iff.mp hs) (PositiveContinuousMap.const r hr)
      obtain ⟨r₀, hr₀, hδ_cont⟩ := Metric.continuousAt_iff.mp
        (δ.continuous.continuousAt (x := x)) (δ x / 2) (half_pos (δ.pos x))
      let ρ : ℝ := min (δ x / 4) (min r₀ r)
      have hρ : 0 < ρ := lt_min (div_pos (δ.pos x) (by norm_num)) (lt_min hr₀ hr)
      obtain ⟨n, hn, y, hy_ball, hTy_ball⟩ :=
        isNonwanderingPt_iff.mp hx (Metric.ball x ρ) (Metric.ball_mem_nhds x hρ)
      rw [mem_preimage] at hTy_ball
      rw [Metric.mem_ball] at hy_ball hTy_ball
      have hTy_r₀ : dist ((T : H → H)^[n] y) x < r₀ :=
        lt_of_lt_of_le hTy_ball ((min_le_right _ _).trans (min_le_left _ _))
      have hδ_lower : δ x / 2 < δ ((T : H → H)^[n] y) := by
        have hdist := hδ_cont hTy_r₀
        rw [Real.dist_eq, abs_sub_lt_iff] at hdist
        have hsub : δ x - δ ((T : H → H)^[n] y) < δ x / 2 := hdist.2
        linarith
      have hTy_y : dist ((T : H → H)^[n] y) y < δ ((T : H → H)^[n] y) := by
        have htri : dist ((T : H → H)^[n] y) y ≤
            dist ((T : H → H)^[n] y) x + dist x y := dist_triangle _ x y
        have hyx : dist x y < ρ := by rwa [dist_comm]
        have hρ1 : ρ ≤ δ x / 4 := min_le_left _ _
        linarith
      let u : ℤ → H := fun m ↦ (T : H → H)^[(m % (n : ℤ)).toNat] y
      have hu_po : IsTopologicalPseudoOrbit T.toEquiv δ u := by
        rw [isTopologicalPseudoOrbit_iff]
        intro m
        have hn_pos : (0 : ℤ) < n := by omega
        have hmod_nn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m hn_pos.ne'
        have hmod_lt : m % (n : ℤ) < n := Int.emod_lt_of_pos m hn_pos
        let k : ℕ := (m % (n : ℤ)).toNat
        have hk_eq : (k : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hmod_nn
        have hk_lt : k < n := by omega
        by_cases hk1 : k + 1 < n
        · have h1 : (1 : ℤ) % (n : ℤ) = 1 := Int.emod_eq_of_lt zero_le_one (by omega)
          have hmod1 : (m + 1) % (n : ℤ) = (k + 1 : ℕ) := by
            rw [Int.add_emod, h1, ← hk_eq, Int.emod_eq_of_lt] <;> omega
          have htoNat1 : ((m + 1) % (n : ℤ)).toNat = k + 1 := by
            rw [hmod1, Int.toNat_natCast]
          have hstep : T.toEquiv (u m) = u (m + 1) := by
            dsimp [u]
            change (T : H → H) ((T : H → H)^[k] y) =
              (T : H → H)^[((m + 1) % (n : ℤ)).toNat] y
            rw [htoNat1, Function.iterate_succ_apply']
          rw [hstep, dist_self]
          exact δ.pos _
        · have hk_eq_n : k + 1 = n := by omega
          have hdvd : (n : ℤ) ∣ m + 1 := ⟨m / (n : ℤ) + 1, by
            have hdiv := Int.mul_ediv_add_emod m (n : ℤ)
            have hk1z : m % (n : ℤ) + 1 = n := by omega
            linarith⟩
          have hmod1 : (m + 1) % (n : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdvd
          have htoNat1 : ((m + 1) % (n : ℤ)).toNat = 0 := by rw [hmod1]; rfl
          have hTum : T.toEquiv (u m) = (T : H → H)^[n] y := by
            dsimp [u]
            change (T : H → H) ((T : H → H)^[k] y) = (T : H → H)^[n] y
            rw [← hk_eq_n]
            exact (Function.iterate_succ_apply' (T : H → H) k y).symm
          have hu1 : u (m + 1) = y := by
            dsimp [u]
            rw [htoNat1, Function.iterate_zero_apply]
          rw [hTum, hu1]
          exact hTy_y
      obtain ⟨z, hz⟩ := hδ u hu_po
      rw [topologicalShadows_iff] at hz
      let C : ℝ := ∑ j ∈ Finset.range n, ‖(T : H → H)^[j] y‖
      have hz_mem : z ∈ boundedOrbitSet T.toEquiv := by
        rw [mem_boundedOrbitSet_iff, Metric.isBounded_iff_subset_closedBall (0 : H)]
        refine ⟨r + C, ?_⟩
        rintro _ ⟨m, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hn_pos : (0 : ℤ) < n := by omega
        have hmod_nn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m hn_pos.ne'
        have hmod_lt : m % (n : ℤ) < n := Int.emod_lt_of_pos m hn_pos
        have hk_lt : (m % (n : ℤ)).toNat < n := by omega
        have hum_le : ‖u m‖ ≤ C := by
          dsimp [u, C]
          exact Finset.single_le_sum (f := fun j ↦ ‖(T : H → H)^[j] y‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk_lt)
        have hzm : dist ((T.toEquiv ^ m) z) (u m) < r := by
          simpa [PositiveContinuousMap.const_apply] using hz m
        have htri : dist ((T.toEquiv ^ m) z) 0 ≤
            dist ((T.toEquiv ^ m) z) (u m) + dist (u m) 0 := dist_triangle _ (u m) 0
        rw [dist_zero_right, dist_zero_right] at htri
        linarith
      have hz0 : z = 0 := hEc_zero z hz_mem
      have h0 : dist ((T.toEquiv ^ (0 : ℤ)) z) (u 0) < r := by
        simpa [PositiveContinuousMap.const_apply] using hz 0
      have hu0 : u 0 = y := by dsimp [u]
      rw [hz0, zpow_zero, Equiv.Perm.one_apply, hu0, dist_zero_left] at h0
      have hyx_r : dist x y < r := by
        rw [dist_comm]
        exact lt_of_lt_of_le hy_ball ((min_le_right _ _).trans (min_le_right _ _))
      have htri : dist x 0 ≤ dist x y + dist y 0 := dist_triangle x y 0
      rw [dist_zero_right, dist_zero_right] at htri
      linarith
    by_contra hx0
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hlt := hnorm_lt (‖x‖ / 2) (half_pos hx_pos)
    linarith
  · rintro rfl
    rw [mem_nonwanderingSet_iff, isNonwanderingPt_iff]
    intro U hU
    refine ⟨1, le_rfl, 0, mem_of_mem_nhds hU, ?_⟩
    rw [mem_preimage, Function.iterate_one, map_zero]
    exact mem_of_mem_nhds hU

end Papers.arxiv_2608_12862
