module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "The differentiation and
   integration operator on weighted spaces of analytic functions in the weight sequence
   setting", arXiv:2610.11902, https://arxiv.org/abs/2610.11902. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedAnalytic.EntireSpace
public import PaperLib.Analysis.Complex.WeightedAnalytic.WeightSeq

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2610_11902.AssocFunTheory
import Papers.arxiv_2610_11902.WeightSeqBasics

/-!
# Essential Weights and Associated Sequences for `arXiv:2610.11902` (Sections 2.3, 2.5–2.6)

Develops weight-function systems (`dilateWeight`, `powWeight`), continuous inclusions on
$H^0_v(\mathbb{C})$ (`inclusionZero`), essential weights (`associatedGrowth`, `essentialWeight`,
`IsEssentialEntireWeight`, isometric norm identity), associated weight sequences (`assocWeightSeq`,
log-convexity, superlinear growth, critical-point interleaving), and sequence-induced weights.

## Source correspondence

* `\label{parametersection}`, `\eqref{218equ}`: `dilateWeight`, `powWeight`, preservation and
  equivalence theorems for entire, normalized, and log-convex weights.
* `\label{essentialdef}`, `\eqref{corrgrowthcond}`–`\eqref{assoweightv}`: `associatedGrowth`,
  `essentialWeight`, `IsEssentialEntireWeight`, `iSup_norm_mul_essentialWeight_eq`.
* `\eqref{vBMTweight1equ1}`, `\eqref{vBMTweight1equ2}`, `\eqref{solidequ65}`, `\eqref{equ14}`:
  `assocWeightSeq`, `critical_point_interleaving`, `isLogConvexWeightSeq_assocWeightSeq`,
  `isLCWeightSeq_assocWeightSeq`, `weightPreceq_seqWeight_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_11902

open Complex.WeightedAnalytic Filter Finset Metric Set Topology

/-! ### Section 1: Weight Transformations (`\label{parametersection}`, `\eqref{218equ}`) -/

section WeightTransformations

/-- Radial dilation `v_c(t) = v(c * t)` of a weight function `v`. -/
def dilateWeight (v : ℝ → ℝ) (c t : ℝ) : ℝ := v (c * t)
lemma dilateWeight_def (v : ℝ → ℝ) (c t : ℝ) : dilateWeight v c t = v (c * t) := rfl
@[simp, grind =] lemma dilateWeight_apply (v : ℝ → ℝ) (c t : ℝ) :
    dilateWeight v c t = v (c * t) := rfl

/-- Power scaling `v^c(t) = (v(t))^c` of a weight function `v`. -/
def powWeight (v : ℝ → ℝ) (c t : ℝ) : ℝ := (v t) ^ c
lemma powWeight_def (v : ℝ → ℝ) (c t : ℝ) : powWeight v c t = (v t) ^ c := rfl
@[simp, grind =] lemma powWeight_apply (v : ℝ → ℝ) (c t : ℝ) : powWeight v c t = (v t) ^ c := rfl

private lemma isEntireWeight_congr_Ici {v₁ v₂ : ℝ → ℝ} (h : Set.EqOn v₁ v₂ (Set.Ici 0)) :
    IsEntireWeight v₁ ↔ IsEntireWeight v₂ := by
  have imp : ∀ {a b : ℝ → ℝ}, Set.EqOn a b (Set.Ici 0) →
      IsEntireWeight a → IsEntireWeight b := fun {a b} hab ha ↦ by
    rw [isEntireWeight_iff]
    refine ⟨fun t ht ↦ hab ht ▸ ha.pos ht, ha.continuousOn.congr fun t ht ↦ (hab ht).symm,
      fun s hs t ht hst ↦ ?_, fun k ↦ (ha.rapidlyDecreasing k).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by rw [hab ht])⟩
    rw [← hab hs, ← hab ht]; exact ha.antitoneOn hs ht hst
  exact ⟨imp h, imp h.symm⟩

private lemma isLogConvexEntireWeight_congr_Ici {v₁ v₂ : ℝ → ℝ}
    (h : Set.EqOn v₁ v₂ (Set.Ici 0)) :
    IsLogConvexEntireWeight v₁ ↔ IsLogConvexEntireWeight v₂ := by
  have hphi : phiOfWeight v₁ = phiOfWeight v₂ :=
    funext fun t ↦ by simp only [phiOfWeight_apply, h (Real.exp_nonneg t)]
  rw [isLogConvexEntireWeight_iff, isLogConvexEntireWeight_iff, isEntireWeight_congr_Ici h, hphi]

private lemma isNormalizedEntireWeight_congr_Ici {v₁ v₂ : ℝ → ℝ}
    (h : Set.EqOn v₁ v₂ (Set.Ici 0)) :
    IsNormalizedEntireWeight v₁ ↔ IsNormalizedEntireWeight v₂ := by
  have hIcc : (∀ t ∈ Set.Icc (0 : ℝ) 1, v₁ t = 1) ↔ (∀ t ∈ Set.Icc (0 : ℝ) 1, v₂ t = 1) :=
    forall₂_congr fun t ht ↦ by rw [h ht.1]
  rw [isNormalizedEntireWeight_iff, isNormalizedEntireWeight_iff,
    isEntireWeight_congr_Ici h, hIcc]

private lemma dilateWeight_inv_self (v : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    dilateWeight (dilateWeight v c) c⁻¹ = v := by
  ext t; simp [dilateWeight_apply, ← mul_assoc, mul_inv_cancel₀ hc]

private lemma powWeight_inv_eqOn {v : ℝ → ℝ} (hv_nn : ∀ t, 0 ≤ t → 0 ≤ v t) {c : ℝ}
    (hc : 0 < c) : Set.EqOn (powWeight (powWeight v c) c⁻¹) v (Set.Ici 0) := fun t ht ↦ by
  simp only [powWeight_apply, ← Real.rpow_mul (hv_nn t ht), mul_inv_cancel₀ hc.ne', Real.rpow_one]

/-- Positive dilation `c > 0` preserves `IsEntireWeight`. -/
theorem isEntireWeight_dilateWeight {v : ℝ → ℝ} (hv : IsEntireWeight v) {c : ℝ} (hc : 0 < c) :
    IsEntireWeight (dilateWeight v c) := by
  rw [isEntireWeight_iff]
  refine ⟨fun _ ht ↦ hv.pos (mul_nonneg hc.le ht),
    hv.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
      fun _ ht ↦ mul_nonneg hc.le ht,
    fun _ hs _ ht hst ↦ hv.antitoneOn (mul_nonneg hc.le hs) (mul_nonneg hc.le ht)
      (mul_le_mul_of_nonneg_left hst hc.le), fun k ↦ ?_⟩
  have hscaled : Tendsto (fun t : ℝ ↦ (c ^ k)⁻¹ * ((c * t) ^ k * v (c * t))) atTop (𝓝 0) := by
    simpa using ((hv.rapidlyDecreasing k).comp (Tendsto.const_mul_atTop hc tendsto_id)).const_mul
      (c ^ k)⁻¹
  refine hscaled.congr fun t ↦ ?_
  simp only [dilateWeight_apply, mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_pos hc k).ne', one_mul]

/-- Positive power scaling `c > 0` preserves `IsEntireWeight`. -/
theorem isEntireWeight_powWeight {v : ℝ → ℝ} (hv : IsEntireWeight v) {c : ℝ} (hc : 0 < c) :
    IsEntireWeight (powWeight v c) := by
  rw [isEntireWeight_iff]
  refine ⟨fun _ ht ↦ Real.rpow_pos_of_pos (hv.pos ht) c,
    hv.continuousOn.rpow_const fun _ ht ↦ Or.inl (hv.ne_zero ht),
    fun _ hs _ ht hst ↦ Real.rpow_le_rpow (hv.nonneg ht) (hv.antitoneOn hs ht hst) hc.le,
    fun k ↦ ?_⟩
  set m : ℕ := Nat.ceil ((k : ℝ) / c)
  have hkm : (k : ℝ) ≤ (m : ℝ) * c := (div_le_iff₀ hc).mp (Nat.le_ceil _)
  have hupper : Tendsto (fun t : ℝ ↦ (t ^ m * v t) ^ c) atTop (𝓝 0) := by
    rw [← Real.zero_rpow hc.ne']
    exact (Real.continuous_rpow_const hc.le).continuousAt.tendsto.comp (hv.rapidlyDecreasing m)
  refine squeeze_zero' (Eventually.mono (eventually_ge_atTop (1 : ℝ)) fun t ht ↦
    mul_nonneg (pow_nonneg (zero_le_one.trans ht) k)
      (Real.rpow_nonneg (hv.nonneg (zero_le_one.trans ht)) c))
    (Eventually.mono (eventually_ge_atTop (1 : ℝ)) fun t ht ↦ ?_) hupper
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  calc t ^ k * powWeight v c t
      = t ^ (k : ℝ) * (v t) ^ c := by rw [powWeight_apply, Real.rpow_natCast]
    _ ≤ t ^ ((m : ℝ) * c) * (v t) ^ c := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le ht hkm) (Real.rpow_nonneg (hv.nonneg ht0) c)
    _ = (t ^ m) ^ c * (v t) ^ c := by rw [Real.rpow_mul ht0, Real.rpow_natCast]
    _ = (t ^ m * v t) ^ c := (Real.mul_rpow (pow_nonneg ht0 m) (hv.nonneg ht0)).symm

/-- Contractive positive dilation `0 < c ≤ 1` preserves `IsNormalizedEntireWeight`. -/
theorem isNormalizedEntireWeight_dilateWeight {v : ℝ → ℝ} (hv : IsNormalizedEntireWeight v)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) : IsNormalizedEntireWeight (dilateWeight v c) := by
  rw [isNormalizedEntireWeight_iff]
  exact ⟨isEntireWeight_dilateWeight hv.isEntireWeight hc0, fun t ht ↦ by
    rw [dilateWeight_apply]; exact hv.eq_one ⟨mul_nonneg hc0.le ht.1, by nlinarith [ht.1, ht.2]⟩⟩

/-- Expansive dilation `1 ≤ c` reflects `IsNormalizedEntireWeight`. -/
theorem isNormalizedEntireWeight_of_dilateWeight {v : ℝ → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hv : IsNormalizedEntireWeight (dilateWeight v c)) : IsNormalizedEntireWeight v := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  rw [← dilateWeight_inv_self v hc0.ne']
  exact isNormalizedEntireWeight_dilateWeight hv (inv_pos.mpr hc0) (inv_le_one_of_one_le₀ hc)

/-- Positive power scaling `c > 0` preserves `IsNormalizedEntireWeight`. -/
theorem isNormalizedEntireWeight_powWeight {v : ℝ → ℝ} (hv : IsNormalizedEntireWeight v)
    {c : ℝ} (hc : 0 < c) : IsNormalizedEntireWeight (powWeight v c) := by
  rw [isNormalizedEntireWeight_iff]
  exact ⟨isEntireWeight_powWeight hv.isEntireWeight hc,
    fun _ ht ↦ by simp [powWeight_apply, hv.eq_one ht]⟩

/-- Positive dilation `c > 0` preserves `IsLogConvexEntireWeight`. -/
theorem isLogConvexEntireWeight_dilateWeight {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v)
    {c : ℝ} (hc : 0 < c) : IsLogConvexEntireWeight (dilateWeight v c) := by
  rw [isLogConvexEntireWeight_iff]
  refine ⟨isEntireWeight_dilateWeight hv.isEntireWeight hc, convex_univ,
    fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hphi : ∀ s : ℝ, phiOfWeight (dilateWeight v c) s = phiOfWeight v (s + Real.log c) :=
    fun s ↦ by
      simp only [phiOfWeight_apply, dilateWeight_apply, Real.exp_add, Real.exp_log hc, mul_comm]
  rw [hphi, hphi, hphi, show a • x + b • y + Real.log c =
    a • (x + Real.log c) + b • (y + Real.log c) by
    simp only [smul_eq_mul]; linear_combination (Real.log c) * hab.symm]
  exact hv.convexOn_phi.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Positive power scaling `c > 0` preserves `IsLogConvexEntireWeight`. -/
theorem isLogConvexEntireWeight_powWeight {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v) {c : ℝ}
    (hc : 0 < c) : IsLogConvexEntireWeight (powWeight v c) := by
  rw [isLogConvexEntireWeight_iff]
  refine ⟨isEntireWeight_powWeight hv.isEntireWeight hc, ?_⟩
  rw [show phiOfWeight (powWeight v c) = fun t ↦ c • phiOfWeight v t from
    funext fun t ↦ by
      simp only [phiOfWeight_apply, powWeight_apply, smul_eq_mul,
        Real.log_rpow (hv.isEntireWeight.pos (Real.exp_nonneg t))]; ring]
  exact hv.convexOn_phi.smul hc.le

/-- Equivalence `IsEntireWeight (dilateWeight v c) ↔ IsEntireWeight v` for `c > 0`. -/
theorem isEntireWeight_dilateWeight_iff {v : ℝ → ℝ} {c : ℝ} (hc : 0 < c) :
    IsEntireWeight (dilateWeight v c) ↔ IsEntireWeight v :=
  ⟨fun h ↦ dilateWeight_inv_self v hc.ne' ▸ isEntireWeight_dilateWeight h (inv_pos.mpr hc),
    fun h ↦ isEntireWeight_dilateWeight h hc⟩

/-- Equivalence `IsLogConvexEntireWeight (dilateWeight v c) ↔ IsLogConvexEntireWeight v`
(`c > 0`). -/
theorem isLogConvexEntireWeight_dilateWeight_iff {v : ℝ → ℝ} {c : ℝ} (hc : 0 < c) :
    IsLogConvexEntireWeight (dilateWeight v c) ↔ IsLogConvexEntireWeight v :=
  ⟨fun h ↦ dilateWeight_inv_self v hc.ne' ▸
      isLogConvexEntireWeight_dilateWeight h (inv_pos.mpr hc),
    fun h ↦ isLogConvexEntireWeight_dilateWeight h hc⟩

/-- Equivalence `IsEntireWeight (powWeight v c) ↔ IsEntireWeight v` (`c > 0`, `v ≥ 0` on
`[0, ∞)`). -/
theorem isEntireWeight_powWeight_iff {v : ℝ → ℝ} (hv_nn : ∀ t, 0 ≤ t → 0 ≤ v t) {c : ℝ}
    (hc : 0 < c) : IsEntireWeight (powWeight v c) ↔ IsEntireWeight v :=
  ⟨fun h ↦ (isEntireWeight_congr_Ici (powWeight_inv_eqOn hv_nn hc)).mp
      (isEntireWeight_powWeight h (inv_pos.mpr hc)),
    fun h ↦ isEntireWeight_powWeight h hc⟩

/-- Equivalence `IsLogConvexEntireWeight (powWeight v c) ↔ IsLogConvexEntireWeight v`
(`c > 0`, `v ≥ 0` on `[0, ∞)`). -/
theorem isLogConvexEntireWeight_powWeight_iff {v : ℝ → ℝ} (hv_nn : ∀ t, 0 ≤ t → 0 ≤ v t) {c : ℝ}
    (hc : 0 < c) : IsLogConvexEntireWeight (powWeight v c) ↔ IsLogConvexEntireWeight v :=
  ⟨fun h ↦ (isLogConvexEntireWeight_congr_Ici (powWeight_inv_eqOn hv_nn hc)).mp
      (isLogConvexEntireWeight_powWeight h (inv_pos.mpr hc)),
    fun h ↦ isLogConvexEntireWeight_powWeight h hc⟩

/-- Equivalence `IsNormalizedEntireWeight (powWeight v c) ↔ IsNormalizedEntireWeight v`
(`c > 0`, `v ≥ 0` on `[0, ∞)`). -/
theorem isNormalizedEntireWeight_powWeight_iff {v : ℝ → ℝ} (hv_nn : ∀ t, 0 ≤ t → 0 ≤ v t) {c : ℝ}
    (hc : 0 < c) : IsNormalizedEntireWeight (powWeight v c) ↔ IsNormalizedEntireWeight v :=
  ⟨fun h ↦ (isNormalizedEntireWeight_congr_Ici (powWeight_inv_eqOn hv_nn hc)).mp
      (isNormalizedEntireWeight_powWeight h (inv_pos.mpr hc)),
    fun h ↦ isNormalizedEntireWeight_powWeight h hc⟩

/-- `\eqref{218equ}`: positive dilation of `seqWeight M` equals `seqWeight (scaleSeq M c⁻¹)`. -/
theorem dilateWeight_seqWeight (M : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    dilateWeight (seqWeight M) c t = seqWeight (scaleSeq M c⁻¹) t := by
  rw [dilateWeight_apply, seqWeight_dilate M hc t]

end WeightTransformations

/-! ### Section 2: Continuous Inclusion for $H^0_v(\mathbb{C})$ -/

section InclusionZero

/-- Continuous inclusion `WeightedEntireZero v₁ hv₁ →L[ℂ] WeightedEntireZero v₂ hv₂` from
`WeightPreceq v₁ v₂`. -/
def inclusionZero {v₁ v₂ : ℝ → ℝ} (hv₁ : IsEntireWeight v₁) (hv₂ : IsEntireWeight v₂)
    (h : WeightPreceq v₁ v₂) : WeightedEntireZero v₁ hv₁ →L[ℂ] WeightedEntireZero v₂ hv₂ :=
  let hw := (weightPreceq_iff v₁ v₂).mp h
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨inclusionInfty hv₁ hv₂ h f.toInfty, by
          obtain ⟨C, _, hle⟩ := hw
          simp_rw [inclusionInfty_apply, WeightedEntireZero.toInfty_apply]
          exact squeeze_zero
            (fun z ↦ mul_nonneg (norm_nonneg _) (hv₂.nonneg (norm_nonneg z)))
            (fun z ↦ calc ‖f z‖ * v₂ ‖z‖ ≤ ‖f z‖ * (C * v₁ ‖z‖) :=
                  mul_le_mul_of_nonneg_left (hle ‖z‖ (norm_nonneg z)) (norm_nonneg _)
              _ = C * (‖f z‖ * v₁ ‖z‖) := by ring)
            (by simpa only [mul_zero] using f.tendsto_zero.const_mul C)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    hw.choose fun f ↦ by
      rw [WeightedEntireZero.norm_eq_toInfty, WeightedEntireZero.norm_eq_toInfty]
      exact norm_inclusionInfty_apply_le hv₁ hv₂ h (zero_le_one.trans hw.choose_spec.1)
        hw.choose_spec.2 f.toInfty

@[simp] lemma inclusionZero_apply {v₁ v₂ : ℝ → ℝ} (hv₁ : IsEntireWeight v₁)
    (hv₂ : IsEntireWeight v₂) (h : WeightPreceq v₁ v₂) (f : WeightedEntireZero v₁ hv₁)
    (z : ℂ) : inclusionZero hv₁ hv₂ h f z = f z := rfl

/-- Norm bound on `inclusionZero` from an explicit domination constant `C ≥ 0`. -/
theorem norm_inclusionZero_apply_le {v₁ v₂ : ℝ → ℝ} (hv₁ : IsEntireWeight v₁)
    (hv₂ : IsEntireWeight v₂) (h : WeightPreceq v₁ v₂) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ t, 0 ≤ t → v₂ t ≤ C * v₁ t) (f : WeightedEntireZero v₁ hv₁) :
    ‖inclusionZero hv₁ hv₂ h f‖ ≤ C * ‖f‖ := by
  rw [WeightedEntireZero.norm_eq_toInfty, WeightedEntireZero.norm_eq_toInfty]
  exact norm_inclusionInfty_apply_le hv₁ hv₂ h hC hle f.toInfty

end InclusionZero

/-! ### Section 3: Essential Weights (`\label{essentialdef}`, `\eqref{assoweightv}`) -/

section EssentialWeight

/-- Associated growth function `\widetilde{w_v}(z) = \sup \{|f(z)| : f \in B_{w_v}(\mathbb{C})\}`
(`\eqref{assoweightw}`). -/
def associatedGrowth (v : ℝ → ℝ) (z : ℂ) : ℝ :=
  ⨆ f : {f : ℂ → ℂ // Differentiable ℂ f ∧ ∀ w : ℂ, ‖f w‖ * v ‖w‖ ≤ 1}, ‖f.1 z‖

lemma associatedGrowth_def (v : ℝ → ℝ) (z : ℂ) : associatedGrowth v z =
    ⨆ f : {f : ℂ → ℂ // Differentiable ℂ f ∧ ∀ w : ℂ, ‖f w‖ * v ‖w‖ ≤ 1}, ‖f.1 z‖ := rfl

/-- Essential weight `\widetilde{v}(t) = (\widetilde{w_v}(t))^{-1}` (`\eqref{assoweightv}`). -/
def essentialWeight (v : ℝ → ℝ) (t : ℝ) : ℝ := (associatedGrowth v (t : ℂ))⁻¹
lemma essentialWeight_def (v : ℝ → ℝ) (t : ℝ) :
    essentialWeight v t = (associatedGrowth v (t : ℂ))⁻¹ := rfl

/-- An entire weight `v` is essential if `v` is equivalent to `essentialWeight v`. -/
def IsEssentialEntireWeight (v : ℝ → ℝ) : Prop := WeightEquiv v (essentialWeight v)
lemma isEssentialEntireWeight_def (v : ℝ → ℝ) :
    IsEssentialEntireWeight v = WeightEquiv v (essentialWeight v) := rfl
@[simp, grind =] lemma isEssentialEntireWeight_iff (v : ℝ → ℝ) :
    IsEssentialEntireWeight v ↔ WeightEquiv v (essentialWeight v) := Iff.rfl

private lemma bddAbove_associatedGrowth {v : ℝ → ℝ} (hv : IsEntireWeight v) (z : ℂ) :
    BddAbove (Set.range fun f : {f : ℂ → ℂ // Differentiable ℂ f ∧ ∀ w : ℂ, ‖f w‖ * v ‖w‖ ≤ 1} ↦
      ‖f.1 z‖) := by
  refine ⟨(v ‖z‖)⁻¹, ?_⟩; rintro _ ⟨f, rfl⟩; dsimp only
  rw [← one_div, le_div_iff₀ (hv.pos (norm_nonneg z))]; exact f.2.2 z

/-- The associated growth function `associatedGrowth v` is radially invariant on `ℂ`. -/
theorem associatedGrowth_radial (v : ℝ → ℝ) (z : ℂ) :
    associatedGrowth v z = associatedGrowth v (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · subst hz; simp
  · set u : ℂ := z / (‖z‖ : ℂ)
    have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hu_norm : ‖u‖ = 1 := by simp [u, Complex.norm_real, div_self (norm_ne_zero_iff.mpr hz)]
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
    have hu_inv_norm : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu_norm, inv_one]
    have huz : u * (‖z‖ : ℂ) = z := div_mul_cancel₀ z hzn
    let S := {f : ℂ → ℂ // Differentiable ℂ f ∧ ∀ w : ℂ, ‖f w‖ * v ‖w‖ ≤ 1}
    let e : S ≃ S :=
      { toFun := fun f ↦ ⟨fun w ↦ f.1 (u * w), f.2.1.comp (differentiable_id.const_smul u),
          fun w ↦ by simpa only [norm_mul, hu_norm, one_mul] using f.2.2 (u * w)⟩
        invFun := fun f ↦ ⟨fun w ↦ f.1 (u⁻¹ * w), f.2.1.comp (differentiable_id.const_smul u⁻¹),
          fun w ↦ by simpa only [norm_mul, hu_inv_norm, one_mul] using f.2.2 (u⁻¹ * w)⟩
        left_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ by
          simp [← mul_assoc, mul_inv_cancel₀ hu_ne]
        right_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ by
          simp [← mul_assoc, inv_mul_cancel₀ hu_ne] }
    rw [associatedGrowth_def, associatedGrowth_def, ← e.symm.iSup_comp]
    congr 1; ext f
    have hinv_z : u⁻¹ * z = (‖z‖ : ℂ) := by
      calc u⁻¹ * z = u⁻¹ * (u * (‖z‖ : ℂ)) := by rw [huz]
        _ = (‖z‖ : ℂ) := by rw [← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]
    simp [e, hinv_z]

/-- For an entire weight `v`, `associatedGrowth v z > 0` for all `z : ℂ`. -/
theorem associatedGrowth_pos {v : ℝ → ℝ} (hv : IsEntireWeight v) (z : ℂ) :
    0 < associatedGrowth v z := by
  let g : {f : ℂ → ℂ // Differentiable ℂ f ∧ ∀ w : ℂ, ‖f w‖ * v ‖w‖ ≤ 1} :=
    ⟨fun _ ↦ ((v 0)⁻¹ : ℂ), differentiable_const _, fun w ↦ by
      dsimp only; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hv.nonneg le_rfl)]
      exact (mul_le_mul_of_nonneg_left (hv.le_zero (norm_nonneg w))
        (inv_nonneg.mpr (hv.nonneg le_rfl))).trans_eq (inv_mul_cancel₀ (hv.ne_zero le_rfl))⟩
  have hpos : 0 < ‖g.1 z‖ := by
    simp only [g, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hv.nonneg le_rfl)]
    exact inv_pos.mpr (hv.pos le_rfl)
  exact hpos.trans_le (le_ciSup (bddAbove_associatedGrowth hv z) g)

/-- Upper bound `associatedGrowth v z ≤ (v ‖z‖)⁻¹` for any entire weight `v`. -/
theorem associatedGrowth_le_inv {v : ℝ → ℝ} (hv : IsEntireWeight v) (z : ℂ) :
    associatedGrowth v z ≤ (v ‖z‖)⁻¹ := by
  have hne : Nonempty {f : ℂ → ℂ // Differentiable ℂ f ∧ ∀ w : ℂ, ‖f w‖ * v ‖w‖ ≤ 1} :=
    ⟨⟨0, differentiable_const 0, fun _ ↦ by simp⟩⟩
  refine ciSup_le fun f ↦ ?_
  rw [← one_div, le_div_iff₀ (hv.pos (norm_nonneg z))]; exact f.2.2 z

/-- For an entire weight `v`, `essentialWeight v t` is strictly positive for all `t : ℝ`. -/
theorem essentialWeight_pos {v : ℝ → ℝ} (hv : IsEntireWeight v) (t : ℝ) :
    0 < essentialWeight v t := inv_pos.mpr (associatedGrowth_pos hv (t : ℂ))

/-- Pointwise domination `v t ≤ essentialWeight v t` for all `t ≥ 0`. -/
theorem le_essentialWeight {v : ℝ → ℝ} (hv : IsEntireWeight v) {t : ℝ} (ht : 0 ≤ t) :
    v t ≤ essentialWeight v t := by
  have hle : associatedGrowth v (t : ℂ) ≤ (v t)⁻¹ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg ht] using associatedGrowth_le_inv hv (t : ℂ)
  rw [essentialWeight_def]; simpa using inv_anti₀ (associatedGrowth_pos hv (t : ℂ)) hle

/-- Every `f : WeightedEntireInfty v hv` satisfies `‖f z‖ * essentialWeight v ‖z‖ ≤ ‖f‖`. -/
theorem norm_apply_mul_essentialWeight_le {v : ℝ → ℝ} {hv : IsEntireWeight v}
    (f : WeightedEntireInfty v hv) (z : ℂ) : ‖f z‖ * essentialWeight v ‖z‖ ≤ ‖f‖ := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    let g : {h : ℂ → ℂ // Differentiable ℂ h ∧ ∀ w : ℂ, ‖h w‖ * v ‖w‖ ≤ 1} :=
      ⟨fun w ↦ (‖f‖ : ℂ)⁻¹ * f w, Differentiable.const_smul f.differentiable ((‖f‖ : ℂ)⁻¹),
        fun w ↦ by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hfpos.le, mul_assoc]
          exact (mul_le_mul_of_nonneg_left (f.norm_apply_mul_le w)
            (inv_nonneg.mpr hfpos.le)).trans_eq (inv_mul_cancel₀ hfpos.ne')⟩
    have hle : ‖f‖⁻¹ * ‖f z‖ ≤ associatedGrowth v (‖z‖ : ℂ) := by
      rw [← associatedGrowth_radial v z, associatedGrowth_def]
      simpa [g, norm_inv, Complex.norm_real] using le_ciSup (bddAbove_associatedGrowth hv z) g
    have hpos : 0 < associatedGrowth v (‖z‖ : ℂ) := associatedGrowth_pos hv (‖z‖ : ℂ)
    rw [essentialWeight_def]
    calc ‖f z‖ * (associatedGrowth v (‖z‖ : ℂ))⁻¹
        = ‖f‖ * (‖f‖⁻¹ * ‖f z‖) * (associatedGrowth v (‖z‖ : ℂ))⁻¹ := by
          rw [← mul_assoc, mul_inv_cancel₀ hfpos.ne', one_mul]
      _ ≤ ‖f‖ * associatedGrowth v (‖z‖ : ℂ) * (associatedGrowth v (‖z‖ : ℂ))⁻¹ := by gcongr
      _ = ‖f‖ := mul_inv_cancel_right₀ hpos.ne' ‖f‖

/-- Isometric norm identity: `⨆ z : ℂ, ‖f z‖ * essentialWeight v ‖z‖ = ‖f‖` for every
`f : WeightedEntireInfty v hv`. -/
theorem iSup_norm_mul_essentialWeight_eq {v : ℝ → ℝ} {hv : IsEntireWeight v}
    (f : WeightedEntireInfty v hv) : ⨆ z : ℂ, ‖f z‖ * essentialWeight v ‖z‖ = ‖f‖ := by
  have hbdd : BddAbove (Set.range fun z : ℂ ↦ ‖f z‖ * essentialWeight v ‖z‖) :=
    ⟨‖f‖, by rintro _ ⟨z, rfl⟩; exact norm_apply_mul_essentialWeight_le f z⟩
  refine le_antisymm (ciSup_le fun z ↦ norm_apply_mul_essentialWeight_le f z) ?_
  rw [WeightedEntireInfty.norm_eq_iSup]
  exact ciSup_le fun z ↦ (mul_le_mul_of_nonneg_left
    (le_essentialWeight hv (norm_nonneg z)) (norm_nonneg _)).trans (le_ciSup hbdd z)

/-- For an entire weight `v`, being essential is equivalent to
`WeightPreceq v (essentialWeight v)`. -/
theorem isEssentialEntireWeight_iff_weightPreceq {v : ℝ → ℝ} (hv : IsEntireWeight v) :
    IsEssentialEntireWeight v ↔ WeightPreceq v (essentialWeight v) := by
  rw [isEssentialEntireWeight_iff, weightEquiv_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, (weightPreceq_iff _ _).mpr ⟨1, le_rfl, fun _ ht ↦ by
    rw [one_mul]; exact le_essentialWeight hv ht⟩⟩⟩

end EssentialWeight

/-! ### Section 4: Associated Weight Sequence (`\eqref{vBMTweight1equ1}`–`\eqref{solidequ65}`) -/

section AssocWeightSeq

private lemma bddAbove_pow_mul_weight {v : ℝ → ℝ} (hv : IsEntireWeight v) (p : ℕ) :
    BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) ^ p * v t) := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((hv.rapidlyDecreasing p).eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    ((continuousOn_pow p).mul (hv.continuousOn.mono Set.Icc_subset_Ici_self))).bddAbove
  refine ⟨max M 1, ?_⟩; rintro _ ⟨⟨t, ht⟩, rfl⟩
  by_cases htR : t ≤ max R₀ 0
  · exact (hM ⟨t, ⟨ht, htR⟩, rfl⟩).trans (le_max_left M 1)
  · exact (hR₀ t ((le_max_left R₀ 0).trans (le_of_not_ge htR))).le.trans (le_max_right M 1)

/-- Associated weight sequence `M^v_p = sup_{t ≥ 0} t ^ p * v(t)` (`\eqref{vBMTweight1equ1}`). -/
def assocWeightSeq (v : ℝ → ℝ) (p : ℕ) : ℝ := ⨆ t : Set.Ici (0 : ℝ), (t : ℝ) ^ p * v t
lemma assocWeightSeq_def (v : ℝ → ℝ) (p : ℕ) :
    assocWeightSeq v p = ⨆ t : Set.Ici (0 : ℝ), (t : ℝ) ^ p * v t := rfl

/-- `\eqref{vBMTweight1equ2}`: `assocWeightSeq v p` coincides with `‖monomial v hv p‖`. -/
theorem assocWeightSeq_eq_norm_monomial {v : ℝ → ℝ} (hv : IsEntireWeight v) (p : ℕ) :
    assocWeightSeq v p = ‖monomial v hv p‖ := (norm_monomial v hv p).symm

/-- Lower bound `t ^ p * v t ≤ assocWeightSeq v p` for any `t ≥ 0`. -/
lemma le_assocWeightSeq {v : ℝ → ℝ} (hv : IsEntireWeight v) (p : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ p * v t ≤ assocWeightSeq v p := le_ciSup (bddAbove_pow_mul_weight hv p) ⟨t, ht⟩

/-- Upper bound for `assocWeightSeq v p` from a uniform bound on `[0, ∞)`. -/
lemma assocWeightSeq_le (v : ℝ → ℝ) (p : ℕ) {C : ℝ} (h : ∀ t, 0 ≤ t → t ^ p * v t ≤ C) :
    assocWeightSeq v p ≤ C := ciSup_le fun t ↦ h t.1 t.2

/-- Strict-positivity supremum formulation `\eqref{vBMTweight1equ1}`:
`assocWeightSeq v p = ⨆ t : Set.Ioi (0 : ℝ), (t : ℝ) ^ p * v t`. -/
theorem assocWeightSeq_eq_iSup_Ioi {v : ℝ → ℝ} (hv : IsEntireWeight v) (p : ℕ) :
    assocWeightSeq v p = ⨆ t : Set.Ioi (0 : ℝ), (t : ℝ) ^ p * v t := by
  have hbdd : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) ↦ (t : ℝ) ^ p * v t) := by
    obtain ⟨M, hM⟩ := bddAbove_pow_mul_weight hv p
    exact ⟨M, by rintro _ ⟨t, rfl⟩; exact hM ⟨⟨t.1, t.2.le⟩, rfl⟩⟩
  refine le_antisymm (assocWeightSeq_le v p fun t ht ↦ ?_)
    (ciSup_le fun t ↦ le_assocWeightSeq hv p t.2.le)
  rcases eq_or_lt_of_le ht with rfl | htpos
  · cases p with
    | zero =>
      have htend : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) :=
        (hv.continuousOn 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).mono_left
          (nhdsWithin_mono 0 fun _ hx ↦ hx.le)
      simp only [pow_zero, one_mul]
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with s hs; simpa using le_ciSup hbdd ⟨s, hs⟩
    | succ n =>
      rw [zero_pow (Nat.succ_ne_zero n), zero_mul]
      exact (mul_nonneg (pow_nonneg zero_le_one _) (hv.nonneg zero_le_one)).trans
        (le_ciSup hbdd ⟨1, zero_lt_one⟩)
  · exact le_ciSup hbdd ⟨t, htpos⟩

/-- The supremum defining `assocWeightSeq v p` is attained at some `t ≥ 0`. -/
theorem exists_assocWeightSeq_eq {v : ℝ → ℝ} (hv : IsEntireWeight v) (p : ℕ) :
    ∃ t ≥ 0, assocWeightSeq v p = t ^ p * v t := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((hv.rapidlyDecreasing p).eventually (Iio_mem_nhds (hv.pos zero_le_one)))
  set R : ℝ := max R₀ 1
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) R := ⟨zero_le_one, le_max_right R₀ 1⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨1, h1_mem⟩
    ((continuousOn_pow p).mul (hv.continuousOn.mono Set.Icc_subset_Ici_self))
  refine ⟨t₀, ht₀_mem.1, le_antisymm (assocWeightSeq_le v p fun t ht ↦ ?_)
    (le_assocWeightSeq hv p ht₀_mem.1)⟩
  by_cases htR : t ≤ R
  · exact ht₀_max ⟨ht, htR⟩
  · exact (hR₀ t ((le_max_left R₀ 1).trans (le_of_not_ge htR))).le.trans
      (by simpa using ht₀_max h1_mem)

/-- Every term of `assocWeightSeq v` is strictly positive. -/
theorem assocWeightSeq_pos {v : ℝ → ℝ} (hv : IsEntireWeight v) (p : ℕ) :
    0 < assocWeightSeq v p :=
  (show 0 < (1 : ℝ) ^ p * v 1 by simpa using hv.pos zero_le_one).trans_le
    (le_assocWeightSeq hv p zero_le_one)

/-- At `p = 0`, `assocWeightSeq v 0 = v 0`. -/
theorem assocWeightSeq_zero {v : ℝ → ℝ} (hv : IsEntireWeight v) : assocWeightSeq v 0 = v 0 :=
  le_antisymm (assocWeightSeq_le v 0 fun _ ht ↦ by simpa using hv.le_zero ht)
    (by simpa using le_assocWeightSeq hv 0 le_rfl)

/-- Logarithmic convexity of `assocWeightSeq v`: `(M^v_p)^2 ≤ M^v_{p-1} * M^v_{p+1}` (`p ≥ 1`). -/
theorem assocWeightSeq_sq_le {v : ℝ → ℝ} (hv : IsEntireWeight v) {p : ℕ} (hp : 1 ≤ p) :
    (assocWeightSeq v p) ^ 2 ≤ assocWeightSeq v (p - 1) * assocWeightSeq v (p + 1) := by
  obtain ⟨t, ht, htp⟩ := exists_assocWeightSeq_eq hv p
  have hpow : t ^ (p - 1) * t ^ (p + 1) = (t ^ p) ^ 2 := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  rw [htp, show (t ^ p * v t) ^ 2 = (t ^ (p - 1) * v t) * (t ^ (p + 1) * v t) from
    calc (t ^ p * v t) ^ 2 = (t ^ p) ^ 2 * (v t) ^ 2 := mul_pow _ _ 2
      _ = (t ^ (p - 1) * t ^ (p + 1)) * (v t * v t) := by rw [← hpow, sq]
      _ = (t ^ (p - 1) * v t) * (t ^ (p + 1) * v t) := by ring]
  exact mul_le_mul (le_assocWeightSeq hv (p - 1) ht) (le_assocWeightSeq hv (p + 1) ht)
    (mul_nonneg (pow_nonneg ht _) (hv.nonneg ht)) (assocWeightSeq_pos hv (p - 1)).le

/-- Superlinear root growth: `(M^v_p)^{1/p} → +∞` as `p → ∞`. -/
theorem assocWeightSeq_tendsto_root {v : ℝ → ℝ} (hv : IsEntireWeight v) :
    Tendsto (fun p : ℕ ↦ (assocWeightSeq v p) ^ ((p : ℝ)⁻¹)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  set R : ℝ := max (2 * M) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hvR : 0 < v R := hv.pos hR_pos.le
  have hvr_lim : Tendsto (fun p : ℕ ↦ (v R) ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hvR.ne').tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hvr_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  refine ⟨max N₀ 1, fun p hp ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hp))
  have hpow : (R ^ p * v R) ^ ((p : ℝ)⁻¹) = R * (v R) ^ ((p : ℝ)⁻¹) := by
    rw [Real.mul_rpow (pow_nonneg hR_pos.le p) hvR.le, ← Real.rpow_natCast R p,
      ← Real.rpow_mul hR_pos.le, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
  calc M ≤ R / 2 := by linarith [le_max_left (2 * M) 1]
    _ = R * (1 / 2) := by ring
    _ ≤ R * (v R) ^ ((p : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (hN₀ p (le_trans (le_max_left N₀ 1) hp)).le hR_pos.le
    _ = (R ^ p * v R) ^ ((p : ℝ)⁻¹) := hpow.symm
    _ ≤ (assocWeightSeq v p) ^ ((p : ℝ)⁻¹) :=
        Real.rpow_le_rpow (mul_nonneg (pow_nonneg hR_pos.le p) hvR.le)
          (le_assocWeightSeq hv p hR_pos.le) (inv_nonneg.mpr hp_pos.le)

/-- For any entire weight `v` with `v 0 = 1`, `assocWeightSeq v` is a log-convex weight
sequence. -/
theorem isLogConvexWeightSeq_assocWeightSeq {v : ℝ → ℝ} (hv : IsEntireWeight v)
    (hv0 : v 0 = 1) : IsLogConvexWeightSeq (assocWeightSeq v) := by
  rw [isLogConvexWeightSeq_iff, isWeightSeq_iff, isLogConvexSeq_iff]
  exact ⟨⟨assocWeightSeq_pos hv, (assocWeightSeq_zero hv).trans hv0,
    assocWeightSeq_tendsto_root hv⟩, ⟨assocWeightSeq_pos hv, fun _ hp ↦ assocWeightSeq_sq_le hv hp⟩⟩

/-- For any normalized entire weight `v`, `assocWeightSeq v` belongs to `IsLCWeightSeq`. -/
theorem isLCWeightSeq_assocWeightSeq {v : ℝ → ℝ} (hv : IsNormalizedEntireWeight v) :
    IsLCWeightSeq (assocWeightSeq v) := by
  rw [isLCWeightSeq_iff]
  refine ⟨isLogConvexWeightSeq_assocWeightSeq hv.isEntireWeight (hv.eq_one ⟨le_rfl, zero_le_one⟩),
    ?_⟩
  have h1 := le_assocWeightSeq hv.isEntireWeight 1 zero_le_one
  rwa [pow_one, one_mul, hv.eq_one ⟨zero_le_one, le_rfl⟩] at h1

/-- Critical-point interleaving (`\eqref{solidequ65}`): any sequence of maximizers `t p ≥ 0`
with `assocWeightSeq v p = (t p)^p * v (t p)` satisfies `t p ≤ M^v_{p+1} / M^v_p ≤ t (p + 1)`. -/
theorem critical_point_interleaving {v : ℝ → ℝ} (hv : IsEntireWeight v) {t : ℕ → ℝ}
    (ht : ∀ p, 0 ≤ t p ∧ assocWeightSeq v p = (t p) ^ p * v (t p)) (p : ℕ) :
    t p ≤ assocWeightSeq v (p + 1) / assocWeightSeq v p ∧
      assocWeightSeq v (p + 1) / assocWeightSeq v p ≤ t (p + 1) := by
  have hMp_pos : 0 < assocWeightSeq v p := assocWeightSeq_pos hv p
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hMp_pos, (ht p).2,
      show t p * ((t p) ^ p * v (t p)) = (t p) ^ (p + 1) * v (t p) by rw [pow_succ']; ring]
    exact le_assocWeightSeq hv (p + 1) (ht p).1
  · rw [div_le_iff₀ hMp_pos, (ht (p + 1)).2,
      show (t (p + 1)) ^ (p + 1) * v (t (p + 1)) =
        t (p + 1) * ((t (p + 1)) ^ p * v (t (p + 1))) by rw [pow_succ']; ring]
    exact mul_le_mul_of_nonneg_left (le_assocWeightSeq hv p (ht (p + 1)).1) (ht (p + 1)).1

/-- Quotient-sequence formulation of critical-point interleaving (`\eqref{solidequ65}`):
`t p ≤ quotSeq (assocWeightSeq v) (p + 1) ≤ t (p + 1)`. -/
theorem critical_point_interleaving_quotSeq {v : ℝ → ℝ} (hv : IsEntireWeight v) {t : ℕ → ℝ}
    (ht : ∀ p, 0 ≤ t p ∧ assocWeightSeq v p = (t p) ^ p * v (t p)) (p : ℕ) :
    t p ≤ quotSeq (assocWeightSeq v) (p + 1) ∧ quotSeq (assocWeightSeq v) (p + 1) ≤ t (p + 1) := by
  simpa only [quotSeq_succ] using critical_point_interleaving hv ht p

/-- Comparison of associated weight sequences under pointwise domination `v₁ ≤ C * v₂`. -/
theorem assocWeightSeq_mono_of_weightPreceq {v₁ v₂ : ℝ → ℝ} (hv₂ : IsEntireWeight v₂)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ t, 0 ≤ t → v₁ t ≤ C * v₂ t) (p : ℕ) :
    assocWeightSeq v₁ p ≤ C * assocWeightSeq v₂ p :=
  assocWeightSeq_le v₁ p fun t ht ↦
    calc t ^ p * v₁ t ≤ t ^ p * (C * v₂ t) := mul_le_mul_of_nonneg_left (h t ht) (pow_nonneg ht p)
      _ = C * (t ^ p * v₂ t) := by ring
      _ ≤ C * assocWeightSeq v₂ p := mul_le_mul_of_nonneg_left (le_assocWeightSeq hv₂ p ht) hC

end AssocWeightSeq

/-! ### Section 5: Sequence-Induced Entire Weights Bridge -/

section SeqEntireWeightBridge

/-- Every weight sequence `M` induces an entire radial weight `seqWeight M`. -/
theorem isEntireWeight_seqWeight {M : ℕ → ℝ} (hM : IsWeightSeq M) :
    IsEntireWeight (seqWeight M) := by
  rw [isEntireWeight_iff]
  exact ⟨fun t _ ↦ seqWeight_pos M t, hM.continuous_seqWeight.continuousOn,
    hM.antitoneOn_seqWeight, fun k ↦ hM.tendsto_pow_mul_seqWeight_zero k⟩

/-- Every weight sequence `M` induces a log-convex entire weight `seqWeight M`. -/
theorem isLogConvexEntireWeight_seqWeight {M : ℕ → ℝ} (hM : IsWeightSeq M) :
    IsLogConvexEntireWeight (seqWeight M) := by
  rw [isLogConvexEntireWeight_iff]
  refine ⟨isEntireWeight_seqWeight hM, ?_⟩
  have hphi : phiOfWeight (seqWeight M) = fun u : ℝ ↦ assocFun M (Real.exp u) := by
    ext u; simp [phiOfWeight_apply, seqWeight_apply]
  rw [hphi]; exact hM.convexOn_assocFun_exp

/-- For `M ∈ LC` (`IsLCWeightSeq M`), `seqWeight M` is a normalized entire weight. -/
theorem isNormalizedEntireWeight_seqWeight {M : ℕ → ℝ} (hM : IsLCWeightSeq M) :
    IsNormalizedEntireWeight (seqWeight M) := by
  rw [isNormalizedEntireWeight_iff]
  refine ⟨isEntireWeight_seqWeight hM.isWeightSeq, fun t ht ↦ ?_⟩
  have h1 : t ≤ quotSeq M 1 := ht.2.trans (hM.one_le_quotSeq 1)
  rw [seqWeight_apply, hM.isLogConvexWeightSeq.assocFun_eq_zero_of_le_quotOne h1,
    neg_zero, Real.exp_zero]

/-- Komatsu recovery for associated sequences: `assocWeightSeq (seqWeight M) p = M p` for every
log-convex weight sequence `M`. -/
theorem assocWeightSeq_seqWeight {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) (p : ℕ) :
    assocWeightSeq (seqWeight M) p = M p := by
  rw [assocWeightSeq_def, ← hM.eq_iSup_pow_mul_seqWeight p]

/-- Exact identity `essentialWeight (seqWeight M) t = seqWeight M t` for all `t ≥ 0` and every
log-convex weight sequence `M`. -/
theorem essentialWeight_seqWeight {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) {t : ℝ}
    (ht : 0 ≤ t) : essentialWeight (seqWeight M) t = seqWeight M t := by
  have hv := isEntireWeight_seqWeight hM.isWeightSeq
  have hle : essentialWeight (seqWeight M) t ≤ seqWeight M t := by
    by_cases ht0 : t = 0
    · subst ht0
      have hconst : (1 : ℝ) ≤ associatedGrowth (seqWeight M) (0 : ℂ) := by
        let f₀ : {f : ℂ → ℂ // Differentiable ℂ f ∧ ∀ w : ℂ, ‖f w‖ * seqWeight M ‖w‖ ≤ 1} :=
          ⟨fun _ ↦ 1, differentiable_const 1, fun w ↦ by
            simpa [hM.zero_eq] using hM.isWeightSeq.pow_mul_seqWeight_le (norm_nonneg w) 0⟩
        simpa [f₀, associatedGrowth_def] using le_ciSup (bddAbove_associatedGrowth hv 0) f₀
      rw [essentialWeight_def]
      exact (inv_anti₀ zero_lt_one (by simpa using hconst)).trans_eq (by simp [seqWeight_apply])
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hlower : ∀ p : ℕ, t ^ p / M p ≤ associatedGrowth (seqWeight M) (t : ℂ) := fun p ↦ by
        let f_p : {f : ℂ → ℂ // Differentiable ℂ f ∧ ∀ w : ℂ, ‖f w‖ * seqWeight M ‖w‖ ≤ 1} :=
          ⟨fun w ↦ ((M p : ℂ)⁻¹) * w ^ p, (differentiable_pow p).const_mul _, fun w ↦ by
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hM.pos p).le, norm_pow,
              mul_assoc, inv_mul_le_iff₀ (hM.pos p), mul_one]
            exact hM.isWeightSeq.pow_mul_seqWeight_le (norm_nonneg w) p⟩
        have h1 : ‖f_p.1 (t : ℂ)‖ ≤ associatedGrowth (seqWeight M) (t : ℂ) := by
          rw [associatedGrowth_def]; exact le_ciSup (bddAbove_associatedGrowth hv (t : ℂ)) f_p
        simpa [f_p, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hM.pos p).le,
          Real.norm_of_nonneg ht, div_eq_inv_mul, mul_comm] using h1
      have hinv_le : (seqWeight M t)⁻¹ ≤ associatedGrowth (seqWeight M) (t : ℂ) := by
        rw [seqWeight_apply, Real.exp_neg, inv_inv, assocFun_of_pos M htpos,
          ← Real.log_le_log_iff (Real.exp_pos _) (associatedGrowth_pos hv (t : ℂ)), Real.log_exp]
        refine ciSup_le fun p ↦ ?_
        rw [hM.zero_eq, one_mul]
        exact Real.log_le_log (div_pos (pow_pos htpos p) (hM.pos p)) (hlower p)
      rw [essentialWeight_def]
      exact (inv_le_comm₀ (seqWeight_pos M t) (associatedGrowth_pos hv (t : ℂ))).mp hinv_le
  exact le_antisymm hle (le_essentialWeight hv ht)

/-- Every log-convex weight sequence `M` induces an essential entire weight `seqWeight M`. -/
theorem isEssentialEntireWeight_seqWeight {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    IsEssentialEntireWeight (seqWeight M) := by
  rw [isEssentialEntireWeight_iff_weightPreceq (isEntireWeight_seqWeight hM.isWeightSeq),
    weightPreceq_iff]
  exact ⟨1, le_rfl, fun t ht ↦ by rw [one_mul, essentialWeight_seqWeight hM ht]⟩

/-- `\eqref{equ14}`: weight domination `seqWeight M ⪯ seqWeight N` holds iff
`∃ A ≥ 1, ∀ p, N p ≤ A * M p`. -/
theorem weightPreceq_seqWeight_iff {M N : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    (hN : IsLogConvexWeightSeq N) :
    WeightPreceq (seqWeight M) (seqWeight N) ↔ ∃ A ≥ (1 : ℝ), ∀ p : ℕ, N p ≤ A * M p := by
  rw [weightPreceq_iff]
  constructor
  · rintro ⟨C, hC, hle⟩; refine ⟨C, hC, fun p ↦ ?_⟩
    rw [← assocWeightSeq_seqWeight hN p, ← assocWeightSeq_seqWeight hM p]
    exact assocWeightSeq_mono_of_weightPreceq (isEntireWeight_seqWeight hM.isWeightSeq)
      (by linarith) hle p
  · rintro ⟨A, hA, hle⟩; refine ⟨A, hA, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simp [seqWeight_apply, hA]
    · rw [seqWeight_apply, seqWeight_apply]
      have hApos : 0 < A := by linarith
      have hlog : assocFun M t ≤ assocFun N t + Real.log A := by
        rw [assocFun_of_pos M htpos]; refine ciSup_le fun p ↦ ?_
        have hpos1 : 0 < M 0 * t ^ p / M p := by positivity [hM.pos 0, hM.pos p]
        have hterm : Real.log (M 0 * t ^ p / M p) ≤ Real.log (N 0 * t ^ p / N p) + Real.log A := by
          rw [← Real.log_mul (by positivity [hN.pos 0, hN.pos p]) hApos.ne']
          refine Real.log_le_log hpos1 ?_
          rw [hM.zero_eq, hN.zero_eq, one_mul, div_mul_eq_mul_div,
            div_le_div_iff₀ (hM.pos p) (hN.pos p)]
          exact (mul_le_mul_of_nonneg_left (hle p) (pow_nonneg htpos.le p)).trans_eq (by ring)
        exact hterm.trans (add_le_add_left (hN.isWeightSeq.le_assocFun htpos p) (Real.log A))
      calc Real.exp (-assocFun N t)
          = A * Real.exp (-(assocFun N t + Real.log A)) := by
            rw [neg_add, Real.exp_add, Real.exp_neg (Real.log A), Real.exp_log hApos,
              mul_left_comm, mul_inv_cancel₀ hApos.ne', mul_one]
        _ ≤ A * Real.exp (-assocFun M t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlog)) hApos.le

end SeqEntireWeightBridge

end Papers.arxiv_2610_11902
