module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Deutsch, Samuele Riccò, "A regularity
   result for $BV^{\mathcal{A}}(Ω)$", arXiv:2605.19504, https://arxiv.org/abs/2605.19504.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19504.Defs
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.TestFunction.NormDuality
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Slicing Theory for $BV^{\mathcal{A}}(\Omega)$

This module formalizes Proposition 2.7 (`prop:slicing_theory`) of Deutsch–Riccò
(`arXiv:2605.19504`) under standard Lean axioms, together with non-vacuity witnesses for
`FirstOrderPDO.MemBVA`.

## Main definitions and results

- `sliceSet`: the open 1D slice domain `Ω_y^ξ = {t ∈ ℝ | y + t • ξ ∈ Ω}`.
- `sliceFun`: the 1D slice function `u_{y,ξ}^{v^*}(t) = v^* (u (y + t • ξ))`.
- `FirstOrderPDO.dual_applyDist_ofFun_eq_neg_integral_lineDeriv`: distributional identity relating
  `w^* (𝒜 u (φ))` to `-∫ (∂_ξ φ) (v^* ∘ u)` whenever `w^* (𝔸(η) v) = ⟪ξ, η⟫ * v^* v`.
- `FirstOrderPDO.lintegral_totalVariationOn_slice_le`: the slicing total-variation bound
  `∫⁻ y, |D u_{y,ξ}^{v^*}|(Ω_y^ξ) ≤ |𝒜 u|(Ω) * ‖w^*‖ₑ`.
- `FirstOrderPDO.ae_memBV_slice`: almost every 1D slice belongs to `BV(Ω_y^ξ)`.
- `FirstOrderPDO.proposition_slicing_theory`: combined statement of Proposition 2.7.
- `FirstOrderPDO.memBVA_of_testFunction` and `FirstOrderPDO.exists_ne_zero_memBVA`: non-vacuity
  witnesses showing every test function belongs to `BV^𝒜(Ω; V)` and nontrivial nonzero elements
  exist on every nonempty open set.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace TestFunction ContinuousLinearMap
open scoped Distributions ENNReal RealInnerProductSpace LineDeriv Convolution Topology

namespace Papers.arxiv_2605_19504

/-! ### 1D Slice Domains and Slice Functions -/

section SliceDefs

variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The open 1D slice domain `Ω_y^ξ = {t ∈ ℝ | y + t • ξ ∈ Ω}` along direction `ξ` through
`y ∈ (ℝ ∙ ξ)ᗮ`. -/
def sliceSet (Ω : Opens E) (ξ : E) (y : (ℝ ∙ ξ)ᗮ) : Opens ℝ :=
  ⟨{t : ℝ | (y : E) + t • ξ ∈ (Ω : Set E)},
    Ω.isOpen.preimage (continuous_const.add (continuous_id.smul continuous_const))⟩

theorem sliceSet_def (Ω : Opens E) (ξ : E) (y : (ℝ ∙ ξ)ᗮ) :
    sliceSet Ω ξ y =
      ⟨{t : ℝ | (y : E) + t • ξ ∈ (Ω : Set E)},
        Ω.isOpen.preimage (continuous_const.add (continuous_id.smul continuous_const))⟩ := by
  rfl

@[simp]
theorem coe_sliceSet (Ω : Opens E) (ξ : E) (y : (ℝ ∙ ξ)ᗮ) :
    (sliceSet Ω ξ y : Set ℝ) = {t : ℝ | (y : E) + t • ξ ∈ (Ω : Set E)} := by
  rfl

@[simp]
theorem mem_sliceSet_iff (Ω : Opens E) (ξ : E) (y : (ℝ ∙ ξ)ᗮ) (t : ℝ) :
    t ∈ sliceSet Ω ξ y ↔ (y : E) + t • ξ ∈ (Ω : Set E) := by
  rfl

/-- `sliceSet` is monotone in the ambient open set. -/
theorem sliceSet_mono {Ω₁ Ω₂ : Opens E} (h : Ω₁ ≤ Ω₂) (ξ : E) (y : (ℝ ∙ ξ)ᗮ) :
    sliceSet Ω₁ ξ y ≤ sliceSet Ω₂ ξ y :=
  fun _ ht => h ht

/-- `sliceSet` commutes with arbitrary suprema of open sets. -/
theorem sliceSet_iSup {ι : Type*} (Ω : ι → Opens E) (ξ : E) (y : (ℝ ∙ ξ)ᗮ) :
    sliceSet (⨆ i, Ω i) ξ y = ⨆ i, sliceSet (Ω i) ξ y := by
  ext t
  simp

/-- The 1D slice function `u_{y,ξ}^{v^*}(t) = ⟨v^*, u(y + t • ξ)⟩`. -/
def sliceFun (u : E → V) (v' : StrongDual ℝ V) (ξ : E) (y : (ℝ ∙ ξ)ᗮ) : ℝ → ℝ :=
  fun t => v' (u ((y : E) + t • ξ))

theorem sliceFun_def (u : E → V) (v' : StrongDual ℝ V) (ξ : E) (y : (ℝ ∙ ξ)ᗮ) :
    sliceFun u v' ξ y = fun t => v' (u ((y : E) + t • ξ)) := by
  rfl

@[simp]
theorem sliceFun_apply (u : E → V) (v' : StrongDual ℝ V) (ξ : E) (y : (ℝ ∙ ξ)ᗮ) (t : ℝ) :
    sliceFun u v' ξ y t = v' (u ((y : E) + t • ξ)) := by
  rfl

end SliceDefs

namespace FirstOrderPDO

/-! ### Directional Derivative Identity for `Distribution.ofFun` -/

section DirectionalIdentity

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Key directional-derivative identity for `Distribution.ofFun`: whenever `w' (A.symbol η v) =
⟪ξ, η⟫ * v' v` for all `(η, v)`, pairing `𝒜 u` with `w'` and `φ : 𝓓(Ω, ℝ)` equals
`-∫ (∂_ξ φ) (v' ∘ u)`. -/
theorem dual_applyDist_ofFun_eq_neg_integral_lineDeriv
    (A : FirstOrderPDO E V W) (Ω : Opens E) (u : E → V) (hu : LocallyIntegrableOn u Ω volume)
    (ξ : E) (v' : StrongDual ℝ V) (w' : StrongDual ℝ W)
    (hw' : ∀ (η : E) (v : V), w' (A.symbol η v) = ⟪ξ, η⟫ * v' v) (φ : 𝓓(Ω, ℝ)) :
    w' (A.applyDist Ω (Distribution.ofFun Ω u volume ⊤) φ) =
      -∫ x, lineDeriv ℝ (φ : E → ℝ) x ξ * v' (u x) := by
  rw [applyDist_apply, map_sum]
  set b := stdOrthonormalBasis ℝ E
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      w' (A.symbol (b i) (Distribution.ofFun Ω u volume ⊤ (-∂_{b i} φ))) =
        ∫ x, -(⟪ξ, b i⟫ * lineDeriv ℝ (φ : E → ℝ) x (b i) * v' (u x)) := by
    intro i
    rw [Distribution.ofFun_apply hu]
    have hint : Integrable (fun x => ((-∂_{b i} φ : 𝓓(Ω, ℝ)) x) • u x) volume :=
      (-∂_{b i} φ).integrable_smul hu
    have hcomp := (w'.comp (A.symbol (b i))).integral_comp_comm hint
    simp only [ContinuousLinearMap.comp_apply] at hcomp
    rw [← hcomp]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    have hneg : (-∂_{b i} φ : 𝓓(Ω, ℝ)) x = -lineDeriv ℝ (φ : E → ℝ) x (b i) := by
      simp [TestFunction.lineDerivOp_apply]
    rw [hneg, map_smul, map_smul, smul_eq_mul, hw' (b i) (u x)]
    ring
  have hint_term : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun x => -(⟪ξ, b i⟫ * lineDeriv ℝ (φ : E → ℝ) x (b i) * v' (u x))) volume := by
    intro i
    have h1 : Integrable (fun x => v' (lineDeriv ℝ (φ : E → ℝ) x (b i) • u x)) volume :=
      v'.integrable_comp (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu φ (b i))
    have h2 : Integrable (fun x => -(⟪ξ, b i⟫ * (lineDeriv ℝ (φ : E → ℝ) x (b i) * v' (u x))))
        volume := by
      refine (h1.const_mul ⟪ξ, b i⟫).neg.congr (.of_forall fun x => ?_)
      dsimp only [Pi.neg_apply]
      rw [map_smul, smul_eq_mul]
    exact h2.congr (.of_forall fun x => by ring)
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ (fun i _ => hint_term i), ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  have hsum_neg :
      ∑ i : Fin (Module.finrank ℝ E),
        -(⟪ξ, b i⟫ * lineDeriv ℝ (φ : E → ℝ) x (b i) * v' (u x)) =
      -((∑ i : Fin (Module.finrank ℝ E),
        ⟪ξ, b i⟫ * fderiv ℝ (φ : E → ℝ) x (b i)) * v' (u x)) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TestFunction.lineDerivOp_apply φ (b i) x, TestFunction.lineDerivOp_apply_eq_fderiv]
  rw [hsum_neg]
  congr 2
  have hlin :
      ∑ i : Fin (Module.finrank ℝ E), ⟪ξ, b i⟫ * fderiv ℝ (φ : E → ℝ) x (b i) =
        fderiv ℝ (φ : E → ℝ) x (∑ i : Fin (Module.finrank ℝ E), ⟪b i, ξ⟫ • b i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, real_inner_comm]
  rw [hlin, b.sum_repr' ξ, ← TestFunction.lineDerivOp_apply_eq_fderiv φ ξ x,
    TestFunction.lineDerivOp_apply]

end DirectionalIdentity

/-! ### Helper Lemmas for Slicing (Proposition 2.7) -/

section SlicingHelpers

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Open exhaustion of any open set `Ω` in a finite-dimensional Euclidean space by an increasing
sequence of open sets with compact closures contained in `Ω`. -/
private lemma exists_opens_exhaustion (Ω : Opens E) :
    ∃ U : ℕ → Opens E, Monotone U ∧ (⨆ m, U m) = Ω ∧
      (∀ m, IsCompact (closure (U m : Set E))) ∧
      (∀ m, closure (U m : Set E) ⊆ (Ω : Set E)) := by
  by_cases hΩ : (Ω : Set E) = Set.univ
  · let U : ℕ → Opens E := fun m => ⟨Metric.ball 0 ((m : ℝ) + 1), Metric.isOpen_ball⟩
    refine ⟨U, ?_, ?_, ?_, ?_⟩
    · intro m₁ m₂ hm x hx
      simp only [U, Opens.mem_mk, Metric.mem_ball, dist_zero_right] at hx ⊢
      have : (m₁ : ℝ) ≤ m₂ := Nat.cast_le.mpr hm
      linarith
    · refine Opens.ext ?_
      simp only [Opens.coe_iSup, hΩ, U, Opens.coe_mk]
      ext x
      simp only [Set.mem_iUnion, Metric.mem_ball, dist_zero_right, Set.mem_univ, iff_true]
      exact ⟨⌊‖x‖⌋₊, by linarith [Nat.lt_floor_add_one ‖x‖]⟩
    · intro m
      exact Metric.isBounded_ball.isCompact_closure
    · intro m _ _
      simp [hΩ]
  · have hne : (Ω : Set E)ᶜ.Nonempty := Set.nonempty_compl.mpr hΩ
    let U : ℕ → Opens E := fun m =>
      ⟨{x : E | ‖x‖ < (m : ℝ) + 1 ∧ ((m : ℝ) + 1)⁻¹ < Metric.infDist x (Ω : Set E)ᶜ},
        (isOpen_lt continuous_norm continuous_const).inter
          (isOpen_lt continuous_const (Metric.continuous_infDist_pt _))⟩
    have hU_sub : ∀ m, closure (U m : Set E) ⊆ (Ω : Set E) := by
      intro m
      have hclosed : IsClosed {x : E | ((m : ℝ) + 1)⁻¹ ≤ Metric.infDist x (Ω : Set E)ᶜ} :=
        isClosed_le continuous_const (Metric.continuous_infDist_pt _)
      have hsub : (U m : Set E) ⊆ {x : E | ((m : ℝ) + 1)⁻¹ ≤ Metric.infDist x (Ω : Set E)ᶜ} :=
        fun x hx => hx.2.le
      intro x hx
      have hle : ((m : ℝ) + 1)⁻¹ ≤ Metric.infDist x (Ω : Set E)ᶜ :=
        closure_minimal hsub hclosed hx
      have hpos : 0 < Metric.infDist x (Ω : Set E)ᶜ := lt_of_lt_of_le (by positivity) hle
      by_contra hxΩ
      rw [Metric.infDist_zero_of_mem hxΩ] at hpos
      exact lt_irrefl 0 hpos
    refine ⟨U, ?_, ?_, ?_, hU_sub⟩
    · intro m₁ m₂ hm x hx
      have hcast : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1 := by
        have : (m₁ : ℝ) ≤ m₂ := Nat.cast_le.mpr hm
        linarith
      refine ⟨hx.1.trans_le hcast, lt_of_le_of_lt ?_ hx.2⟩
      exact inv_anti₀ (by positivity) hcast
    · refine le_antisymm (iSup_le fun m => subset_closure.trans (hU_sub m)) ?_
      intro x hx
      rw [Opens.mem_iSup]
      have hpos : 0 < Metric.infDist x (Ω : Set E)ᶜ :=
        (Ω.isOpen.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hx)
      obtain ⟨m, hm⟩ := exists_nat_gt (max ‖x‖ (Metric.infDist x (Ω : Set E)ᶜ)⁻¹)
      have hm1 : ‖x‖ < (m : ℝ) + 1 := by
        have := (le_max_left _ _).trans_lt hm
        linarith
      have hm2 : ((m : ℝ) + 1)⁻¹ < Metric.infDist x (Ω : Set E)ᶜ := by
        have hlt : (Metric.infDist x (Ω : Set E)ᶜ)⁻¹ < (m : ℝ) + 1 := by
          have := (le_max_right _ _).trans_lt hm
          linarith
        simpa [inv_inv] using inv_strictAnti₀ (by positivity) hlt
      exact ⟨m, hm1, hm2⟩
    · intro m
      have hb : Bornology.IsBounded (U m : Set E) :=
        (Metric.isBounded_ball (x := (0 : E)) (r := (m : ℝ) + 1)).subset fun x hx => by
          simpa [Metric.mem_ball, dist_zero_right] using hx.1
      exact hb.isCompact_closure

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise 1D slice total variation of a `C¹` function on an open set `U`. -/
private lemma totalVariationOn_slice_eq_of_contDiff
    {w : E → ℝ} (hw : ContDiff ℝ 1 w) (U : Opens E) (ξ : E) (y : (ℝ ∙ ξ)ᗮ) :
    TauCeti.totalVariationOn volume (sliceSet U ξ y) (fun t : ℝ => w ((y : E) + t • ξ)) =
      ∫⁻ t : ℝ, (U : Set E).indicator (fun x => ‖fderiv ℝ w x ξ‖ₑ) ((y : E) + t • ξ) := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => w ((y : E) + t • ξ)) :=
    hw.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  rw [hc.locallyLipschitz.locallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv,
    ← lintegral_indicator (sliceSet U ξ y).isOpen.measurableSet]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ (sliceSet U ξ y : Set ℝ)
  · have htU : (y : E) + t • ξ ∈ (U : Set E) := ht
    rw [Set.indicator_of_mem ht, Set.indicator_of_mem htU]
    have hl : HasDerivAt (fun s : ℝ => (y : E) + s • ξ) ξ t := by
      simpa using ((hasDerivAt_id t).smul_const ξ).const_add (y : E)
    have hd := ((hw.differentiable one_ne_zero ((y : E) + t • ξ)).hasFDerivAt.comp_hasDerivAt
      t hl).deriv
    rw [← hd]
    simp only [eNorm_eq_nnNorm, ENNReal.coe_inj]
    exact NNReal.eq (norm_deriv_eq_norm_fderiv (f := fun s : ℝ => w ((y : E) + s • ξ))).symm
  · have htU : (y : E) + t • ξ ∉ (U : Set E) := ht
    rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem htU]

/-- For a `C¹` function `w`, the 1D total variations of its restrictions to lines parallel to a
unit vector `ξ` restricted to an open set `U` integrate to `∫⁻ x in U, ‖fderiv ℝ w x ξ‖ₑ`. -/
private lemma lintegral_totalVariationOn_slice_eq_of_contDiff
    {w : E → ℝ} (hw : ContDiff ℝ 1 w) (U : Opens E) (ξ : E) (hξ : ‖ξ‖ = 1) :
    ∫⁻ y : (ℝ ∙ ξ)ᗮ, TauCeti.totalVariationOn volume (sliceSet U ξ y)
        (fun t : ℝ => w ((y : E) + t • ξ)) =
      ∫⁻ x in (U : Set E), ‖fderiv ℝ w x ξ‖ₑ := by
  simp_rw [totalVariationOn_slice_eq_of_contDiff hw U ξ]
  have hm : AEMeasurable ((U : Set E).indicator (fun x => ‖fderiv ℝ w x ξ‖ₑ)) volume :=
    (((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).eNorm.aemeasurable).indicator
      U.isOpen.measurableSet
  rw [← TauCeti.lintegral_eq_lintegral_lintegral_line ξ hξ hm,
    lintegral_indicator U.isOpen.measurableSet]

/-- The slice total variations of a `C¹` function on an open set form an a.e. measurable function
of the transverse coordinate. -/
private lemma aemeasurable_totalVariationOn_slice_of_contDiff
    {w : E → ℝ} (hw : ContDiff ℝ 1 w) (U : Opens E) (ξ : E) (hξ : ‖ξ‖ = 1) :
    AEMeasurable (fun y : (ℝ ∙ ξ)ᗮ =>
      TauCeti.totalVariationOn volume (sliceSet U ξ y)
        (fun t : ℝ => w ((y : E) + t • ξ))) volume := by
  simp_rw [totalVariationOn_slice_eq_of_contDiff hw U ξ]
  have hm : AEMeasurable ((U : Set E).indicator (fun x => ‖fderiv ℝ w x ξ‖ₑ)) volume :=
    (((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).eNorm.aemeasurable).indicator
      U.isOpen.measurableSet
  exact TauCeti.aemeasurable_lintegral_line ξ hξ hm

/-- Mollification directional-derivative bound on an open set `U` whose `ρ.rOut`-ball lies
in `Ω`: if `‖∫ ∂_ξ φ * f‖ₑ ≤ C` for all `φ ∈ 𝓓(Ω, ℝ)` with `‖φ‖ ≤ 1`, then
`∫⁻ x in U, ‖fderiv ℝ (ρ_normed ⋆ 1_Ω f) x ξ‖ₑ ≤ C`. -/
private lemma setLIntegral_enorm_fderiv_mollification_le
    {Ω U : Opens E} {f : E → ℝ} (hf : IntegrableOn f (Ω : Set E) volume)
    {ξ : E} {C : ℝ≥0∞}
    (hbound : ∀ φ : 𝓓(Ω, ℝ), (∀ x, ‖φ x‖ ≤ 1) →
      ‖∫ x, lineDeriv ℝ (φ : E → ℝ) x ξ * f x‖ₑ ≤ C)
    (ρ : ContDiffBump (0 : E)) (hρU : ∀ x ∈ (U : Set E), closedBall x ρ.rOut ⊆ (Ω : Set E)) :
    ∫⁻ x in (U : Set E),
        ‖fderiv ℝ (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] ((Ω : Set E).indicator f)) x ξ‖ₑ ≤ C := by
  set f' : E → ℝ := (Ω : Set E).indicator f
  have hf' : Integrable f' volume := hf.integrable_indicator Ω.isOpen.measurableSet
  set w : E → ℝ := ρ.normed volume ⋆[lsmul ℝ ℝ, volume] f'
  have hw : ContDiff ℝ 1 w :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed hf'.locallyIntegrable
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let G : E → ℝ →L[ℝ] ℝ := fun x => L (fderiv ℝ w x ξ)
  have hG_cont : Continuous G :=
    L.continuous.comp ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hG_loc : LocallyIntegrableOn G (U : Set E) volume :=
    hG_cont.locallyIntegrable.locallyIntegrableOn _
  have hG_enorm : ∀ x, ‖G x‖ₑ = ‖fderiv ℝ w x ξ‖ₑ := fun x => by
    simp [G, L]
  have hmass : Distribution.mass (fun ψ : 𝓓(U, ℝ) => ∫ x, G x (ψ x)) =
      ∫⁻ x in (U : Set E), ‖fderiv ℝ w x ξ‖ₑ := by
    rw [Distribution.mass_integral_apply hG_loc]
    simp_rw [hG_enorm]
  rw [← hmass, Distribution.mass_le_iff]
  intro ψ hψ
  -- Integration by parts on `w ∈ C¹`: `∫ fderiv w x ξ * ψ x = -∫ lineDeriv ψ x ξ * w x`.
  have hweak : TauCeti.HasWeakFDerivOn volume U w (fderiv ℝ w) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hw.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      (fun x _ => hw.differentiable one_ne_zero x)
  have hibp := (hweak.hasWeakLineDerivOn ξ).integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have hG_int : ∫ x, G x (ψ x) = -∫ x, lineDeriv ℝ (ψ : E → ℝ) x ξ * w x := by
    have h1 : ∫ x, G x (ψ x) = ∫ x, (ψ : E → ℝ) x • fderiv ℝ w x ξ := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp [G, L, mul_comm]
    rw [h1]
    simp only [smul_eq_mul] at hibp ⊢
    linarith
  rw [hG_int, eNorm_neg]
  -- Fubini / convolution pairing identity:
  set ψ₁ : 𝓓(U, ℝ) := ∂_{ξ} ψ
  have hψ₁_eq : ∀ x, (ψ₁ : E → ℝ) x = lineDeriv ℝ (ψ : E → ℝ) x ξ := fun x =>
    TestFunction.lineDerivOp_apply ψ ξ x
  have hsub :
      ∀ t ∈ tsupport (ρ.normed volume), ∀ x ∈ tsupport (ψ₁ : E → ℝ), x - t ∈ (Ω : Set E) := by
    intro t ht x hx
    rw [ρ.tsupport_normed_eq, mem_closedBall_zero_iff] at ht
    exact hρU x (ψ₁.tsupport_subset hx) (by simpa [dist_eq_norm] using ht)
  have hconv := MeasureTheory.integral_mul_convolution_eq_integral_mul_integral_comp_sub
    ψ₁.continuous ψ₁.hasCompactSupport ρ.integrable_normed ρ.hasCompactSupport_normed
    (hf'.locallyIntegrable.locallyIntegrableOn (Ω : Set E)) hsub
  have hrew : ∫ x, lineDeriv ℝ (ψ : E → ℝ) x ξ * w x =
      ∫ t, ρ.normed volume t * ∫ x, lineDeriv ℝ (ψ : E → ℝ) x ξ * f' (x - t) := by
    simpa only [hψ₁_eq] using hconv
  rw [hrew]
  -- Bound each translated pairing by `C`.
  have htrans : ∀ t ∈ tsupport (ρ.normed volume),
      ‖∫ x, lineDeriv ℝ (ψ : E → ℝ) x ξ * f' (x - t)‖ₑ ≤ C := by
    intro t ht
    rw [ρ.tsupport_normed_eq, mem_closedBall_zero_iff] at ht
    have hmap : MapsTo (· + (-t)) (U : Set E) (Ω : Set E) := fun x hx => by
      have : x - t ∈ (Ω : Set E) := hρU x hx (by simpa [dist_eq_norm] using ht)
      simpa [sub_eq_add_neg] using this
    let φt : 𝓓(Ω, ℝ) := TauCeti.translateTestFunction hmap ψ
    have hφt_norm : ∀ y, ‖φt y‖ ≤ 1 := fun y => by
      simpa [φt, TauCeti.translateTestFunction_apply, sub_neg_eq_add] using hψ (y + t)
    have hshift :
        ∫ x, lineDeriv ℝ (ψ : E → ℝ) x ξ * f' (x - t) =
          ∫ y, lineDeriv ℝ (φt : E → ℝ) y ξ * f y := by
      have h1 := integral_add_right_eq_self
        (μ := volume) (fun y => lineDeriv ℝ (φt : E → ℝ) y ξ * f' y) (-t)
      have h2 :
          ∫ y, lineDeriv ℝ (φt : E → ℝ) (y + -t) ξ * f' (y + -t) =
            ∫ x, lineDeriv ℝ (ψ : E → ℝ) x ξ * f' (x - t) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp [φt, TauCeti.lineDeriv_translateTestFunction, sub_eq_add_neg]
      rw [← h2, h1]
      refine integral_congr_ae (.of_forall fun y => ?_)
      by_cases hy : y ∈ (Ω : Set E)
      · simp [f', Set.indicator_of_mem hy]
      · have hnot : y ∉ tsupport (φt : E → ℝ) := fun hmem => hy (φt.tsupport_subset hmem)
        simp [TauCeti.lineDeriv_of_notMem_tsupport hnot]
    rw [hshift]
    exact hbound φt hφt_norm
  have hnorm_rho : ∫⁻ t, ‖ρ.normed volume t‖ₑ = 1 := by
    simp_rw [Real.eNorm_of_nonneg (ρ.nonneg_normed _)]
    rw [← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed
      (.of_forall ρ.nonneg_normed), ρ.integral_normed, ENNReal.ofReal_one]
  calc ‖∫ t, ρ.normed volume t * ∫ x, lineDeriv ℝ (ψ : E → ℝ) x ξ * f' (x - t)‖ₑ
      ≤ ∫⁻ t, ‖ρ.normed volume t‖ₑ * ‖∫ x, lineDeriv ℝ (ψ : E → ℝ) x ξ * f' (x - t)‖ₑ := by
        simpa only [eNorm_mul] using
          eNorm_integral_le_lintegral_eNorm fun t =>
            ρ.normed volume t * ∫ x, lineDeriv ℝ (ψ : E → ℝ) x ξ * f' (x - t)
    _ ≤ ∫⁻ t, ‖ρ.normed volume t‖ₑ * C := by
        refine lintegral_mono fun t => ?_
        by_cases ht : t ∈ tsupport (ρ.normed volume)
        · exact mul_le_mul_right (htrans t ht) _
        · simp [image_eq_zero_of_notMem_tsupport ht]
    _ = (∫⁻ t, ‖ρ.normed volume t‖ₑ) * C :=
        lintegral_mul_const'' _ ρ.integrable_normed.aemeasurable.eNorm
    _ = C := by rw [hnorm_rho, one_mul]

/-- Step A: on any compactly-contained open `U` (`closure U ⊆ Ω`), there exists an a.e. measurable
majorant `G` of the slice total variations `y ↦ |D(f(y + · • ξ))|(U_y^ξ)` with `∫⁻ y, G y ≤ C`. -/
private lemma exists_aemeasurable_majorant_on_compact_open
    {Ω U : Opens E} (hUc : IsCompact (closure (U : Set E))) (hUΩ : closure (U : Set E) ⊆ Ω)
    {f : E → ℝ} (hf : IntegrableOn f (Ω : Set E) volume)
    {ξ : E} (hξ : ‖ξ‖ = 1) {C : ℝ≥0∞}
    (hbound : ∀ φ : 𝓓(Ω, ℝ), (∀ x, ‖φ x‖ ≤ 1) →
      ‖∫ x, lineDeriv ℝ (φ : E → ℝ) x ξ * f x‖ₑ ≤ C) :
    ∃ G : (ℝ ∙ ξ)ᗮ → ℝ≥0∞, AEMeasurable G volume ∧
      (∀ᵐ y : (ℝ ∙ ξ)ᗮ, TauCeti.totalVariationOn volume (sliceSet U ξ y)
        (fun t : ℝ => f ((y : E) + t • ξ)) ≤ G y) ∧
      ∫⁻ y : (ℝ ∙ ξ)ᗮ, G y ≤ C := by
  obtain ⟨δ, hδ, hδΩ⟩ := hUc.exists_cthickening_subset_open Ω.isOpen hUΩ
  set f' : E → ℝ := (Ω : Set E).indicator f
  have hf' : Integrable f' volume := hf.integrable_indicator Ω.isOpen.measurableSet
  -- Pick bumps with `rOut ≤ δ` tending to `0`.
  obtain ⟨N, hN⟩ := exists_nat_gt (δ⁻¹)
  have hNpos : ∀ m : ℕ, (1 : ℝ) / ((m + N : ℕ) + 1 : ℝ) ≤ δ := by
    intro m
    have hlt : δ⁻¹ < ((m + N : ℕ) + 1 : ℝ) := by
      have : (N : ℝ) ≤ (m + N : ℕ) := by exact_mod_cast Nat.le_add_left N m
      linarith
    have hinv := inv_strictAnti₀ (by positivity) hlt
    rw [inv_inv] at hinv
    simpa [one_div] using hinv.le
  let ρ : ℕ → ContDiffBump (0 : E) := fun m =>
    ⟨1 / ((m + N : ℕ) + 2 : ℝ), 1 / ((m + N : ℕ) + 1 : ℝ), by positivity, by
      gcongr; linarith⟩
  have hρ_tendsto : Tendsto (fun m => (ρ m).rOut) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.comp (tendsto_add_atTop_nat N)
  let w : ℕ → E → ℝ := fun m => (ρ m).normed volume ⋆[lsmul ℝ ℝ, volume] f'
  have hw_smooth : ∀ m, ContDiff ℝ 1 (w m) := fun m =>
    (ρ m).hasCompactSupport_normed.contDiff_convolution_left _ (ρ m).contDiff_normed
      hf'.locallyIntegrable
  have hL1 : Tendsto (fun m => ∫⁻ x, ‖w m x - f' x‖ₑ) atTop (𝓝 0) :=
    TauCeti.tendsto_lintegral_enorm_normed_convolution_sub hρ_tendsto hf'
  obtain ⟨σ, hσ, hline_L1⟩ := TauCeti.exists_strictMono_ae_tendsto_lintegral_line ξ hξ
    (fun m => ((hw_smooth m).continuous.aestronglyMeasurable.sub
      hf'.aestronglyMeasurable).eNorm) hL1
  have hline_int : ∀ᵐ y : (ℝ ∙ ξ)ᗮ, Integrable (fun t : ℝ => f' ((y : E) + t • ξ)) volume := by
    simpa only [Function.comp_def, TauCeti.orthogonalLineEquiv_apply] using
      ((TauCeti.measurePreserving_orthogonalLineEquiv ξ hξ).integrable_comp_of_integrable
        hf').prod_right_ae
  let V : ℕ → (ℝ ∙ ξ)ᗮ → ℝ≥0∞ := fun j y =>
    TauCeti.totalVariationOn volume (sliceSet U ξ y) (fun t : ℝ => w (σ j) ((y : E) + t • ξ))
  have hVm : ∀ j, AEMeasurable (V j) volume := fun j =>
    aemeasurable_totalVariationOn_slice_of_contDiff (hw_smooth (σ j)) U ξ hξ
  refine ⟨fun y => liminf (fun j => V j y) atTop, AEMeasurable.liminf hVm, ?_, ?_⟩
  · filter_upwards [hline_L1, hline_int] with y hy hyi
    have hUΩ' : (U : Set E) ⊆ (Ω : Set E) := subset_closure.trans hUΩ
    have hf_loc :
        LocallyIntegrableOn (fun t : ℝ => f ((y : E) + t • ξ)) (sliceSet U ξ y) volume :=
      (hyi.integrableOn.congr_fun (fun t ht => Set.indicator_of_mem (hUΩ' ht) f)
        (sliceSet U ξ y).isOpen.measurableSet).locallyIntegrableOn
    have hwm_loc : ∀ j, LocallyIntegrableOn
        (fun t : ℝ => w (σ j) ((y : E) + t • ξ)) (sliceSet U ξ y) volume := fun j =>
      ((hw_smooth (σ j)).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).locallyIntegrable
        |>.locallyIntegrableOn _
    refine TauCeti.totalVariationOn_le_liminf (.of_forall hwm_loc) hf_loc fun K hK hKU => ?_
    have hcongr : ∀ j,
        ∫⁻ t in K, ‖w (σ j) ((y : E) + t • ξ) - f ((y : E) + t • ξ)‖ₑ =
          ∫⁻ t in K, ‖w (σ j) ((y : E) + t • ξ) - f' ((y : E) + t • ξ)‖ₑ := by
      intro j
      refine setLIntegral_congr_fun hK.measurableSet fun t ht => ?_
      have htΩ : (y : E) + t • ξ ∈ (Ω : Set E) := hUΩ' (hKU ht)
      simp [f', Set.indicator_of_mem htΩ]
    simp_rw [hcongr]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy (fun _ => zero_le)
      fun j => setLIntegral_le_lintegral _ _
  · have hV_bound : ∀ j, ∫⁻ y : (ℝ ∙ ξ)ᗮ, V j y ≤ C := by
      intro j
      rw [lintegral_totalVariationOn_slice_eq_of_contDiff (hw_smooth (σ j)) U ξ hξ]
      refine setLIntegral_enorm_fderiv_mollification_le hf hbound (ρ (σ j)) fun x hx => ?_
      have hball : closedBall x (ρ (σ j)).rOut ⊆ cthickening δ (closure (U : Set E)) :=
        (closedBall_subset_closedBall (hNpos (σ j))).trans
          (closedBall_subset_cthickening (subset_closure hx) δ)
      exact hball.trans hδΩ
    calc ∫⁻ y : (ℝ ∙ ξ)ᗮ, liminf (fun j => V j y) atTop
        ≤ liminf (fun j => ∫⁻ y : (ℝ ∙ ξ)ᗮ, V j y) atTop := lintegral_liminf_le' hVm
      _ ≤ liminf (fun _ : ℕ => C) atTop := liminf_le_liminf (.of_forall hV_bound)
      _ = C := liminf_const C

/-- Step B: combining compactly-contained exhaustion with a monotone a.e. measurable majorant to
obtain an a.e. measurable majorant `H` of `y ↦ |D(f(y + · • ξ))|(Ω_y^ξ)` with `∫⁻ y, H y ≤ C`. -/
private lemma exists_aemeasurable_majorant_on_open
    {Ω : Opens E} {f : E → ℝ} (hf : IntegrableOn f (Ω : Set E) volume)
    {ξ : E} (hξ : ‖ξ‖ = 1) {C : ℝ≥0∞}
    (hbound : ∀ φ : 𝓓(Ω, ℝ), (∀ x, ‖φ x‖ ≤ 1) →
      ‖∫ x, lineDeriv ℝ (φ : E → ℝ) x ξ * f x‖ₑ ≤ C) :
    ∃ H : (ℝ ∙ ξ)ᗮ → ℝ≥0∞, AEMeasurable H volume ∧
      (∀ᵐ y : (ℝ ∙ ξ)ᗮ, TauCeti.totalVariationOn volume (sliceSet Ω ξ y)
        (fun t : ℝ => f ((y : E) + t • ξ)) ≤ H y) ∧
      ∫⁻ y : (ℝ ∙ ξ)ᗮ, H y ≤ C := by
  obtain ⟨U, hU_mono, hU_sup, hU_comp, hU_sub⟩ := exists_opens_exhaustion Ω
  have hex : ∀ m : ℕ, ∃ G : (ℝ ∙ ξ)ᗮ → ℝ≥0∞, AEMeasurable G volume ∧
      (∀ᵐ y : (ℝ ∙ ξ)ᗮ, TauCeti.totalVariationOn volume (sliceSet (U m) ξ y)
        (fun t : ℝ => f ((y : E) + t • ξ)) ≤ G y) ∧
      ∫⁻ y : (ℝ ∙ ξ)ᗮ, G y ≤ C :=
    fun m => exists_aemeasurable_majorant_on_compact_open (hU_comp m) (hU_sub m) hf hξ hbound
  choose G hGm hGle hGint using hex
  let Hseq : ℕ → (ℝ ∙ ξ)ᗮ → ℝ≥0∞ := fun m y => ⨅ k : ℕ, G (m + k) y
  have hHseq_meas : ∀ m, AEMeasurable (Hseq m) volume := fun m =>
    AEMeasurable.iInf fun k => hGm (m + k)
  have hHseq_mono : ∀ y, Monotone (fun m => Hseq m y) := by
    intro y m₁ m₂ hm
    refine le_iInf fun k => ?_
    have hk : m₁ + (m₂ - m₁ + k) = m₂ + k := by omega
    rw [← hk]
    exact iInf_le (fun j => G (m₁ + j) y) (m₂ - m₁ + k)
  have hHseq_int : ∀ m, ∫⁻ y : (ℝ ∙ ξ)ᗮ, Hseq m y ≤ C := fun m =>
    (lintegral_mono fun y => iInf_le (fun k => G (m + k) y) 0).trans (by simpa using hGint m)
  refine ⟨fun y => ⨆ m, Hseq m y, AEMeasurable.iSup hHseq_meas, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hGle] with y hy
    have hdir : Directed (· ≤ ·) (fun m => sliceSet (U m) ξ y) :=
      Monotone.directed_le fun m₁ m₂ hm => sliceSet_mono (hU_mono hm) ξ y
    have hslice_sup : sliceSet Ω ξ y = ⨆ m, sliceSet (U m) ξ y := by
      rw [← hU_sup, sliceSet_iSup]
    rw [hslice_sup, TauCeti.totalVariationOn_iSup hdir]
    refine iSup_le fun m => le_iSup_of_le m (le_iInf fun k => ?_)
    have hle_open : sliceSet (U m) ξ y ≤ sliceSet (U (m + k)) ξ y :=
      sliceSet_mono (hU_mono (Nat.le_add_right m k)) ξ y
    exact (TauCeti.totalVariationOn_mono hle_open).trans (hy (m + k))
  · rw [lintegral_iSup' hHseq_meas (.of_forall hHseq_mono)]
    exact iSup_le hHseq_int

end SlicingHelpers

/-! ### Proposition 2.7: Slicing Theory for $BV^{\mathcal{A}}(\Omega)$ -/

section PropositionSlicing

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Slicing total-variation inequality (Proposition 2.7, second conclusion):
`∫⁻ y : (ℝ ∙ ξ)ᗮ, |D u_{y,ξ}^{v^*}|(Ω_y^ξ) ≤ |𝒜 u|(Ω) * ‖w^*‖ₑ`. -/
theorem lintegral_totalVariationOn_slice_le
    (A : FirstOrderPDO E V W) (Ω : Opens E) (u : E → V) (hu : A.MemBVA Ω u)
    (ξ : E) (hξ : ‖ξ‖ = 1) (v' : StrongDual ℝ V) (w' : StrongDual ℝ W)
    (hw' : ∀ (η : E) (v : V), w' (A.symbol η v) = ⟪ξ, η⟫ * v' v) :
    ∫⁻ y : (ℝ ∙ ξ)ᗮ,
        TauCeti.totalVariationOn volume (sliceSet Ω ξ y) (sliceFun u v' ξ y) ≤
      A.totalVariationOn Ω (Distribution.ofFun Ω u volume ⊤) * ‖w'‖ₑ := by
  rw [memBVA_def] at hu
  have hf_int : IntegrableOn (fun x => v' (u x)) (Ω : Set E) volume :=
    v'.integrable_comp hu.1
  have hbound : ∀ φ : 𝓓(Ω, ℝ), (∀ x, ‖φ x‖ ≤ 1) →
      ‖∫ x, lineDeriv ℝ (φ : E → ℝ) x ξ * v' (u x)‖ₑ ≤
        A.totalVariationOn Ω (Distribution.ofFun Ω u volume ⊤) * ‖w'‖ₑ := by
    intro φ hφ
    have hid := A.dual_applyDist_ofFun_eq_neg_integral_lineDeriv Ω u
      hu.1.locallyIntegrableOn ξ v' w' hw' φ
    have hle := A.enorm_dual_applyDist_le Ω (Distribution.ofFun Ω u volume ⊤) w' φ hφ
    rw [hid, eNorm_neg, mul_comm] at hle
    exact hle
  obtain ⟨H, _, hHle, hHint⟩ := exists_aemeasurable_majorant_on_open hf_int hξ hbound
  exact (lintegral_mono_ae hHle).trans hHint

/-- Almost-everywhere `BV` regularity of 1D slices (Proposition 2.7, first conclusion):
for a.e. `y ∈ (ℝ ∙ ξ)ᗮ`, `u_{y,ξ}^{v^*} ∈ BV(Ω_y^ξ)`. -/
theorem ae_memBV_slice
    (A : FirstOrderPDO E V W) (Ω : Opens E) (u : E → V) (hu : A.MemBVA Ω u)
    (ξ : E) (hξ : ‖ξ‖ = 1) (v' : StrongDual ℝ V) (w' : StrongDual ℝ W)
    (hw' : ∀ (η : E) (v : V), w' (A.symbol η v) = ⟪ξ, η⟫ * v' v) :
    ∀ᵐ y : (ℝ ∙ ξ)ᗮ ∂volume,
      TauCeti.MemBV volume (sliceSet Ω ξ y) (sliceFun u v' ξ y) := by
  rw [memBVA_def] at hu
  have hf_int : IntegrableOn (fun x => v' (u x)) (Ω : Set E) volume :=
    v'.integrable_comp hu.1
  have hbound : ∀ φ : 𝓓(Ω, ℝ), (∀ x, ‖φ x‖ ≤ 1) →
      ‖∫ x, lineDeriv ℝ (φ : E → ℝ) x ξ * v' (u x)‖ₑ ≤
        A.totalVariationOn Ω (Distribution.ofFun Ω u volume ⊤) * ‖w'‖ₑ := by
    intro φ hφ
    have hid := A.dual_applyDist_ofFun_eq_neg_integral_lineDeriv Ω u
      hu.1.locallyIntegrableOn ξ v' w' hw' φ
    have hle := A.enorm_dual_applyDist_le Ω (Distribution.ofFun Ω u volume ⊤) w' φ hφ
    rw [hid, eNorm_neg, mul_comm] at hle
    exact hle
  obtain ⟨H, hHm, hHle, hHint⟩ := exists_aemeasurable_majorant_on_open hf_int hξ hbound
  have hC_lt : A.totalVariationOn Ω (Distribution.ofFun Ω u volume ⊤) * ‖w'‖ₑ < ∞ :=
    ENNReal.mul_lt_top hu.2 eNorm_lt_top
  have hH_lt : ∀ᵐ y : (ℝ ∙ ξ)ᗮ ∂volume, H y < ∞ :=
    ae_lt_top' hHm (lt_of_le_of_lt hHint hC_lt).ne
  set f' : E → ℝ := (Ω : Set E).indicator (fun x => v' (u x))
  have hf' : Integrable f' volume := hf_int.integrable_indicator Ω.isOpen.measurableSet
  have hline_int : ∀ᵐ y : (ℝ ∙ ξ)ᗮ ∂volume,
      Integrable (fun t : ℝ => f' ((y : E) + t • ξ)) volume := by
    simpa only [Function.comp_def, TauCeti.orthogonalLineEquiv_apply] using
      ((TauCeti.measurePreserving_orthogonalLineEquiv ξ hξ).integrable_comp_of_integrable
        hf').prod_right_ae
  filter_upwards [hHle, hH_lt, hline_int] with y hy_le hy_lt hy_int
  rw [TauCeti.memBV_iff]
  refine ⟨?_, lt_of_le_of_lt hy_le hy_lt⟩
  refine hy_int.integrableOn.congr_fun ?_ (sliceSet Ω ξ y).isOpen.measurableSet
  intro t ht
  exact Set.indicator_of_mem (a := (y : E) + t • ξ) ht (fun x => v' (u x))

/-- **Proposition 2.7 (`prop:slicing_theory`)**: For any first-order homogeneous differential
operator `A`, `u ∈ BV^𝒜(Ω; V)`, and `(ξ, v^*) ∈ ∂σ(𝒜)` with `‖ξ‖ = 1` witnessed by `w^* ∈ W^*`
(strictly generalizing Proposition 2.7, as ellipticity and algebraic mixing are not needed for the
slicing estimate), we have `u_{y,ξ}^{v^*} ∈ BV(Ω_y^ξ)` for almost every `y ∈ (ℝ ∙ ξ)ᗮ` and
`∫⁻ y, |D u_{y,ξ}^{v^*}|(Ω_y^ξ) ≤ |𝒜 u|(Ω) * ‖w^*‖ₑ`. -/
theorem proposition_slicing_theory
    (A : FirstOrderPDO E V W)
    (Ω : Opens E) (u : E → V) (hu : A.MemBVA Ω u)
    (ξ : E) (hξ : ‖ξ‖ = 1) (v' : StrongDual ℝ V) (w' : StrongDual ℝ W)
    (hw' : ∀ (η : E) (v : V), w' (A.symbol η v) = ⟪ξ, η⟫ * v' v) :
    (∀ᵐ y : (ℝ ∙ ξ)ᗮ ∂volume,
        TauCeti.MemBV volume (sliceSet Ω ξ y) (sliceFun u v' ξ y)) ∧
      ∫⁻ y : (ℝ ∙ ξ)ᗮ,
          TauCeti.totalVariationOn volume (sliceSet Ω ξ y) (sliceFun u v' ξ y) ≤
        A.totalVariationOn Ω (Distribution.ofFun Ω u volume ⊤) * ‖w'‖ₑ :=
  ⟨A.ae_memBV_slice Ω u hu ξ hξ v' w' hw',
   A.lintegral_totalVariationOn_slice_le Ω u hu ξ hξ v' w' hw'⟩

end PropositionSlicing

/-! ### Non-Vacuity Witnesses for `FirstOrderPDO.MemBVA` -/

section NonVacuity

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Every smooth compactly supported test function `φ : 𝓓(Ω, V)` belongs to `BV^𝒜(Ω; V)`. -/
theorem memBVA_of_testFunction (A : FirstOrderPDO E V W) (Ω : Opens E) (φ : 𝓓(Ω, V)) :
    A.MemBVA Ω (φ : E → V) := by
  rw [memBVA_def]
  have hφ_int : Integrable (φ : E → V) volume :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  refine ⟨hφ_int.integrableOn, ?_⟩
  let eE := stdOrthonormalBasis ℝ E
  let eW := stdOrthonormalBasis ℝ W
  have hφ1 : ContDiff ℝ 1 (φ : E → V) := φ.contDiff.of_le (by simp)
  have hweak : TauCeti.HasWeakFDerivOn volume Ω (φ : E → V) (fderiv ℝ (φ : E → V)) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hφ1.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      (fun x _ => hφ1.differentiable one_ne_zero x)
  let B : ℝ≥0∞ :=
    ∑ j : Fin (Module.finrank ℝ W), ∑ i : Fin (Module.finrank ℝ E),
      ‖A.symbol (eE i)‖ₑ * ∫⁻ x, ‖fderiv ℝ (φ : E → V) x (eE i)‖ₑ
  have hB_lt : B < ∞ := by
    refine ENNReal.sum_lt_top.mpr fun j _ => ENNReal.sum_lt_top.mpr fun i _ => ?_
    refine ENNReal.mul_lt_top eNorm_lt_top ?_
    have hcont : Continuous (fun x => fderiv ℝ (φ : E → V) x (eE i)) :=
      (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hsupp : HasCompactSupport (fun x => fderiv ℝ (φ : E → V) x (eE i)) :=
      (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] V => L (eE i)) rfl
    exact (hcont.integrable_of_hasCompactSupport hsupp).2
  have hle : A.totalVariationOn Ω (Distribution.ofFun Ω (φ : E → V) volume ⊤) ≤ B := by
    rw [totalVariationOn_def, Distribution.mass_le_iff]
    intro Φ hΦ
    rw [pairedDist_apply]
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    set Φj : 𝓓(Ω, ℝ) := TestFunction.postcompCLM (innerSL ℝ (eW j)) Φ
    have hΦj_norm : ∀ x, ‖Φj x‖ ≤ 1 := by
      intro x
      simp only [Φj, TestFunction.postcompCLM_apply, Function.comp_apply, innerSL_apply_apply]
      calc ‖⟪eW j, Φ x⟫‖ ≤ ‖eW j‖ * ‖Φ x‖ := norm_inner_le_norm (eW j) (Φ x)
        _ = ‖Φ x‖ := by rw [eW.orthonormal.1 j, one_mul]
        _ ≤ 1 := hΦ x
    have hinner : ‖⟪eW j, A.applyDist Ω (Distribution.ofFun Ω (φ : E → V) volume ⊤) Φj⟫‖ₑ ≤
        ‖A.applyDist Ω (Distribution.ofFun Ω (φ : E → V) volume ⊤) Φj‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖⟪eW j, A.applyDist Ω (Distribution.ofFun Ω (φ : E → V) volume ⊤) Φj⟫‖
          ≤ ‖eW j‖ * ‖A.applyDist Ω (Distribution.ofFun Ω (φ : E → V) volume ⊤) Φj‖ :=
            norm_inner_le_norm _ _
        _ = ‖A.applyDist Ω (Distribution.ofFun Ω (φ : E → V) volume ⊤) Φj‖ := by
            rw [eW.orthonormal.1 j, one_mul]
    refine hinner.trans ?_
    rw [applyDist_apply]
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine ((A.symbol (eE i)).le_opENorm _).trans ?_
    gcongr
    rw [Distribution.ofFun_apply hφ_int.integrableOn.locallyIntegrableOn]
    have hneg_int :
        ∫ x, ((-∂_{eE i} Φj : 𝓓(Ω, ℝ)) x) • (φ : E → V) x =
          ∫ x, (Φj : E → ℝ) x • fderiv ℝ (φ : E → V) x (eE i) := by
      have hibp :=
        (hweak.hasWeakLineDerivOn (eE i)).integral_lineDeriv_smul_eq_neg_integral_smul Φj
      have h1 : ∫ x, ((-∂_{eE i} Φj : 𝓓(Ω, ℝ)) x) • (φ : E → V) x =
          -∫ x, lineDeriv ℝ (Φj : E → ℝ) x (eE i) • (φ : E → V) x := by
        rw [← integral_neg]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp [TestFunction.lineDerivOp_apply]
      rw [h1, hibp, neg_neg]
    rw [hneg_int]
    calc ‖∫ x, (Φj : E → ℝ) x • fderiv ℝ (φ : E → V) x (eE i)‖ₑ
        ≤ ∫⁻ x, ‖(Φj : E → ℝ) x • fderiv ℝ (φ : E → V) x (eE i)‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x, ‖fderiv ℝ (φ : E → V) x (eE i)‖ₑ := by
          refine lintegral_mono fun x => ?_
          rw [eNorm_smul]
          calc ‖Φj x‖ₑ * ‖fderiv ℝ (φ : E → V) x (eE i)‖ₑ
              ≤ 1 * ‖fderiv ℝ (φ : E → V) x (eE i)‖ₑ := by
                gcongr
                rw [← ofReal_norm]
                exact (ENNReal.ofReal_le_ofReal (hΦj_norm x)).trans_eq ENNReal.ofReal_one
            _ = ‖fderiv ℝ (φ : E → V) x (eE i)‖ₑ := one_mul _
  exact lt_of_le_of_lt hle hB_lt

/-- Non-vacuity of `BV^𝒜(Ω; V)`: for any nontrivial target `V` and any nonempty open set `Ω`,
there exists a function `u ∈ BV^𝒜(Ω; V)` which is nonzero at some point of `Ω`. -/
theorem exists_ne_zero_memBVA [Nontrivial V]
    (A : FirstOrderPDO E V W) (Ω : Opens E) (hΩ : (Ω : Set E).Nonempty) :
    ∃ u : E → V, (∃ x ∈ (Ω : Set E), u x ≠ 0) ∧ A.MemBVA Ω u := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let b : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have htsupp : tsupport (b : E → ℝ) ⊆ (Ω : Set E) := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hball
  let ψ : 𝓓(Ω, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, htsupp⟩
  let φ : 𝓓(Ω, V) :=
    TestFunction.postcompCLM (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀) ψ
  refine ⟨φ, ⟨x₀, hx₀, ?_⟩, A.memBVA_of_testFunction Ω φ⟩
  have hb1 : b x₀ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  simpa [φ, ψ, TestFunction.postcompCLM_apply, hb1] using hv₀

end NonVacuity

end FirstOrderPDO

end Papers.arxiv_2605_19504
