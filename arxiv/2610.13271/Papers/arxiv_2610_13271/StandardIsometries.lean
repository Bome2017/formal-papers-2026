module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenwen Zhang, Qi Liu, "On Surjective
   Max-Phase Isometries of Schatten p-Classes (0<p<1)", arXiv:2610.13271v1,
   https://arxiv.org/abs/2610.13271v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13271.MaxPhaseSupport

import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Isometry

/-!
# Standard Real-Linear Schatten Isometries

This module defines conjugation of bounded operators by antiunitary equivalences and the four
standard real-linear Schatten isometries on `SchattenClass p H`, establishing their real-linearity,
complex-linearity or conjugate-linearity, bijectivity, singular value preservation, Schatten
quasi-norm preservation, max-phase isometry property, and finite-rank preservation.

## Main declarations

* `antiComp`: conjugation of a bounded operator by two antiunitary equivalences.
* `stdUnitaryMap`, `stdAntiunitaryAdjMap`, `stdAntiunitaryMap`, `stdUnitaryAdjMap`, and
  `IsStandardSchattenIsometry`: the four standard real-linear Schatten isometries on
  `SchattenClass p H` and their invariance properties.

## Source correspondence

* Equations (`eq:fourforms`), (`eq:main-form-intro`): `stdUnitaryMap`, `stdAntiunitaryAdjMap`,
  `stdAntiunitaryMap`, `stdUnitaryAdjMap`, `IsStandardSchattenIsometry`.
-/

public section

noncomputable section

open Filter Set Topology InnerProductSpace
open scoped BigOperators ComplexOrder ENNReal NNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_2610_13271

/-! ### Section 1: Conjugation by Antiunitary Equivalences -/

section AntiunitaryConjugation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Conjugate a bounded linear operator `B : H →L[ℂ] H` by antiunitary equivalences
`U, V : H ≃ₗᵢ⋆[ℂ] H`, yielding `x ↦ U (B (V.symm x))`. -/
@[expose] def antiComp (U V : H ≃ₗᵢ⋆[ℂ] H) (B : H →L[ℂ] H) : H →L[ℂ] H where
  toFun x := U (B (V.symm x))
  map_add' x y := by simp
  map_smul' c x := by rw [V.symm.map_smulₛₗ, B.map_smul, U.map_smulₛₗ]; simp
  cont := U.continuous.comp (B.continuous.comp V.symm.continuous)

theorem antiComp_def (U V : H ≃ₗᵢ⋆[ℂ] H) (B : H →L[ℂ] H) :
    antiComp U V B =
      { toFun := fun x ↦ U (B (V.symm x)), map_add' := fun _ _ ↦ by simp
        map_smul' := fun c x ↦ by rw [V.symm.map_smulₛₗ, B.map_smul, U.map_smulₛₗ]; simp
        cont := U.continuous.comp (B.continuous.comp V.symm.continuous) } := rfl

@[simp, grind =] theorem antiComp_apply (U V : H ≃ₗᵢ⋆[ℂ] H) (B : H →L[ℂ] H) (x : H) :
    antiComp U V B x = U (B (V.symm x)) := rfl

theorem antiComp_eq_comp (U V : H ≃ₗᵢ⋆[ℂ] H) (B : H →L[ℂ] H) :
    antiComp U V B = (U : H →L⋆[ℂ] H) ∘SL B ∘SL (V.symm : H →L⋆[ℂ] H) := by ext x; rfl

@[simp] theorem antiComp_zero (U V : H ≃ₗᵢ⋆[ℂ] H) : antiComp U V 0 = 0 := by ext x; simp

@[simp] theorem antiComp_add (U V : H ≃ₗᵢ⋆[ℂ] H) (A B : H →L[ℂ] H) :
    antiComp U V (A + B) = antiComp U V A + antiComp U V B := by ext x; simp

@[simp] theorem antiComp_neg (U V : H ≃ₗᵢ⋆[ℂ] H) (B : H →L[ℂ] H) :
    antiComp U V (-B) = -antiComp U V B := by ext x; simp

@[simp] theorem antiComp_sub (U V : H ≃ₗᵢ⋆[ℂ] H) (A B : H →L[ℂ] H) :
    antiComp U V (A - B) = antiComp U V A - antiComp U V B := by ext x; simp

@[simp] theorem antiComp_smul (U V : H ≃ₗᵢ⋆[ℂ] H) (c : ℂ) (B : H →L[ℂ] H) :
    antiComp U V (c • B) = star c • antiComp U V B := by
  ext x; simp only [antiComp_apply, smul_apply, U.map_smulₛₗ, Complex.star_def]

@[simp] theorem antiComp_real_smul (U V : H ≃ₗᵢ⋆[ℂ] H) (r : ℝ) (B : H →L[ℂ] H) :
    antiComp U V (r • B) = r • antiComp U V B := by
  rw [← Complex.coe_smul, antiComp_smul, Complex.star_def, Complex.conj_ofReal, Complex.coe_smul]

@[simp] theorem antiComp_symm_apply (U V : H ≃ₗᵢ⋆[ℂ] H) (B : H →L[ℂ] H) :
    antiComp U.symm V.symm (antiComp U V B) = B := by ext x; simp

@[simp] theorem antiComp_apply_symm (U V : H ≃ₗᵢ⋆[ℂ] H) (B : H →L[ℂ] H) :
    antiComp U V (antiComp U.symm V.symm B) = B := by ext x; simp

private lemma antiComp_nnnorm_le (U V : H ≃ₗᵢ⋆[ℂ] H) (B : H →L[ℂ] H) :
    ‖antiComp U V B‖₊ ≤ ‖B‖₊ := by
  refine ContinuousLinearMap.opNNNorm_le_bound _ ‖B‖₊ fun x ↦ ?_
  calc ‖antiComp U V B x‖ = ‖B (V.symm x)‖ := U.norm_map _
    _ ≤ ‖B‖ * ‖V.symm x‖ := B.le_opNorm _
    _ = ‖B‖ * ‖x‖ := by rw [V.symm.norm_map]

@[simp] theorem antiComp_nnnorm (U V : H ≃ₗᵢ⋆[ℂ] H) (B : H →L[ℂ] H) :
    ‖antiComp U V B‖₊ = ‖B‖₊ :=
  le_antisymm (antiComp_nnnorm_le U V B) <| by
    simpa [antiComp_symm_apply] using antiComp_nnnorm_le U.symm V.symm (antiComp U V B)

@[simp] theorem antiComp_norm (U V : H ≃ₗᵢ⋆[ℂ] H) (B : H →L[ℂ] H) :
    ‖antiComp U V B‖ = ‖B‖ := congrArg NNReal.toReal (antiComp_nnnorm U V B)

private lemma antiComp_rank_le (U V : H ≃ₗᵢ⋆[ℂ] H) (R : H →L[ℂ] H) {n : ℕ}
    (hR : R.rank ≤ n) : (antiComp U V R).rank ≤ n := by
  classical
  have hlt : Module.rank ℂ (LinearMap.range (R : H →ₗ[ℂ] H)) < Cardinal.aleph0 :=
    hR.trans_lt (Cardinal.natCast_lt_aleph0 (n := n))
  have hfd : FiniteDimensional ℂ (LinearMap.range (R : H →ₗ[ℂ] H)) := by
    let b := Module.Basis.ofVectorSpace ℂ (LinearMap.range (R : H →ₗ[ℂ] H))
    rw [← b.mk_eq_rank'', Cardinal.lt_aleph0_iff_finite] at hlt
    exact Module.Finite.of_basis b
  let b := Module.finBasis ℂ (LinearMap.range (R : H →ₗ[ℂ] H))
  set k := Module.finrank ℂ (LinearMap.range (R : H →ₗ[ℂ] H))
  have hk_le : (k : Cardinal) ≤ n := by rwa [Module.finrank_eq_rank]
  let s : Finset H := Finset.univ.image fun i : Fin k ↦ U (b i : H)
  have hle_span : LinearMap.range ((antiComp U V R : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
      Submodule.span ℂ (s : Set H) := by
    rintro _ ⟨x, rfl⟩
    let y : LinearMap.range (R : H →ₗ[ℂ] H) := ⟨R (V.symm x), ⟨V.symm x, rfl⟩⟩
    have hy : (y : H) = ∑ i : Fin k, b.repr y i • (b i : H) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr y).symm
    change U (y : H) ∈ Submodule.span ℂ (s : Set H)
    rw [hy, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [U.map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have : FiniteDimensional ℂ (Submodule.span ℂ (s : Set H)) :=
    FiniteDimensional.span_of_finite ℂ s.finite_toSet
  have hspan_le : Module.rank ℂ (Submodule.span ℂ (s : Set H)) ≤ (k : Cardinal) := by
    rw [← Module.finrank_eq_rank]
    exact Nat.cast_le.mpr ((finrank_span_finset_le_card s).trans
      (Finset.card_image_le.trans (by simp)))
  exact (Submodule.rank_mono hle_span).trans (hspan_le.trans hk_le)

@[simp] theorem antiComp_singularValue (U V : H ≃ₗᵢ⋆[ℂ] H) (B : H →L[ℂ] H) (n : ℕ) :
    (antiComp U V B).singularValue n = B.singularValue n := by
  have hle (U₀ V₀ : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) :
      (antiComp U₀ V₀ A).singularValue n ≤ A.singularValue n := by
    let _ : Nonempty { R : H →L[ℂ] H // R.rank ≤ n } := ⟨⟨0, by simp⟩⟩
    rw [ContinuousLinearMap.singularValue_def A n]
    refine le_ciInf fun R ↦ ?_
    calc (antiComp U₀ V₀ A).singularValue n
        ≤ ‖antiComp U₀ V₀ A - antiComp U₀ V₀ R.1‖₊ :=
          ContinuousLinearMap.singularValue_le_nnnorm_sub _ (antiComp_rank_le U₀ V₀ R.1 R.2)
      _ = ‖A - R.1‖₊ := by rw [← antiComp_sub, antiComp_nnnorm]
  exact le_antisymm (hle U V B)
    (by simpa [antiComp_symm_apply] using hle U.symm V.symm (antiComp U V B))

theorem antiComp_memSchatten_iff (U V : H ≃ₗᵢ⋆[ℂ] H) {p : ℝ} (B : H →L[ℂ] H) :
    (antiComp U V B).MemSchatten p ↔ B.MemSchatten p := by
  simp only [ContinuousLinearMap.memSchatten_iff, antiComp_singularValue]

private lemma antiComp_hasFiniteRange_of (U V : H ≃ₗᵢ⋆[ℂ] H) {B : H →L[ℂ] H}
    (hB : (B : H →ₗ[ℂ] H).HasFiniteRange) :
    ((antiComp U V B : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  have hran : LinearMap.range ((antiComp U V B : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      (LinearMap.range (B : H →ₗ[ℂ] H)).map (U : H →ₗ⋆[ℂ] H) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact ⟨B (V.symm x), ⟨V.symm x, rfl⟩, rfl⟩
    · rintro _ ⟨z, ⟨y, rfl⟩, rfl⟩
      exact ⟨V y, by change U (B (V.symm (V y))) = U (B y); rw [V.symm_apply_apply]⟩
  rw [LinearMap.HasFiniteRange, hran]; exact Submodule.FG.map _ hB

theorem antiComp_hasFiniteRange_iff (U V : H ≃ₗᵢ⋆[ℂ] H) (B : H →L[ℂ] H) :
    ((antiComp U V B : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange ↔
      (B : H →ₗ[ℂ] H).HasFiniteRange :=
  ⟨fun h ↦ by simpa [antiComp_symm_apply] using antiComp_hasFiniteRange_of U.symm V.symm h,
    antiComp_hasFiniteRange_of U V⟩

private lemma antiunitary_inner_map_symm_eq {x y : H} (U : H ≃ₗᵢ⋆[ℂ] H) :
    ⟪y, U x⟫_ℂ = ⟪x, U.symm y⟫_ℂ := by
  have hpol : ⟪U (U.symm y), U x⟫_ℂ = starRingEnd ℂ ⟪U.symm y, x⟫_ℂ := by
    have hsum := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (U (U.symm y)) (U x)
    have hsum' := congrArg (starRingEnd ℂ) (inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (U.symm y) x)
    have hn1 : ‖U (U.symm y) + U x‖ = ‖U.symm y + x‖ := by rw [← U.map_add, U.norm_map]
    have hn2 : ‖U (U.symm y) - U x‖ = ‖U.symm y - x‖ := by rw [← U.map_sub, U.norm_map]
    have hn3 : ‖U (U.symm y) - Complex.I • U x‖ = ‖U.symm y + Complex.I • x‖ := by
      have hU : U (U.symm y + Complex.I • x) = U (U.symm y) - Complex.I • U x := by
        rw [U.map_add, U.map_smulₛₗ]; simp [sub_eq_add_neg]
      rw [← hU, U.norm_map]
    have hn4 : ‖U (U.symm y) + Complex.I • U x‖ = ‖U.symm y - Complex.I • x‖ := by
      have hU : U (U.symm y - Complex.I • x) = U (U.symm y) + Complex.I • U x := by
        rw [U.map_sub, U.map_smulₛₗ]; simp [sub_eq_add_neg]
      rw [← hU, U.norm_map]
    rw [hsum, hsum']
    simp only [RCLike.I_to_complex, Complex.coe_algebraMap, map_div₀, map_add, map_sub, map_mul,
      map_pow, map_ofNat, Complex.conj_I, Complex.conj_ofReal, hn1, hn2, hn3, hn4]
    ring
  rw [U.apply_symm_apply] at hpol
  exact hpol.trans (inner_conj_symm x (U.symm y))

private lemma antiunitary_inner_map_left_eq {x y : H} (U : H ≃ₗᵢ⋆[ℂ] H) :
    ⟪U x, y⟫_ℂ = ⟪U.symm y, x⟫_ℂ := by
  rw [← inner_conj_symm (U x) y, antiunitary_inner_map_symm_eq U, inner_conj_symm]

@[simp]
theorem antiComp_adjoint [CompleteSpace H] (U V : H ≃ₗᵢ⋆[ℂ] H) (B : H →L[ℂ] H) :
    (antiComp U V B)† = antiComp V U (B†) := by
  ext x; apply ext_inner_left ℂ fun y ↦ ?_
  calc ⟪y, ((antiComp U V B)†) x⟫_ℂ
      = ⟪U (B (V.symm y)), x⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = ⟪U.symm x, B (V.symm y)⟫_ℂ := antiunitary_inner_map_left_eq U
    _ = ⟪(B†) (U.symm x), V.symm y⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left B _ _).symm
    _ = ⟪y, antiComp V U (B†) x⟫_ℂ := antiunitary_inner_map_symm_eq V.symm

end AntiunitaryConjugation

/-! ### Section 2: Standard Real-Linear Schatten Isometries -/

section StandardMaps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma linearIsometryEquiv_adjoint [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) :
    (U : H →L[ℂ] H)† = (U.symm : H →L[ℂ] H) := by
  ext x; apply ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  calc ⟪U y, x⟫_ℂ = ⟪U y, U (U.symm x)⟫_ℂ := by simp
    _ = ⟪y, U.symm x⟫_ℂ := U.inner_map_map y (U.symm x)

private lemma linearIsometryEquiv_comp_hasFiniteRange_of (U V : H ≃ₗᵢ[ℂ] H) {B : H →L[ℂ] H}
    (hB : (B : H →ₗ[ℂ] H).HasFiniteRange) :
    (((U : H →L[ℂ] H) ∘L B ∘L (V.symm : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  have hran : LinearMap.range (((U : H →L[ℂ] H) ∘L B ∘L (V.symm : H →L[ℂ] H) : H →L[ℂ] H) :
      H →ₗ[ℂ] H) = (LinearMap.range (B : H →ₗ[ℂ] H)).map ((U : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact ⟨B (V.symm x), ⟨V.symm x, rfl⟩, rfl⟩
    · rintro _ ⟨z, ⟨y, rfl⟩, rfl⟩
      exact ⟨V y, by change U (B (V.symm (V y))) = U (B y); rw [V.symm_apply_apply]⟩
  rw [LinearMap.HasFiniteRange, hran]; exact Submodule.FG.map _ hB

private lemma linearIsometryEquiv_comp_hasFiniteRange_iff (U V : H ≃ₗᵢ[ℂ] H) (B : H →L[ℂ] H) :
    (((U : H →L[ℂ] H) ∘L B ∘L (V.symm : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange ↔
      (B : H →ₗ[ℂ] H).HasFiniteRange := by
  refine ⟨fun h ↦ ?_, linearIsometryEquiv_comp_hasFiniteRange_of U V⟩
  have heq : (U.symm : H →L[ℂ] H) ∘L ((U : H →L[ℂ] H) ∘L B ∘L (V.symm : H →L[ℂ] H)) ∘L
      (V.symm.symm : H →L[ℂ] H) = B := by ext x; simp
  simpa only [heq] using linearIsometryEquiv_comp_hasFiniteRange_of U.symm V.symm h

private lemma hasFiniteRange_adjoint_of [CompleteSpace H] {p : ℝ} {A : SchattenClass p H}
    (hfin : (A.op : H →ₗ[ℂ] H).HasFiniteRange) :
    ((A.op† : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  by_cases h0 : A.op = 0
  · rw [h0, ContinuousLinearMap.adjoint.map_zero]; exact ⟨∅, by simp⟩
  · have hne : LinearMap.range (A.op : H →ₗ[ℂ] H) ≠ ⊥ := fun hbot ↦ h0 <| by
      ext x
      have hmem : A.op x ∈ (⊥ : Submodule ℂ H) :=
        hbot ▸ LinearMap.mem_range_self (A.op : H →ₗ[ℂ] H) x
      simpa using hmem
    have : Nontrivial (LinearMap.range (A.op : H →ₗ[ℂ] H)) :=
      Submodule.nontrivial_iff_ne_bot.mpr hne
    have : FiniteDimensional ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) := Module.Finite.iff_fg.mpr hfin
    have hpos : 0 < Module.finrank ℂ (rightSupport A) := by
      rw [finrank_rightSupport_eq_finrank_range hfin]; exact Module.finrank_pos
    have : FiniteDimensional ℂ (rightSupport A) := Module.finite_of_finrank_pos hpos
    have hle : LinearMap.range ((A.op† : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ rightSupport A :=
      Submodule.le_topologicalClosure _
    have : FiniteDimensional ℂ (LinearMap.range ((A.op† : H →L[ℂ] H) : H →ₗ[ℂ] H)) :=
      Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    exact Module.Finite.iff_fg.mp inferInstance

private lemma hasFiniteRange_adjoint_iff [CompleteSpace H] {p : ℝ} (A : SchattenClass p H) :
    ((A.op† : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange ↔ (A.op : H →ₗ[ℂ] H).HasFiniteRange :=
  ⟨fun h ↦ by
    simpa only [SchattenClass.op_adjoint, ContinuousLinearMap.adjoint_adjoint] using
      hasFiniteRange_adjoint_of (A := A.adjoint) h, hasFiniteRange_adjoint_of⟩

private lemma isMaxPhaseIsometry_of_add_sub_norm {p : ℝ}
    {T : SchattenClass p H → SchattenClass p H}
    (hadd : ∀ A B, T (A + B) = T A + T B) (hsub : ∀ A B, T (A - B) = T A - T B)
    (hnorm : ∀ A, schattenQuasiNorm (T A) = schattenQuasiNorm A) : IsMaxPhaseIsometry p T :=
  isMaxPhaseIsometry_iff.mpr fun A B ↦ by
    rw [maxPhaseKernel_def, maxPhaseKernel_def, ← hadd, ← hsub, hnorm, hnorm]

/-- Standard unitary conjugation map `A ↦ U ∘L A ∘L V⁻¹` on `SchattenClass p H`. -/
@[expose] def stdUnitaryMap (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) (A : SchattenClass p H) :
    SchattenClass p H where
  op := (U : H →L[ℂ] H) ∘L A.op ∘L (V.symm : H →L[ℂ] H)
  mem_schatten := by
    rcases A.mem_schatten with ⟨hp, hA⟩ | ⟨hp, h0⟩
    · exact Or.inl ⟨hp,
        (ContinuousLinearMap.memSchatten_comp_linearIsometryEquiv_iff p A.op V.symm U).mpr hA⟩
    · exact Or.inr ⟨hp, by simp [h0]⟩

theorem stdUnitaryMap_def (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) (A : SchattenClass p H) :
    (stdUnitaryMap p U V A).op = (U : H →L[ℂ] H) ∘L A.op ∘L (V.symm : H →L[ℂ] H) := rfl

@[simp, grind =] theorem op_stdUnitaryMap (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) (A : SchattenClass p H) :
    (stdUnitaryMap p U V A).op = (U : H →L[ℂ] H) ∘L A.op ∘L (V.symm : H →L[ℂ] H) := rfl

@[simp] theorem stdUnitaryMap_zero (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) :
    stdUnitaryMap p U V 0 = 0 := SchattenClass.ext <| by simp

@[simp] theorem stdUnitaryMap_add (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) (A B : SchattenClass p H) :
    stdUnitaryMap p U V (A + B) = stdUnitaryMap p U V A + stdUnitaryMap p U V B :=
  SchattenClass.ext <| by ext x; simp

@[simp] theorem stdUnitaryMap_neg (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) (A : SchattenClass p H) :
    stdUnitaryMap p U V (-A) = -stdUnitaryMap p U V A := SchattenClass.ext <| by ext x; simp

@[simp] theorem stdUnitaryMap_sub (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) (A B : SchattenClass p H) :
    stdUnitaryMap p U V (A - B) = stdUnitaryMap p U V A - stdUnitaryMap p U V B :=
  SchattenClass.ext <| by ext x; simp

@[simp] theorem stdUnitaryMap_smul (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) (c : ℂ) (A : SchattenClass p H) :
    stdUnitaryMap p U V (c • A) = c • stdUnitaryMap p U V A := SchattenClass.ext <| by ext x; simp

@[simp] theorem stdUnitaryMap_real_smul (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) (r : ℝ)
    (A : SchattenClass p H) : stdUnitaryMap p U V (r • A) = r • stdUnitaryMap p U V A :=
  SchattenClass.ext <| by ext x; simp

@[simp] theorem stdUnitaryMap_symm_apply (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) (A : SchattenClass p H) :
    stdUnitaryMap p U.symm V.symm (stdUnitaryMap p U V A) = A :=
  SchattenClass.ext <| by ext x; simp

@[simp] theorem stdUnitaryMap_apply_symm (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) (A : SchattenClass p H) :
    stdUnitaryMap p U V (stdUnitaryMap p U.symm V.symm A) = A :=
  SchattenClass.ext <| by ext x; simp

theorem stdUnitaryMap_bijective (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) :
    Function.Bijective (stdUnitaryMap p U V) :=
  Equiv.bijective ⟨stdUnitaryMap p U V, stdUnitaryMap p U.symm V.symm,
    stdUnitaryMap_symm_apply p U V, stdUnitaryMap_apply_symm p U V⟩

theorem stdUnitaryMap_singularValue (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H)
    (A : SchattenClass p H) (n : ℕ) :
    (stdUnitaryMap p U V A).op.singularValue n = A.op.singularValue n :=
  ContinuousLinearMap.singularValue_comp_linearIsometryEquiv A.op V.symm U n

@[simp] theorem schattenQuasiNorm_stdUnitaryMap (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H)
    (A : SchattenClass p H) : schattenQuasiNorm (stdUnitaryMap p U V A) = schattenQuasiNorm A := by
  simp only [schattenQuasiNorm_def, stdUnitaryMap_singularValue]

theorem stdUnitaryMap_isMaxPhaseIsometry (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) :
    IsMaxPhaseIsometry p (stdUnitaryMap p U V) :=
  isMaxPhaseIsometry_of_add_sub_norm (stdUnitaryMap_add p U V) (stdUnitaryMap_sub p U V)
    (schattenQuasiNorm_stdUnitaryMap p U V)

theorem stdUnitaryMap_hasFiniteRange_iff (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) (A : SchattenClass p H) :
    ((stdUnitaryMap p U V A).op : H →ₗ[ℂ] H).HasFiniteRange ↔ (A.op : H →ₗ[ℂ] H).HasFiniteRange :=
  linearIsometryEquiv_comp_hasFiniteRange_iff U V A.op

/-- Standard antiunitary-adjoint conjugation map `A ↦ U ∘SL A† ∘SL V⁻¹` on `SchattenClass p H`. -/
@[expose] def stdAntiunitaryAdjMap [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H)
    (A : SchattenClass p H) : SchattenClass p H where
  op := antiComp U V (A.op†)
  mem_schatten := by
    rcases A.mem_schatten with ⟨hp, hA⟩ | ⟨hp, h0⟩
    · exact Or.inl ⟨hp, (antiComp_memSchatten_iff U V (A.op†)).mpr
        ((ContinuousLinearMap.memSchatten_adjoint_iff p A.op).mpr hA)⟩
    · exact Or.inr ⟨hp, by simp [h0]⟩

theorem stdAntiunitaryAdjMap_def [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H)
    (A : SchattenClass p H) : (stdAntiunitaryAdjMap p U V A).op = antiComp U V (A.op†) := rfl

@[simp, grind =] theorem op_stdAntiunitaryAdjMap [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H)
    (A : SchattenClass p H) : (stdAntiunitaryAdjMap p U V A).op = antiComp U V (A.op†) := rfl

@[simp] theorem stdAntiunitaryAdjMap_zero [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) :
    stdAntiunitaryAdjMap p U V 0 = 0 := SchattenClass.ext <| by simp

@[simp] theorem stdAntiunitaryAdjMap_add [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H)
    (A B : SchattenClass p H) : stdAntiunitaryAdjMap p U V (A + B) =
      stdAntiunitaryAdjMap p U V A + stdAntiunitaryAdjMap p U V B := SchattenClass.ext <| by simp

@[simp] theorem stdAntiunitaryAdjMap_neg [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H)
    (A : SchattenClass p H) : stdAntiunitaryAdjMap p U V (-A) = -stdAntiunitaryAdjMap p U V A :=
  SchattenClass.ext <| by simp

@[simp] theorem stdAntiunitaryAdjMap_sub [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H)
    (A B : SchattenClass p H) : stdAntiunitaryAdjMap p U V (A - B) =
      stdAntiunitaryAdjMap p U V A - stdAntiunitaryAdjMap p U V B := SchattenClass.ext <| by simp

@[simp] theorem stdAntiunitaryAdjMap_smul [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H)
    (c : ℂ) (A : SchattenClass p H) :
    stdAntiunitaryAdjMap p U V (c • A) = c • stdAntiunitaryAdjMap p U V A :=
  SchattenClass.ext <| by simp [ContinuousLinearMap.adjoint.map_smulₛₗ]

@[simp] theorem stdAntiunitaryAdjMap_real_smul [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H)
    (r : ℝ) (A : SchattenClass p H) :
    stdAntiunitaryAdjMap p U V (r • A) = r • stdAntiunitaryAdjMap p U V A :=
  SchattenClass.ext <| by simp [← Complex.coe_smul]

@[simp] theorem stdAntiunitaryAdjMap_symm_apply [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H)
    (A : SchattenClass p H) :
    stdAntiunitaryAdjMap p V.symm U.symm (stdAntiunitaryAdjMap p U V A) = A :=
  SchattenClass.ext <| by simp

@[simp] theorem stdAntiunitaryAdjMap_apply_symm [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H)
    (A : SchattenClass p H) :
    stdAntiunitaryAdjMap p U V (stdAntiunitaryAdjMap p V.symm U.symm A) = A :=
  SchattenClass.ext <| by simp

theorem stdAntiunitaryAdjMap_bijective [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) :
    Function.Bijective (stdAntiunitaryAdjMap p U V) :=
  Equiv.bijective ⟨stdAntiunitaryAdjMap p U V, stdAntiunitaryAdjMap p V.symm U.symm,
    stdAntiunitaryAdjMap_symm_apply p U V, stdAntiunitaryAdjMap_apply_symm p U V⟩

theorem stdAntiunitaryAdjMap_singularValue [CompleteSpace H] (p : ℝ)
    (U V : H ≃ₗᵢ⋆[ℂ] H) (A : SchattenClass p H) (n : ℕ) :
    (stdAntiunitaryAdjMap p U V A).op.singularValue n = A.op.singularValue n := by
  rw [op_stdAntiunitaryAdjMap, antiComp_singularValue, ContinuousLinearMap.singularValue_adjoint]

@[simp] theorem schattenQuasiNorm_stdAntiunitaryAdjMap [CompleteSpace H] (p : ℝ)
    (U V : H ≃ₗᵢ⋆[ℂ] H) (A : SchattenClass p H) :
    schattenQuasiNorm (stdAntiunitaryAdjMap p U V A) = schattenQuasiNorm A := by
  simp only [schattenQuasiNorm_def, stdAntiunitaryAdjMap_singularValue]

theorem stdAntiunitaryAdjMap_isMaxPhaseIsometry [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) :
    IsMaxPhaseIsometry p (stdAntiunitaryAdjMap p U V) :=
  isMaxPhaseIsometry_of_add_sub_norm (stdAntiunitaryAdjMap_add p U V)
    (stdAntiunitaryAdjMap_sub p U V) (schattenQuasiNorm_stdAntiunitaryAdjMap p U V)

theorem stdAntiunitaryAdjMap_hasFiniteRange_iff [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H)
    (A : SchattenClass p H) :
    ((stdAntiunitaryAdjMap p U V A).op : H →ₗ[ℂ] H).HasFiniteRange ↔
      (A.op : H →ₗ[ℂ] H).HasFiniteRange := by
  rw [op_stdAntiunitaryAdjMap, antiComp_hasFiniteRange_iff, hasFiniteRange_adjoint_iff]

/-- Standard antiunitary conjugation map `A ↦ U ∘SL A ∘SL V⁻¹` on `SchattenClass p H`. -/
@[expose] def stdAntiunitaryMap (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) (A : SchattenClass p H) :
    SchattenClass p H where
  op := antiComp U V A.op
  mem_schatten := by
    rcases A.mem_schatten with ⟨hp, hA⟩ | ⟨hp, h0⟩
    · exact Or.inl ⟨hp, (antiComp_memSchatten_iff U V A.op).mpr hA⟩
    · exact Or.inr ⟨hp, by simp [h0]⟩

theorem stdAntiunitaryMap_def (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) (A : SchattenClass p H) :
    (stdAntiunitaryMap p U V A).op = antiComp U V A.op := rfl

@[simp, grind =] theorem op_stdAntiunitaryMap (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) (A : SchattenClass p H) :
    (stdAntiunitaryMap p U V A).op = antiComp U V A.op := rfl

@[simp] theorem stdAntiunitaryMap_zero (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) :
    stdAntiunitaryMap p U V 0 = 0 := SchattenClass.ext <| by simp

@[simp] theorem stdAntiunitaryMap_add (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) (A B : SchattenClass p H) :
    stdAntiunitaryMap p U V (A + B) = stdAntiunitaryMap p U V A + stdAntiunitaryMap p U V B :=
  SchattenClass.ext <| by simp

@[simp] theorem stdAntiunitaryMap_neg (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) (A : SchattenClass p H) :
    stdAntiunitaryMap p U V (-A) = -stdAntiunitaryMap p U V A := SchattenClass.ext <| by simp

@[simp] theorem stdAntiunitaryMap_sub (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) (A B : SchattenClass p H) :
    stdAntiunitaryMap p U V (A - B) = stdAntiunitaryMap p U V A - stdAntiunitaryMap p U V B :=
  SchattenClass.ext <| by simp

@[simp] theorem stdAntiunitaryMap_smul (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) (c : ℂ) (A : SchattenClass p H) :
    stdAntiunitaryMap p U V (c • A) = star c • stdAntiunitaryMap p U V A :=
  SchattenClass.ext <| by simp

@[simp] theorem stdAntiunitaryMap_real_smul (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) (r : ℝ)
    (A : SchattenClass p H) : stdAntiunitaryMap p U V (r • A) = r • stdAntiunitaryMap p U V A :=
  SchattenClass.ext <| by simp

@[simp] theorem stdAntiunitaryMap_symm_apply (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) (A : SchattenClass p H) :
    stdAntiunitaryMap p U.symm V.symm (stdAntiunitaryMap p U V A) = A :=
  SchattenClass.ext <| by simp

@[simp] theorem stdAntiunitaryMap_apply_symm (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) (A : SchattenClass p H) :
    stdAntiunitaryMap p U V (stdAntiunitaryMap p U.symm V.symm A) = A :=
  SchattenClass.ext <| by simp

theorem stdAntiunitaryMap_bijective (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) :
    Function.Bijective (stdAntiunitaryMap p U V) :=
  Equiv.bijective ⟨stdAntiunitaryMap p U V, stdAntiunitaryMap p U.symm V.symm,
    stdAntiunitaryMap_symm_apply p U V, stdAntiunitaryMap_apply_symm p U V⟩

theorem stdAntiunitaryMap_singularValue (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H)
    (A : SchattenClass p H) (n : ℕ) :
    (stdAntiunitaryMap p U V A).op.singularValue n = A.op.singularValue n := by
  rw [op_stdAntiunitaryMap, antiComp_singularValue]

@[simp] theorem schattenQuasiNorm_stdAntiunitaryMap (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H)
    (A : SchattenClass p H) :
    schattenQuasiNorm (stdAntiunitaryMap p U V A) = schattenQuasiNorm A := by
  simp only [schattenQuasiNorm_def, stdAntiunitaryMap_singularValue]

theorem stdAntiunitaryMap_isMaxPhaseIsometry (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) :
    IsMaxPhaseIsometry p (stdAntiunitaryMap p U V) :=
  isMaxPhaseIsometry_of_add_sub_norm (stdAntiunitaryMap_add p U V) (stdAntiunitaryMap_sub p U V)
    (schattenQuasiNorm_stdAntiunitaryMap p U V)

theorem stdAntiunitaryMap_hasFiniteRange_iff (p : ℝ) (U V : H ≃ₗᵢ⋆[ℂ] H) (A : SchattenClass p H) :
    ((stdAntiunitaryMap p U V A).op : H →ₗ[ℂ] H).HasFiniteRange ↔
      (A.op : H →ₗ[ℂ] H).HasFiniteRange := by
  rw [op_stdAntiunitaryMap, antiComp_hasFiniteRange_iff]

/-- Standard unitary-adjoint conjugation map `A ↦ U ∘L A† ∘L V⁻¹` on `SchattenClass p H`. -/
@[expose] def stdUnitaryAdjMap [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H)
    (A : SchattenClass p H) : SchattenClass p H where
  op := (U : H →L[ℂ] H) ∘L (A.op†) ∘L (V.symm : H →L[ℂ] H)
  mem_schatten := by
    rcases A.mem_schatten with ⟨hp, hA⟩ | ⟨hp, h0⟩
    · exact Or.inl ⟨hp,
        (ContinuousLinearMap.memSchatten_comp_linearIsometryEquiv_iff p (A.op†) V.symm U).mpr
          ((ContinuousLinearMap.memSchatten_adjoint_iff p A.op).mpr hA)⟩
    · exact Or.inr ⟨hp, by simp [h0]⟩

theorem stdUnitaryAdjMap_def [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H)
    (A : SchattenClass p H) :
    (stdUnitaryAdjMap p U V A).op = (U : H →L[ℂ] H) ∘L (A.op†) ∘L (V.symm : H →L[ℂ] H) := rfl

@[simp, grind =] theorem op_stdUnitaryAdjMap [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H)
    (A : SchattenClass p H) :
    (stdUnitaryAdjMap p U V A).op = (U : H →L[ℂ] H) ∘L (A.op†) ∘L (V.symm : H →L[ℂ] H) := rfl

@[simp] theorem stdUnitaryAdjMap_zero [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) :
    stdUnitaryAdjMap p U V 0 = 0 := SchattenClass.ext <| by simp

@[simp] theorem stdUnitaryAdjMap_add [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H)
    (A B : SchattenClass p H) : stdUnitaryAdjMap p U V (A + B) =
      stdUnitaryAdjMap p U V A + stdUnitaryAdjMap p U V B := SchattenClass.ext <| by ext x; simp

@[simp] theorem stdUnitaryAdjMap_neg [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H)
    (A : SchattenClass p H) : stdUnitaryAdjMap p U V (-A) = -stdUnitaryAdjMap p U V A :=
  SchattenClass.ext <| by ext x; simp

@[simp] theorem stdUnitaryAdjMap_sub [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H)
    (A B : SchattenClass p H) : stdUnitaryAdjMap p U V (A - B) =
      stdUnitaryAdjMap p U V A - stdUnitaryAdjMap p U V B := SchattenClass.ext <| by ext x; simp

@[simp] theorem stdUnitaryAdjMap_smul [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) (c : ℂ)
    (A : SchattenClass p H) : stdUnitaryAdjMap p U V (c • A) = star c • stdUnitaryAdjMap p U V A :=
  SchattenClass.ext <| by ext x; simp [ContinuousLinearMap.adjoint.map_smulₛₗ]

@[simp] theorem stdUnitaryAdjMap_real_smul [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H)
    (r : ℝ) (A : SchattenClass p H) :
    stdUnitaryAdjMap p U V (r • A) = r • stdUnitaryAdjMap p U V A :=
  SchattenClass.ext <| by ext x; simp [← Complex.coe_smul]

@[simp] theorem stdUnitaryAdjMap_symm_apply [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H)
    (A : SchattenClass p H) : stdUnitaryAdjMap p V.symm U.symm (stdUnitaryAdjMap p U V A) = A := by
  apply SchattenClass.ext
  rw [op_stdUnitaryAdjMap, op_stdUnitaryAdjMap, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    linearIsometryEquiv_adjoint, linearIsometryEquiv_adjoint, LinearIsometryEquiv.symm_symm]
  ext x; simp

@[simp] theorem stdUnitaryAdjMap_apply_symm [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H)
    (A : SchattenClass p H) : stdUnitaryAdjMap p U V (stdUnitaryAdjMap p V.symm U.symm A) = A := by
  simpa using stdUnitaryAdjMap_symm_apply p V.symm U.symm A

theorem stdUnitaryAdjMap_bijective [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) :
    Function.Bijective (stdUnitaryAdjMap p U V) :=
  Equiv.bijective ⟨stdUnitaryAdjMap p U V, stdUnitaryAdjMap p V.symm U.symm,
    stdUnitaryAdjMap_symm_apply p U V, stdUnitaryAdjMap_apply_symm p U V⟩

theorem stdUnitaryAdjMap_singularValue [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H)
    (A : SchattenClass p H) (n : ℕ) :
    (stdUnitaryAdjMap p U V A).op.singularValue n = A.op.singularValue n := by
  rw [op_stdUnitaryAdjMap]
  exact (ContinuousLinearMap.singularValue_comp_linearIsometryEquiv (A.op†) V.symm U n).trans
    (ContinuousLinearMap.singularValue_adjoint A.op n)

@[simp] theorem schattenQuasiNorm_stdUnitaryAdjMap [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H)
    (A : SchattenClass p H) :
    schattenQuasiNorm (stdUnitaryAdjMap p U V A) = schattenQuasiNorm A := by
  simp only [schattenQuasiNorm_def, stdUnitaryAdjMap_singularValue]

theorem stdUnitaryAdjMap_isMaxPhaseIsometry [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H) :
    IsMaxPhaseIsometry p (stdUnitaryAdjMap p U V) :=
  isMaxPhaseIsometry_of_add_sub_norm (stdUnitaryAdjMap_add p U V) (stdUnitaryAdjMap_sub p U V)
    (schattenQuasiNorm_stdUnitaryAdjMap p U V)

theorem stdUnitaryAdjMap_hasFiniteRange_iff [CompleteSpace H] (p : ℝ) (U V : H ≃ₗᵢ[ℂ] H)
    (A : SchattenClass p H) :
    ((stdUnitaryAdjMap p U V A).op : H →ₗ[ℂ] H).HasFiniteRange ↔
      (A.op : H →ₗ[ℂ] H).HasFiniteRange := by
  rw [op_stdUnitaryAdjMap, linearIsometryEquiv_comp_hasFiniteRange_iff,
    hasFiniteRange_adjoint_iff]

end StandardMaps

section StandardIsometryPred

/-- Predicate expressing that `T : SchattenClass p H → SchattenClass p H` is one of the four
standard real-linear Schatten isometries. -/
def IsStandardSchattenIsometry {p : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SchattenClass p H → SchattenClass p H) : Prop :=
  (∃ U V : H ≃ₗᵢ[ℂ] H, T = stdUnitaryMap p U V) ∨
    (∃ U V : H ≃ₗᵢ⋆[ℂ] H, T = stdAntiunitaryAdjMap p U V) ∨
    (∃ U V : H ≃ₗᵢ⋆[ℂ] H, T = stdAntiunitaryMap p U V) ∨
    (∃ U V : H ≃ₗᵢ[ℂ] H, T = stdUnitaryAdjMap p U V)

theorem isStandardSchattenIsometry_def {p : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SchattenClass p H → SchattenClass p H) :
    IsStandardSchattenIsometry T ↔
      (∃ U V : H ≃ₗᵢ[ℂ] H, T = stdUnitaryMap p U V) ∨
        (∃ U V : H ≃ₗᵢ⋆[ℂ] H, T = stdAntiunitaryAdjMap p U V) ∨
        (∃ U V : H ≃ₗᵢ⋆[ℂ] H, T = stdAntiunitaryMap p U V) ∨
        (∃ U V : H ≃ₗᵢ[ℂ] H, T = stdUnitaryAdjMap p U V) := by
  rw [IsStandardSchattenIsometry]

@[simp] theorem isStandardSchattenIsometry_iff {p : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : SchattenClass p H → SchattenClass p H} :
    IsStandardSchattenIsometry T ↔
      (∃ U V : H ≃ₗᵢ[ℂ] H, T = stdUnitaryMap p U V) ∨
        (∃ U V : H ≃ₗᵢ⋆[ℂ] H, T = stdAntiunitaryAdjMap p U V) ∨
        (∃ U V : H ≃ₗᵢ⋆[ℂ] H, T = stdAntiunitaryMap p U V) ∨
        (∃ U V : H ≃ₗᵢ[ℂ] H, T = stdUnitaryAdjMap p U V) :=
  isStandardSchattenIsometry_def T

section StandardIsometryProps

variable {p : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : SchattenClass p H → SchattenClass p H}

theorem IsStandardSchattenIsometry.map_zero (hT : IsStandardSchattenIsometry T) : T 0 = 0 := by
  rcases hT with ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ <;> simp

theorem IsStandardSchattenIsometry.map_add (hT : IsStandardSchattenIsometry T)
    (A B : SchattenClass p H) : T (A + B) = T A + T B := by
  rcases hT with ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ <;> simp

theorem IsStandardSchattenIsometry.map_neg (hT : IsStandardSchattenIsometry T)
    (A : SchattenClass p H) : T (-A) = -T A := by
  rcases hT with ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ <;> simp

theorem IsStandardSchattenIsometry.map_sub (hT : IsStandardSchattenIsometry T)
    (A B : SchattenClass p H) : T (A - B) = T A - T B := by
  rcases hT with ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ <;> simp

theorem IsStandardSchattenIsometry.map_real_smul (hT : IsStandardSchattenIsometry T)
    (r : ℝ) (A : SchattenClass p H) : T (r • A) = r • T A := by
  rcases hT with ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ <;> simp

theorem IsStandardSchattenIsometry.complexLinear_or_conjugateLinear
    (hT : IsStandardSchattenIsometry T) :
    (∀ (c : ℂ) (A : SchattenClass p H), T (c • A) = c • T A) ∨
      (∀ (c : ℂ) (A : SchattenClass p H), T (c • A) = star c • T A) := by
  rcases hT with ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩
  exacts [Or.inl (stdUnitaryMap_smul p U V), Or.inl (stdAntiunitaryAdjMap_smul p U V),
    Or.inr (stdAntiunitaryMap_smul p U V), Or.inr (stdUnitaryAdjMap_smul p U V)]

theorem IsStandardSchattenIsometry.bijective (hT : IsStandardSchattenIsometry T) :
    Function.Bijective T := by
  rcases hT with ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩
  exacts [stdUnitaryMap_bijective p U V, stdAntiunitaryAdjMap_bijective p U V,
    stdAntiunitaryMap_bijective p U V, stdUnitaryAdjMap_bijective p U V]

/-- Promote a standard real-linear Schatten isometry to a real-linear equivalence
`SchattenClass p H ≃ₗ[ℝ] SchattenClass p H`. -/
def IsStandardSchattenIsometry.linearEquiv (hT : IsStandardSchattenIsometry T) :
    SchattenClass p H ≃ₗ[ℝ] SchattenClass p H :=
  LinearEquiv.ofBijective
    { toFun := T, map_add' := hT.map_add, map_smul' := hT.map_real_smul } hT.bijective

theorem IsStandardSchattenIsometry.linearEquiv_def (hT : IsStandardSchattenIsometry T) :
    hT.linearEquiv = LinearEquiv.ofBijective
      { toFun := T, map_add' := hT.map_add, map_smul' := hT.map_real_smul } hT.bijective := by
  rw [IsStandardSchattenIsometry.linearEquiv]

@[simp] theorem IsStandardSchattenIsometry.coe_linearEquiv (hT : IsStandardSchattenIsometry T)
    (A : SchattenClass p H) : hT.linearEquiv A = T A := by
  rw [IsStandardSchattenIsometry.linearEquiv]; rfl

theorem IsStandardSchattenIsometry.singularValue_eq (hT : IsStandardSchattenIsometry T)
    (A : SchattenClass p H) (n : ℕ) : (T A).op.singularValue n = A.op.singularValue n := by
  rcases hT with ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩
  exacts [stdUnitaryMap_singularValue p U V A n, stdAntiunitaryAdjMap_singularValue p U V A n,
    stdAntiunitaryMap_singularValue p U V A n, stdUnitaryAdjMap_singularValue p U V A n]

theorem IsStandardSchattenIsometry.norm_map (hT : IsStandardSchattenIsometry T)
    (A : SchattenClass p H) : schattenQuasiNorm (T A) = schattenQuasiNorm A := by
  rcases hT with ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩
  exacts [schattenQuasiNorm_stdUnitaryMap p U V A,
    schattenQuasiNorm_stdAntiunitaryAdjMap p U V A,
    schattenQuasiNorm_stdAntiunitaryMap p U V A,
    schattenQuasiNorm_stdUnitaryAdjMap p U V A]

theorem IsStandardSchattenIsometry.isMaxPhaseIsometry (hT : IsStandardSchattenIsometry T) :
    IsMaxPhaseIsometry p T := by
  rcases hT with ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩
  exacts [stdUnitaryMap_isMaxPhaseIsometry p U V, stdAntiunitaryAdjMap_isMaxPhaseIsometry p U V,
    stdAntiunitaryMap_isMaxPhaseIsometry p U V, stdUnitaryAdjMap_isMaxPhaseIsometry p U V]

theorem IsStandardSchattenIsometry.hasFiniteRange_iff (hT : IsStandardSchattenIsometry T)
    (A : SchattenClass p H) :
    ((T A).op : H →ₗ[ℂ] H).HasFiniteRange ↔ (A.op : H →ₗ[ℂ] H).HasFiniteRange := by
  rcases hT with ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩ | ⟨U, V, rfl⟩
  exacts [stdUnitaryMap_hasFiniteRange_iff p U V A,
    stdAntiunitaryAdjMap_hasFiniteRange_iff p U V A,
    stdAntiunitaryMap_hasFiniteRange_iff p U V A,
    stdUnitaryAdjMap_hasFiniteRange_iff p U V A]

end StandardIsometryProps

end StandardIsometryPred

end Papers.arxiv_2610_13271
