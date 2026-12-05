module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Saipele nansidi, Bertuel Tangue
   Ndawa, Luc Emery Diekouam Fotso, Emmanuel Fouotsa, Joseph Dongho, "Factorization of
   Isomorphisms of $(H,θ)$-twisted Lie algebroids", arXiv:2608.09306,
   https://arxiv.org/abs/2608.09306. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.PoissonManifold.CotangentEndomorphism
public import Papers.arxiv_2608_09306.GroupoidDelta

import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# `B`-Field Gauge Groupoid `Gau(M)` and Classification of `𝒯_fix`

This module formalizes Section 4 of `arXiv:2608.09306` (*Factorization of Isomorphisms of
`(H, θ)`-twisted Lie algebroids*, `Dyn_Twister_Theta.tex`, lines 745–970):

1. **`B`-field gauge action on `(θ, H)`-Courant algebroids** (Proposition `prop:Bgauge`):
   `twistedThetaDorfmanBracket_bFieldGauge`, `twistedThetaDorfmanBracket_bFieldGauge_eq`,
   `lichnerowiczDeriv_sub_lichnerowiczDeriv_eq_zero`, and `isThetaDiracSubbundle_map_bFieldGauge`.
2. **Gauge transformations on `θ`-atP structures** (Proposition `prop:preserve`):
   `bFieldCotangentMap`, `gaugeTarget`, `gaugeIso`, and `gaugeIso_mem_tfixSubgroupoid`.
3. **Composition law and the gauge subgroupoid `Gau(M)`** (Proposition `prop:gauge` and
   Remark lines 877–889): `gaugeIso_comp_apply`, `gaugeTarget_gaugeTarget_eq`,
   `gaugeIso_comp_eq`, `IsGaugeIso`, `gauSubgroupoid`, and `gauSubgroupoid_le_tfixSubgroupoid`.
4. **Factorization theorem and nondegenerate corollary** (Theorem `thm:classification` and
   Corollary lines 960–969): `tfix_classification` and `mem_gauSubgroupoid_of_ker_eq_bot`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_09306

open Bundle CategoryTheory Filter Manifold Module VectorField TauCeti
open scoped ContDiff Manifold Topology

/-! ### `B`-field gauge action on `(θ, H)`-Courant algebroids -/

section BFieldGaugeCourant

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M]

/-- **Proposition `prop:Bgauge` (formula `\eqref{eq:Bformula}`)**:
`e^B(e₁) ∘_{θ, H} e^B(e₂) = e^B(e₁ ∘_{θ, H} e₂) + (0, i_{X₂} i_{X₁} d_θ B)`
(`Dyn_Twister_Theta.tex`, lines 760–766). -/
theorem twistedThetaDorfmanBracket_bFieldGauge (θ : SmoothForm I M ℝ 1)
    (H_flux : SmoothForm I M ℝ 3) (B : SmoothForm I M ℝ 2)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    twistedThetaDorfmanBracket θ H_flux (bFieldGauge B e₁) (bFieldGauge B e₂) =
      bFieldGauge B (twistedThetaDorfmanBracket θ H_flux e₁ e₂) +
        (0, ((SmoothForm.lichnerowiczDerivₗ θ 2 B).interior e₁.1).interior e₂.1) := by
  refine Prod.ext (by simp) ?_
  have hcomm := modLieDeriv_interior_comm θ e₁.1 e₂.1 B
  have hB : modLieDeriv θ e₁.1 1 (B.interior e₂.1) -
      (SmoothForm.lichnerowiczDerivₗ θ 1 (B.interior e₁.1)).interior e₂.1 =
      B.interior ((LieAlgebroid.tangent I M).bracket e₁.1 e₂.1) +
        ((SmoothForm.lichnerowiczDerivₗ θ 2 B).interior e₁.1).interior e₂.1 := by
    rw [modLieDeriv_succ_eq_lichnerowiczDeriv_interior_add θ e₁.1 B,
      SmoothForm.interior_add] at hcomm
    rw [← hcomm]; abel
  rw [Prod.snd_add, bFieldGauge_snd, twistedThetaDorfmanBracket_snd,
    twistedThetaDorfmanBracket_snd, twistedThetaDorfmanBracket_fst, bFieldGauge_fst,
    bFieldGauge_fst, bFieldGauge_snd, bFieldGauge_snd, map_add, map_add, SmoothForm.interior_add]
  change (modLieDeriv θ e₁.1 1 e₂.2 + modLieDeriv θ e₁.1 1 (B.interior e₂.1)) -
      (((SmoothForm.lichnerowiczDerivₗ θ 1 e₁.2).interior e₂.1) +
        ((SmoothForm.lichnerowiczDerivₗ θ 1 (B.interior e₁.1)).interior e₂.1)) +
      (H_flux.interior e₁.1).interior e₂.1 =
    modLieDeriv θ e₁.1 1 e₂.2 - (SmoothForm.lichnerowiczDerivₗ θ 1 e₁.2).interior e₂.1 +
      (H_flux.interior e₁.1).interior e₂.1 +
      B.interior ((LieAlgebroid.tangent I M).bracket e₁.1 e₂.1) +
      ((SmoothForm.lichnerowiczDerivₗ θ 2 B).interior e₁.1).interior e₂.1
  rw [add_assoc _ (B.interior _) _, ← hB]; abel

/-- **Proposition `prop:Bgauge` (Courant isomorphism)**:
`e^B` intertwines `∘_{θ, H}` with `∘_{θ, H - d_θ B}` (`Dyn_Twister_Theta.tex`, lines 767–768). -/
theorem twistedThetaDorfmanBracket_bFieldGauge_eq (θ : SmoothForm I M ℝ 1)
    (H_flux : SmoothForm I M ℝ 3) (B : SmoothForm I M ℝ 2)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    twistedThetaDorfmanBracket θ (H_flux - SmoothForm.lichnerowiczDerivₗ θ 2 B)
        (bFieldGauge B e₁) (bFieldGauge B e₂) =
      bFieldGauge B (twistedThetaDorfmanBracket θ H_flux e₁ e₂) := by
  rw [twistedThetaDorfmanBracket_bFieldGauge]
  refine Prod.ext (by simp) ?_
  simp only [Prod.snd_add, bFieldGauge_snd, twistedThetaDorfmanBracket_snd,
    twistedThetaDorfmanBracket_fst, SmoothForm.interior_sub]; abel

omit [FiniteDimensional ℝ E] in
/-- When `dθ = 0` and `d_θ H = 0`, the gauge-shifted flux `H' = H - d_θ B` also satisfies
`d_θ H' = 0` (`Dyn_Twister_Theta.tex`, line 790). -/
theorem lichnerowiczDeriv_sub_lichnerowiczDeriv_eq_zero {θ : SmoothForm I M ℝ 1}
    (hθ : θ.IsClosed) {H_flux : SmoothForm I M ℝ 3}
    (hH : SmoothForm.lichnerowiczDerivₗ θ 3 H_flux = 0) (B : SmoothForm I M ℝ 2) :
    SmoothForm.lichnerowiczDerivₗ θ 3 (H_flux - SmoothForm.lichnerowiczDerivₗ θ 2 B) = 0 := by
  have hd2 := LinearMap.congr_fun
    (SmoothForm.lichnerowiczDerivₗ_comp_lichnerowiczDerivₗ_of_isClosed hθ 2) B
  rw [map_sub, hH, show SmoothForm.lichnerowiczDerivₗ θ 3 (SmoothForm.lichnerowiczDerivₗ θ 2 B) =
    0 from hd2, sub_zero]

private def bFieldFiberMap (B : SmoothForm I M ℝ 2) (x : M) :
    TangentSpace I x →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  let : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  { toFun := fun v ↦ LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ B.1 x ![v, w]
        map_add' := fun w₁ w₂ ↦ by
          have h0 : ![v, w₁ + w₂] = Function.update ![v, w₁] 1 (w₁ + w₂) := by
            ext i; fin_cases i <;> rfl
          have h1 : ![v, w₁] = Function.update ![v, w₁] 1 w₁ := by
            ext i; fin_cases i <;> rfl
          have h2 : ![v, w₂] = Function.update ![v, w₁] 1 w₂ := by
            ext i; fin_cases i <;> rfl
          rw [h0, (B.1 x).map_update_add, ← h1, ← h2]
        map_smul' := fun c w ↦ by
          have h0 : ![v, c • w] = Function.update ![v, w] 1 (c • w) := by
            ext i; fin_cases i <;> rfl
          have h1 : ![v, w] = Function.update ![v, w] 1 w := by
            ext i; fin_cases i <;> rfl
          rw [h0, (B.1 x).map_update_smul, ← h1, RingHom.id_apply, smul_eq_mul] }
    map_add' := fun v₁ v₂ ↦ ContinuousLinearMap.ext fun w ↦ by
      change B.1 x ![v₁ + v₂, w] = B.1 x ![v₁, w] + B.1 x ![v₂, w]
      have h0 : ![v₁ + v₂, w] = Function.update ![v₁, w] 0 (v₁ + v₂) := by
        ext i; fin_cases i <;> rfl
      have h1 : ![v₁, w] = Function.update ![v₁, w] 0 v₁ := by ext i; fin_cases i <;> rfl
      have h2 : ![v₂, w] = Function.update ![v₁, w] 0 v₂ := by ext i; fin_cases i <;> rfl
      rw [h0, (B.1 x).map_update_add, ← h1, ← h2]
    map_smul' := fun c v ↦ ContinuousLinearMap.ext fun w ↦ by
      change B.1 x ![c • v, w] = c * B.1 x ![v, w]
      have h0 : ![c • v, w] = Function.update ![v, w] 0 (c • v) := by
        ext i; fin_cases i <;> rfl
      have h1 : ![v, w] = Function.update ![v, w] 0 v := by ext i; fin_cases i <;> rfl
      rw [h0, (B.1 x).map_update_smul, ← h1, smul_eq_mul] }

private def bFieldFiberEquiv (B : SmoothForm I M ℝ 2) (x : M) :
    (TangentSpace I x × (TangentSpace I x →L[ℝ] ℝ)) ≃ₗ[ℝ]
      (TangentSpace I x × (TangentSpace I x →L[ℝ] ℝ)) where
  toFun p := (p.1, p.2 + bFieldFiberMap B x p.1)
  invFun p := (p.1, p.2 - bFieldFiberMap B x p.1)
  map_add' p q := Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
  map_smul' c p := Prod.ext rfl (by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_add])
  left_inv p := Prod.ext rfl (by simp only [add_sub_cancel_right])
  right_inv p := Prod.ext rfl (by simp only [sub_add_cancel])

/-- **Proposition `prop:Bgauge` (Dirac pushforward)**: if `L` is a Dirac structure in
`(TM ⊕ T^*M, ∘_{θ, H})`, then `e^B(L)` is a Dirac structure in `(TM ⊕ T^*M, ∘_{θ, H - d_θ B})`
(`Dyn_Twister_Theta.tex`, lines 767–768 and 814–815). -/
theorem isThetaDiracSubbundle_map_bFieldGauge [T2Space M] {θ : SmoothForm I M ℝ 1}
    (hθ : θ.IsClosed) (H_flux : SmoothForm I M ℝ 3) (B : SmoothForm I M ℝ 2)
    {L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)}
    (hL : IsThetaDiracSubbundle θ H_flux L) :
    IsThetaDiracSubbundle θ (H_flux - SmoothForm.lichnerowiczDerivₗ θ 2 B)
      (Submodule.map (bFieldGauge B) L) where
  isCourant := by
    have hH := (isThetaCourantStructure_twistedThetaDorfmanBracket_iff hθ H_flux).mp hL.isCourant
    exact (isThetaCourantStructure_twistedThetaDorfmanBracket_iff hθ _).mpr
      (lichnerowiczDeriv_sub_lichnerowiczDeriv_eq_zero hθ hH B)
  isIsotropic := by
    rw [isCourantIsotropic_iff]
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩
    rw [courantPairing_bFieldGauge]
    exact (isCourantIsotropic_iff L).mp hL.isIsotropic e₁ he₁ e₂ he₂
  hasMaximalRank x := by
    have hmap : courantFiberSubspace (Submodule.map (bFieldGauge B) L) x =
        Submodule.map (bFieldFiberEquiv B x).toLinearMap (courantFiberSubspace L x) := by
      ext q
      rw [mem_courantFiberSubspace_iff, Submodule.mem_map]
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
        refine ⟨(e.1 x, SmoothForm.degreeOneEquiv e.2 x),
          (mem_courantFiberSubspace_iff L x _).mpr ⟨e, he, rfl⟩, ?_⟩
        rw [bFieldGauge_fst, bFieldGauge_snd, map_add]
        refine Prod.ext rfl (ContinuousLinearMap.ext fun v ↦ ?_)
        change SmoothForm.degreeOneEquiv e.2 x v + B.1 x ![e.1 x, v] =
          (SmoothForm.degreeOneEquiv e.2 + SmoothForm.degreeOneEquiv (B.interior e.1)) x v
        simp only [ContMDiffSection.coe_add, Pi.add_apply, add_apply,
          SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.interior_apply]
      · rintro ⟨p, hp, rfl⟩
        rw [mem_courantFiberSubspace_iff] at hp
        obtain ⟨e, he, rfl⟩ := hp
        refine ⟨bFieldGauge B e, ⟨e, he, rfl⟩, ?_⟩
        rw [bFieldGauge_fst, bFieldGauge_snd, map_add]
        refine Prod.ext rfl (ContinuousLinearMap.ext fun v ↦ ?_)
        change (SmoothForm.degreeOneEquiv e.2 + SmoothForm.degreeOneEquiv (B.interior e.1)) x v =
          SmoothForm.degreeOneEquiv e.2 x v + B.1 x ![e.1 x, v]
        simp only [ContMDiffSection.coe_add, Pi.add_apply, add_apply,
          SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.interior_apply]
    rw [hmap, LinearEquiv.finrank_map_eq, hL.hasMaximalRank x]
  closed_under_bracket := by
    rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
    rw [twistedThetaDorfmanBracket_bFieldGauge_eq]
    exact ⟨_, hL.closed_under_bracket he₁ he₂, rfl⟩

end BFieldGaugeCourant

/-! ### Gauge transformations on `θ`-atP structures (`prop:preserve`) -/

section GaugeTransformations

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- The `C^∞(M)`-linear cotangent map `Φ_B = id + B^♭ ∘ Λ♯ : Ω¹(M) →ₗ[C^∞(M)] Ω¹(M)`
associated to a `θ`-atP structure `S` and a `2`-form `B` (`Dyn_Twister_Theta.tex`,
lines 798–801). -/
def bFieldCotangentMap (S : ThetaATP I M) (B : SmoothForm I M ℝ 2) :
    SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 where
  toFun α := α + B.interior (S.isBivector.oneFormField α)
  map_add' _ _ := by simp only [map_add, SmoothForm.interior_add_field]; abel
  map_smul' _ _ := by
    simp only [LinearMap.map_smul, SmoothForm.interior_smul_contMDiffMap_field,
      RingHom.id_apply, smul_add]

/-- Definitional formula `bFieldCotangentMap S B α = α + B.interior (S.isBivector.oneFormField α)`.
-/
@[simp] theorem bFieldCotangentMap_apply (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (α : SmoothForm I M ℝ 1) :
    bFieldCotangentMap S B α = α + B.interior (S.isBivector.oneFormField α) := by rfl

/-- `Φ_B(θ) = θ` because `Λ♯(θ) = 0`. -/
theorem bFieldCotangentMap_leeForm (S : ThetaATP I M) (B : SmoothForm I M ℝ 2) :
    bFieldCotangentMap S B S.leeForm = S.leeForm := by
  rw [bFieldCotangentMap_apply, S.sharp_leeForm, SmoothForm.interior_zero_field, add_zero]

/-- For `B = 0`, `Φ_0 = id`. -/
@[simp] theorem bFieldCotangentMap_zero (S : ThetaATP I M) :
    bFieldCotangentMap S (0 : SmoothForm I M ℝ 2) = LinearMap.id := by
  ext α x v
  simp only [bFieldCotangentMap_apply, SmoothForm.interior_zero, add_zero, LinearMap.id_apply]

/-- Composition of cotangent gauge maps when the intermediate anchor satisfies
`(Λ₁)♯ ∘ Φ_{B₁} = Λ♯`. -/
theorem bFieldCotangentMap_comp_gauge {S S₁ : ThetaATP I M} (B₁ B₂ : SmoothForm I M ℝ 2)
    (hanchor : ∀ α : SmoothForm I M ℝ 1,
      S₁.isBivector.oneFormField (bFieldCotangentMap S B₁ α) = S.isBivector.oneFormField α) :
    (bFieldCotangentMap S₁ B₂).comp (bFieldCotangentMap S B₁) =
      bFieldCotangentMap S (B₁ + B₂) := by
  ext α : 1
  rw [LinearMap.comp_apply, bFieldCotangentMap_apply, hanchor α, bFieldCotangentMap_apply,
    bFieldCotangentMap_apply, SmoothForm.interior_add]; abel

private def gaugeBivector (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  let Φ_eq := LinearEquiv.ofBijective (bFieldCotangentMap S B) hinv
  { toFun := fun f ↦
      { toFun := fun g ↦ S.isBivector.oneFormPairing
          (Φ_eq.symm (mextDerivₗ I 0 (SmoothForm.ofFunctionLinearMap f)))
          (mextDerivₗ I 0 (SmoothForm.ofFunctionLinearMap g))
        map_add' := fun _ _ ↦ by simp only [map_add]
        map_smul' := fun _ _ ↦ by
          simp only [map_smul, LinearMap.map_smul_of_tower, RingHom.id_apply] }
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
      rw [map_smul, map_smul, LinearMapClass.map_smul_of_tower Φ_eq.symm c,
        LinearMap.map_smul_of_tower, LinearMap.smul_apply] }

private lemma isAlternatingBiderivation_gaugeBivector (S : ThetaATP I M)
    (B : SmoothForm I M ℝ 2) (hinv : Function.Bijective (bFieldCotangentMap S B)) :
    (gaugeBivector S B hinv).IsAlternatingBiderivation := by
  let Φ_eq := LinearEquiv.ofBijective (bFieldCotangentMap S B) hinv
  rw [LinearMap.isAlternatingBiderivation_iff]
  refine ⟨fun f ↦ ?_, fun f g h ↦ ?_⟩
  · let α := mextDerivₗ I 0 (SmoothForm.ofFunction f)
    let ξ := Φ_eq.symm α
    have hα : α = bFieldCotangentMap S B ξ := (Φ_eq.apply_symm_apply α).symm
    simp only [gaugeBivector, LinearMap.coe_mk, AddHom.coe_mk, SmoothForm.ofFunctionLinearMap_apply]
    change S.isBivector.oneFormPairing ξ α = 0
    rw [hα, bFieldCotangentMap_apply, map_add, S.isBivector.oneFormPairing_self, zero_add]
    ext x
    rw [S.isBivector.oneFormPairing_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      SmoothForm.interior_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
      show Matrix.vecCons (S.isBivector.oneFormField ξ x) ![S.isBivector.oneFormField ξ x] =
        fun _ : Fin 2 ↦ S.isBivector.oneFormField ξ x from by ext i; fin_cases i <;> rfl]
    exact (B.1 x).map_eq_zero_of_eq _ rfl (by decide : (0 : Fin 2) ≠ 1)
  · have hleib : mextDerivₗ I 0 (SmoothForm.ofFunction (g * h)) =
        g • mextDerivₗ I 0 (SmoothForm.ofFunction h) +
          h • mextDerivₗ I 0 (SmoothForm.ofFunction g) := by
      simpa only [SmoothForm.extDerivDerivation_apply, smul_eq_mul] using
        SmoothForm.extDerivDerivation.leibniz g h
    simp only [gaugeBivector, LinearMap.coe_mk, AddHom.coe_mk, SmoothForm.ofFunctionLinearMap_apply]
    rw [hleib, map_add, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]; ring

private lemma sharpAt_gaugeBivector (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) (x : M) :
    (isAlternatingBiderivation_gaugeBivector S B hinv).sharpAt x =
      (S.isBivector.sharpAt x).comp
        (LinearMap.oneFormBundleEndo
          (LinearEquiv.ofBijective (bFieldCotangentMap S B) hinv).symm.toLinearMap x) := by
  let hΛ := isAlternatingBiderivation_gaugeBivector S B hinv
  refine (hΛ.eq_sharpAt_of_mvfderiv x _ fun f ↦ ?_).symm
  apply tangentToPointDerivation_injective x; ext (g : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
    Derivation.mvfderiv_vectorField, hΛ.rightDerivation_apply, ContinuousLinearMap.comp_apply,
    ← SmoothForm.degreeOneEquiv_mextDeriv_ofFunction f x,
    LinearMap.oneFormBundleEndo_apply_degreeOneEquiv, ← S.isBivector.oneFormField_apply,
    ← SmoothForm.degreeOneEquiv_mextDeriv_ofFunction g x, ← S.isBivector.oneFormPairing_apply]
  simp only [gaugeBivector, LinearMap.coe_mk, AddHom.coe_mk, SmoothForm.ofFunctionLinearMap_apply,
    LinearEquiv.coe_coe]

private lemma oneFormField_gaugeBivector (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) (α : SmoothForm I M ℝ 1) :
    (isAlternatingBiderivation_gaugeBivector S B hinv).oneFormField α =
      S.isBivector.oneFormField
        ((LinearEquiv.ofBijective (bFieldCotangentMap S B) hinv).symm α) := by
  ext x
  rw [LinearMap.IsAlternatingBiderivation.oneFormField_apply, sharpAt_gaugeBivector,
    ContinuousLinearMap.comp_apply, LinearMap.oneFormBundleEndo_apply_degreeOneEquiv,
    ← S.isBivector.oneFormField_apply, LinearEquiv.coe_coe]

private lemma characteristicDist_gaugeBivector (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) (x : M) :
    (isAlternatingBiderivation_gaugeBivector S B hinv).characteristicDist x =
      S.isBivector.characteristicDist x := by
  let Φ_eq := LinearEquiv.ofBijective (bFieldCotangentMap S B) hinv
  have hbij := (LinearMap.oneFormEndoEquiv_bijective_iff Φ_eq.symm.toLinearMap).mp
    Φ_eq.symm.bijective x
  ext v
  rw [LinearMap.IsAlternatingBiderivation.mem_characteristicDist_iff,
    S.isBivector.mem_characteristicDist_iff]
  refine ⟨fun ⟨ξ, hv⟩ ↦ ⟨_, by rwa [sharpAt_gaugeBivector, ContinuousLinearMap.comp_apply] at hv⟩,
    fun ⟨η, hv⟩ ↦ ?_⟩
  obtain ⟨ξ, hξ⟩ := hbij.surjective η
  exact ⟨ξ, by rw [sharpAt_gaugeBivector, ContinuousLinearMap.comp_apply, hξ, hv]⟩

private lemma bivectorGraph_gaugeBivector (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) :
    bivectorGraph (isAlternatingBiderivation_gaugeBivector S B hinv) =
      Submodule.map (bFieldGauge B) (bivectorGraph S.isBivector) := by
  let Φ_eq := LinearEquiv.ofBijective (bFieldCotangentMap S B) hinv
  ext ⟨X, α⟩; rw [mem_bivectorGraph_iff]
  constructor
  · intro hX
    refine ⟨(S.isBivector.oneFormField (Φ_eq.symm α), Φ_eq.symm α),
      (mem_bivectorGraph_iff S.isBivector _).mpr rfl,
      Prod.ext (by rw [bFieldGauge_fst, ← oneFormField_gaugeBivector S B hinv α, ← hX])
        (by rw [bFieldGauge_snd]; exact Φ_eq.apply_symm_apply α)⟩
  · rintro ⟨e, he, hbe⟩
    change e ∈ bivectorGraph S.isBivector at he; rw [mem_bivectorGraph_iff] at he
    have h1 : e.1 = X := by rw [← bFieldGauge_fst B e, hbe]
    have hξ : Φ_eq.symm α = e.2 := by
      rw [show α = e.2 + B.interior e.1 from by rw [← bFieldGauge_snd B e, hbe], he,
        ← bFieldCotangentMap_apply S B e.2]; exact Φ_eq.symm_apply_apply e.2
    change X = (isAlternatingBiderivation_gaugeBivector S B hinv).oneFormField α
    rw [oneFormField_gaugeBivector, hξ, ← he, h1]

private lemma sharp_leeForm_gaugeBivector (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) :
    (isAlternatingBiderivation_gaugeBivector S B hinv).oneFormField S.leeForm = 0 := by
  let Φ_eq := LinearEquiv.ofBijective (bFieldCotangentMap S B) hinv
  have hlee : Φ_eq.symm S.leeForm = S.leeForm :=
    Φ_eq.injective (by rw [Φ_eq.apply_symm_apply]; exact (bFieldCotangentMap_leeForm S B).symm)
  rw [oneFormField_gaugeBivector, hlee, S.sharp_leeForm]

/-- **Proposition `prop:preserve` (target `θ`-atP structure)**:
the `B`-field gauge-transformed structure `(Λ_B, H - d_θ B, θ)` induced by an invertible
cotangent map `Φ_B = id + B^♭ ∘ Λ♯` (`Dyn_Twister_Theta.tex`, lines 795–830). -/
def gaugeTarget (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) : ThetaATP I M where
  bivector := gaugeBivector S B hinv
  isBivector := isAlternatingBiderivation_gaugeBivector S B hinv
  hasConstantRank := by
    obtain ⟨r, hr⟩ := S.hasConstantRank
    exact ⟨r, fun x ↦ by rw [characteristicDist_gaugeBivector, hr x]⟩
  flux := S.flux - SmoothForm.lichnerowiczDerivₗ S.leeForm 2 B
  leeForm := S.leeForm
  isClosed_leeForm := S.isClosed_leeForm
  sharp_leeForm := sharp_leeForm_gaugeBivector S B hinv
  schouten_eq := by
    let hΛ_B := isAlternatingBiderivation_gaugeBivector S B hinv
    have hH := lichnerowiczDeriv_sub_lichnerowiczDeriv_eq_zero S.isClosed_leeForm
      S.lichnerowicz_flux B
    refine (isThetaDiracSubbundle_bivectorGraph_iff hΛ_B S.isClosed_leeForm hH
      (sharp_leeForm_gaugeBivector S B hinv)).mp
      { isCourant := (isThetaCourantStructure_twistedThetaDorfmanBracket_iff
          S.isClosed_leeForm _).mpr hH
        isIsotropic := isCourantIsotropic_bivectorGraph hΛ_B
        hasMaximalRank := finrank_courantFiberSubspace_bivectorGraph hΛ_B
        closed_under_bracket := fun {e₁' e₂'} he₁' he₂' ↦ by
          rw [bivectorGraph_gaugeBivector] at he₁' he₂' ⊢
          obtain ⟨e₁, he₁, h1⟩ := he₁'; obtain ⟨e₂, he₂, h2⟩ := he₂'
          rw [← h1, ← h2, twistedThetaDorfmanBracket_bFieldGauge_eq]
          exact ⟨_, S.isThetaDiracSubbundle_bivectorGraph.closed_under_bracket he₁ he₂, rfl⟩ }
  lichnerowicz_flux :=
    lichnerowiczDeriv_sub_lichnerowiczDeriv_eq_zero S.isClosed_leeForm S.lichnerowicz_flux B

/-- Flux of `gaugeTarget S B hinv` is `S.flux - d_θ B`. -/
@[simp] theorem gaugeTarget_flux (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) :
    (gaugeTarget S B hinv).flux = S.flux - SmoothForm.lichnerowiczDerivₗ S.leeForm 2 B := by rfl

/-- Lee form of `gaugeTarget S B hinv` equals `S.leeForm`. -/
@[simp] theorem gaugeTarget_leeForm (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) :
    (gaugeTarget S B hinv).leeForm = S.leeForm := by rfl

/-- Defining formula for `(gaugeTarget S B hinv).bivector`. -/
theorem gaugeTarget_bivector_apply (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) (f g : C^∞⟮I, M; ℝ⟯) :
    (gaugeTarget S B hinv).bivector f g =
      S.isBivector.oneFormPairing
        ((LinearEquiv.ofBijective (bFieldCotangentMap S B) hinv).symm
          (mextDerivₗ I 0 (SmoothForm.ofFunction f)))
        (mextDerivₗ I 0 (SmoothForm.ofFunction g)) := by
  simp only [gaugeTarget, gaugeBivector, LinearMap.coe_mk, AddHom.coe_mk,
    SmoothForm.ofFunctionLinearMap_apply]

/-- Sharp map of `gaugeTarget S B hinv` satisfies `(Λ_B)♯ = Λ♯ ∘ Φ_B⁻¹`. -/
theorem gaugeTarget_oneFormField_apply (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) (α : SmoothForm I M ℝ 1) :
    (gaugeTarget S B hinv).isBivector.oneFormField α =
      S.isBivector.oneFormField
        ((LinearEquiv.ofBijective (bFieldCotangentMap S B) hinv).symm α) :=
  oneFormField_gaugeBivector S B hinv α

/-- Anchor compatibility `(Λ_B)♯(Φ_B α) = Λ♯ α` (`Dyn_Twister_Theta.tex`, line 847). -/
theorem gaugeTarget_oneFormField_bFieldCotangentMap (S : ThetaATP I M)
    (B : SmoothForm I M ℝ 2) (hinv : Function.Bijective (bFieldCotangentMap S B))
    (α : SmoothForm I M ℝ 1) :
    (gaugeTarget S B hinv).isBivector.oneFormField (bFieldCotangentMap S B α) =
      S.isBivector.oneFormField α := by
  rw [gaugeTarget_oneFormField_apply]
  exact congrArg S.isBivector.oneFormField
    ((LinearEquiv.ofBijective (bFieldCotangentMap S B) hinv).symm_apply_apply α)

/-- **Proposition `prop:preserve` (gauge morphism)**:
an invertible `Φ_B = id + B^♭ ∘ Λ♯` induces a morphism `S ⟶ gaugeTarget S B hinv` in `𝒯(M)`
(`Dyn_Twister_Theta.tex`, lines 795–849). -/
def gaugeIso (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) : S ⟶ gaugeTarget S B hinv where
  toLinearEquiv := LinearEquiv.ofBijective (bFieldCotangentMap S B) hinv
  anchor_comp α := gaugeTarget_oneFormField_bFieldCotangentMap S B hinv α
  map_bracket α β := by
    have hg := congrArg (bFieldGauge B) (S.twistedThetaDorfmanBracket_bivectorGraph α β)
    rw [← twistedThetaDorfmanBracket_bFieldGauge_eq S.leeForm S.flux B] at hg
    have hpair (γ : SmoothForm I M ℝ 1) :
        bFieldGauge B (S.isBivector.oneFormField γ, γ) =
          ((gaugeTarget S B hinv).isBivector.oneFormField (bFieldCotangentMap S B γ),
            bFieldCotangentMap S B γ) :=
      Prod.ext (by rw [bFieldGauge_fst, gaugeTarget_oneFormField_bFieldCotangentMap])
        (by rw [bFieldGauge_snd, bFieldCotangentMap_apply])
    rw [hpair α, hpair β, hpair (S.twistedKoszulBracket α β), ← gaugeTarget_flux S B hinv,
      ← gaugeTarget_leeForm S B hinv,
      (gaugeTarget S B hinv).twistedThetaDorfmanBracket_bivectorGraph] at hg
    exact (congrArg Prod.snd hg).symm

/-- Applying `gaugeIso S B hinv` to `α` evaluates `bFieldCotangentMap S B α`. -/
@[simp] theorem gaugeIso_apply (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) (α : SmoothForm I M ℝ 1) :
    gaugeIso S B hinv α = bFieldCotangentMap S B α := by rfl

/-- Underlying `LinearEquiv` of `gaugeIso S B hinv`. -/
theorem gaugeIso_toLinearEquiv (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) :
    (gaugeIso S B hinv).toLinearEquiv =
      LinearEquiv.ofBijective (bFieldCotangentMap S B) hinv := by rfl

/-- Every gauge morphism `gaugeIso S B hinv` lies in `𝒯_fix` (`Dyn_Twister_Theta.tex`,
line 802). -/
theorem gaugeIso_mem_tfixSubgroupoid (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) :
    gaugeIso S B hinv ∈ (tfixSubgroupoid (I := I) (M := M)).arrows S (gaugeTarget S B hinv) :=
  (mem_tfixSubgroupoid_iff_leeForm (gaugeIso S B hinv)).mpr rfl

end GaugeTransformations

/-! ### Composition law and the gauge subgroupoid `Gau(M)` -/

section GauSubgroupoid

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- Composing two composable gauge maps yields a bijective `bFieldCotangentMap S (B₁ + B₂)`. -/
theorem bijective_bFieldCotangentMap_add (S : ThetaATP I M) (B₁ B₂ : SmoothForm I M ℝ 2)
    (h₁ : Function.Bijective (bFieldCotangentMap S B₁))
    (h₂ : Function.Bijective (bFieldCotangentMap (gaugeTarget S B₁ h₁) B₂)) :
    Function.Bijective (bFieldCotangentMap S (B₁ + B₂)) := by
  rw [show ⇑(bFieldCotangentMap S (B₁ + B₂)) =
      ⇑((bFieldCotangentMap (gaugeTarget S B₁ h₁) B₂).comp (bFieldCotangentMap S B₁)) from by
    rw [bFieldCotangentMap_comp_gauge B₁ B₂ (gaugeTarget_oneFormField_bFieldCotangentMap S B₁ h₁)]]
  exact h₂.comp h₁

/-- **Proposition `prop:gauge` (action on `Ω¹(M)`)**:
`Φ_{B₂, Λ₁} ∘ Φ_{B₁} = Φ_{B₁ + B₂}` (`Dyn_Twister_Theta.tex`, lines 854–863). -/
theorem gaugeIso_comp_apply (S : ThetaATP I M) (B₁ B₂ : SmoothForm I M ℝ 2)
    (h₁ : Function.Bijective (bFieldCotangentMap S B₁))
    (h₂ : Function.Bijective (bFieldCotangentMap (gaugeTarget S B₁ h₁) B₂))
    (α : SmoothForm I M ℝ 1) :
    (gaugeIso S B₁ h₁ ≫ gaugeIso (gaugeTarget S B₁ h₁) B₂ h₂) α =
      bFieldCotangentMap S (B₁ + B₂) α := by
  rw [ThetaATPIso.comp_apply, gaugeIso_apply, gaugeIso_apply]
  exact LinearMap.congr_fun
    (bFieldCotangentMap_comp_gauge B₁ B₂ (gaugeTarget_oneFormField_bFieldCotangentMap S B₁ h₁)) α

/-- **Proposition `prop:gauge` (target identification)**:
successive gauge deformations by `B₁` and `B₂` agree with the single gauge deformation by
`B₁ + B₂`, with `H₂ = H - d_θ(B₁ + B₂)` (`Dyn_Twister_Theta.tex`, lines 864–875). -/
theorem gaugeTarget_gaugeTarget_eq (S : ThetaATP I M) (B₁ B₂ : SmoothForm I M ℝ 2)
    (h₁ : Function.Bijective (bFieldCotangentMap S B₁))
    (h₂ : Function.Bijective (bFieldCotangentMap (gaugeTarget S B₁ h₁) B₂))
    (h₁₂ : Function.Bijective (bFieldCotangentMap S (B₁ + B₂))) :
    gaugeTarget (gaugeTarget S B₁ h₁) B₂ h₂ = gaugeTarget S (B₁ + B₂) h₁₂ := by
  let S₁ := gaugeTarget S B₁ h₁
  let Φ₁ := LinearEquiv.ofBijective (bFieldCotangentMap S B₁) h₁
  let Φ₂ := LinearEquiv.ofBijective (bFieldCotangentMap S₁ B₂) h₂
  let Φ₁₂ := LinearEquiv.ofBijective (bFieldCotangentMap S (B₁ + B₂)) h₁₂
  refine ThetaATP.ext ?_ (by rw [gaugeTarget_flux, gaugeTarget_flux, gaugeTarget_leeForm,
    gaugeTarget_flux, map_add, sub_sub]) rfl
  ext f g x; rw [gaugeTarget_bivector_apply, gaugeTarget_bivector_apply]
  let df := mextDerivₗ I 0 (SmoothForm.ofFunction f)
  have hsymm : Φ₁.symm (Φ₂.symm df) = Φ₁₂.symm df := by
    apply h₁₂.injective
    change bFieldCotangentMap S (B₁ + B₂) (Φ₁.symm (Φ₂.symm df)) = Φ₁₂ (Φ₁₂.symm df)
    rw [← gaugeIso_comp_apply S B₁ B₂ h₁ h₂, ThetaATPIso.comp_apply, gaugeIso_apply, gaugeIso_apply]
    change Φ₂ (Φ₁ (Φ₁.symm (Φ₂.symm df))) = Φ₁₂ (Φ₁₂.symm df)
    simp only [LinearEquiv.apply_symm_apply]
  change S₁.isBivector.oneFormPairing (Φ₂.symm df) _ x =
    S.isBivector.oneFormPairing (Φ₁₂.symm df) _ x
  rw [S₁.isBivector.oneFormPairing_apply, S.isBivector.oneFormPairing_apply,
    gaugeTarget_oneFormField_apply, hsymm]

/-- **Proposition `prop:gauge` (morphism composition law)**:
`gaugeIso S B₁ h₁ ≫ gaugeIso (gaugeTarget S B₁ h₁) B₂ h₂ = gaugeIso S (B₁ + B₂) h₁₂ ≫ eqToHom ...`.
-/
theorem gaugeIso_comp_eq (S : ThetaATP I M) (B₁ B₂ : SmoothForm I M ℝ 2)
    (h₁ : Function.Bijective (bFieldCotangentMap S B₁))
    (h₂ : Function.Bijective (bFieldCotangentMap (gaugeTarget S B₁ h₁) B₂))
    (h₁₂ : Function.Bijective (bFieldCotangentMap S (B₁ + B₂))) :
    gaugeIso S B₁ h₁ ≫ gaugeIso (gaugeTarget S B₁ h₁) B₂ h₂ =
      gaugeIso S (B₁ + B₂) h₁₂ ≫
        eqToHom (gaugeTarget_gaugeTarget_eq S B₁ B₂ h₁ h₂ h₁₂).symm :=
  ThetaATPIso.ext fun _ ↦ by
    rw [gaugeIso_comp_apply, ThetaATPIso.comp_apply, gaugeIso_apply, ThetaATPIso.eqToHom_apply]

/-- For `B = 0`, `bFieldCotangentMap S 0` is bijective. -/
theorem bijective_bFieldCotangentMap_zero (S : ThetaATP I M) :
    Function.Bijective (bFieldCotangentMap S (0 : SmoothForm I M ℝ 2)) := by
  rw [bFieldCotangentMap_zero]; exact Function.bijective_id

/-- For `B = 0`, `gaugeTarget S 0 h₀ = S`. -/
theorem gaugeTarget_zero_eq (S : ThetaATP I M)
    (h₀ : Function.Bijective (bFieldCotangentMap S (0 : SmoothForm I M ℝ 2))) :
    gaugeTarget S (0 : SmoothForm I M ℝ 2) h₀ = S := by
  let Φ₀ := LinearEquiv.ofBijective (bFieldCotangentMap S (0 : SmoothForm I M ℝ 2)) h₀
  refine ThetaATP.ext ?_ (by rw [gaugeTarget_flux, map_zero, sub_zero]) rfl
  ext f g x; rw [gaugeTarget_bivector_apply]
  have hsymm : Φ₀.symm (mextDerivₗ I 0 (SmoothForm.ofFunction f)) =
      mextDerivₗ I 0 (SmoothForm.ofFunction f) := by
    apply h₀.injective
    have happ := Φ₀.apply_symm_apply (mextDerivₗ I 0 (SmoothForm.ofFunction f))
    change bFieldCotangentMap S 0 (Φ₀.symm _) = _ at happ
    rw [happ, bFieldCotangentMap_zero, LinearMap.id_apply]
  change (S.isBivector.oneFormPairing (Φ₀.symm _) _) x = _
  rw [hsymm, S.isBivector.oneFormPairing_mextDeriv_ofFunction]

/-- On `gaugeTarget S B hinv`, `bFieldCotangentMap _ (-B)` equals the inverse of `Φ_B`. -/
theorem bFieldCotangentMap_neg_apply (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) (α : SmoothForm I M ℝ 1) :
    bFieldCotangentMap (gaugeTarget S B hinv) (-B) α =
      (LinearEquiv.ofBijective (bFieldCotangentMap S B) hinv).symm α := by
  let Φ_eq := LinearEquiv.ofBijective (bFieldCotangentMap S B) hinv
  have hcomp := bFieldCotangentMap_comp_gauge B (-B)
    (gaugeTarget_oneFormField_bFieldCotangentMap S B hinv)
  rw [add_neg_cancel, bFieldCotangentMap_zero] at hcomp
  have h := LinearMap.congr_fun hcomp (Φ_eq.symm α)
  rw [LinearMap.comp_apply, LinearMap.id_apply,
    show bFieldCotangentMap S B (Φ_eq.symm α) = α from Φ_eq.apply_symm_apply α] at h
  exact h

/-- For an invertible gauge map `Φ_B`, the inverse gauge map `Φ_{-B, Λ_B}` on `gaugeTarget S B hinv`
is also bijective (`Dyn_Twister_Theta.tex`, lines 877–881). -/
theorem bijective_bFieldCotangentMap_neg (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) :
    Function.Bijective (bFieldCotangentMap (gaugeTarget S B hinv) (-B)) := by
  rw [show ⇑(bFieldCotangentMap (gaugeTarget S B hinv) (-B)) =
      ⇑(LinearEquiv.ofBijective (bFieldCotangentMap S B) hinv).symm from
    funext (bFieldCotangentMap_neg_apply S B hinv)]
  exact (LinearEquiv.ofBijective (bFieldCotangentMap S B) hinv).symm.bijective

/-- Predicate expressing that a morphism `Φ : S ⟶ S'` in `𝒯(M)` is a `B`-field gauge
transformation (`Dyn_Twister_Theta.tex`, lines 884–888). -/
def IsGaugeIso {S S' : ThetaATP I M} (Φ : S ⟶ S') : Prop :=
  ∃ (B : SmoothForm I M ℝ 2) (hinv : Function.Bijective (bFieldCotangentMap S B))
    (htgt : gaugeTarget S B hinv = S'), Φ = gaugeIso S B hinv ≫ eqToHom htgt

/-- Definitional unfolding of `IsGaugeIso`. -/
theorem isGaugeIso_iff {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    IsGaugeIso Φ ↔
      ∃ (B : SmoothForm I M ℝ 2) (hinv : Function.Bijective (bFieldCotangentMap S B))
        (htgt : gaugeTarget S B hinv = S'), Φ = gaugeIso S B hinv ≫ eqToHom htgt := Iff.rfl

/-- **Remark (lines 877–889)**: the subgroupoid `Gau(M) ≤ 𝒯_fix ≤ 𝒯(M)` of `B`-field gauge
transformations. -/
def gauSubgroupoid : Subgroupoid (ThetaATP I M) where
  arrows S S' := { Φ : S ⟶ S' | IsGaugeIso Φ }
  inv := by
    rintro S S' Φ ⟨B, hinv, rfl, rfl⟩
    have hinv' := bijective_bFieldCotangentMap_neg S B hinv
    have h₀ := bijective_bFieldCotangentMap_zero S
    have h12 : Function.Bijective (bFieldCotangentMap S (B + -B)) := by
      simpa only [add_neg_cancel] using h₀
    have htgt' : gaugeTarget (gaugeTarget S B hinv) (-B) hinv' = S := by
      calc gaugeTarget (gaugeTarget S B hinv) (-B) hinv' = gaugeTarget S (B + -B) h12 :=
            gaugeTarget_gaugeTarget_eq S B (-B) hinv hinv' h12
        _ = gaugeTarget S 0 h₀ := by simp only [add_neg_cancel]
        _ = S := gaugeTarget_zero_eq S h₀
    refine ⟨-B, hinv', htgt', ?_⟩
    simp only [eqToHom_refl, Category.comp_id]
    refine ThetaATPIso.ext fun α ↦ ?_
    rw [ThetaATPIso.groupoid_inv_apply, ThetaATPIso.comp_apply, gaugeIso_apply,
      ThetaATPIso.eqToHom_apply, gaugeIso_toLinearEquiv, bFieldCotangentMap_neg_apply]
  mul := by
    rintro S₁ S₂ S₃ p ⟨B₁, h₁, rfl, rfl⟩ q ⟨B₂, h₂, rfl, rfl⟩
    have h₁₂ := bijective_bFieldCotangentMap_add S₁ B₁ B₂ h₁ h₂
    refine ⟨B₁ + B₂, h₁₂, (gaugeTarget_gaugeTarget_eq S₁ B₁ B₂ h₁ h₂ h₁₂).symm, ?_⟩
    simp only [eqToHom_refl, Category.comp_id]; exact gaugeIso_comp_eq S₁ B₁ B₂ h₁ h₂ h₁₂

/-- Membership characterization for `gauSubgroupoid`. -/
@[simp] theorem mem_gauSubgroupoid_iff {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    Φ ∈ (gauSubgroupoid (I := I) (M := M)).arrows S S' ↔ IsGaugeIso Φ := Iff.rfl

/-- Every `gaugeIso S B hinv` belongs to `gauSubgroupoid`. -/
theorem gaugeIso_mem_gauSubgroupoid (S : ThetaATP I M) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (bFieldCotangentMap S B)) :
    gaugeIso S B hinv ∈ (gauSubgroupoid (I := I) (M := M)).arrows S (gaugeTarget S B hinv) :=
  ⟨B, hinv, rfl, (Category.comp_id _).symm⟩

/-- Every identity morphism belongs to `gauSubgroupoid`. -/
theorem id_mem_gauSubgroupoid (S : ThetaATP I M) :
    𝟙 S ∈ (gauSubgroupoid (I := I) (M := M)).arrows S S := by
  have h₀ := bijective_bFieldCotangentMap_zero S
  refine ⟨0, h₀, gaugeTarget_zero_eq S h₀, ThetaATPIso.ext fun _ ↦ ?_⟩
  rw [ThetaATPIso.id_apply, ThetaATPIso.comp_apply, gaugeIso_apply, ThetaATPIso.eqToHom_apply,
    bFieldCotangentMap_zero, LinearMap.id_apply]

/-- `Gau(M) ≤ 𝒯_fix` (`Dyn_Twister_Theta.tex`, line 888). -/
theorem gauSubgroupoid_le_tfixSubgroupoid :
    (gauSubgroupoid (I := I) (M := M)) ≤ tfixSubgroupoid := by
  rw [Subgroupoid.le_iff]; rintro S S' Φ ⟨B, hinv, rfl, rfl⟩
  rw [mem_tfixSubgroupoid_iff_leeForm]; rfl

end GauSubgroupoid

/-! ### Factorization theorem `thm:classification` and nondegenerate corollary -/

section ClassificationAndNondegenerate

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
private lemma exists_oneForm_eval_at (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    ∃ α : SmoothForm I M ℝ 1, SmoothForm.degreeOneEquiv α x = ξ := by
  obtain ⟨s, hs⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) ∞ x ξ
  rw [ContMDiffSection.evalLinearMap_apply] at hs
  exact ⟨SmoothForm.degreeOneEquiv.symm s, by rw [LinearEquiv.apply_symm_apply, hs]⟩

omit [BoundarylessManifold I M] in
private lemma sharpAt_eq_zero_of_forall_eval_zero {x : M} (v : TangentSpace I x)
    (hv : ∀ γ : SmoothForm I M ℝ 1, SmoothForm.degreeOneEquiv γ x v = 0) : v = 0 := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  apply b.repr.injective; ext i; rw [map_zero, Finsupp.zero_apply]
  obtain ⟨γ, hγ⟩ := exists_oneForm_eval_at x (b.coord i).toContinuousLinearMap
  have hz := hv γ; rwa [hγ] at hz

/-- **Theorem `thm:classification`** (`Dyn_Twister_Theta.tex`, lines 893–958):
every morphism `Φ : S ⟶ S'` in `𝒯_fix` factors as `Φ = Ψ ∘ Φ_B`, where `Φ_B ∈ Gau(M)` and `Ψ` is
a `C^∞(M)`-linear isomorphism of `Ω¹(M)` acting as the identity modulo `ker Λ♯`. -/
theorem tfix_classification [SigmaCompactSpace M] {S S' : ThetaATP I M}
    (Φ : S ⟶ S') (hΦ : Φ ∈ (tfixSubgroupoid (I := I) (M := M)).arrows S S') :
    ∃ (B : SmoothForm I M ℝ 2) (hinv : Function.Bijective (bFieldCotangentMap S B))
      (Ψ : SmoothForm I M ℝ 1 ≃ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1),
      (∀ α : SmoothForm I M ℝ 1, Ψ α - α ∈ S.characteristicKernel) ∧
      (∀ α : SmoothForm I M ℝ 1, Φ α = Ψ (gaugeIso S B hinv α)) ∧
      Φ.toLinearEquiv.toLinearMap = Ψ.toLinearMap.comp (bFieldCotangentMap S B) ∧
      gaugeIso S B hinv ∈ (gauSubgroupoid (I := I) (M := M)).arrows S (gaugeTarget S B hinv) ∧
      Groupoid.inv (gaugeIso S B hinv) ≫ Φ ∈
        (tfixSubgroupoid (I := I) (M := M)).arrows (gaugeTarget S B hinv) S' := by
  let T : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯]
      SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ :=
    { toFun := fun α ↦
        { toFun := fun β ↦
            S'.isBivector.oneFormPairing (Φ β) (Φ α) - S.isBivector.oneFormPairing β α
          map_add' := fun _ _ ↦ by
            ext x; simp only [Φ.map_add, map_add, LinearMap.add_apply, ContMDiffMap.coe_add,
              ContMDiffMap.coe_sub, Pi.add_apply, Pi.sub_apply]; ring
          map_smul' := fun _ _ ↦ by
            ext x; simp only [Φ.map_smul_fun, map_smul, LinearMap.smul_apply, smul_eq_mul,
              RingHom.id_apply, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.sub_apply,
              Pi.mul_apply]; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        ext x; simp only [Φ.map_add, map_add, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.add_apply,
          Pi.sub_apply]; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        ext x; simp only [Φ.map_smul_fun, map_smul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, ContMDiffMap.coe_sub,
          ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply]; ring }
  have hT_self (α : SmoothForm I M ℝ 1) : T α α = 0 := by
    change S'.isBivector.oneFormPairing (Φ α) (Φ α) - S.isBivector.oneFormPairing α α = 0
    rw [S'.isBivector.oneFormPairing_self, S.isBivector.oneFormPairing_self, sub_zero]
  have hT_ker (α β : SmoothForm I M ℝ 1) (x : M) (hα : S.isBivector.oneFormField α x = 0) :
      T α β x = 0 := by
    change (S'.isBivector.oneFormPairing (Φ β) (Φ α) - S.isBivector.oneFormPairing β α) x = 0
    rw [ContMDiffMap.coe_sub, Pi.sub_apply, S'.isBivector.oneFormPairing_skew (Φ β) (Φ α),
      S.isBivector.oneFormPairing_skew β α, ContMDiffMap.coe_neg, ContMDiffMap.coe_neg,
      Pi.neg_apply, Pi.neg_apply, S'.isBivector.oneFormPairing_apply,
      S.isBivector.oneFormPairing_apply, Φ.oneFormField_apply, hα]
    simp only [map_zero, neg_zero, sub_self]
  obtain ⟨B, hB⟩ :=
    S.isBivector.exists_smoothTwoForm_eq_of_constantRank S.hasConstantRank T hT_self hT_ker
  have hdiff_ker (α : SmoothForm I M ℝ 1) :
      bFieldCotangentMap S B α - Φ α ∈ S.characteristicKernel := by
    rw [S.characteristicKernel_eq_annihilator]
    intro X hX; obtain ⟨β, rfl⟩ := (S.mem_characteristicImage_iff X).mp hX; ext x
    rw [SmoothForm.evalVectorField_apply, map_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
      sub_apply, bFieldCotangentMap_apply, map_add, ContMDiffSection.coe_add, Pi.add_apply,
      add_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
      SmoothForm.interior_apply,
      show Matrix.vecCons (S.isBivector.oneFormField α x) ![S.isBivector.oneFormField β x] =
        ![S.isBivector.oneFormField α x, S.isBivector.oneFormField β x] from
          by ext i; fin_cases i <;> rfl,
      hB α β x]
    change α.1 x ![S.isBivector.oneFormField β x] +
        (S'.isBivector.oneFormPairing (Φ β) (Φ α) x - S.isBivector.oneFormPairing β α x) -
        (Φ α).1 x ![S.isBivector.oneFormField β x] = 0
    rw [S'.isBivector.oneFormPairing_apply, S.isBivector.oneFormPairing_apply,
      Φ.oneFormField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      SmoothForm.degreeOneEquiv_apply_apply_vec]; ring
  have hinv : Function.Bijective (bFieldCotangentMap S B) := by
    rw [LinearMap.oneFormEndoEquiv_bijective_iff_forall_injective]
    intro x ξ₁ ξ₂ hξ
    suffices hker : ∀ ξ : TangentSpace I x →L[ℝ] ℝ,
        LinearMap.oneFormBundleEndo (bFieldCotangentMap S B) x ξ = 0 → ξ = 0 from
      sub_eq_zero.mp (hker (ξ₁ - ξ₂) (by rw [map_sub, hξ, sub_self]))
    intro ξ hξ0; obtain ⟨α, hαx⟩ := exists_oneForm_eval_at x ξ
    have hΦBx : SmoothForm.degreeOneEquiv (bFieldCotangentMap S B α) x = 0 := by
      rw [← LinearMap.oneFormBundleEndo_apply_degreeOneEquiv, hαx, hξ0]
    have hS_ΦBx : S.isBivector.oneFormField (bFieldCotangentMap S B α) x = 0 := by
      rw [S.isBivector.oneFormField_apply, hΦBx, map_zero]
    have hdiff_x : S.isBivector.oneFormField (Φ α) x = 0 := by
      have hk := congrArg (· x) ((S.mem_characteristicKernel_iff _).mp (hdiff_ker α))
      rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, hS_ΦBx, zero_sub,
        ContMDiffSection.coe_zero, Pi.zero_apply, neg_eq_zero] at hk; exact hk
    have hS'_Φα : S'.isBivector.oneFormField (Φ α) x = 0 := by
      apply sharpAt_eq_zero_of_forall_eval_zero; intro γ
      let β := (Groupoid.inv Φ) γ; rw [← Φ.apply_groupoid_inv γ]
      change SmoothForm.degreeOneEquiv (Φ β) x (S'.isBivector.oneFormField (Φ α) x) = 0
      rw [← S'.isBivector.oneFormPairing_apply, S'.isBivector.oneFormPairing_skew (Φ α) (Φ β),
        ContMDiffMap.coe_neg, Pi.neg_apply, S'.isBivector.oneFormPairing_apply,
        Φ.oneFormField_apply, ← S.isBivector.oneFormPairing_apply,
        S.isBivector.oneFormPairing_skew β (Φ α), ContMDiffMap.coe_neg, Pi.neg_apply, neg_neg,
        S.isBivector.oneFormPairing_apply, hdiff_x, map_zero]
    have hSα : S.isBivector.oneFormField α x = 0 := by rw [← Φ.oneFormField_apply α, hS'_Φα]
    have hBint : SmoothForm.degreeOneEquiv (B.interior (S.isBivector.oneFormField α)) x = 0 := by
      ext v
      rw [SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.interior_apply, hSα,
        show Matrix.vecCons (0 : TangentSpace I x) ![v] =
          Function.update (fun _ : Fin 2 ↦ v) 0 0 from by ext i; fin_cases i <;> rfl]
      exact (B.1 x).map_update_zero (fun _ ↦ v) 0
    rw [bFieldCotangentMap_apply, map_add, ContMDiffSection.coe_add, Pi.add_apply, hαx, hBint,
      add_zero] at hΦBx; exact hΦBx
  let Ψ : SmoothForm I M ℝ 1 ≃ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 :=
    (gaugeIso S B hinv).toLinearEquiv.symm.trans Φ.toLinearEquiv
  have hcomp (α : SmoothForm I M ℝ 1) : Φ α = Ψ (gaugeIso S B hinv α) := by
    simp only [Ψ, LinearEquiv.trans_apply, ThetaATPIso.toLinearEquiv_apply]
    exact (congrArg Φ ((gaugeIso S B hinv).toLinearEquiv.symm_apply_apply α)).symm
  refine ⟨B, hinv, Ψ, fun α ↦ ?_, hcomp, LinearMap.ext hcomp,
    gaugeIso_mem_gauSubgroupoid S B hinv,
    (mem_tfixSubgroupoid_iff_leeForm _).mpr ((mem_tfixSubgroupoid_iff_leeForm Φ).mp hΦ)⟩
  let β := (gaugeIso S B hinv).toLinearEquiv.symm α
  have hα : bFieldCotangentMap S B β = α := (gaugeIso S B hinv).toLinearEquiv.apply_symm_apply α
  change Φ β - α ∈ S.characteristicKernel
  rw [← hα]; simpa only [neg_sub] using Submodule.neg_mem S.characteristicKernel (hdiff_ker β)

private lemma oneFormField_surjective_of_ker_eq_bot (S : ThetaATP I M)
    (hnondeg : LinearMap.ker S.isBivector.oneFormField = ⊥) :
    Function.Surjective S.isBivector.oneFormField := by
  have hbij := S.forall_sharpAt_bijective_of_ker_eq_bot hnondeg
  have hinv_ex (x : M) : ∃ e : (TangentSpace I x →L[ℝ] ℝ) ≃L[ℝ] TangentSpace I x,
      (e : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x) = S.isBivector.sharpAt x := by
    let := VectorBundle.finiteDimensional ℝ (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
    let : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
    let := FiberBundle.t2Space (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
    exact ⟨(LinearEquiv.ofBijective (S.isBivector.sharpAt x).toLinearMap
      (hbij x)).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩
  choose e he using hinv_ex
  have he_sec (x : M) : (e x : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x) =
      S.isBivector.sharpSection x := by ext ξ; rw [he x, S.isBivector.sharpSection_apply]
  let Ainv : Cₛ^∞⟮I; E →L[ℝ] (E →L[ℝ] ℝ),
      fun x : M ↦ TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)⟯ :=
    ⟨fun x ↦ (S.isBivector.sharpSection x).inverse,
      S.isBivector.sharpSection.contMDiff.clm_bundle_inverse fun x ↦ ⟨e x, he_sec x⟩⟩
  intro X; refine ⟨SmoothForm.degreeOneEquiv.symm
    ⟨fun x ↦ Ainv x (X x), Ainv.contMDiff.clm_bundle_apply X.contMDiff⟩, ?_⟩
  ext x; rw [S.isBivector.oneFormField_apply]
  change S.isBivector.sharpAt x (SmoothForm.degreeOneEquiv (SmoothForm.degreeOneEquiv.symm _) x) = _
  rw [LinearEquiv.apply_symm_apply]
  change S.isBivector.sharpAt x ((S.isBivector.sharpSection x).inverse (X x)) = X x
  rw [← S.isBivector.sharpSection_apply, ← he_sec x, ContinuousLinearMap.inverse_equiv]
  exact (e x).right_inv (X x)

private lemma oneFormKoszulBracket_eq_of_bivector_eq
    {Λ₁ Λ₂ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hΛ₁ : Λ₁.IsAlternatingBiderivation) (hΛ₂ : Λ₂.IsAlternatingBiderivation)
    (heq : Λ₁ = Λ₂) (α β : SmoothForm I M ℝ 1) :
    hΛ₁.oneFormKoszulBracket α β = hΛ₂.oneFormKoszulBracket α β := by subst heq; rfl

private lemma oneFormPairing_eq_of_bivector_eq
    {Λ₁ Λ₂ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hΛ₁ : Λ₁.IsAlternatingBiderivation) (hΛ₂ : Λ₂.IsAlternatingBiderivation)
    (heq : Λ₁ = Λ₂) (α β : SmoothForm I M ℝ 1) :
    hΛ₁.oneFormPairing α β = hΛ₂.oneFormPairing α β := by subst heq; rfl

/-- **Corollary (`Dyn_Twister_Theta.tex`, lines 960–969)**:
every morphism `Φ ∈ 𝒯_fix` with nondegenerate source bivector `ker Λ♯ = ⊥` is a `B`-field
gauge transformation in `Gau(M)`. -/
theorem mem_gauSubgroupoid_of_ker_eq_bot [SigmaCompactSpace M] {S S' : ThetaATP I M}
    (hnondeg : LinearMap.ker S.isBivector.oneFormField = ⊥)
    {Φ : S ⟶ S'} (hΦ : Φ ∈ (tfixSubgroupoid (I := I) (M := M)).arrows S S') :
    Φ ∈ (gauSubgroupoid (I := I) (M := M)).arrows S S' := by
  obtain ⟨B, hinv, Ψ, hker, hΦ_apply, -, -, -⟩ := tfix_classification Φ hΦ
  have hΨ_id (α : SmoothForm I M ℝ 1) : Ψ α = α := by
    have hmem : Ψ α - α ∈ LinearMap.ker S.isBivector.oneFormField := by
      rw [LinearMap.mem_ker, ← S.mem_characteristicKernel_iff]; exact hker α
    rwa [hnondeg, Submodule.mem_bot, sub_eq_zero] at hmem
  have hΦ_eq (α : SmoothForm I M ℝ 1) : Φ α = gaugeIso S B hinv α := by rw [hΦ_apply α, hΨ_id]
  let S_B := gaugeTarget S B hinv
  have hlee : S_B.leeForm = S'.leeForm := ((mem_tfixSubgroupoid_iff_leeForm Φ).mp hΦ).symm
  have hsharp (α : SmoothForm I M ℝ 1) :
      S_B.isBivector.oneFormField α = S'.isBivector.oneFormField α := by
    let ξ := (gaugeIso S B hinv).toLinearEquiv.symm α
    have h1 : gaugeIso S B hinv ξ = α := (gaugeIso S B hinv).toLinearEquiv.apply_symm_apply α
    have h2 : Φ ξ = α := (hΦ_eq ξ).trans h1
    conv_lhs => rw [← h1, (gaugeIso S B hinv).oneFormField_apply]
    conv_rhs => rw [← h2, Φ.oneFormField_apply]
  have hbiv : S_B.bivector = S'.bivector := by
    ext f g x
    rw [← S_B.isBivector.oneFormPairing_mextDeriv_ofFunction,
      ← S'.isBivector.oneFormPairing_mextDeriv_ofFunction,
      S_B.isBivector.oneFormPairing_apply, S'.isBivector.oneFormPairing_apply, hsharp]
  have hsurj := oneFormField_surjective_of_ker_eq_bot S hnondeg
  have hflux : S_B.flux = S'.flux := by
    apply eq_of_sub_eq_zero
    apply smoothForm_eq_zero_of_forall_interior_eq_zero; intro X
    apply smoothForm_eq_zero_of_forall_interior_eq_zero; intro Y
    obtain ⟨ξ, hX⟩ := hsurj X; obtain ⟨η, hY⟩ := hsurj Y
    have hbr : S_B.twistedKoszulBracket (Φ ξ) (Φ η) = S'.twistedKoszulBracket (Φ ξ) (Φ η) := by
      conv_lhs => rw [hΦ_eq ξ, hΦ_eq η, ← (gaugeIso S B hinv).twistedKoszulBracket_apply,
        ← hΦ_eq (S.twistedKoszulBracket ξ η), Φ.twistedKoszulBracket_apply]
    rw [S_B.twistedKoszulBracket_apply, S'.twistedKoszulBracket_apply,
      oneFormKoszulBracket_eq_of_bivector_eq S_B.isBivector S'.isBivector hbiv,
      oneFormPairing_eq_of_bivector_eq S_B.isBivector S'.isBivector hbiv, hlee,
      add_left_inj, add_right_inj] at hbr
    rw [show S_B.isBivector.oneFormField (Φ ξ) = X by
        rw [hΦ_eq ξ, (gaugeIso S B hinv).oneFormField_apply, hX],
      show S_B.isBivector.oneFormField (Φ η) = Y by
        rw [hΦ_eq η, (gaugeIso S B hinv).oneFormField_apply, hY],
      Φ.oneFormField_apply, hX, Φ.oneFormField_apply, hY] at hbr
    rw [SmoothForm.interior_sub, SmoothForm.interior_sub, hbr, sub_self]
  refine ⟨B, hinv, ThetaATP.ext hbiv hflux hlee, ThetaATPIso.ext fun α ↦ ?_⟩
  rw [ThetaATPIso.comp_apply, ThetaATPIso.eqToHom_apply]; exact hΦ_eq α

end ClassificationAndNondegenerate

end Papers.arxiv_2608_09306
