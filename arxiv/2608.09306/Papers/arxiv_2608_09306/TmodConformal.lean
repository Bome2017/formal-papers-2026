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

public import Papers.arxiv_2608_09306.ConformalCasimir
public import Papers.arxiv_2608_09306.TfixGauge

import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Conformal Gauge Morphisms, Exact Shift Fiber Structure, and No-Go for `𝒯_cg`

This module formalizes the second half of Section 5 of `arXiv:2608.09306` (*Factorization of
Isomorphisms of `(H, θ)`-twisted Lie algebroids*, `Dyn_Twister_Theta.tex`, lines 1085–1237):

1. **Conformal gauge morphisms `Θ_{f, B}`** (`prop:conformal-gauge`, lines 1085–1106):
   `conformalGaugeMap`, `conformalGaugeMap_eq_comp`,
   `bijective_bFieldCotangentMap_conformalDeform_iff`, and `conformalGaugeIso`.
2. **Annihilator `Ann(D)` and equivalence criterion** (`lem:B-equiv`, lines 1108–1125):
   `annihilatorTwoForms`, `mem_annihilatorTwoForms_iff`, and `conformalGaugeMap_eq_iff`.
3. **Structure of exact shift fibers `ℱ_X(df)` and nondegenerate case** (`thm:structure-fibre`
   and `cor:nondeg`, lines 1127–1181): `structure_shiftFiber_exact`, the sharp quotient and
   fiber-equality characterizations `conformalGaugeMap_quotient_injOn` and
   `conformalGaugeIso_shiftFiber_eq_iff`, and `nondegenerate_shiftFiber_equiv`.
4. **Conformal-gauge subgroupoid `𝒯_cg` and no-go theorem** (`def:Tcg` and `prop:nogo`,
   lines 1191–1236): `cgGenerators`, `tcgSubgroupoid`, `delta_mem_exactForms_of_mem_tcgSubgroupoid`,
   and `tcgSubgroupoid_disjoint_shiftFiber_of_cohomology_ne_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_09306

open Bundle CategoryTheory Filter Manifold Module VectorField TauCeti
open scoped ContDiff Manifold Topology

/-! ### Conformal gauge morphisms `Θ_{f, B}` (`prop:conformal-gauge`) -/

section ConformalGauge

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- The `C^∞(M)`-linear conformal gauge map `Θ_{f, B}(α) = e^f α + i_{Λ♯ α} B` on `Ω¹(M)`
(`Dyn_Twister_Theta.tex`, lines 1086–1089). -/
def conformalGaugeMap (S : ThetaATP I M) (f : C^∞⟮I, M; ℝ⟯) (B : SmoothForm I M ℝ 2) :
    SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 where
  toFun α := expFun f • α + B.interior (S.isBivector.oneFormField α)
  map_add' _ _ := by
    simp only [smul_add, map_add, SmoothForm.interior_add_field]
    abel
  map_smul' g α := by
    simp only [RingHom.id_apply, smul_add, smul_smul, mul_comm (expFun f) g,
      LinearMap.map_smul, SmoothForm.interior_smul_contMDiffMap_field]

/-- Definitional formula `conformalGaugeMap S f B α = expFun f • α + B.interior (Λ♯ α)`. -/
@[simp] theorem conformalGaugeMap_apply (S : ThetaATP I M) (f : C^∞⟮I, M; ℝ⟯)
    (B : SmoothForm I M ℝ 2) (α : SmoothForm I M ℝ 1) :
    conformalGaugeMap S f B α = expFun f • α + B.interior (S.isBivector.oneFormField α) := by
  rfl

/-- Factorization `Θ_{f, B} = Φ_B ∘ Ψ_f` via `conformalDeform S hf` (`Dyn_Twister_Theta.tex`,
lines 1101–1104). -/
theorem conformalGaugeMap_eq_comp (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f)
    (B : SmoothForm I M ℝ 2) :
    conformalGaugeMap S f B =
      (bFieldCotangentMap (conformalDeform S hf) B).comp
        (conformalCasimirIso S hf).toLinearEquiv.toLinearMap := by
  ext α : 1
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, bFieldCotangentMap_apply,
    (conformalCasimirIso S hf).anchor_comp α, ThetaATPIso.toLinearEquiv_apply,
    conformalCasimirIso_apply, conformalGaugeMap_apply]

/-- Bijectivity of `Φ_B` at `conformalDeform S hf` is equivalent to bijectivity of
`conformalGaugeMap S f B`. -/
theorem bijective_bFieldCotangentMap_conformalDeform_iff (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) (B : SmoothForm I M ℝ 2) :
    Function.Bijective (bFieldCotangentMap (conformalDeform S hf) B) ↔
      Function.Bijective (conformalGaugeMap S f B) := by
  have hcomp : ⇑(conformalGaugeMap S f B) =
      ⇑(bFieldCotangentMap (conformalDeform S hf) B) ∘
        ⇑(conformalCasimirIso S hf).toLinearEquiv := by
    funext α
    exact LinearMap.congr_fun (conformalGaugeMap_eq_comp S hf B) α
  rw [hcomp]
  exact ((conformalCasimirIso S hf).toLinearEquiv.toEquiv.bijective_comp _).symm

/-- **Lemma `prop:conformal-gauge`** (`Dyn_Twister_Theta.tex`, lines 1085–1106):
if `Θ_{f, B}` is invertible, the composite `Φ_B ∘ Ψ_f` is a morphism in `𝒯(M)` from `S` to
`gaugeTarget (conformalDeform S hf) B _` with `Δ(Θ_{f, B}) = df`. -/
def conformalGaugeIso (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f)
    (B : SmoothForm I M ℝ 2) (hinv : Function.Bijective (conformalGaugeMap S f B)) :
    S ⟶ gaugeTarget (conformalDeform S hf) B
      ((bijective_bFieldCotangentMap_conformalDeform_iff S hf B).mpr hinv) :=
  conformalCasimirIso S hf ≫
    gaugeIso (conformalDeform S hf) B
      ((bijective_bFieldCotangentMap_conformalDeform_iff S hf B).mpr hinv)

/-- Forward `1`-form action `(conformalGaugeIso S hf B hinv) α = conformalGaugeMap S f B α`. -/
@[simp] theorem conformalGaugeIso_apply (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f)
    (B : SmoothForm I M ℝ 2) (hinv : Function.Bijective (conformalGaugeMap S f B))
    (α : SmoothForm I M ℝ 1) :
    conformalGaugeIso S hf B hinv α = conformalGaugeMap S f B α := by
  rw [conformalGaugeIso, ThetaATPIso.comp_apply, gaugeIso_apply]
  exact (LinearMap.congr_fun (conformalGaugeMap_eq_comp S hf B) α).symm

/-- Underlying `1`-form of `Δ(Θ_{f, B})` equals `df`. -/
theorem conformalGaugeIso_delta (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f)
    (B : SmoothForm I M ℝ 2) (hinv : Function.Bijective (conformalGaugeMap S f B)) :
    (conformalGaugeIso S hf B hinv).delta.1 = mextDerivₗ I 0 (SmoothForm.ofFunction f) := by
  rw [ThetaATPIso.delta_coe, gaugeTarget_leeForm, conformalDeform_leeForm, add_sub_cancel_left]

/-- Shift invariant `Δ(Θ_{f, B})` equals `df` in `closedForms I M 1`, placing `Θ_{f, B}` in
`ShiftFiber S df`. -/
@[simp] theorem conformalGaugeIso_mem_shiftFiber (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (conformalGaugeMap S f B)) :
    (conformalGaugeIso S hf B hinv).delta =
      ⟨mextDerivₗ I 0 (SmoothForm.ofFunction f), mextDerivₗ_mem_closedForms I 0 _⟩ :=
  Subtype.ext (conformalGaugeIso_delta S hf B hinv)

end ConformalGauge

/-! ### Annihilator `Ann(D)` and equivalence criterion (`lem:B-equiv`) -/

section Annihilator

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- The annihilator `Ann(D) = { C ∈ Ω²(M) : i_X C = 0 ∀ X ∈ D }` of the characteristic
distribution `D = im Λ♯` (`Dyn_Twister_Theta.tex`, line 1111). -/
def annihilatorTwoForms (S : ThetaATP I M) : Submodule ℝ (SmoothForm I M ℝ 2) where
  carrier := { C | ∀ X ∈ S.characteristicImage, C.interior X = 0 }
  zero_mem' X _ := SmoothForm.interior_zero X
  add_mem' ha hb X hX := by
    rw [SmoothForm.interior_add, ha X hX, hb X hX, add_zero]
  smul_mem' c _ ha X hX := by
    rw [SmoothForm.interior_smul, ha X hX, smul_zero]

/-- Membership in `annihilatorTwoForms S` in terms of `S.characteristicImage`. -/
theorem mem_annihilatorTwoForms_iff_characteristicImage (S : ThetaATP I M)
    (C : SmoothForm I M ℝ 2) :
    C ∈ annihilatorTwoForms S ↔ ∀ X ∈ S.characteristicImage, C.interior X = 0 :=
  Iff.rfl

/-- Characterization `C ∈ Ann(D) ↔ ∀ α ∈ Ω¹(M), i_{Λ♯ α} C = 0` (`Dyn_Twister_Theta.tex`,
lines 1121–1124). -/
@[simp] theorem mem_annihilatorTwoForms_iff (S : ThetaATP I M) (C : SmoothForm I M ℝ 2) :
    C ∈ annihilatorTwoForms S ↔ ∀ α : SmoothForm I M ℝ 1,
      C.interior (S.isBivector.oneFormField α) = 0 := by
  constructor
  · intro hC α
    exact hC (S.isBivector.oneFormField α) ((S.mem_characteristicImage_iff _).mpr ⟨α, rfl⟩)
  · intro hα X hX
    obtain ⟨α, rfl⟩ := (S.mem_characteristicImage_iff X).mp hX
    exact hα α

/-- **Lemma `lem:B-equiv`** (`Dyn_Twister_Theta.tex`, lines 1108–1125):
`Θ_{f, B₁} = Θ_{f, B₂}` as endomorphisms of `Ω¹(M)` if and only if `B₁ - B₂ ∈ Ann(D)`. -/
theorem conformalGaugeMap_eq_iff (S : ThetaATP I M) (f : C^∞⟮I, M; ℝ⟯)
    (B₁ B₂ : SmoothForm I M ℝ 2) :
    conformalGaugeMap S f B₁ = conformalGaugeMap S f B₂ ↔ B₁ - B₂ ∈ annihilatorTwoForms S := by
  rw [LinearMap.ext_iff, mem_annihilatorTwoForms_iff]
  refine forall_congr' fun α ↦ ?_
  rw [conformalGaugeMap_apply, conformalGaugeMap_apply, add_right_inj, ← sub_eq_zero,
    ← SmoothForm.interior_sub]

end Annihilator

/-! ### Exact shift fiber structure theorem and nondegenerate case -/

section FiberStructure

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- If `Ψ α - α ∈ S.characteristicKernel` for all `α`, then `Ψ` induces the identity on the
quotient `Ω¹(M) / K` (`Dyn_Twister_Theta.tex`, lines 1131–1132). -/
theorem quotient_mk_eq_of_sub_mem_characteristicKernel (S : ThetaATP I M)
    (Ψ : SmoothForm I M ℝ 1 ≃ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1)
    (hΨ : ∀ α : SmoothForm I M ℝ 1, Ψ α - α ∈ S.characteristicKernel)
    (α : SmoothForm I M ℝ 1) :
    (Submodule.Quotient.mk (Ψ α) : SmoothForm I M ℝ 1 ⧸ S.characteristicKernel) =
      Submodule.Quotient.mk α :=
  (Submodule.Quotient.eq S.characteristicKernel).mpr (hΨ α)

/-- **Theorem `thm:structure-fibre` (i)** (`Dyn_Twister_Theta.tex`, lines 1129–1155):
every morphism `Φ ∈ ℱ_S(df)` factors as `Φ = Ψ ∘ Θ_{f, B}` for some `B ∈ Ω²(M)` with `Θ_{f, B}`
bijective and some `C^∞(M)`-linear automorphism `Ψ` satisfying `Ψ(α) - α ∈ ker Λ♯`. -/
theorem structure_shiftFiber_exact [SigmaCompactSpace M] (S : ThetaATP I M)
    {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f)
    (m : ShiftFiber S ⟨mextDerivₗ I 0 (SmoothForm.ofFunction f),
      mextDerivₗ_mem_closedForms I 0 _⟩) :
    ∃ (B : SmoothForm I M ℝ 2) (hinv : Function.Bijective (conformalGaugeMap S f B))
      (Ψ : SmoothForm I M ℝ 1 ≃ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1),
      (∀ α : SmoothForm I M ℝ 1, Ψ α - α ∈ S.characteristicKernel) ∧
      (∀ α : SmoothForm I M ℝ 1, m.2.1 α = Ψ (conformalGaugeIso S hf B hinv α)) ∧
      m.2.1.toLinearEquiv.toLinearMap = Ψ.toLinearMap.comp (conformalGaugeMap S f B) := by
  let y := conformalReductionEquiv S hf m
  let χ := y.2.1
  have hχ : χ ∈ (tfixSubgroupoid (I := I) (M := M)).arrows (conformalDeform S hf) y.1 := y.2.2
  obtain ⟨B, hinv', Ψ, hker', hχ_apply, -, -, -⟩ := tfix_classification χ hχ
  have hinv : Function.Bijective (conformalGaugeMap S f B) :=
    (bijective_bFieldCotangentMap_conformalDeform_iff S hf B).mp hinv'
  have hker (α : SmoothForm I M ℝ 1) : Ψ α - α ∈ S.characteristicKernel := by
    rw [← (conformalCasimirIso S hf).characteristicKernel_eq]
    exact hker' α
  have hm_apply (α : SmoothForm I M ℝ 1) :
      m.2.1 α = Ψ (conformalGaugeIso S hf B hinv α) := by
    calc m.2.1 α
      _ = m.2.1 ((expFun (-f) * expFun f) • α) := by rw [expFun_neg_mul, one_smul]
      _ = m.2.1 (expFun (-f) • (expFun f • α)) := by rw [smul_smul]
      _ = χ (expFun f • α) := (conformalReductionEquiv_snd_apply S hf m (expFun f • α)).symm
      _ = Ψ (gaugeIso (conformalDeform S hf) B hinv' (conformalCasimirIso S hf α)) := by
            rw [conformalCasimirIso_apply, hχ_apply]
      _ = Ψ (conformalGaugeIso S hf B hinv α) := by
            rw [conformalGaugeIso, ThetaATPIso.comp_apply]
  refine ⟨B, hinv, Ψ, hker, hm_apply, LinearMap.ext fun α ↦ ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    ThetaATPIso.toLinearEquiv_apply, hm_apply α, conformalGaugeIso_apply]

private def bFieldMapLinear (S : ThetaATP I M) :
    SmoothForm I M ℝ 2 →ₗ[ℝ] (SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1) where
  toFun B :=
    { toFun := fun α ↦ B.interior (S.isBivector.oneFormField α)
      map_add' := fun _ _ ↦ by simp only [map_add, SmoothForm.interior_add_field]
      map_smul' := fun _ _ ↦ by
        simp only [LinearMap.map_smul, SmoothForm.interior_smul_contMDiffMap_field,
          RingHom.id_apply] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, SmoothForm.interior_add]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      SmoothForm.interior_smul]

/-- Induced map `Ω²(M) / Ann(D) → End_{C^∞(M)}(Ω¹(M))` sending `[B]` to `Θ_{f, B}`
(`Dyn_Twister_Theta.tex`, Theorem `thm:structure-fibre` (ii), line 1133). -/
def conformalGaugeMapQuotient (S : ThetaATP I M) (f : C^∞⟮I, M; ℝ⟯) :
    (SmoothForm I M ℝ 2 ⧸ annihilatorTwoForms S) →
      (SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1) :=
  fun q ↦ (expFun_oneFormEquiv f).toLinearMap +
    (annihilatorTwoForms S).liftQ (bFieldMapLinear S) (fun B hB ↦ by
      rw [LinearMap.mem_ker]
      exact LinearMap.ext fun α ↦ (mem_annihilatorTwoForms_iff S B).mp hB α) q

/-- Evaluation of `conformalGaugeMapQuotient S f` on a quotient class `[B]`. -/
@[simp] theorem conformalGaugeMapQuotient_mk (S : ThetaATP I M) (f : C^∞⟮I, M; ℝ⟯)
    (B : SmoothForm I M ℝ 2) :
    conformalGaugeMapQuotient S f (Submodule.Quotient.mk B) = conformalGaugeMap S f B := by
  refine LinearMap.ext fun α ↦ ?_
  simp only [conformalGaugeMapQuotient, LinearMap.add_apply, LinearEquiv.coe_toLinearMap,
    expFun_oneFormEquiv_apply, Submodule.liftQ_apply, conformalGaugeMap_apply]
  rfl

/-- `conformalGaugeMapQuotient S f` is injective on all of `Ω²(M) / Ann(D)`. -/
theorem conformalGaugeMapQuotient_injective (S : ThetaATP I M) (f : C^∞⟮I, M; ℝ⟯) :
    Function.Injective (conformalGaugeMapQuotient S f) := by
  intro q₁ q₂ hq
  obtain ⟨B₁, rfl⟩ := Submodule.Quotient.mk_surjective (annihilatorTwoForms S) q₁
  obtain ⟨B₂, rfl⟩ := Submodule.Quotient.mk_surjective (annihilatorTwoForms S) q₂
  rw [conformalGaugeMapQuotient_mk, conformalGaugeMapQuotient_mk,
    conformalGaugeMap_eq_iff] at hq
  exact (Submodule.Quotient.eq (annihilatorTwoForms S)).mpr hq

/-- **Theorem `thm:structure-fibre` (ii) (sharp cotangent-map formulation)**:
restricted to classes `[B] ∈ Ω²(M) / Ann(D)` with `Θ_{f, B}` bijective, the induced assignment
`[B] ↦ Θ_{f, B}` into `End_{C^∞(M)}(Ω¹(M))` is injective. -/
theorem conformalGaugeMap_quotient_injOn (S : ThetaATP I M) (f : C^∞⟮I, M; ℝ⟯) :
    Set.InjOn (conformalGaugeMapQuotient S f)
      { q : SmoothForm I M ℝ 2 ⧸ annihilatorTwoForms S |
        ∃ B : SmoothForm I M ℝ 2,
          Submodule.Quotient.mk B = q ∧ Function.Bijective (conformalGaugeMap S f B) } :=
  (conformalGaugeMapQuotient_injective S f).injOn

private lemma shiftFiber_ext {S : ThetaATP I M} {η : closedForms I M 1}
    {p₁ p₂ : ShiftFiber S η} (h1 : p₁.1 = p₂.1) (h2 : ∀ α, p₁.2.1 α = p₂.2.1 α) :
    p₁ = p₂ := by
  rcases p₁ with ⟨S₁, Φ₁, hΦ₁⟩
  rcases p₂ with ⟨S₂, Φ₂, hΦ₂⟩
  dsimp only at h1 h2
  subst h1
  exact congrArg (Sigma.mk S₁) (Subtype.ext (ThetaATPIso.ext h2))

/-- **Theorem `thm:structure-fibre` (ii) (sharp fiber-equality criterion)**:
two invertible `2`-forms `B₁, B₂` yield equal elements in `ShiftFiber S df` if and only if
`B₁ - B₂ ∈ Ann(D) ∩ ker(d_{θ_f})`. -/
theorem conformalGaugeIso_shiftFiber_eq_iff (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) {B₁ B₂ : SmoothForm I M ℝ 2}
    (h₁ : Function.Bijective (conformalGaugeMap S f B₁))
    (h₂ : Function.Bijective (conformalGaugeMap S f B₂)) :
    (⟨_, conformalGaugeIso S hf B₁ h₁, conformalGaugeIso_mem_shiftFiber S hf B₁ h₁⟩ :
        ShiftFiber S ⟨mextDerivₗ I 0 (SmoothForm.ofFunction f),
          mextDerivₗ_mem_closedForms I 0 _⟩) =
      ⟨_, conformalGaugeIso S hf B₂ h₂, conformalGaugeIso_mem_shiftFiber S hf B₂ h₂⟩ ↔
    B₁ - B₂ ∈ annihilatorTwoForms S ⊓
      LinearMap.ker (SmoothForm.lichnerowiczDerivₗ (conformalDeform S hf).leeForm 2) := by
  let h₁' := (bijective_bFieldCotangentMap_conformalDeform_iff S hf B₁).mpr h₁
  let h₂' := (bijective_bFieldCotangentMap_conformalDeform_iff S hf B₂).mpr h₂
  constructor
  · intro hp
    have hS : gaugeTarget (conformalDeform S hf) B₁ h₁' =
        gaugeTarget (conformalDeform S hf) B₂ h₂' := congrArg Sigma.fst hp
    have hfun : (fun α ↦ conformalGaugeIso S hf B₁ h₁ α) =
        fun α ↦ conformalGaugeIso S hf B₂ h₂ α :=
      congrArg (fun p : ShiftFiber S ⟨mextDerivₗ I 0 (SmoothForm.ofFunction f),
        mextDerivₗ_mem_closedForms I 0 _⟩ ↦ fun α ↦ p.2.1 α) hp
    rw [Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [← conformalGaugeMap_eq_iff S f B₁ B₂]
      refine LinearMap.ext fun α ↦ ?_
      rw [← conformalGaugeIso_apply S hf B₁ h₁ α, ← conformalGaugeIso_apply S hf B₂ h₂ α]
      exact congrFun hfun α
    · rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      have hflux := congrArg ThetaATP.flux hS
      rw [gaugeTarget_flux, gaugeTarget_flux] at hflux
      exact sub_right_inj.mp hflux
  · intro hmem
    rw [Submodule.mem_inf] at hmem
    obtain ⟨hAnn, hKer⟩ := hmem
    have hb_eq : bFieldCotangentMap (conformalDeform S hf) B₁ =
        bFieldCotangentMap (conformalDeform S hf) B₂ := by
      ext α : 1
      rw [bFieldCotangentMap_apply, bFieldCotangentMap_apply, add_right_inj, ← sub_eq_zero,
        ← SmoothForm.interior_sub]
      refine hAnn ((conformalDeform S hf).isBivector.oneFormField α) ?_
      rw [← (conformalCasimirIso S hf).characteristicImage_eq]
      exact ((conformalDeform S hf).mem_characteristicImage_iff _).mpr ⟨α, rfl⟩
    have hS : gaugeTarget (conformalDeform S hf) B₁ h₁' =
        gaugeTarget (conformalDeform S hf) B₂ h₂' := by
      refine ThetaATP.ext ?_ ?_ (by rw [gaugeTarget_leeForm, gaugeTarget_leeForm])
      · ext g₁ g₂ x
        rw [gaugeTarget_bivector_apply, gaugeTarget_bivector_apply]
        have hsymm :
            (LinearEquiv.ofBijective (bFieldCotangentMap (conformalDeform S hf) B₁) h₁').symm
              (mextDerivₗ I 0 (SmoothForm.ofFunction g₁)) =
            (LinearEquiv.ofBijective (bFieldCotangentMap (conformalDeform S hf) B₂) h₂').symm
              (mextDerivₗ I 0 (SmoothForm.ofFunction g₁)) := by
          apply h₁'.injective
          have hL := (LinearEquiv.ofBijective (bFieldCotangentMap (conformalDeform S hf) B₁)
            h₁').apply_symm_apply (mextDerivₗ I 0 (SmoothForm.ofFunction g₁))
          have hR := (LinearEquiv.ofBijective (bFieldCotangentMap (conformalDeform S hf) B₂)
            h₂').apply_symm_apply (mextDerivₗ I 0 (SmoothForm.ofFunction g₁))
          change bFieldCotangentMap (conformalDeform S hf) B₁ _ = _ at hL
          change bFieldCotangentMap (conformalDeform S hf) B₂ _ = _ at hR
          calc bFieldCotangentMap (conformalDeform S hf) B₁
                ((LinearEquiv.ofBijective (bFieldCotangentMap (conformalDeform S hf) B₁) h₁').symm
                  (mextDerivₗ I 0 (SmoothForm.ofFunction g₁)))
            _ = mextDerivₗ I 0 (SmoothForm.ofFunction g₁) := hL
            _ = bFieldCotangentMap (conformalDeform S hf) B₂
                  ((LinearEquiv.ofBijective (bFieldCotangentMap (conformalDeform S hf) B₂)
                    h₂').symm (mextDerivₗ I 0 (SmoothForm.ofFunction g₁))) := hR.symm
            _ = bFieldCotangentMap (conformalDeform S hf) B₁
                  ((LinearEquiv.ofBijective (bFieldCotangentMap (conformalDeform S hf) B₂)
                    h₂').symm (mextDerivₗ I 0 (SmoothForm.ofFunction g₁))) := by rw [hb_eq]
        rw [hsymm]
      · rw [gaugeTarget_flux, gaugeTarget_flux]
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hKer
        rw [hKer]
    refine shiftFiber_ext hS fun α ↦ ?_
    rw [conformalGaugeIso_apply, conformalGaugeIso_apply,
      (conformalGaugeMap_eq_iff S f B₁ B₂).mpr hAnn]

private lemma oneFormField_surjective_of_ker_eq_bot (S : ThetaATP I M)
    (hnondeg : LinearMap.ker S.isBivector.oneFormField = ⊥) :
    Function.Surjective S.isBivector.oneFormField := by
  have hbij := S.forall_sharpAt_bijective_of_ker_eq_bot hnondeg
  have hinv_ex (x : M) : ∃ e : (TangentSpace I x →L[ℝ] ℝ) ≃L[ℝ] TangentSpace I x,
      (e : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x) = S.isBivector.sharpAt x := by
    have _ : FiniteDimensional ℝ (TangentSpace I x →L[ℝ] ℝ) :=
      VectorBundle.finiteDimensional ℝ (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
    have _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
    have _ : T2Space (TangentSpace I x →L[ℝ] ℝ) :=
      FiberBundle.t2Space (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
    exact ⟨(LinearEquiv.ofBijective (S.isBivector.sharpAt x).toLinearMap
      (hbij x)).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩
  choose e he using hinv_ex
  have he_sec (x : M) : (e x : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x) =
      S.isBivector.sharpSection x := by
    ext ξ
    rw [he x, S.isBivector.sharpSection_apply]
  let Ainv : Cₛ^∞⟮I; E →L[ℝ] (E →L[ℝ] ℝ),
      fun x : M ↦ TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)⟯ :=
    ⟨fun x ↦ (S.isBivector.sharpSection x).inverse,
      S.isBivector.sharpSection.contMDiff.clm_bundle_inverse fun x ↦ ⟨e x, he_sec x⟩⟩
  intro X
  refine ⟨SmoothForm.degreeOneEquiv.symm
    ⟨fun x ↦ Ainv x (X x), Ainv.contMDiff.clm_bundle_apply X.contMDiff⟩, ?_⟩
  ext x
  rw [S.isBivector.oneFormField_apply]
  change S.isBivector.sharpAt x (SmoothForm.degreeOneEquiv (SmoothForm.degreeOneEquiv.symm _) x) = _
  rw [LinearEquiv.apply_symm_apply]
  change S.isBivector.sharpAt x ((S.isBivector.sharpSection x).inverse (X x)) = X x
  rw [← S.isBivector.sharpSection_apply, ← he_sec x, ContinuousLinearMap.inverse_equiv]
  exact (e x).right_inv (X x)

/-- When `Λ` is nondegenerate (`ker Λ♯ = ⊥`), `Ann(D) = ⊥`. -/
theorem annihilatorTwoForms_eq_bot_of_ker_eq_bot (S : ThetaATP I M)
    (hnondeg : LinearMap.ker S.isBivector.oneFormField = ⊥) :
    annihilatorTwoForms S = ⊥ := by
  have hsurj : Function.Surjective S.isBivector.oneFormField :=
    oneFormField_surjective_of_ker_eq_bot S hnondeg
  rw [Submodule.eq_bot_iff]
  intro C hC
  refine smoothForm_eq_zero_of_forall_interior_eq_zero fun X ↦ ?_
  obtain ⟨α, rfl⟩ := hsurj X
  exact (mem_annihilatorTwoForms_iff S C).mp hC α

/-- **Corollary `cor:nondeg` (uniqueness of `Ψ = id`)**:
when `Λ` is nondegenerate (`ker Λ♯ = ⊥`), any automorphism `Ψ` satisfying `Ψ(α) - α ∈ ker Λ♯`
is the identity on `Ω¹(M)`. -/
theorem eq_refl_of_sub_mem_characteristicKernel_of_ker_eq_bot (S : ThetaATP I M)
    (hnondeg : LinearMap.ker S.isBivector.oneFormField = ⊥)
    (Ψ : SmoothForm I M ℝ 1 ≃ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1)
    (hΨ : ∀ α : SmoothForm I M ℝ 1, Ψ α - α ∈ S.characteristicKernel) :
    Ψ = LinearEquiv.refl _ _ := by
  refine LinearEquiv.ext fun α ↦ ?_
  rw [LinearEquiv.refl_apply, ← sub_eq_zero, ← Submodule.mem_bot C^∞⟮I, M; ℝ⟯, ← hnondeg,
    LinearMap.mem_ker, ← S.mem_characteristicKernel_iff]
  exact hΨ α

/-- **Corollary `cor:nondeg`** (`Dyn_Twister_Theta.tex`, lines 1165–1172):
when `Λ` is nondegenerate (`ker Λ♯ = ⊥`), `B ↦ Θ_{f, B}` establishes a bijection between
`{ B ∈ Ω²(M) : Θ_{f, B} is bijective }` and the exact shift fiber `ℱ_S(df)`. -/
def nondegenerate_shiftFiber_equiv [SigmaCompactSpace M] (S : ThetaATP I M)
    (hnondeg : LinearMap.ker S.isBivector.oneFormField = ⊥)
    {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f) :
    { B : SmoothForm I M ℝ 2 // Function.Bijective (conformalGaugeMap S f B) } ≃
      ShiftFiber S ⟨mextDerivₗ I 0 (SmoothForm.ofFunction f),
        mextDerivₗ_mem_closedForms I 0 _⟩ :=
  let toFun : { B : SmoothForm I M ℝ 2 // Function.Bijective (conformalGaugeMap S f B) } →
      ShiftFiber S ⟨mextDerivₗ I 0 (SmoothForm.ofFunction f),
        mextDerivₗ_mem_closedForms I 0 _⟩ :=
    fun B ↦ ⟨_, conformalGaugeIso S hf B.1 B.2, conformalGaugeIso_mem_shiftFiber S hf B.1 B.2⟩
  have hnondeg_f : LinearMap.ker (conformalDeform S hf).isBivector.oneFormField = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro α hα
    rw [LinearMap.mem_ker, ← (conformalDeform S hf).mem_characteristicKernel_iff,
      (conformalCasimirIso S hf).characteristicKernel_eq, S.mem_characteristicKernel_iff,
      ← LinearMap.mem_ker, hnondeg] at hα
    exact hα
  have hsurj : Function.Surjective toFun := by
    intro m
    let y := conformalReductionEquiv S hf m
    have hy : y.2.1 ∈ (gauSubgroupoid (I := I) (M := M)).arrows (conformalDeform S hf) y.1 :=
      mem_gauSubgroupoid_of_ker_eq_bot hnondeg_f y.2.2
    rw [mem_gauSubgroupoid_iff, isGaugeIso_iff] at hy
    obtain ⟨B, hinv', htgt, hyeq⟩ := hy
    have hinv : Function.Bijective (conformalGaugeMap S f B) :=
      (bijective_bFieldCotangentMap_conformalDeform_iff S hf B).mp hinv'
    refine ⟨⟨B, hinv⟩, shiftFiber_ext ?_ fun α ↦ ?_⟩
    · exact htgt.trans (conformalReductionEquiv_fst S hf m)
    · calc conformalGaugeIso S hf B hinv α
        _ = gaugeIso (conformalDeform S hf) B hinv' (expFun f • α) := by
              rw [conformalGaugeIso, ThetaATPIso.comp_apply, conformalCasimirIso_apply]
        _ = (gaugeIso (conformalDeform S hf) B hinv' ≫ eqToHom htgt) (expFun f • α) := by
              rw [ThetaATPIso.comp_apply, ThetaATPIso.eqToHom_apply]
        _ = y.2.1 (expFun f • α) := by rw [← hyeq]
        _ = m.2.1 (expFun (-f) • (expFun f • α)) := conformalReductionEquiv_snd_apply S hf m _
        _ = m.2.1 α := by rw [smul_smul, expFun_neg_mul, one_smul]
  have hinj : Function.Injective toFun := by
    intro B₁ B₂ hB
    have hmem := (conformalGaugeIso_shiftFiber_eq_iff S hf B₁.2 B₂.2).mp hB
    have hbot : B₁.1 - B₂.1 ∈ (⊥ : Submodule ℝ (SmoothForm I M ℝ 2)) := by
      rw [← annihilatorTwoForms_eq_bot_of_ker_eq_bot S hnondeg]
      exact hmem.1
    exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hbot))
  { toFun := toFun
    invFun := fun m ↦ Classical.choose (hsurj m)
    left_inv := fun B ↦ hinj (Classical.choose_spec (hsurj (toFun B)))
    right_inv := fun m ↦ Classical.choose_spec (hsurj m) }

/-- Evaluation formula for `nondegenerate_shiftFiber_equiv`. -/
@[simp] theorem nondegenerate_shiftFiber_equiv_apply [SigmaCompactSpace M] (S : ThetaATP I M)
    (hnondeg : LinearMap.ker S.isBivector.oneFormField = ⊥)
    {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir S f)
    (B : { B : SmoothForm I M ℝ 2 // Function.Bijective (conformalGaugeMap S f B) }) :
    nondegenerate_shiftFiber_equiv S hnondeg hf B =
      ⟨_, conformalGaugeIso S hf B.1 B.2, conformalGaugeIso_mem_shiftFiber S hf B.1 B.2⟩ := by
  rfl

/-- Every morphism `Φ : S ⟶ S'` in `𝒯(M)` has shift `Δ(Φ) ∈ ker Λ♯` (`Dyn_Twister_Theta.tex`,
lines 1183–1189). -/
theorem delta_mem_characteristicKernel {S S' : ThetaATP I M} (Φ : S ⟶ S') :
    (Φ.delta : SmoothForm I M ℝ 1) ∈ S.characteristicKernel := by
  rw [ThetaATPIso.delta_coe]
  refine S.characteristicKernel.sub_mem ?_ ?_
  · rw [← Φ.characteristicKernel_eq, S'.mem_characteristicKernel_iff]
    exact S'.sharp_leeForm
  · rw [S.mem_characteristicKernel_iff]
    exact S.sharp_leeForm

/-- When `Λ` is nondegenerate (`ker Λ♯ = ⊥`), every morphism in `𝒯(M)` issuing from `S` fixes
`θ` (`Δ(Φ) = 0`), so non-exact shift fibers are empty (`Dyn_Twister_Theta.tex`, lines 1185–1189). -/
theorem delta_eq_zero_of_ker_eq_bot {S S' : ThetaATP I M}
    (hnondeg : LinearMap.ker S.isBivector.oneFormField = ⊥) (Φ : S ⟶ S') :
    Φ.delta = 0 := by
  apply Subtype.ext
  have hmem : (Φ.delta : SmoothForm I M ℝ 1) ∈ LinearMap.ker S.isBivector.oneFormField := by
    rw [LinearMap.mem_ker, ← S.mem_characteristicKernel_iff]
    exact delta_mem_characteristicKernel Φ
  rwa [hnondeg, Submodule.mem_bot] at hmem

end FiberStructure

/-! ### Conformal-gauge subgroupoid `𝒯_cg` and no-go theorem (`def:Tcg`, `prop:nogo`) -/

section ConformalGaugeSubgroupoid

variable {E H_mod : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod]

/-- Generating arrow family for `𝒯_cg`: all `B`-field gauge morphisms in `Gau(M)` and all
conformal Casimir transformations `Ψ_f` (`Dyn_Twister_Theta.tex`, Definition `def:Tcg`,
lines 1191–1195). -/
def cgGenerators (I : ModelWithCorners ℝ E H_mod) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] :
    ∀ S₁ S₂ : ThetaATP I M, Set (S₁ ⟶ S₂) :=
  fun S₁ S₂ ↦
    { Φ : S₁ ⟶ S₂ |
      Φ ∈ (gauSubgroupoid (I := I) (M := M)).arrows S₁ S₂ ∨
        ∃ (f : C^∞⟮I, M; ℝ⟯) (hf : IsCasimir S₁ f) (htgt : conformalDeform S₁ hf = S₂),
          Φ = conformalCasimirIso S₁ hf ≫ eqToHom htgt }

variable {M : Type*} {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- **Definition `def:Tcg`** (`Dyn_Twister_Theta.tex`, lines 1191–1195):
the conformal-gauge subgroupoid `𝒯_cg ≤ 𝒯(M)` generated under composition and inversion by
`Gau(M)` and all conformal Casimir isomorphisms `Ψ_f`. -/
def tcgSubgroupoid : Subgroupoid (ThetaATP I M) :=
  Subgroupoid.generated (cgGenerators I M)

/-- `Gau(M) ≤ 𝒯_cg`. -/
theorem gauSubgroupoid_le_tcgSubgroupoid :
    (gauSubgroupoid (I := I) (M := M)) ≤ tcgSubgroupoid := by
  rw [Subgroupoid.le_iff]
  intro S₁ S₂ Φ hΦ
  exact Subgroupoid.subset_generated (cgGenerators I M) S₁ S₂ (Or.inl hΦ)

/-- Every conformal Casimir isomorphism `Ψ_f` belongs to `𝒯_cg`. -/
theorem conformalCasimirIso_mem_tcgSubgroupoid (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) :
    conformalCasimirIso S hf ∈
      (tcgSubgroupoid (I := I) (M := M)).arrows S (conformalDeform S hf) := by
  apply Subgroupoid.subset_generated (cgGenerators I M) S (conformalDeform S hf)
  exact Or.inr ⟨f, hf, rfl, (Category.comp_id _).symm⟩

/-- Every conformal gauge isomorphism `Θ_{f, B}` belongs to `𝒯_cg`. -/
theorem conformalGaugeIso_mem_tcgSubgroupoid (S : ThetaATP I M) {f : C^∞⟮I, M; ℝ⟯}
    (hf : IsCasimir S f) (B : SmoothForm I M ℝ 2)
    (hinv : Function.Bijective (conformalGaugeMap S f B)) :
    conformalGaugeIso S hf B hinv ∈
      (tcgSubgroupoid (I := I) (M := M)).arrows S
        (gaugeTarget (conformalDeform S hf) B
          ((bijective_bFieldCotangentMap_conformalDeform_iff S hf B).mpr hinv)) := by
  refine (tcgSubgroupoid (I := I) (M := M)).mul
    (conformalCasimirIso_mem_tcgSubgroupoid S hf) ?_
  exact (Subgroupoid.le_iff _ _).mp gauSubgroupoid_le_tcgSubgroupoid
    (gaugeIso_mem_gauSubgroupoid (conformalDeform S hf) B _)

private def exactDeltaSubgroupoid : Subgroupoid (ThetaATP I M) where
  arrows S₁ S₂ := { Φ : S₁ ⟶ S₂ | Φ.delta.1 ∈ exactForms I M 1 }
  inv := by
    intro S₁ S₂ Φ hΦ
    change (Groupoid.inv Φ).delta.1 ∈ exactForms I M 1
    rw [ThetaATPIso.delta_inv, Submodule.coe_neg]
    exact (exactForms I M 1).neg_mem hΦ
  mul := by
    intro S₁ S₂ S₃ Φ hΦ Ψ hΨ
    change (Φ ≫ Ψ).delta.1 ∈ exactForms I M 1
    rw [ThetaATPIso.delta_comp, Submodule.coe_add]
    exact (exactForms I M 1).add_mem hΨ hΦ

/-- Every morphism `Φ ∈ 𝒯_cg` has an exact shift `Δ(Φ) ∈ B¹_dR(M)` (`Dyn_Twister_Theta.tex`,
lines 1207–1228). -/
theorem delta_mem_exactForms_of_mem_tcgSubgroupoid {S₁ S₂ : ThetaATP I M} {Φ : S₁ ⟶ S₂}
    (hΦ : Φ ∈ (tcgSubgroupoid (I := I) (M := M)).arrows S₁ S₂) :
    Φ.delta.1 ∈ exactForms I M 1 := by
  have hle : (tcgSubgroupoid (I := I) (M := M)) ≤ exactDeltaSubgroupoid := by
    apply sInf_le
    intro A B ψ hψ
    rcases hψ with hgau | ⟨f, hf, htgt, rfl⟩
    · have hfix : ψ ∈ (tfixSubgroupoid (I := I) (M := M)).arrows A B :=
        (Subgroupoid.le_iff _ _).mp gauSubgroupoid_le_tfixSubgroupoid hgau
      change ψ.delta.1 ∈ exactForms I M 1
      rw [(mem_tfixSubgroupoid_iff ψ).mp hfix, ZeroMemClass.coe_zero]
      exact (exactForms I M 1).zero_mem
    · change (conformalCasimirIso A hf ≫ eqToHom htgt).delta.1 ∈ exactForms I M 1
      subst htgt
      rw [eqToHom_refl, Category.comp_id, conformalCasimirIso_delta, TauCeti.exactForms_succ I 0]
      exact ⟨SmoothForm.ofFunction f, rfl⟩
  exact (Subgroupoid.le_iff _ _).mp hle hΦ

/-- **Proposition `prop:nogo`** (`Dyn_Twister_Theta.tex`, lines 1198–1229):
if `η ∈ Z¹_dR(M)` has nonzero de Rham cohomology class `[η] ≠ 0 ∈ H¹_dR(M, ℝ)`, then no morphism
in `𝒯_cg` satisfies `Δ(Φ) = η`. -/
theorem tcgSubgroupoid_disjoint_shiftFiber_of_cohomology_ne_zero {η : closedForms I M 1}
    (hη : deRhamCohomology.mk I 1 η ≠ 0) {S₁ S₂ : ThetaATP I M} {Φ : S₁ ⟶ S₂}
    (hΦ : Φ ∈ (tcgSubgroupoid (I := I) (M := M)).arrows S₁ S₂) :
    Φ.delta ≠ η := by
  intro hδ
  apply hη
  rw [TauCeti.deRhamCohomology.mk_eq_zero_iff I 1 η, ← hδ]
  exact delta_mem_exactForms_of_mem_tcgSubgroupoid hΦ

/-- Shift-fiber formulation of `prop:nogo`: when `[η] ≠ 0 ∈ H¹_dR(M, ℝ)`, no element of
`ShiftFiber S₁ η` lies in `𝒯_cg`. -/
theorem shiftFiber_not_mem_tcgSubgroupoid_of_cohomology_ne_zero {η : closedForms I M 1}
    (hη : deRhamCohomology.mk I 1 η ≠ 0) {S₁ : ThetaATP I M} (m : ShiftFiber S₁ η) :
    m.2.1 ∉ (tcgSubgroupoid (I := I) (M := M)).arrows S₁ m.1 := fun hΦ ↦
  tcgSubgroupoid_disjoint_shiftFiber_of_cohomology_ne_zero hη hΦ m.2.2

/-- **Non-exact shift realization outside `𝒯_cg`** (`Dyn_Twister_Theta.tex`, lines 1231–1236):
for any closed non-exact `1`-form `η`, `idZeroShiftIso η : (0, 0, 0) ⟶ (0, 0, η)` realizes `Δ = η`
in `𝒯(M)` outside `𝒯_cg`. -/
theorem idZeroShiftIso_not_mem_tcgSubgroupoid_of_cohomology_ne_zero {η : closedForms I M 1}
    (hη : deRhamCohomology.mk I 1 η ≠ 0) :
    idZeroShiftIso (I := I) (M := M) η ∉
      (tcgSubgroupoid (I := I) (M := M)).arrows (zeroThetaATP 0) (zeroThetaATP η) := fun hΦ ↦
  tcgSubgroupoid_disjoint_shiftFiber_of_cohomology_ne_zero hη hΦ (idZeroShiftIso_delta η)

end ConformalGaugeSubgroupoid

end Papers.arxiv_2608_09306
