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

public import PaperLib.Geometry.Manifold.CourantAlgebroid.Dorfman
public import PaperLib.Geometry.Manifold.PoissonManifold.CotangentEndomorphism
public import PaperLib.Geometry.Symplectic.LocallyConformal

import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# `θ`-Twisted Courant Algebroids and Dirac Characterization of `θ`-atP Structures

This module formalizes Sections 2.1 and 2.2 of `arXiv:2608.09306` (*Factorization of Isomorphisms
of `(H, θ)`-twisted Lie algebroids*):

1. **Modified Lie derivative and Cartan identities** (`modLieDeriv`, equations `\eqref{cartan1}`,
   `\eqref{cartan2}`, `\eqref{cartan3}`):
   `\mathcal{L}_X^θ = d_θ i_X + i_X d_θ = \mathcal{L}_X - θ(X)`
   on smooth differential forms, built on `TauCeti.SmoothForm.lichnerowiczDerivₗ`.
2. **`θ`-twisted Courant algebroids** (Proposition `prop:Courant-theta`): the `θ`-twisted Dorfman
   bracket `thetaDorfmanBracket`, differential `thetaCourantDiff`, abstract axiom bundle
   `IsThetaCourantStructure`, and verification on `TM ⊕ T^*M` when `dθ = 0`.
3. **`H`-twisted `θ`-Courant algebroids** (Proposition around `\eqref{closedH}`):
   `twistedThetaDorfmanBracket`, the exact `d_θ H` Loday–Jacobiator defect, and the sharp
   equivalence `isThetaCourantStructure_twistedThetaDorfmanBracket_iff` (`(E, ∘_{θ, H})` is a
   `θ`-Courant algebroid iff `d_θ H = 0`).
4. **Dirac structures and `θ`-almost twisted Poisson structures** (Definition before `dirac`,
   Proposition `dirac`, and Definition `def_theta_alP`): `IsThetaDiracSubbundle`, the graph
   `bivectorGraph` (`L_Λ`), isotropic/maximal-rank verification, equivalence with
   `½[Λ, Λ] = Λ♯(H)` when `dθ = 0`, `d_θ H = 0`, and `Λ♯(θ) = 0`, and the bundled structure
   `ThetaATP`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_09306

open Bundle Filter Manifold Module VectorField TauCeti
open scoped ContDiff Manifold Topology

section ModifiedCartan

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M]

/-- The **modified Lie derivative** `L^θ_X α = L_X α - θ(X) • α` associated to a smooth `1`-form
`θ` and vector field `X` (`Dyn_Twister_Theta.tex`, §2.2, lines 298–302). -/
def modLieDeriv (θ : SmoothForm I M ℝ 1) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (k : ℕ) : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k where
  toFun α := SmoothForm.lieDeriv X α - SmoothForm.evalVectorField θ X • α
  map_add' α β := by simp only [map_add, smul_add]; abel
  map_smul' c α := by simp only [map_smul, RingHom.id_apply, smul_sub, smul_comm c]

/-- Definitional formula `modLieDeriv θ X k α = L_X α - θ(X) • α`. -/
theorem modLieDeriv_apply (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ} (α : SmoothForm I M ℝ k) :
    modLieDeriv θ X k α = SmoothForm.lieDeriv X α - SmoothForm.evalVectorField θ X • α := by rfl

/-- Modified Cartan magic formula in positive degree:
`L^θ_X α = d_θ (i_X α) + i_X (d_θ α)` (`Dyn_Twister_Theta.tex`, line 300). -/
theorem modLieDeriv_succ_eq_lichnerowiczDeriv_interior_add (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ} (α : SmoothForm I M ℝ (k + 1)) :
    modLieDeriv θ X (k + 1) α =
      SmoothForm.lichnerowiczDerivₗ θ k (α.interior X) +
        (SmoothForm.lichnerowiczDerivₗ θ (k + 1) α).interior X := by
  rw [modLieDeriv_apply, SmoothForm.lieDeriv_eq_lichnerowiczDeriv_interior_add θ X α]
  abel

/-- Modified Cartan magic formula in degree zero:
`L^θ_X α = i_X (d_θ α)` (`Dyn_Twister_Theta.tex`, line 300). -/
theorem modLieDeriv_zero_eq_interior_lichnerowiczDeriv (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α : SmoothForm I M ℝ 0) :
    modLieDeriv θ X 0 α = (SmoothForm.lichnerowiczDerivₗ θ 0 α).interior X := by
  rw [modLieDeriv_apply, SmoothForm.lieDeriv_zero_eq_interior_lichnerowiczDeriv_add θ X α]
  abel

/-- Action of `modLieDeriv θ X 0` on smooth functions viewed as `0`-forms. -/
theorem modLieDeriv_ofFunction (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) :
    modLieDeriv θ X 0 (SmoothForm.ofFunction f) =
      SmoothForm.ofFunction (vectorFieldDerivation X f - SmoothForm.evalVectorField θ X * f) := by
  ext x u
  rw [modLieDeriv_zero_eq_interior_lichnerowiczDeriv, Subsingleton.elim u 0,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, SmoothForm.interior_apply,
    SmoothForm.lichnerowiczDerivₗ_ofFunction_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
    ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffSection.vectorFieldDerivation_apply_apply]
  have hvec : Matrix.vecCons (X x) (0 : Fin 0 → TangentSpace I x) = ![X x] :=
    funext fun i ↦ by fin_cases i; rfl
  rw [hvec, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
    ← SmoothForm.evalVectorField_apply]
  ring

/-- `modLieDeriv` at `X = 0` vanishes. -/
@[simp] theorem modLieDeriv_zero_field (θ : SmoothForm I M ℝ 1) {k : ℕ}
    (α : SmoothForm I M ℝ k) : modLieDeriv θ 0 k α = 0 := by
  rw [modLieDeriv_apply, SmoothForm.lieDeriv_zero_field, SmoothForm.evalVectorField_zero_right,
    zero_smul, sub_zero]

/-- Right `C^∞(M)`-Leibniz rule for `modLieDeriv`:
`L^θ_X (f • α) = f • L^θ_X α + (X f) • α`. -/
theorem modLieDeriv_smul_contMDiffMap (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯)
    {k : ℕ} (α : SmoothForm I M ℝ k) :
    modLieDeriv θ X k (f • α) =
      f • modLieDeriv θ X k α + (vectorFieldDerivation X f) • α := by
  rw [modLieDeriv_apply, modLieDeriv_apply, SmoothForm.lieDeriv_smul_contMDiffMap,
    smul_sub, smul_comm (SmoothForm.evalVectorField θ X) f α]
  abel

/-- **Cartan identity `\eqref{cartan1}`** (`Dyn_Twister_Theta.tex`, line 305):
when `θ` is closed (`dθ = 0`), `[L^θ_X, d_θ] = 0` in every degree. -/
theorem modLieDeriv_lichnerowiczDeriv_comm
    {θ : SmoothForm I M ℝ 1} (hθ : θ.IsClosed)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) (α : SmoothForm I M ℝ k) :
    modLieDeriv θ X (k + 1) (SmoothForm.lichnerowiczDerivₗ θ k α) =
      SmoothForm.lichnerowiczDerivₗ θ k (modLieDeriv θ X k α) := by
  have hd2_gen : ∀ (n : ℕ) (η : SmoothForm I M ℝ n),
      SmoothForm.lichnerowiczDerivₗ θ (n + 1) (SmoothForm.lichnerowiczDerivₗ θ n η) = 0 :=
    fun n η ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
        LinearMap.congr_fun (SmoothForm.lichnerowiczDerivₗ_comp_lichnerowiczDerivₗ_of_isClosed hθ n)
          η
  rw [modLieDeriv_succ_eq_lichnerowiczDeriv_interior_add, hd2_gen k α, SmoothForm.interior_zero,
    add_zero]
  cases k with
  | zero =>
    rw [modLieDeriv_zero_eq_interior_lichnerowiczDeriv]
  | succ m =>
    rw [modLieDeriv_succ_eq_lichnerowiczDeriv_interior_add, map_add, hd2_gen m (α.interior X),
      zero_add]

/-- **Cartan identity `\eqref{cartan2}`** (`Dyn_Twister_Theta.tex`, line 306):
`[L^θ_X, i_Y] = i_{[X, Y]}` on smooth `(k + 1)`-forms. -/
theorem modLieDeriv_interior_comm [FiniteDimensional ℝ E] (θ : SmoothForm I M ℝ 1)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ}
    (α : SmoothForm I M ℝ (k + 1)) :
    modLieDeriv θ X k (α.interior Y) - (modLieDeriv θ X (k + 1) α).interior Y =
      α.interior ((LieAlgebroid.tangent I M).bracket X Y) := by
  rw [modLieDeriv_apply, modLieDeriv_apply, SmoothForm.interior_sub,
    SmoothForm.interior_smul_contMDiffMap, SmoothForm.lieDeriv_interior X Y α]
  abel

/-- **Cartan identity `\eqref{cartan3}`** (`Dyn_Twister_Theta.tex`, line 307):
when `θ` is closed (`dθ = 0`), `[L^θ_X, L^θ_Y] = L^θ_{[X, Y]}` in every degree. -/
theorem modLieDeriv_comm [FiniteDimensional ℝ E] {θ : SmoothForm I M ℝ 1} (hθ : θ.IsClosed)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ} (α : SmoothForm I M ℝ k) :
    modLieDeriv θ X k (modLieDeriv θ Y k α) - modLieDeriv θ Y k (modLieDeriv θ X k α) =
      modLieDeriv θ ((LieAlgebroid.tangent I M).bracket X Y) k α := by
  have hθ_closed_apply : ∀ x : M, mextDeriv θ.1 x ![X x, Y x] = 0 := fun x ↦ by
    have hc := (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero θ).mp hθ
    have hx := congrArg (fun (η : SmoothForm I M ℝ 2) ↦ η.1 x ![X x, Y x]) hc
    simpa only [mextDerivₗ_apply, Submodule.coe_zero, Pi.zero_apply,
      ContinuousAlternatingMap.coe_zero] using hx
  have hθ_br : SmoothForm.evalVectorField θ ((LieAlgebroid.tangent I M).bracket X Y) =
      vectorFieldDerivation X (SmoothForm.evalVectorField θ Y) -
        vectorFieldDerivation Y (SmoothForm.evalVectorField θ X) := by
    ext x
    have hdiff := θ.mextDeriv_apply_one (x := x)
      (X.contMDiff.mdifferentiableAt (by simp)) (Y.contMDiff.mdifferentiableAt (by simp))
    rw [hθ_closed_apply x] at hdiff
    have hYfun : (fun y ↦ θ.1 y ![Y y]) = ⇑(SmoothForm.evalVectorField θ Y) :=
      funext fun y ↦ by
        rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
    have hXfun : (fun y ↦ θ.1 y ![X y]) = ⇑(SmoothForm.evalVectorField θ X) :=
      funext fun y ↦ by
        rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
    rw [hYfun, hXfun] at hdiff
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      LieAlgebroid.tangent_bracket_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply]
    linarith
  rw [modLieDeriv_apply, modLieDeriv_apply, modLieDeriv_apply, modLieDeriv_apply,
    modLieDeriv_apply, map_sub, map_sub, SmoothForm.lieDeriv_smul_contMDiffMap,
    SmoothForm.lieDeriv_smul_contMDiffMap, ← SmoothForm.lieDeriv_lieDeriv_sub X Y α, hθ_br,
    sub_smul, smul_sub, smul_sub,
    smul_comm (SmoothForm.evalVectorField θ X) (SmoothForm.evalVectorField θ Y)]
  abel

end ModifiedCartan

/-! ### `θ`-twisted Courant algebroids and `H`-twisting -/

section ThetaCourant

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M]

/-- Scalar modified Lie derivative `L^θ_X f = X(f) - θ(X) f` on smooth functions `f : C^∞(M)`. -/
def modLieDerivFun (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  vectorFieldDerivation X f - SmoothForm.evalVectorField θ X * f

/-- Definitional formula `modLieDerivFun θ X f = X(f) - θ(X) * f`. -/
@[simp] theorem modLieDerivFun_apply (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) :
    modLieDerivFun θ X f = vectorFieldDerivation X f - SmoothForm.evalVectorField θ X * f := by rfl

/-- The **`θ`-twisted differential** `D_θ : C^∞(M) → Γ(TM ⊕ T^*M)` sending `f` to `(0, d_θ f)`
(`Dyn_Twister_Theta.tex`, §2.2, lines 320–321). -/
def thetaCourantDiff (θ : SmoothForm I M ℝ 1) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] GeneralizedTangentSection I M where
  toFun f := (0, SmoothForm.lichnerowiczDerivₗ θ 0 (SmoothForm.ofFunctionLinearMap f))
  map_add' f g := Prod.ext (zero_add 0).symm (by rw [Prod.snd_add, map_add, map_add])
  map_smul' c f := Prod.ext (smul_zero c).symm
    (by rw [Prod.smul_snd, map_smul, map_smul, RingHom.id_apply])

/-- First projection of `thetaCourantDiff θ f` vanishes. -/
@[simp] theorem thetaCourantDiff_fst (θ : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) :
    (thetaCourantDiff θ f).1 = 0 := by rfl

/-- Second projection of `thetaCourantDiff θ f` is `d_θ f`. -/
@[simp] theorem thetaCourantDiff_snd (θ : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) :
    (thetaCourantDiff θ f).2 = SmoothForm.lichnerowiczDerivₗ θ 0 (SmoothForm.ofFunction f) := by
  change SmoothForm.lichnerowiczDerivₗ θ 0 (SmoothForm.ofFunctionLinearMap f) = _
  rw [SmoothForm.ofFunctionLinearMap_apply]

/-- Pairing `⟨e, D_θ f⟩` equals `L^θ_{ρ(e)} f` (`Dyn_Twister_Theta.tex`, line 398). -/
theorem courantPairing_thetaCourantDiff_right (θ : SmoothForm I M ℝ 1)
    (e : GeneralizedTangentSection I M) (f : C^∞⟮I, M; ℝ⟯) :
    courantPairing e (thetaCourantDiff θ f) = modLieDerivFun θ (courantAnchor e) f := by
  ext x
  rw [courantPairing_apply, thetaCourantDiff_fst, thetaCourantDiff_snd, ContMDiffSection.coe_zero,
    Pi.zero_apply]
  have hz : e.2.1 x ![0] = 0 := by
    rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, map_zero]
  rw [hz, zero_add, SmoothForm.lichnerowiczDerivₗ_ofFunction_apply, modLieDerivFun_apply,
    ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    courantAnchor_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
    ← SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    ← SmoothForm.degreeOneEquiv_apply_apply_vec, ← SmoothForm.evalVectorField_apply]
  ring

variable [FiniteDimensional ℝ E]

/-- The `(θ, H)`-twisted Dorfman bracket on `Γ(TM ⊕ T^*M)`, defined by
`e₁ ∘_{θ, H} e₂ = ([X₁, X₂], L^θ_{X₁} ξ₂ - i_{X₂} d_θ ξ₁ + i_{X₂} i_{X₁} H)`
(`Dyn_Twister_Theta.tex`, §2.2, lines 316–319 and 403–409). -/
def twistedThetaDorfmanBracket (θ : SmoothForm I M ℝ 1) (H_flux : SmoothForm I M ℝ 3) :
    GeneralizedTangentSection I M →ₗ[ℝ]
      GeneralizedTangentSection I M →ₗ[ℝ] GeneralizedTangentSection I M where
  toFun e₁ :=
    { toFun := fun e₂ ↦
        ((LieAlgebroid.tangent I M).bracket e₁.1 e₂.1,
          modLieDeriv θ e₁.1 1 e₂.2 -
            (SmoothForm.lichnerowiczDerivₗ θ 1 e₁.2).interior e₂.1 +
            (H_flux.interior e₁.1).interior e₂.1)
      map_add' := fun e₂ e₃ ↦ by
        refine Prod.ext (by simp) ?_
        simp only [Prod.fst_add, Prod.snd_add, map_add, SmoothForm.interior_add_field]
        abel
      map_smul' := fun c e₂ ↦ by
        refine Prod.ext (by simp) ?_
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, SmoothForm.interior_smul_field,
          RingHom.id_apply, smul_add, smul_sub] }
  map_add' e₁ e₂ := LinearMap.ext fun e₃ ↦ by
    refine Prod.ext (by simp) ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
      modLieDeriv_apply, SmoothForm.lieDeriv_add_field, SmoothForm.evalVectorField_add_right,
      add_smul, map_add, SmoothForm.interior_add, SmoothForm.interior_add_field]
    abel
  map_smul' c e₁ := LinearMap.ext fun e₂ ↦ by
    refine Prod.ext (by simp) ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      Prod.smul_fst, Prod.smul_snd, modLieDeriv_apply, SmoothForm.lieDeriv_smul_field,
      SmoothForm.evalVectorField_smul_right, map_smul, SmoothForm.interior_smul,
      SmoothForm.interior_smul_field, smul_assoc, smul_sub, smul_add]

/-- First projection of `twistedThetaDorfmanBracket`. -/
@[simp] theorem twistedThetaDorfmanBracket_fst (θ : SmoothForm I M ℝ 1)
    (H_flux : SmoothForm I M ℝ 3) (e₁ e₂ : GeneralizedTangentSection I M) :
    (twistedThetaDorfmanBracket θ H_flux e₁ e₂).1 =
      (LieAlgebroid.tangent I M).bracket e₁.1 e₂.1 := by rfl

/-- Second projection of `twistedThetaDorfmanBracket`. -/
@[simp] theorem twistedThetaDorfmanBracket_snd (θ : SmoothForm I M ℝ 1)
    (H_flux : SmoothForm I M ℝ 3) (e₁ e₂ : GeneralizedTangentSection I M) :
    (twistedThetaDorfmanBracket θ H_flux e₁ e₂).2 =
      modLieDeriv θ e₁.1 1 e₂.2 -
        (SmoothForm.lichnerowiczDerivₗ θ 1 e₁.2).interior e₂.1 +
        (H_flux.interior e₁.1).interior e₂.1 := by rfl

/-- The untwisted **`θ`-twisted Dorfman bracket** `e₁ ∘_θ e₂` (`H = 0`)
(`Dyn_Twister_Theta.tex`, §2.2, line 318). -/
def thetaDorfmanBracket (θ : SmoothForm I M ℝ 1) :
    GeneralizedTangentSection I M →ₗ[ℝ]
      GeneralizedTangentSection I M →ₗ[ℝ] GeneralizedTangentSection I M :=
  twistedThetaDorfmanBracket θ 0

/-- Relation `e₁ ∘_{θ, H} e₂ = e₁ ∘_θ e₂ + (0, i_{X₂} i_{X₁} H)` (`Dyn_Twister_Theta.tex`,
line 406). -/
theorem twistedThetaDorfmanBracket_eq_add_flux (θ : SmoothForm I M ℝ 1)
    (H_flux : SmoothForm I M ℝ 3) (e₁ e₂ : GeneralizedTangentSection I M) :
    twistedThetaDorfmanBracket θ H_flux e₁ e₂ =
      thetaDorfmanBracket θ e₁ e₂ + (0, (H_flux.interior e₁.1).interior e₂.1) := by
  refine Prod.ext (by simp [thetaDorfmanBracket]) ?_
  simp [thetaDorfmanBracket]

/-- The five axioms of a **`θ`-twisted Courant algebroid** on `TM ⊕ T^*M` with anchor
`courantAnchor`, pairing `courantPairing`, bracket `circ`, and differential `thetaCourantDiff θ`
(Proposition `prop:Courant-theta`, `Dyn_Twister_Theta.tex`, lines 324–334). -/
structure IsThetaCourantStructure (θ : SmoothForm I M ℝ 1)
    (circ : GeneralizedTangentSection I M →ₗ[ℝ]
      GeneralizedTangentSection I M →ₗ[ℝ] GeneralizedTangentSection I M) : Prop where
  /-- Axiom 1: `ρ(e₁ ∘ e₂) = [ρ(e₁), ρ(e₂)]`. -/
  anchor_bracket : ∀ e₁ e₂ : GeneralizedTangentSection I M,
    courantAnchor (circ e₁ e₂) =
      (LieAlgebroid.tangent I M).bracket (courantAnchor e₁) (courantAnchor e₂)
  /-- Axiom 2: `e₁ ∘ e₂ + e₂ ∘ e₁ = D_θ ⟨e₁, e₂⟩`. -/
  add_swap : ∀ e₁ e₂ : GeneralizedTangentSection I M,
    circ e₁ e₂ + circ e₂ e₁ = thetaCourantDiff θ (courantPairing e₁ e₂)
  /-- Axiom 3: `⟨e₁ ∘ e₂, e₃⟩ + ⟨e₂, e₁ ∘ e₃⟩ = L^θ_{ρ(e₁)} ⟨e₂, e₃⟩`. -/
  metric_invariance : ∀ e₁ e₂ e₃ : GeneralizedTangentSection I M,
    courantPairing (circ e₁ e₂) e₃ + courantPairing e₂ (circ e₁ e₃) =
      modLieDerivFun θ (courantAnchor e₁) (courantPairing e₂ e₃)
  /-- Axiom 4: left Loday–Jacobi identity `e₁ ∘ (e₂ ∘ e₃) = (e₁ ∘ e₂) ∘ e₃ + e₂ ∘ (e₁ ∘ e₃)`. -/
  leibniz_jacobi : ∀ e₁ e₂ e₃ : GeneralizedTangentSection I M,
    circ e₁ (circ e₂ e₃) = circ (circ e₁ e₂) e₃ + circ e₂ (circ e₁ e₃)
  /-- Axiom 5a: `D_θ f ∘ e₁ = 0`. -/
  diff_left : ∀ (f : C^∞⟮I, M; ℝ⟯) (e₁ : GeneralizedTangentSection I M),
    circ (thetaCourantDiff θ f) e₁ = 0
  /-- Axiom 5b: `e₁ ∘ D_θ f = D_θ ⟨e₁, D_θ f⟩`. -/
  diff_right : ∀ (e₁ : GeneralizedTangentSection I M) (f : C^∞⟮I, M; ℝ⟯),
    circ e₁ (thetaCourantDiff θ f) = thetaCourantDiff θ (courantPairing e₁ (thetaCourantDiff θ f))

/-- Axiom 1 for `twistedThetaDorfmanBracket θ H_flux`. -/
theorem courantAnchor_twistedThetaDorfmanBracket (θ : SmoothForm I M ℝ 1)
    (H_flux : SmoothForm I M ℝ 3) (e₁ e₂ : GeneralizedTangentSection I M) :
    courantAnchor (twistedThetaDorfmanBracket θ H_flux e₁ e₂) =
      (LieAlgebroid.tangent I M).bracket (courantAnchor e₁) (courantAnchor e₂) := by
  rw [courantAnchor_apply, courantAnchor_apply, courantAnchor_apply,
    twistedThetaDorfmanBracket_fst]

/-- Axiom 2 for `twistedThetaDorfmanBracket θ H_flux`:
`e₁ ∘_{θ, H} e₂ + e₂ ∘_{θ, H} e₁ = D_θ ⟨e₁, e₂⟩`. -/
theorem twistedThetaDorfmanBracket_add_swap (θ : SmoothForm I M ℝ 1)
    (H_flux : SmoothForm I M ℝ 3) (e₁ e₂ : GeneralizedTangentSection I M) :
    twistedThetaDorfmanBracket θ H_flux e₁ e₂ + twistedThetaDorfmanBracket θ H_flux e₂ e₁ =
      thetaCourantDiff θ (courantPairing e₁ e₂) := by
  refine Prod.ext ?_ ?_
  · have hskew := congrArg (LieAlgebroid.tangent I M).sectionsEquiv <|
      lie_skew ((LieAlgebroid.tangent I M).sectionsEquiv.symm e₁.1)
        ((LieAlgebroid.tangent I M).sectionsEquiv.symm e₂.1)
    simp only [map_neg, LieAlgebroid.sectionsEquiv_lie, LinearEquiv.apply_symm_apply] at hskew
    rw [Prod.fst_add, twistedThetaDorfmanBracket_fst, twistedThetaDorfmanBracket_fst,
      thetaCourantDiff_fst, ← hskew, neg_add_cancel]
  · have hpair : SmoothForm.ofFunction (courantPairing e₁ e₂) =
        e₁.2.interior e₂.1 + e₂.2.interior e₁.1 := by
      ext x v; rw [Subsingleton.elim v ![], SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
        courantPairing_apply, SmoothForm.add_toRoughForm, Pi.add_apply,
        ContinuousAlternatingMap.add_apply, SmoothForm.interior_apply, SmoothForm.interior_apply]
    rw [Prod.snd_add, twistedThetaDorfmanBracket_snd, twistedThetaDorfmanBracket_snd,
      thetaCourantDiff_snd, modLieDeriv_succ_eq_lichnerowiczDeriv_interior_add θ e₁.1 e₂.2,
      modLieDeriv_succ_eq_lichnerowiczDeriv_interior_add θ e₂.1 e₁.2,
      H_flux.interior_swap e₁.1 e₂.1, hpair, map_add]
    abel

/-- Right `C^∞(M)`-Leibniz rule for `twistedThetaDorfmanBracket`:
`e₁ ∘_{θ, H} (f • e₂) = f • (e₁ ∘_{θ, H} e₂) + (ρ(e₁) f) • e₂`. -/
theorem twistedThetaDorfmanBracket_smul_right (θ : SmoothForm I M ℝ 1)
    (H_flux : SmoothForm I M ℝ 3) (e₁ e₂ : GeneralizedTangentSection I M)
    (f : C^∞⟮I, M; ℝ⟯) :
    twistedThetaDorfmanBracket θ H_flux e₁ (f • e₂) =
      f • twistedThetaDorfmanBracket θ H_flux e₁ e₂ +
        (vectorFieldDerivation (courantAnchor e₁) f) • e₂ := by
  have htan : (LieAlgebroid.tangent I M).anchorDeriv e₁.1 f =
      vectorFieldDerivation (courantAnchor e₁) f := by
    ext x; rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply,
      courantAnchor_apply, ContMDiffSection.vectorFieldDerivation_apply_apply]
  refine Prod.ext (by simp [htan]) ?_
  simp only [twistedThetaDorfmanBracket_snd, Prod.smul_fst, Prod.smul_snd, Prod.snd_add,
    courantAnchor_apply, modLieDeriv_smul_contMDiffMap, SmoothForm.interior_smul_contMDiffMap_field,
    smul_sub, smul_add]
  abel

omit [FiniteDimensional ℝ E] in
private lemma interior_oneForm_wedge_oneForm (θ ξ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (SmoothForm.wedge θ ξ).interior X =
      SmoothForm.evalVectorField θ X • ξ - SmoothForm.evalVectorField ξ X • θ := by
  ext x v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  have hcons : Matrix.vecCons (X x) ![v 0] = ![X x, v 0] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hv, SmoothForm.interior_apply, hcons, SmoothForm.wedge_apply_one_one,
    Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
    SmoothForm.smul_contMDiffMap_apply, SmoothForm.smul_contMDiffMap_apply, smul_eq_mul,
    smul_eq_mul, SmoothForm.evalVectorField_apply, SmoothForm.evalVectorField_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec]
  ring

/-- Relation between `twistedThetaDorfmanBracket` and `TauCeti.twistedDorfmanBracket`:
`(e₁ ∘_{θ, H} e₂).2 = (⟦e₁, e₂⟧_H).2 - θ(X₁) • ξ₂ + θ(X₂) • ξ₁ - ξ₁(X₂) • θ`. -/
theorem twistedThetaDorfmanBracket_snd_eq_twistedDorfmanBracket (θ : SmoothForm I M ℝ 1)
    (H_flux : SmoothForm I M ℝ 3) (e₁ e₂ : GeneralizedTangentSection I M) :
    (twistedThetaDorfmanBracket θ H_flux e₁ e₂).2 =
      (twistedDorfmanBracket H_flux e₁ e₂).2 - SmoothForm.evalVectorField θ e₁.1 • e₂.2 +
        SmoothForm.evalVectorField θ e₂.1 • e₁.2 - SmoothForm.evalVectorField e₁.2 e₂.1 • θ := by
  have hcast : LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
      (show 1 + 1 = 1 + 1 by omega) (SmoothForm.wedge θ e₁.2) = SmoothForm.wedge θ e₁.2 := rfl
  rw [twistedThetaDorfmanBracket_snd, twistedDorfmanBracket_snd, modLieDeriv_apply,
    SmoothForm.lichnerowiczDerivₗ_def, hcast, SmoothForm.interior_sub,
    interior_oneForm_wedge_oneForm]
  abel

/-- Axiom 3 for `twistedThetaDorfmanBracket θ H_flux`:
`⟨e₁ ∘_{θ, H} e₂, e₃⟩ + ⟨e₂, e₁ ∘_{θ, H} e₃⟩ = L^θ_{ρ(e₁)} ⟨e₂, e₃⟩`. -/
theorem courantPairing_twistedThetaDorfmanBracket (θ : SmoothForm I M ℝ 1)
    (H_flux : SmoothForm I M ℝ 3) (e₁ e₂ e₃ : GeneralizedTangentSection I M) :
    courantPairing (twistedThetaDorfmanBracket θ H_flux e₁ e₂) e₃ +
        courantPairing e₂ (twistedThetaDorfmanBracket θ H_flux e₁ e₃) =
      modLieDerivFun θ (courantAnchor e₁) (courantPairing e₂ e₃) := by
  ext x
  have h0 := congrArg (· x) (vectorFieldDerivation_courantPairing H_flux e₁ e₂ e₃)
  rw [ContMDiffMap.coe_add, Pi.add_apply, courantPairing_def, courantPairing_def,
     twistedThetaDorfmanBracket_fst, twistedThetaDorfmanBracket_fst,
    twistedThetaDorfmanBracket_snd_eq_twistedDorfmanBracket,
    twistedThetaDorfmanBracket_snd_eq_twistedDorfmanBracket]
  rw [ContMDiffMap.coe_add, Pi.add_apply, courantPairing_def, courantPairing_def,
    twistedDorfmanBracket_fst, twistedDorfmanBracket_fst] at h0
  simp only [map_sub, map_add, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    ContMDiffSection.coe_sub, ContMDiffSection.coe_add, ContMDiffSection.smul_apply,
    Pi.sub_apply, Pi.add_apply, sub_apply, add_apply, smul_apply, smul_eq_mul,
    modLieDerivFun_apply, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.mul_apply,
    courantPairing_def, SmoothForm.evalVectorField_apply, courantAnchor_apply] at h0 ⊢
  linarith

/-- Axiom 5a for `twistedThetaDorfmanBracket θ H_flux` when `θ` is closed:
`D_θ f ∘_{θ, H} e₁ = 0`. -/
theorem twistedThetaDorfmanBracket_thetaCourantDiff_left {θ : SmoothForm I M ℝ 1}
    (hθ : θ.IsClosed) (H_flux : SmoothForm I M ℝ 3) (f : C^∞⟮I, M; ℝ⟯)
    (e₁ : GeneralizedTangentSection I M) :
    twistedThetaDorfmanBracket θ H_flux (thetaCourantDiff θ f) e₁ = 0 := by
  have hd2 : SmoothForm.lichnerowiczDerivₗ θ 1
      (SmoothForm.lichnerowiczDerivₗ θ 0 (SmoothForm.ofFunction f)) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (SmoothForm.lichnerowiczDerivₗ_comp_lichnerowiczDerivₗ_of_isClosed hθ 0)
        (SmoothForm.ofFunction f)
  refine Prod.ext (by simp) ?_
  rw [twistedThetaDorfmanBracket_snd, thetaCourantDiff_fst, thetaCourantDiff_snd,
    modLieDeriv_zero_field, hd2, SmoothForm.interior_zero, SmoothForm.interior_zero_field,
    SmoothForm.interior_zero, sub_zero, add_zero, Prod.snd_zero]

/-- Axiom 5b for `twistedThetaDorfmanBracket θ H_flux` when `θ` is closed:
`e₁ ∘_{θ, H} D_θ f = D_θ ⟨e₁, D_θ f⟩`. -/
theorem twistedThetaDorfmanBracket_thetaCourantDiff_right {θ : SmoothForm I M ℝ 1}
    (hθ : θ.IsClosed) (H_flux : SmoothForm I M ℝ 3) (e₁ : GeneralizedTangentSection I M)
    (f : C^∞⟮I, M; ℝ⟯) :
    twistedThetaDorfmanBracket θ H_flux e₁ (thetaCourantDiff θ f) =
      thetaCourantDiff θ (courantPairing e₁ (thetaCourantDiff θ f)) := by
  refine Prod.ext (by simp) ?_
  rw [twistedThetaDorfmanBracket_snd, thetaCourantDiff_fst, thetaCourantDiff_snd,
    thetaCourantDiff_snd, SmoothForm.interior_zero_field, SmoothForm.interior_zero_field,
    sub_zero, add_zero, modLieDeriv_lichnerowiczDeriv_comm hθ e₁.1 0 (SmoothForm.ofFunction f),
    courantPairing_thetaCourantDiff_right, modLieDeriv_ofFunction, courantAnchor_apply,
    modLieDerivFun_apply]

private lemma theta_flux_jacobiator_eq_lichnerowiczDeriv_interior (θ : SmoothForm I M ℝ 1)
    (H_flux : SmoothForm I M ℝ 3) (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    modLieDeriv θ X 1 ((H_flux.interior Y).interior Z) +
      (H_flux.interior X).interior ((LieAlgebroid.tangent I M).bracket Y Z) +
      (SmoothForm.lichnerowiczDerivₗ θ 1 ((H_flux.interior X).interior Y)).interior Z -
      (H_flux.interior ((LieAlgebroid.tangent I M).bracket X Y)).interior Z -
      modLieDeriv θ Y 1 ((H_flux.interior X).interior Z) -
      (H_flux.interior Y).interior ((LieAlgebroid.tangent I M).bracket X Z) =
      (((SmoothForm.lichnerowiczDerivₗ θ 3 H_flux).interior X).interior Y).interior Z := by
  have hLY : (modLieDeriv θ Y 2 (H_flux.interior X)).interior Z =
      ((SmoothForm.lichnerowiczDerivₗ θ 2 (H_flux.interior X)).interior Y).interior Z +
        (SmoothForm.lichnerowiczDerivₗ θ 1 ((H_flux.interior X).interior Y)).interior Z := by
    rw [modLieDeriv_succ_eq_lichnerowiczDeriv_interior_add θ Y (H_flux.interior X),
      SmoothForm.interior_add, add_comm]
  have hdHX : ((modLieDeriv θ X 3 H_flux).interior Y).interior Z =
      (((SmoothForm.lichnerowiczDerivₗ θ 3 H_flux).interior X).interior Y).interior Z +
        ((SmoothForm.lichnerowiczDerivₗ θ 2 (H_flux.interior X)).interior Y).interior Z := by
    rw [modLieDeriv_succ_eq_lichnerowiczDeriv_interior_add θ X H_flux, SmoothForm.interior_add,
      SmoothForm.interior_add, add_comm]
  have h2Z : (modLieDeriv θ X 2 (H_flux.interior Y)).interior Z =
      (H_flux.interior ((LieAlgebroid.tangent I M).bracket X Y)).interior Z +
        ((modLieDeriv θ X 3 H_flux).interior Y).interior Z := by
    have hc := modLieDeriv_interior_comm θ X Y H_flux
    rw [sub_eq_iff_eq_add.mp hc, SmoothForm.interior_add]
  have hc1 := sub_eq_iff_eq_add.mp (modLieDeriv_interior_comm θ X Z (H_flux.interior Y))
  have hc2 := sub_eq_iff_eq_add.mp (modLieDeriv_interior_comm θ Y Z (H_flux.interior X))
  rw [hc1, hc2, eq_sub_of_add_eq' hLY.symm, eq_sub_of_add_eq' hdHX.symm, h2Z]
  abel

/-- **Exact `d_θ H` Loday–Jacobiator defect** (`Dyn_Twister_Theta.tex`, §2.2, lines 427–459):
when `dθ = 0`, the Loday–Jacobiator of `∘_{θ, H}` equals `(0, i_{X₃} i_{X₂} i_{X₁} (d_θ H))`. -/
theorem twistedThetaDorfmanBracket_jacobiator {θ : SmoothForm I M ℝ 1} (hθ : θ.IsClosed)
    (H_flux : SmoothForm I M ℝ 3) (e₁ e₂ e₃ : GeneralizedTangentSection I M) :
    twistedThetaDorfmanBracket θ H_flux e₁ (twistedThetaDorfmanBracket θ H_flux e₂ e₃) -
      twistedThetaDorfmanBracket θ H_flux (twistedThetaDorfmanBracket θ H_flux e₁ e₂) e₃ -
      twistedThetaDorfmanBracket θ H_flux e₂ (twistedThetaDorfmanBracket θ H_flux e₁ e₃) =
      (0, (((SmoothForm.lichnerowiczDerivₗ θ 3 H_flux).interior (courantAnchor e₁)).interior
        (courantAnchor e₂)).interior (courantAnchor e₃)) := by
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, twistedThetaDorfmanBracket_fst]
    rw [(LieAlgebroid.tangent I M).bracket_bracket]; abel
  · rcases e₁ with ⟨X, α⟩; rcases e₂ with ⟨Y, β⟩; rcases e₃ with ⟨Z, γ⟩
    have hd2α : SmoothForm.lichnerowiczDerivₗ θ 2
        (SmoothForm.lichnerowiczDerivₗ θ 1 α) = 0 := by
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
        LinearMap.congr_fun (SmoothForm.lichnerowiczDerivₗ_comp_lichnerowiczDerivₗ_of_isClosed hθ 1)
          α
    have hd_iYdα : SmoothForm.lichnerowiczDerivₗ θ 1
        ((SmoothForm.lichnerowiczDerivₗ θ 1 α).interior Y) =
        modLieDeriv θ Y 2 (SmoothForm.lichnerowiczDerivₗ θ 1 α) := by
      rw [modLieDeriv_succ_eq_lichnerowiczDeriv_interior_add, hd2α, SmoothForm.interior_zero,
        add_zero]
    have hcomm_γ := (modLieDeriv_comm hθ X Y γ).symm
    have hc1 := sub_eq_iff_eq_add.mp
      (modLieDeriv_interior_comm θ X Z (SmoothForm.lichnerowiczDerivₗ θ 1 β))
    have hc2 := sub_eq_iff_eq_add.mp
      (modLieDeriv_interior_comm θ Y Z (SmoothForm.lichnerowiczDerivₗ θ 1 α))
    simp only [Prod.snd_sub, twistedThetaDorfmanBracket_fst, twistedThetaDorfmanBracket_snd,
      courantAnchor_apply, map_add, map_sub, SmoothForm.interior_add, SmoothForm.interior_sub]
    rw [← modLieDeriv_lichnerowiczDeriv_comm hθ X 1 β, hd_iYdα, hc1, hc2, hcomm_γ,
      ← theta_flux_jacobiator_eq_lichnerowiczDeriv_interior θ H_flux X Y Z]
    abel

/-- **Proposition `prop:Courant-theta`** (`Dyn_Twister_Theta.tex`, lines 324–401):
for any closed `1`-form `θ`, `(TM ⊕ T^*M, ρ, ⟨·, ·⟩, ∘_θ, D_θ)` is a `θ`-twisted Courant
algebroid. -/
theorem isThetaCourantStructure_thetaDorfmanBracket {θ : SmoothForm I M ℝ 1} (hθ : θ.IsClosed) :
    IsThetaCourantStructure θ (thetaDorfmanBracket θ) where
  anchor_bracket := courantAnchor_twistedThetaDorfmanBracket θ 0
  add_swap := twistedThetaDorfmanBracket_add_swap θ 0
  metric_invariance := courantPairing_twistedThetaDorfmanBracket θ 0
  leibniz_jacobi e₁ e₂ e₃ := by
    have hj := twistedThetaDorfmanBracket_jacobiator hθ 0 e₁ e₂ e₃
    rw [map_zero, SmoothForm.interior_zero, SmoothForm.interior_zero, SmoothForm.interior_zero,
      show ((0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯), (0 : SmoothForm I M ℝ 1)) = 0 from rfl,
      sub_sub, sub_eq_zero] at hj
    exact hj
  diff_left := twistedThetaDorfmanBracket_thetaCourantDiff_left hθ 0
  diff_right := twistedThetaDorfmanBracket_thetaCourantDiff_right hθ 0

/-- **Proposition around `\eqref{closedH}`** (`Dyn_Twister_Theta.tex`, lines 411–461):
on a Hausdorff manifold with `dθ = 0`, `(TM ⊕ T^*M, ρ, ⟨·, ·⟩, ∘_{θ, H}, D_θ)` is a `θ`-Courant
algebroid if and only if `d_θ H = 0`. -/
theorem isThetaCourantStructure_twistedThetaDorfmanBracket_iff [T2Space M]
    {θ : SmoothForm I M ℝ 1} (hθ : θ.IsClosed) (H_flux : SmoothForm I M ℝ 3) :
    IsThetaCourantStructure θ (twistedThetaDorfmanBracket θ H_flux) ↔
      SmoothForm.lichnerowiczDerivₗ θ 3 H_flux = 0 := by
  constructor
  · intro hC
    apply smoothForm_eq_zero_of_forall_interior_eq_zero; intro X
    apply smoothForm_eq_zero_of_forall_interior_eq_zero; intro Y
    apply smoothForm_eq_zero_of_forall_interior_eq_zero; intro Z
    have hj := twistedThetaDorfmanBracket_jacobiator hθ H_flux (X, 0) (Y, 0) (Z, 0)
    rw [hC.leibniz_jacobi (X, 0) (Y, 0) (Z, 0), sub_sub, sub_self] at hj
    simpa using (congrArg Prod.snd hj).symm
  · intro hH
    refine
      { anchor_bracket := courantAnchor_twistedThetaDorfmanBracket θ H_flux
        add_swap := twistedThetaDorfmanBracket_add_swap θ H_flux
        metric_invariance := courantPairing_twistedThetaDorfmanBracket θ H_flux
        leibniz_jacobi := fun e₁ e₂ e₃ ↦ by
          have hj := twistedThetaDorfmanBracket_jacobiator hθ H_flux e₁ e₂ e₃
          rw [hH, SmoothForm.interior_zero, SmoothForm.interior_zero, SmoothForm.interior_zero,
            show ((0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
              (0 : SmoothForm I M ℝ 1)) = 0 from rfl,
            sub_sub, sub_eq_zero] at hj
          exact hj
        diff_left := twistedThetaDorfmanBracket_thetaCourantDiff_left hθ H_flux
        diff_right := twistedThetaDorfmanBracket_thetaCourantDiff_right hθ H_flux }

end ThetaCourant

/-! ### Dirac structures, bivector graphs, and `θ`-almost twisted Poisson structures -/

section DiracAndThetaATP

variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M]

/-- Fiberwise subspace `L(x) ⊆ T_x M × T^*_x M` spanned by global sections of `L`. -/
def courantFiberSubspace (L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)) (x : M) :
    Submodule ℝ (TangentSpace I x × (TangentSpace I x →L[ℝ] ℝ)) where
  carrier := { p | ∃ e ∈ L, (e.1 x, SmoothForm.degreeOneEquiv e.2 x) = p }
  zero_mem' := ⟨0, L.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
    refine ⟨e₁ + e₂, L.add_mem he₁ he₂, ?_⟩
    ext <;> simp
  smul_mem' := by
    rintro c _ ⟨e, he, rfl⟩
    refine ⟨ContMDiffMap.const c • e, L.smul_mem _ he, ?_⟩
    refine Prod.ext ?_ ?_
    · rw [Prod.smul_fst, ContMDiffSection.smul_apply]; rfl
    · ext v
      rw [Prod.smul_snd, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
        ContMDiffSection.smul_apply]; rfl

omit [FiniteDimensional ℝ E] in
/-- Membership characterization for `courantFiberSubspace`. -/
@[simp] theorem mem_courantFiberSubspace_iff
    (L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)) (x : M)
    (p : TangentSpace I x × (TangentSpace I x →L[ℝ] ℝ)) :
    p ∈ courantFiberSubspace L x ↔
      ∃ e ∈ L, (e.1 x, SmoothForm.degreeOneEquiv e.2 x) = p :=
  Iff.rfl

/-- **Definition of a Dirac structure in `(E, ∘_{θ, H})`** (`Dyn_Twister_Theta.tex`, §2.2,
lines 463–472): `L` is isotropic (`⟨L, L⟩ = 0`), has maximal fiberwise rank
`dim L_x = dim E = ½ rank(TM ⊕ T^*M)`, and its sections are closed under `∘_{θ, H}`. -/
structure IsThetaDiracSubbundle (θ : SmoothForm I M ℝ 1) (H_flux : SmoothForm I M ℝ 3)
    (L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)) : Prop where
  /-- Ambient `(E, ∘_{θ, H})` is a `θ`-twisted Courant algebroid (`dθ = 0` and `d_θ H = 0`). -/
  isCourant : IsThetaCourantStructure θ (twistedThetaDorfmanBracket θ H_flux)
  /-- `(i)` Isotropy `⟨e₁, e₂⟩ = 0` for all `e₁, e₂ ∈ L`. -/
  isIsotropic : IsCourantIsotropic L
  /-- `(i)` Maximal rank `finrank(L_x) = finrank(E) = ½ finrank(T_x M ⊕ T^*_x M)`. -/
  hasMaximalRank : ∀ x : M, Module.finrank ℝ (courantFiberSubspace L x) = Module.finrank ℝ E
  /-- `(ii)` Involutive closure under `∘_{θ, H}`. -/
  closed_under_bracket : ∀ ⦃e₁ e₂ : GeneralizedTangentSection I M⦄,
    e₁ ∈ L → e₂ ∈ L → twistedThetaDorfmanBracket θ H_flux e₁ e₂ ∈ L

section GraphDirac

variable [T2Space M] [BoundarylessManifold I M]
  {Λ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- `C^∞(M)`-linear graph embedding `ξ ↦ (Λ♯ ξ, ξ)` into `Γ(TM ⊕ T^*M)`. -/
def bivectorGraphInclusion (hΛ : Λ.IsAlternatingBiderivation) :
    SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] GeneralizedTangentSection I M where
  toFun ξ := (hΛ.oneFormField ξ, ξ)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- **Graph `L_Λ = {(Λ♯ ξ, ξ) | ξ ∈ Ω¹(M)}`** (`Dyn_Twister_Theta.tex`, §2.2, lines 474–480). -/
def bivectorGraph (hΛ : Λ.IsAlternatingBiderivation) :
    Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M) :=
  LinearMap.range (bivectorGraphInclusion hΛ)

/-- Membership in `bivectorGraph hΛ`: `e ∈ L_Λ ↔ e.1 = Λ♯(e.2)`. -/
@[simp] theorem mem_bivectorGraph_iff (hΛ : Λ.IsAlternatingBiderivation)
    (e : GeneralizedTangentSection I M) :
    e ∈ bivectorGraph hΛ ↔ e.1 = hΛ.oneFormField e.2 := by
  constructor
  · rintro ⟨ξ, rfl⟩; rfl
  · intro he; exact ⟨e.2, Prod.ext he.symm rfl⟩

/-- `L_Λ` is always Courant-isotropic (`Dyn_Twister_Theta.tex`, lines 481–488). -/
theorem isCourantIsotropic_bivectorGraph (hΛ : Λ.IsAlternatingBiderivation) :
    IsCourantIsotropic (bivectorGraph hΛ) := by
  rw [isCourantIsotropic_iff]
  intro e₁ he₁ e₂ he₂
  rw [mem_bivectorGraph_iff] at he₁ he₂
  ext x
  rw [courantPairing_def, he₁, he₂, ← hΛ.oneFormPairing_apply, ← hΛ.oneFormPairing_apply,
    hΛ.oneFormPairing_skew e₁.2 e₂.2, ContMDiffMap.coe_neg, Pi.neg_apply, add_neg_cancel,
    ContMDiffMap.coe_zero, Pi.zero_apply]

/-- `L_Λ` has maximal fiberwise rank `dim(L_Λ)_x = dim E` at every point `x : M`
(`Dyn_Twister_Theta.tex`, line 481). -/
theorem finrank_courantFiberSubspace_bivectorGraph (hΛ : Λ.IsAlternatingBiderivation) (x : M) :
    Module.finrank ℝ (courantFiberSubspace (bivectorGraph hΛ) x) = Module.finrank ℝ E := by
  let f : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ]
      TangentSpace I x × (TangentSpace I x →L[ℝ] ℝ) :=
    (hΛ.sharpAt x).toLinearMap.prod LinearMap.id
  have hf_inj : Function.Injective f := fun ξ₁ ξ₂ h ↦ congrArg Prod.snd h
  have hsub : courantFiberSubspace (bivectorGraph hΛ) x = LinearMap.range f := by
    ext ⟨v, ξ⟩
    constructor
    · rintro ⟨e, he, hval⟩
      rw [mem_bivectorGraph_iff] at he
      have h1 : e.1 x = v := congrArg Prod.fst hval
      have h2 : SmoothForm.degreeOneEquiv e.2 x = ξ := congrArg Prod.snd hval
      refine ⟨ξ, Prod.ext ?_ rfl⟩
      change hΛ.sharpAt x ξ = v
      rw [← h2, ← hΛ.oneFormField_apply, ← he, h1]
    · rintro ⟨ξ, hval⟩
      obtain ⟨s, hs⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
        (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) ∞ x ξ
      rw [ContMDiffSection.evalLinearMap_apply] at hs
      let α : SmoothForm I M ℝ 1 := SmoothForm.degreeOneEquiv.symm s
      have hα : SmoothForm.degreeOneEquiv α x = ξ := by
        dsimp only [α]; rw [LinearEquiv.apply_symm_apply, hs]
      refine ⟨(hΛ.oneFormField α, α), (mem_bivectorGraph_iff hΛ _).mpr rfl, ?_⟩
      rw [hΛ.oneFormField_apply, hα]
      exact hval
  have htan : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
    TauCeti.finrank_tangentSpace x
  have hdual : Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ) = Module.finrank ℝ E := by
    let : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
    have heq := (LinearMap.toContinuousLinearMap :
      Module.Dual ℝ (TangentSpace I x) ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ)).finrank_eq
    rw [← heq, Subspace.dual_finrank_eq, htan]
  rw [hsub, LinearMap.finrank_range_of_inj hf_inj, hdual]

private lemma evalVectorField_oneFormField_eq_oneFormPairing
    (hΛ : Λ.IsAlternatingBiderivation) (α β : SmoothForm I M ℝ 1) :
    SmoothForm.evalVectorField α (hΛ.oneFormField β) = hΛ.oneFormPairing β α := by
  ext x; rw [SmoothForm.evalVectorField_apply, hΛ.oneFormPairing_apply]

/-- Second component of `(Λ♯ α, α) ∘_{θ, H} (Λ♯ β, β)` equals the `(H, θ)`-twisted Koszul
expression `[α, β]_K + i_{Λ♯ β} i_{Λ♯ α} H + Λ(α, β) • θ - θ(Λ♯ α) • β + θ(Λ♯ β) • α`. -/
theorem twistedThetaDorfmanBracket_bivectorGraph_snd (hΛ : Λ.IsAlternatingBiderivation)
    (θ : SmoothForm I M ℝ 1) (H_flux : SmoothForm I M ℝ 3) (α β : SmoothForm I M ℝ 1) :
    (twistedThetaDorfmanBracket θ H_flux (hΛ.oneFormField α, α) (hΛ.oneFormField β, β)).2 =
      hΛ.oneFormKoszulBracket α β +
        (H_flux.interior (hΛ.oneFormField α)).interior (hΛ.oneFormField β) +
        hΛ.oneFormPairing α β • θ -
        SmoothForm.evalVectorField θ (hΛ.oneFormField α) • β +
        SmoothForm.evalVectorField θ (hΛ.oneFormField β) • α := by
  rw [twistedThetaDorfmanBracket_snd_eq_twistedDorfmanBracket, twistedDorfmanBracket_snd,
    ← hΛ.oneFormKoszulBracket_eq_lieDeriv_sub_interior,
    evalVectorField_oneFormField_eq_oneFormPairing hΛ α β,
    hΛ.oneFormPairing_skew β α, neg_smul]
  abel

/-- **Proposition `dirac`** (`Dyn_Twister_Theta.tex`, §2.2, lines 490–534):
let `θ` be a closed `1`-form and `H` a `3`-form with `d_θ H = 0`, and assume `Λ♯(θ) = 0`.
Then the graph `L_Λ` is a Dirac structure for `∘_{θ, H}` if and only if `½[Λ, Λ] = Λ♯(H)`. -/
theorem isThetaDiracSubbundle_bivectorGraph_iff (hΛ : Λ.IsAlternatingBiderivation)
    {θ : SmoothForm I M ℝ 1} (hθ : θ.IsClosed)
    {H_flux : SmoothForm I M ℝ 3} (hH : SmoothForm.lichnerowiczDerivₗ θ 3 H_flux = 0)
    (hΛθ : hΛ.oneFormField θ = 0) :
    IsThetaDiracSubbundle θ H_flux (bivectorGraph hΛ) ↔
      hΛ.schoutenBivector = hΛ.sharpForm 3 H_flux := by
  have hθ_eval (γ : SmoothForm I M ℝ 1) :
      SmoothForm.evalVectorField θ (hΛ.oneFormField γ) = 0 := by
    rw [evalVectorField_oneFormField_eq_oneFormPairing hΛ θ γ,
      hΛ.oneFormPairing_skew γ θ]
    ext x
    rw [ContMDiffMap.coe_neg, Pi.neg_apply, hΛ.oneFormPairing_apply, hΛθ,
      ContMDiffSection.coe_zero, Pi.zero_apply, map_zero, neg_zero, ContMDiffMap.coe_zero,
      Pi.zero_apply]
  rw [hΛ.schoutenBivector_eq_sharpForm_iff]
  constructor
  · intro hD α β
    have hmem := hD.closed_under_bracket ((mem_bivectorGraph_iff hΛ (hΛ.oneFormField α, α)).mpr rfl)
      ((mem_bivectorGraph_iff hΛ (hΛ.oneFormField β, β)).mpr rfl)
    rw [mem_bivectorGraph_iff, twistedThetaDorfmanBracket_fst,
      twistedThetaDorfmanBracket_bivectorGraph_snd, hθ_eval α, hθ_eval β, zero_smul, zero_smul,
      sub_zero, add_zero, map_add, map_add, map_smul, hΛθ, smul_zero, add_zero] at hmem
    rw [hΛ.schoutenDefect_def, hmem]; abel
  · intro hsch
    refine
      { isCourant := (isThetaCourantStructure_twistedThetaDorfmanBracket_iff hθ H_flux).mpr hH
        isIsotropic := isCourantIsotropic_bivectorGraph hΛ
        hasMaximalRank := finrank_courantFiberSubspace_bivectorGraph hΛ
        closed_under_bracket := by
          rintro e₁ e₂ ⟨α, rfl⟩ ⟨β, rfl⟩
          rw [mem_bivectorGraph_iff]
          change (LieAlgebroid.tangent I M).bracket (hΛ.oneFormField α) (hΛ.oneFormField β) =
            hΛ.oneFormField (twistedThetaDorfmanBracket θ H_flux (hΛ.oneFormField α, α)
              (hΛ.oneFormField β, β)).2
          rw [twistedThetaDorfmanBracket_bivectorGraph_snd, hθ_eval α, hθ_eval β, zero_smul,
            zero_smul, sub_zero, add_zero, map_add, map_add, map_smul, hΛθ, smul_zero, add_zero]
          have h0 := hsch α β
          rw [hΛ.schoutenDefect_def] at h0
          exact sub_eq_iff_eq_add'.mp h0 }

end GraphDirac

end DiracAndThetaATP

section ThetaATPStruct

variable {E H_mod : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod]

/-- **Definition `def_theta_alP` (`θ`-almost twisted Poisson structure)**
(`Dyn_Twister_Theta.tex`, §2.2, lines 537–543, together with the standing constant-rank assumption
on line 285): a triple `(Λ, H, θ)` consisting of a constant-rank smooth bivector field `Λ`, a
smooth `3`-form `H`, and a smooth `1`-form `θ` satisfying
`dθ = 0`, `Λ♯(θ) = 0`, `½[Λ, Λ] = Λ♯(H)`, and `d_θ H = 0` (`dH = θ ∧ H`). -/
@[ext]
structure ThetaATP (I : ModelWithCorners ℝ E H_mod) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] where
  /-- Underlying alternating biderivation `Λ` on `C^∞(M)`. -/
  bivector : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯
  /-- Proof that `bivector` is an alternating `ℝ`-biderivation. -/
  isBivector : bivector.IsAlternatingBiderivation
  /-- Standing constant-rank condition on `D = im Λ♯` (`Dyn_Twister_Theta.tex`, line 285). -/
  hasConstantRank : isBivector.HasConstantRank
  /-- Background `3`-form flux `H ∈ Ω³(M)`. -/
  flux : SmoothForm I M ℝ 3
  /-- Lee / twist `1`-form `θ ∈ Ω¹(M)`. -/
  leeForm : SmoothForm I M ℝ 1
  /-- `dθ = 0`. -/
  isClosed_leeForm : leeForm.IsClosed
  /-- `Λ♯(θ) = 0`. -/
  sharp_leeForm : isBivector.oneFormField leeForm = 0
  /-- `½[Λ, Λ] = Λ♯(H)`. -/
  schouten_eq : isBivector.schoutenBivector = isBivector.sharpForm 3 flux
  /-- `d_θ H = 0`, i.e., `dH = θ ∧ H`. -/
  lichnerowicz_flux : SmoothForm.lichnerowiczDerivₗ leeForm 3 flux = 0

/-- Every `ThetaATP` structure has a Dirac graph `L_Λ` inside `(TM ⊕ T^*M, ∘_{θ, H})`. -/
theorem ThetaATP.isThetaDiracSubbundle_bivectorGraph {I : ModelWithCorners ℝ E H_mod} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M] (S : ThetaATP I M) :
    IsThetaDiracSubbundle S.leeForm S.flux (bivectorGraph S.isBivector) :=
  (isThetaDiracSubbundle_bivectorGraph_iff S.isBivector S.isClosed_leeForm S.lichnerowicz_flux
    S.sharp_leeForm).mpr S.schouten_eq

end ThetaATPStruct

end Papers.arxiv_2608_09306
