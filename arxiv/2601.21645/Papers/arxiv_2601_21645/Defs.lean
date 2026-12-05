module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Data.Fin.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Shahverdi, Giovanni Luca Marchetti,
   Georg Bökman, Kathlén Kohn, "Identifiable Equivariant Networks are Layerwise Equivariant",
   arXiv:2601.21645 (v2), https://arxiv.org/abs/2601.21645. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Formalism of Deep Models, Submodels, Symmetries, Identifiability, and Equivariance

This module formalizes Section 3 of *Identifiable Equivariant Networks
are Layerwise Equivariant* (`arXiv:2601.21645v2`), covering deep parametric models, submodels and
their commutative layer diagrams, latent symmetry groups, identifiability, weak identifiability,
end-to-end equivariance, and both endpoint and generalized layerwise adjunction properties.

## Main declarations

- `Papers.arxiv_2601_21645.DeepModel`, `DeepModel.Param`, `DeepModel.evalUpTo`, `DeepModel.eval`:
  depth-`L` parametric model and sequential layer composition.
- `Papers.arxiv_2601_21645.Submodel`, `Submodel.refl`, `Submodel.eval_liftParam`:
  submodel diagrams and end-to-end function agreement.
- `Papers.arxiv_2601_21645.LatentSymmetry`, `LatentSymmetry.toPermHom`,
  `LatentSymmetry.toPermHom_zero`, `LatentSymmetry.toPermHom_last`, `SymmSubmodel`,
  `SymmSubmodel.refl`: latent space symmetry actions as homomorphisms into `Equiv.Perm` with
  trivial endpoints and equivariant submodel embeddings.
- `Papers.arxiv_2601_21645.IsIdentifiable`, `IsWeaklyIdentifiable`,
  `IsWeaklyIdentifiableIn`, `IsIdentifiable.isWeaklyIdentifiable`:
  identifiability and weak identifiability.
- `Papers.arxiv_2601_21645.IsEquivariant`, `IsLayerEquivariant`, `HasEndpointAdjunction`,
  `HasLayerwiseAdjunction`: end-to-end and layerwise equivariance and adjunction properties.

## Source correspondence

From `Main_icml_camera_ready.tex` (`arXiv:2601.21645v2`):

- `\label{def:deepmodel}`: `DeepModel`, `DeepModel.Param`, `DeepModel.evalUpTo`, `DeepModel.eval`.
- `\label{def:submodel}`: `Submodel`, `Submodel.refl`, `Submodel.eval_liftParam`.
- `\label{sec:symmiden}`, `\label{eq:gammaequiv}`: `LatentSymmetry`, `LatentSymmetry.toPermHom`,
  `LatentSymmetry.toPermHom_zero`, `LatentSymmetry.toPermHom_last`, `SymmSubmodel`.
- `\label{defn:identii}`, `\label{eq:symmlat}`: `IsIdentifiable`.
- `\label{def:weak_ident}`: `IsWeaklyIdentifiable`, `IsWeaklyIdentifiableIn`,
  `IsIdentifiable.isWeaklyIdentifiable`.
- `\label{sec:euqiv}`, `\label{eq:adjunct}`: `IsEquivariant`, `IsLayerEquivariant`,
  `HasEndpointAdjunction`, `SubmodelHasEndpointAdjunction`.
- `\label{rem:adjunct}`, `\label{eq:adjunct_all}`: `HasLayerwiseAdjunction`,
  `SubmodelHasLayerwiseAdjunction`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_21645

universe u v w

/-! ### Action Application and Index Helpers -/

/-- Apply an explicit `MulAction G X` to `(g, x)` without requiring a global typeclass instance. -/
def actSmul {G : Type*} {X : Type*} [Monoid G] (act : MulAction G X) (g : G) (x : X) : X :=
  @SMul.smul G X act.toSMul g x

lemma actSmul_def {G X : Type*} [Monoid G] (act : MulAction G X) (g : G) (x : X) :
    actSmul act g x = @SMul.smul G X act.toSMul g x := by rfl

/-- Identity element law for `actSmul`. -/
lemma actSmul_one {G X : Type*} [Monoid G] (act : MulAction G X) (x : X) :
    actSmul act 1 x = x := by
  rw [actSmul_def]
  exact act.one_smul x

/-- Multiplicative associativity law for `actSmul`. -/
lemma actSmul_mul {G X : Type*} [Monoid G] (act : MulAction G X) (g h : G) (x : X) :
    actSmul act (g * h) x = actSmul act g (actSmul act h x) := by
  simp only [actSmul_def]
  exact act.mul_smul g h x

/-- Left cancellation `g⁻¹ • (g • x) = x` for `actSmul`. -/
lemma actSmul_inv_smul {G X : Type*} [Group G] (act : MulAction G X) (g : G) (x : X) :
    actSmul act g⁻¹ (actSmul act g x) = x := by
  rw [← actSmul_mul, inv_mul_cancel, actSmul_one]

/-- Right cancellation `g • (g⁻¹ • x) = x` for `actSmul`. -/
lemma actSmul_smul_inv {G X : Type*} [Group G] (act : MulAction G X) (g : G) (x : X) :
    actSmul act g (actSmul act g⁻¹ x) = x := by
  rw [← actSmul_mul, mul_inv_cancel, actSmul_one]

/-- The trivial `MulAction` of a monoid `G` on any type `X`. -/
@[instance_reducible]
def trivialMulAction (G : Type*) (X : Type*) [Monoid G] : MulAction G X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp]
lemma actSmul_trivialMulAction {G X : Type*} [Monoid G] (g : G) (x : X) :
    actSmul (trivialMulAction G X) g x = x := by rfl

/-- Pull back a `MulAction G X` through a monoid homomorphism `φ : H →* G`. -/
@[instance_reducible]
def pullMulActionHom {H G X : Type*} [Monoid H] [Monoid G]
    (act : MulAction G X) (φ : H →* G) : MulAction H X where
  smul h x := actSmul act (φ h) x
  one_smul x := by
    change actSmul act (φ 1) x = x
    rw [map_one, actSmul_one]
  mul_smul h₁ h₂ x := by
    change actSmul act (φ (h₁ * h₂)) x = actSmul act (φ h₁) (actSmul act (φ h₂) x)
    rw [map_mul, actSmul_mul]

@[simp]
lemma actSmul_pullMulActionHom {H G X : Type*} [Monoid H] [Monoid G]
    (act : MulAction G X) (φ : H →* G) (h : H) (x : X) :
    actSmul (pullMulActionHom act φ) h x = actSmul act (φ h) x := by rfl

/-- Index `L - 1` of the final layer in `Fin L` when `1 ≤ L`. -/
@[expose] def lastLayerIdx {L : ℕ} (hL : 1 ≤ L) : Fin L :=
  ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩

@[simp]
lemma lastLayerIdx_val {L : ℕ} (hL : 1 ≤ L) : (lastLayerIdx hL).val = L - 1 := rfl

/-- Successor of `lastLayerIdx hL` equals `Fin.last L`. -/
lemma lastLayerIdx_succ {L : ℕ} (hL : 1 ≤ L) : (lastLayerIdx hL).succ = Fin.last L :=
  Fin.ext (Nat.sub_add_cancel hL)

/-! ### Deep Models (Definition 3.1) -/

/-- A deep parametric model of depth `L` (`1 ≤ L`), specified by latent spaces
`V : Fin (L + 1) → Type u`, parameter spaces `Theta : Fin L → Type v`, and layer maps
`layer i : V i.castSucc → Theta i → V i.succ`. -/
structure DeepModel (L : ℕ) where
  /-- Sequence of `L + 1` latent spaces `V₀, ..., V_L`. -/
  V : Fin (L + 1) → Type u
  /-- Sequence of `L` parameter spaces `Θ₁, ..., Θ_L`. -/
  Theta : Fin L → Type v
  /-- Layer maps `fᵢ : V_{i-1} × Θᵢ → Vᵢ` in curried form. -/
  layer : (i : Fin L) → V i.castSucc → Theta i → V i.succ

namespace DeepModel

/-- Total parameter space `Θ = ∏ᵢ Θᵢ` of a deep model `M`. -/
abbrev Param {L : ℕ} (M : DeepModel.{u, v} L) : Type v :=
  (i : Fin L) → M.Theta i

/-- Prefix composition `f_k(·; θ_k) ∘ ⋯ ∘ f_1(·; θ_1)` of the first `k ≤ L` layers of `M`. -/
def evalUpTo {L : ℕ} (M : DeepModel.{u, v} L) (θ : M.Param) :
    (k : ℕ) → (hk : k ≤ L) → M.V 0 → M.V ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _, x => x
  | k + 1, hk, x =>
    M.layer ⟨k, hk⟩ (M.evalUpTo θ k (Nat.le_of_succ_le hk) x) (θ ⟨k, hk⟩)

@[simp]
lemma evalUpTo_zero {L : ℕ} (M : DeepModel.{u, v} L) (θ : M.Param) (hk : 0 ≤ L) (x : M.V 0) :
    M.evalUpTo θ 0 hk x = x := by rfl

@[simp]
lemma evalUpTo_succ {L : ℕ} (M : DeepModel.{u, v} L) (θ : M.Param) (k : ℕ) (hk : k + 1 ≤ L)
    (x : M.V 0) :
    M.evalUpTo θ (k + 1) hk x =
      M.layer ⟨k, hk⟩ (M.evalUpTo θ k (Nat.le_of_succ_le hk) x) (θ ⟨k, hk⟩) := by rfl

/-- End-to-end realized map `f(·; θ) : M.V 0 → M.V (Fin.last L)` of a deep model `M`. -/
def eval {L : ℕ} (M : DeepModel.{u, v} L) (θ : M.Param) (x : M.V 0) : M.V (Fin.last L) :=
  M.evalUpTo θ L (Nat.le_refl L) x

lemma eval_def {L : ℕ} (M : DeepModel.{u, v} L) (θ : M.Param) (x : M.V 0) :
    M.eval θ x = M.evalUpTo θ L (Nat.le_refl L) x := by rfl

/-- End-to-end evaluation of a depth-`1` model equals its single layer map `M.layer 0`. -/
lemma eval_one {M : DeepModel.{u, v} 1} (θ : M.Param) (x : M.V 0) :
    M.eval θ x = M.layer 0 x (θ 0) := by rfl

end DeepModel

/-! ### Submodels (Definition 3.2) -/

/-- A submodel of a depth-`L` deep model `M`, equipped with latent embeddings `αᵢ`, left inverses
`αᵢ*`, parameter maps `βᵢ`, endpoint identifications `Ṽ₀ = V₀` and `Ṽ_L = V_L`, and the
layerwise commuting diagram `fᵢ(x; βᵢ(θ̃ᵢ)) = αᵢ(f̃ᵢ(αᵢ₋₁*(x); θ̃ᵢ))`. -/
structure Submodel {L : ℕ} (M : DeepModel.{u, v} L) where
  /-- Underlying deep model of the same depth `L`. -/
  sub : DeepModel.{u, v} L
  /-- Latent space embeddings `αᵢ : Ṽᵢ → Vᵢ`. -/
  alpha : (i : Fin (L + 1)) → sub.V i → M.V i
  /-- Latent space retractions `αᵢ* : Vᵢ → Ṽᵢ`. -/
  alphaStar : (i : Fin (L + 1)) → M.V i → sub.V i
  /-- Parameter maps `βᵢ : Θ̃ᵢ → Θᵢ`. -/
  beta : (i : Fin L) → sub.Theta i → M.Theta i
  /-- Endpoint latent space equality `Ṽ₀ = V₀`. -/
  hV0 : sub.V 0 = M.V 0
  /-- Endpoint latent space equality `Ṽ_L = V_L`. -/
  hVL : sub.V (Fin.last L) = M.V (Fin.last L)
  /-- `α₀` is the identity map under `hV0`. -/
  alpha_zero : ∀ x : sub.V 0, alpha 0 x = cast hV0 x
  /-- `α₀*` is the identity map under `hV0`. -/
  alphaStar_zero : ∀ x : M.V 0, alphaStar 0 x = cast hV0.symm x
  /-- `α_L` is the identity map under `hVL`. -/
  alpha_last : ∀ x : sub.V (Fin.last L), alpha (Fin.last L) x = cast hVL x
  /-- `α_L*` is the identity map under `hVL`. -/
  alphaStar_last : ∀ x : M.V (Fin.last L), alphaStar (Fin.last L) x = cast hVL.symm x
  /-- Retraction condition `αᵢ* ∘ αᵢ = id` for all `i`. -/
  left_inv : ∀ (i : Fin (L + 1)) (x : sub.V i), alphaStar i (alpha i x) = x
  /-- Commutativity of the layerwise submodel diagram. -/
  comm : ∀ (i : Fin L) (x : M.V i.castSucc) (θ : sub.Theta i),
    M.layer i x (beta i θ) = alpha i.succ (sub.layer i (alphaStar i.castSucc x) θ)

namespace Submodel

/-- Transport a parameter tuple `θ̃` of the submodel to `M.Param` via `β`. -/
def liftParam {L : ℕ} {M : DeepModel.{u, v} L} (S : Submodel M) (θ : S.sub.Param) : M.Param :=
  fun i ↦ S.beta i (θ i)

@[simp]
lemma liftParam_apply {L : ℕ} {M : DeepModel.{u, v} L} (S : Submodel M) (θ : S.sub.Param)
    (i : Fin L) :
    S.liftParam θ i = S.beta i (θ i) := by rfl

/-- Right-inverse identity `α₀ (α₀* x) = x` at the input endpoint `0`. -/
lemma alpha_alphaStar_zero {L : ℕ} {M : DeepModel.{u, v} L} (S : Submodel M) (x : M.V 0) :
    S.alpha 0 (S.alphaStar 0 x) = x := by
  rw [S.alpha_zero, S.alphaStar_zero, cast_cast, cast_eq]

/-- Right-inverse identity `α_L (α_L* x) = x` at the output endpoint `Fin.last L`. -/
lemma alpha_alphaStar_last {L : ℕ} {M : DeepModel.{u, v} L} (S : Submodel M)
    (x : M.V (Fin.last L)) :
    S.alpha (Fin.last L) (S.alphaStar (Fin.last L) x) = x := by
  rw [S.alpha_last, S.alphaStar_last, cast_cast, cast_eq]

/-- Pull back a `G`-action on `M.V 0` to `S.sub.V 0` via `α₀` and `α₀*`. -/
@[instance_reducible]
def pullInAction {L : ℕ} {M : DeepModel.{u, v} L} (S : Submodel M)
    {G : Type*} [Group G] (actIn : MulAction G (M.V 0)) : MulAction G (S.sub.V 0) where
  smul g x := S.alphaStar 0 (actSmul actIn g (S.alpha 0 x))
  one_smul x := by
    change S.alphaStar 0 (actSmul actIn 1 (S.alpha 0 x)) = x
    rw [actSmul_one, S.left_inv]
  mul_smul g h x := by
    change S.alphaStar 0 (actSmul actIn (g * h) (S.alpha 0 x)) =
      S.alphaStar 0 (actSmul actIn g (S.alpha 0 (S.alphaStar 0 (actSmul actIn h (S.alpha 0 x)))))
    rw [S.alpha_alphaStar_zero, actSmul_mul]

/-- Pull back a `G`-action on `M.V (Fin.last L)` to `S.sub.V (Fin.last L)` via `α_L` and `α_L*`. -/
@[instance_reducible]
def pullOutAction {L : ℕ} {M : DeepModel.{u, v} L} (S : Submodel M)
    {G : Type*} [Group G] (actOut : MulAction G (M.V (Fin.last L))) :
    MulAction G (S.sub.V (Fin.last L)) where
  smul g x := S.alphaStar (Fin.last L) (actSmul actOut g (S.alpha (Fin.last L) x))
  one_smul x := by
    change S.alphaStar (Fin.last L) (actSmul actOut 1 (S.alpha (Fin.last L) x)) = x
    rw [actSmul_one, S.left_inv]
  mul_smul g h x := by
    change S.alphaStar (Fin.last L) (actSmul actOut (g * h) (S.alpha (Fin.last L) x)) =
      S.alphaStar (Fin.last L) (actSmul actOut g
        (S.alpha (Fin.last L) (S.alphaStar (Fin.last L)
          (actSmul actOut h (S.alpha (Fin.last L) x)))))
    rw [S.alpha_alphaStar_last, actSmul_mul]

/-- Equivariance of `α₀` with respect to `pullInAction`. -/
lemma alpha_zero_pullInAction {L : ℕ} {M : DeepModel.{u, v} L} (S : Submodel M)
    {G : Type*} [Group G] (actIn : MulAction G (M.V 0)) (g : G) (x : S.sub.V 0) :
    S.alpha 0 (actSmul (S.pullInAction actIn) g x) = actSmul actIn g (S.alpha 0 x) :=
  S.alpha_alphaStar_zero (actSmul actIn g (S.alpha 0 x))

/-- Equivariance of `α₀*` with respect to `pullInAction`. -/
lemma alphaStar_zero_pullInAction {L : ℕ} {M : DeepModel.{u, v} L} (S : Submodel M)
    {G : Type*} [Group G] (actIn : MulAction G (M.V 0)) (g : G) (x : M.V 0) :
    actSmul (S.pullInAction actIn) g (S.alphaStar 0 x) = S.alphaStar 0 (actSmul actIn g x) := by
  change S.alphaStar 0 (actSmul actIn g (S.alpha 0 (S.alphaStar 0 x))) =
    S.alphaStar 0 (actSmul actIn g x)
  rw [S.alpha_alphaStar_zero]

/-- Equivariance of `α_L` with respect to `pullOutAction`. -/
lemma alpha_last_pullOutAction {L : ℕ} {M : DeepModel.{u, v} L} (S : Submodel M)
    {G : Type*} [Group G] (actOut : MulAction G (M.V (Fin.last L))) (g : G)
    (x : S.sub.V (Fin.last L)) :
    S.alpha (Fin.last L) (actSmul (S.pullOutAction actOut) g x) =
      actSmul actOut g (S.alpha (Fin.last L) x) :=
  S.alpha_alphaStar_last (actSmul actOut g (S.alpha (Fin.last L) x))

/-- Equivariance of `α_L*` with respect to `pullOutAction`. -/
lemma alphaStar_last_pullOutAction {L : ℕ} {M : DeepModel.{u, v} L} (S : Submodel M)
    {G : Type*} [Group G] (actOut : MulAction G (M.V (Fin.last L))) (g : G)
    (x : M.V (Fin.last L)) :
    actSmul (S.pullOutAction actOut) g (S.alphaStar (Fin.last L) x) =
      S.alphaStar (Fin.last L) (actSmul actOut g x) := by
  change S.alphaStar (Fin.last L) (actSmul actOut g (S.alpha (Fin.last L)
    (S.alphaStar (Fin.last L) x))) = S.alphaStar (Fin.last L) (actSmul actOut g x)
  rw [S.alpha_alphaStar_last]

/-- Every deep model is a trivial submodel of itself. -/
def refl {L : ℕ} (M : DeepModel.{u, v} L) : Submodel M where
  sub := M
  alpha _ := id
  alphaStar _ := id
  beta _ := id
  hV0 := rfl
  hVL := rfl
  alpha_zero _ := rfl
  alphaStar_zero _ := rfl
  alpha_last _ := rfl
  alphaStar_last _ := rfl
  left_inv _ _ := rfl
  comm _ _ _ := rfl

/-- Layerwise prefix agreement between a submodel and its ambient model. -/
theorem evalUpTo_liftParam {L : ℕ} {M : DeepModel.{u, v} L} (S : Submodel M)
    (θ : S.sub.Param) :
    ∀ (k : ℕ) (hk : k ≤ L) (x : M.V 0),
      M.evalUpTo (S.liftParam θ) k hk x =
        S.alpha ⟨k, Nat.lt_succ_of_le hk⟩ (S.sub.evalUpTo θ k hk (S.alphaStar 0 x))
  | 0, _, x => (S.alpha_alphaStar_zero x).symm
  | k + 1, hk, x => by
    rw [DeepModel.evalUpTo_succ, DeepModel.evalUpTo_succ, S.liftParam_apply]
    rw [S.evalUpTo_liftParam θ k (Nat.le_of_succ_le hk) x]
    rw [S.comm ⟨k, hk⟩ _ (θ ⟨k, hk⟩)]
    exact congrArg
      (fun y ↦ S.alpha ⟨k + 1, Nat.lt_succ_of_le hk⟩ (S.sub.layer ⟨k, hk⟩ y (θ ⟨k, hk⟩)))
      (S.left_inv ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
        (S.sub.evalUpTo θ k (Nat.le_of_succ_le hk) (S.alphaStar 0 x)))

/-- End-to-end function agreement `M.eval (β(θ̃)) x = α_L (sub.eval θ̃ (α₀*(x)))` between a
submodel and its ambient model (when `hV0` and `hVL` are `rfl`, literally
`M.eval (β(θ̃)) x = sub.eval θ̃ x`). -/
theorem eval_liftParam {L : ℕ} {M : DeepModel.{u, v} L} (S : Submodel M) (θ : S.sub.Param)
    (x : M.V 0) :
    M.eval (S.liftParam θ) x = S.alpha (Fin.last L) (S.sub.eval θ (S.alphaStar 0 x)) :=
  S.evalUpTo_liftParam θ L (Nat.le_refl L) x

end Submodel

/-! ### Latent Symmetries and Identifiability (Section 3.2) -/

/-- Latent symmetry group actions `Kᵢ` on the latent spaces `M.V i`, with trivial endpoint groups
`K₀` and `K_L`. -/
structure LatentSymmetry {L : ℕ} (M : DeepModel.{u, v} L) where
  /-- Symmetry group `Kᵢ` at level `i`. -/
  K : Fin (L + 1) → Type w
  /-- Group structure on `Kᵢ`. -/
  groupK : ∀ i, Group (K i)
  /-- Left action of `Kᵢ` on `M.V i`. -/
  actionK : ∀ i, MulAction (K i) (M.V i)
  /-- `K₀` is trivial. -/
  trivial_zero : Subsingleton (K 0)
  /-- `K_L` is trivial. -/
  trivial_last : Subsingleton (K (Fin.last L))

/-- Group instance on the latent symmetry group `KM.K i`. -/
scoped instance instGroupLatentSymmetry {L : ℕ} {M : DeepModel.{u, v} L}
    (KM : LatentSymmetry.{u, v, w} M) (i : Fin (L + 1)) : Group (KM.K i) :=
  KM.groupK i

/-- Left `MulAction` instance of `KM.K i` on the latent space `M.V i`. -/
scoped instance instMulActionLatentSymmetry {L : ℕ} {M : DeepModel.{u, v} L}
    (KM : LatentSymmetry.{u, v, w} M) (i : Fin (L + 1)) : MulAction (KM.K i) (M.V i) :=
  KM.actionK i

namespace LatentSymmetry

/-- Each latent symmetry group `Kᵢ` acts on `M.V i` via a group homomorphism into the group
of bijections `Equiv.Perm (M.V i)`. -/
def toPermHom {L : ℕ} {M : DeepModel.{u, v} L} (KM : LatentSymmetry.{u, v, w} M)
    (i : Fin (L + 1)) : KM.K i →* Equiv.Perm (M.V i) :=
  let _ := KM.groupK i
  let _ := KM.actionK i
  MulAction.toPermHom (KM.K i) (M.V i)

@[simp]
lemma toPermHom_apply {L : ℕ} {M : DeepModel.{u, v} L} (KM : LatentSymmetry.{u, v, w} M)
    (i : Fin (L + 1)) (k : KM.K i) (x : M.V i) :
    KM.toPermHom i k x = actSmul (KM.actionK i) k x := by
  rfl

/-- At the input endpoint `i = 0`, `KM.toPermHom 0` sends every element to the identity
bijection. -/
theorem toPermHom_zero {L : ℕ} {M : DeepModel.{u, v} L} (KM : LatentSymmetry.{u, v, w} M)
    (k : KM.K 0) :
    KM.toPermHom 0 k = 1 := by
  have hk : k = 1 := @Subsingleton.elim _ KM.trivial_zero k 1
  rw [hk, map_one]

/-- At the output endpoint `i = Fin.last L`, `KM.toPermHom (Fin.last L)` sends every element to
the identity bijection. -/
theorem toPermHom_last {L : ℕ} {M : DeepModel.{u, v} L} (KM : LatentSymmetry.{u, v, w} M)
    (k : KM.K (Fin.last L)) :
    KM.toPermHom (Fin.last L) k = 1 := by
  have hk : k = 1 := @Subsingleton.elim _ KM.trivial_last k 1
  rw [hk, map_one]

end LatentSymmetry

/-- A submodel compatible with latent symmetry groups via injective group homomorphisms
`γᵢ : K̃ᵢ →* Kᵢ` making `αᵢ` and `αᵢ*` equivariant. -/
structure SymmSubmodel {L : ℕ} {M : DeepModel.{u, v} L}
    (KM : LatentSymmetry.{u, v, w} M) where
  /-- Underlying submodel. -/
  toSubmodel : Submodel M
  /-- Latent symmetries on the submodel spaces. -/
  subSymm : LatentSymmetry.{u, v, w} toSubmodel.sub
  /-- Injective group homomorphisms `γᵢ : K̃ᵢ →* Kᵢ`. -/
  gamma : (i : Fin (L + 1)) → subSymm.K i →* KM.K i
  /-- Injectivity of each `γᵢ`. -/
  gamma_injective : ∀ i, Function.Injective (gamma i)
  /-- Equivariance of `αᵢ` with respect to `γᵢ`. -/
  alpha_smul : ∀ (i : Fin (L + 1)) (k : subSymm.K i) (x : toSubmodel.sub.V i),
    toSubmodel.alpha i (actSmul (subSymm.actionK i) k x) =
      actSmul (KM.actionK i) (gamma i k) (toSubmodel.alpha i x)
  /-- Equivariance of `αᵢ*` with respect to `γᵢ`. -/
  alphaStar_smul : ∀ (i : Fin (L + 1)) (k : subSymm.K i) (x : M.V i),
    actSmul (subSymm.actionK i) k (toSubmodel.alphaStar i x) =
      toSubmodel.alphaStar i (actSmul (KM.actionK i) (gamma i k) x)

namespace SymmSubmodel

/-- Every symmetric model is a symmetric submodel of itself. -/
def refl {L : ℕ} {M : DeepModel.{u, v} L} (KM : LatentSymmetry.{u, v, w} M) :
    SymmSubmodel KM where
  toSubmodel := Submodel.refl M
  subSymm := KM
  gamma i := MonoidHom.id (KM.K i)
  gamma_injective _ := Function.injective_id
  alpha_smul _ _ _ := rfl
  alphaStar_smul _ _ _ := rfl

end SymmSubmodel

/-- A parameter `θ` is **identifiable** if any parameter `θ'` realizing
the same end-to-end function differs from `θ` by a unique sequence of latent symmetries `kᵢ ∈ Kᵢ`
satisfying `fᵢ(x; θ'ᵢ) = kᵢ • fᵢ(kᵢ₋₁⁻¹ • x; θᵢ)`. -/
def IsIdentifiable {L : ℕ} {M : DeepModel.{u, v} L} (KM : LatentSymmetry.{u, v, w} M)
    (θ : M.Param) : Prop :=
  ∀ θ' : M.Param, (∀ x : M.V 0, M.eval θ x = M.eval θ' x) →
    ∃! k : (i : Fin (L + 1)) → KM.K i,
      ∀ (i : Fin L) (x : M.V i.castSucc),
        M.layer i x (θ' i) =
          actSmul (KM.actionK i.succ) (k i.succ)
            (M.layer i (actSmul (KM.actionK i.castSucc) (k i.castSucc)⁻¹ x) (θ i))

lemma isIdentifiable_iff {L : ℕ} {M : DeepModel.{u, v} L} (KM : LatentSymmetry.{u, v, w} M)
    (θ : M.Param) :
    IsIdentifiable KM θ ↔
      ∀ θ' : M.Param, (∀ x : M.V 0, M.eval θ x = M.eval θ' x) →
        ∃! k : (i : Fin (L + 1)) → KM.K i,
          ∀ (i : Fin L) (x : M.V i.castSucc),
            M.layer i x (θ' i) =
              actSmul (KM.actionK i.succ) (k i.succ)
                (M.layer i (actSmul (KM.actionK i.castSucc) (k i.castSucc)⁻¹ x) (θ i)) :=
  Iff.rfl

/-- A parameter `θ` is **weakly identifiable** if it is the parameter
image of an identifiable parameter of a symmetric submodel.

Note: Without a submodel-class predicate `P`, this bare definition is universally satisfied via a
1-point parameter submodel; `IsWeaklyIdentifiableIn` is the nontrivial class-restricted definition
used in all main theorems. -/
def IsWeaklyIdentifiable {L : ℕ} {M : DeepModel.{u, v} L} (KM : LatentSymmetry.{u, v, w} M)
    (θ : M.Param) : Prop :=
  ∃ (S : SymmSubmodel KM) (θSub : S.toSubmodel.sub.Param),
    IsIdentifiable S.subSymm θSub ∧ θ = S.toSubmodel.liftParam θSub

lemma isWeaklyIdentifiable_iff {L : ℕ} {M : DeepModel.{u, v} L}
    (KM : LatentSymmetry.{u, v, w} M) (θ : M.Param) :
    IsWeaklyIdentifiable KM θ ↔
      ∃ (S : SymmSubmodel KM) (θSub : S.toSubmodel.sub.Param),
        IsIdentifiable S.subSymm θSub ∧ θ = S.toSubmodel.liftParam θSub :=
  Iff.rfl

/-- Parameterized weak identifiability requiring the witnessing symmetric submodel `S` to satisfy
a model-class predicate `P` (for example, carrying compatible `G`-actions and adjunction). -/
def IsWeaklyIdentifiableIn {L : ℕ} {M : DeepModel.{u, v} L} (KM : LatentSymmetry.{u, v, w} M)
    (P : SymmSubmodel KM → Prop) (θ : M.Param) : Prop :=
  ∃ (S : SymmSubmodel KM) (θSub : S.toSubmodel.sub.Param),
    P S ∧ IsIdentifiable S.subSymm θSub ∧ θ = S.toSubmodel.liftParam θSub

lemma isWeaklyIdentifiableIn_iff {L : ℕ} {M : DeepModel.{u, v} L}
    (KM : LatentSymmetry.{u, v, w} M) (P : SymmSubmodel KM → Prop) (θ : M.Param) :
    IsWeaklyIdentifiableIn KM P θ ↔
      ∃ (S : SymmSubmodel KM) (θSub : S.toSubmodel.sub.Param),
        P S ∧ IsIdentifiable S.subSymm θSub ∧ θ = S.toSubmodel.liftParam θSub :=
  Iff.rfl

/-- Every identifiable parameter is weakly identifiable via the trivial submodel. -/
theorem IsIdentifiable.isWeaklyIdentifiable {L : ℕ} {M : DeepModel.{u, v} L}
    {KM : LatentSymmetry.{u, v, w} M} {θ : M.Param} (h : IsIdentifiable KM θ) :
    IsWeaklyIdentifiable KM θ :=
  ⟨SymmSubmodel.refl KM, θ, h, rfl⟩

/-- Every identifiable parameter is weakly identifiable in any predicate `P` satisfied by the
trivial submodel `SymmSubmodel.refl KM`. -/
theorem IsIdentifiable.isWeaklyIdentifiableIn {L : ℕ} {M : DeepModel.{u, v} L}
    {KM : LatentSymmetry.{u, v, w} M} {P : SymmSubmodel KM → Prop} {θ : M.Param}
    (hP : P (SymmSubmodel.refl KM)) (h : IsIdentifiable KM θ) :
    IsWeaklyIdentifiableIn KM P θ :=
  ⟨SymmSubmodel.refl KM, θ, hP, h, rfl⟩

/-! ### Equivariance and Adjunction (Section 3.3 and Remark 4.3) -/

/-- A deep model `M` is **`G`-equivariant at `θ`** with respect to input action `actIn` and output
action `actOut` if `f(g • x; θ) = g • f(x; θ)` for all `g ∈ G` and `x ∈ V₀`. -/
def IsEquivariant {L : ℕ} (M : DeepModel.{u, v} L) (G : Type*) [Group G]
    (actIn : MulAction G (M.V 0)) (actOut : MulAction G (M.V (Fin.last L)))
    (θ : M.Param) : Prop :=
  ∀ (g : G) (x : M.V 0), M.eval θ (actSmul actIn g x) = actSmul actOut g (M.eval θ x)

lemma isEquivariant_iff {L : ℕ} (M : DeepModel.{u, v} L) (G : Type*) [Group G]
    (actIn : MulAction G (M.V 0)) (actOut : MulAction G (M.V (Fin.last L))) (θ : M.Param) :
    IsEquivariant M G actIn actOut θ ↔
      ∀ (g : G) (x : M.V 0), M.eval θ (actSmul actIn g x) = actSmul actOut g (M.eval θ x) :=
  Iff.rfl

/-- Layer `i` of `M` is **`G`-equivariant at `θᵢ`** with respect to actions `actPrev` on `V_{i-1}`
and `actNext` on `Vᵢ` if `fᵢ(g • x; θᵢ) = g • fᵢ(x; θᵢ)` for all `g, x`. -/
def IsLayerEquivariant {L : ℕ} (M : DeepModel.{u, v} L) {G : Type*} [Group G]
    (i : Fin L) (actPrev : MulAction G (M.V i.castSucc)) (actNext : MulAction G (M.V i.succ))
    (θᵢ : M.Theta i) : Prop :=
  ∀ (g : G) (x : M.V i.castSucc),
    M.layer i (actSmul actPrev g x) θᵢ = actSmul actNext g (M.layer i x θᵢ)

lemma isLayerEquivariant_iff {L : ℕ} (M : DeepModel.{u, v} L) {G : Type*} [Group G]
    (i : Fin L) (actPrev : MulAction G (M.V i.castSucc)) (actNext : MulAction G (M.V i.succ))
    (θᵢ : M.Theta i) :
    IsLayerEquivariant M i actPrev actNext θᵢ ↔
      ∀ (g : G) (x : M.V i.castSucc),
        M.layer i (actSmul actPrev g x) θᵢ = actSmul actNext g (M.layer i x θᵢ) :=
  Iff.rfl

/-- **Endpoint adjunction property** for depth `L ≥ 1`: there exist
`G`-actions on the first and last parameter spaces `Θ₁` and `Θ_L` satisfying
`f₁(g • x₀; θ₁) = f₁(x₀; g⁻¹ • θ₁)` and `g • f_L(x_{L-1}; θ_L) = f_L(x_{L-1}; g • θ_L)`. -/
def HasEndpointAdjunction {L : ℕ} (hL : 1 ≤ L) (M : DeepModel.{u, v} L) (G : Type*) [Group G]
    (actIn : MulAction G (M.V 0)) (actOut : MulAction G (M.V (Fin.last L))) : Prop :=
  (∃ actFirst : MulAction G (M.Theta ⟨0, hL⟩),
    ∀ (g : G) (x : M.V 0) (θ₁ : M.Theta ⟨0, hL⟩),
      M.layer ⟨0, hL⟩ (actSmul actIn g x) θ₁ =
        M.layer ⟨0, hL⟩ x (actSmul actFirst g⁻¹ θ₁)) ∧
  (∃ actLast : MulAction G (M.Theta (lastLayerIdx hL)),
    ∀ (g : G) (x : M.V (lastLayerIdx hL).castSucc) (θ_L : M.Theta (lastLayerIdx hL)),
      actSmul actOut g (cast (congrArg M.V (lastLayerIdx_succ hL))
        (M.layer (lastLayerIdx hL) x θ_L)) =
          cast (congrArg M.V (lastLayerIdx_succ hL))
            (M.layer (lastLayerIdx hL) x (actSmul actLast g θ_L)))

lemma hasEndpointAdjunction_iff {L : ℕ} (hL : 1 ≤ L) (M : DeepModel.{u, v} L) (G : Type*)
    [Group G] (actIn : MulAction G (M.V 0)) (actOut : MulAction G (M.V (Fin.last L))) :
    HasEndpointAdjunction hL M G actIn actOut ↔
      (∃ actFirst : MulAction G (M.Theta ⟨0, hL⟩),
        ∀ (g : G) (x : M.V 0) (θ₁ : M.Theta ⟨0, hL⟩),
          M.layer ⟨0, hL⟩ (actSmul actIn g x) θ₁ =
            M.layer ⟨0, hL⟩ x (actSmul actFirst g⁻¹ θ₁)) ∧
      (∃ actLast : MulAction G (M.Theta (lastLayerIdx hL)),
        ∀ (g : G) (x : M.V (lastLayerIdx hL).castSucc) (θ_L : M.Theta (lastLayerIdx hL)),
          actSmul actOut g (cast (congrArg M.V (lastLayerIdx_succ hL))
            (M.layer (lastLayerIdx hL) x θ_L)) =
              cast (congrArg M.V (lastLayerIdx_succ hL))
                (M.layer (lastLayerIdx hL) x (actSmul actLast g θ_L))) :=
  Iff.rfl

/-- A symmetric submodel `S` inherits the endpoint adjunction property for `G` with respect to
the pulled-back input and output `G`-actions. -/
def SubmodelHasEndpointAdjunction {L : ℕ} (hL : 1 ≤ L) {M : DeepModel.{u, v} L}
    {KM : LatentSymmetry.{u, v, w} M} (G : Type*) [Group G]
    (actIn : MulAction G (M.V 0)) (actOut : MulAction G (M.V (Fin.last L)))
    (S : SymmSubmodel KM) : Prop :=
  HasEndpointAdjunction hL S.toSubmodel.sub G
    (S.toSubmodel.pullInAction actIn) (S.toSubmodel.pullOutAction actOut)

lemma submodelHasEndpointAdjunction_iff {L : ℕ} (hL : 1 ≤ L) {M : DeepModel.{u, v} L}
    {KM : LatentSymmetry.{u, v, w} M} (G : Type*) [Group G]
    (actIn : MulAction G (M.V 0)) (actOut : MulAction G (M.V (Fin.last L)))
    (S : SymmSubmodel KM) :
    SubmodelHasEndpointAdjunction hL G actIn actOut S ↔
      HasEndpointAdjunction hL S.toSubmodel.sub G
        (S.toSubmodel.pullInAction actIn) (S.toSubmodel.pullOutAction actOut) :=
  Iff.rfl

@[simp]
lemma submodelHasEndpointAdjunction_refl {L : ℕ} (hL : 1 ≤ L) {M : DeepModel.{u, v} L}
    (KM : LatentSymmetry.{u, v, w} M) (G : Type*) [Group G]
    (actIn : MulAction G (M.V 0)) (actOut : MulAction G (M.V (Fin.last L))) :
    SubmodelHasEndpointAdjunction hL G actIn actOut (SymmSubmodel.refl KM) ↔
      HasEndpointAdjunction hL M G actIn actOut := by
  rfl

/-- **Generalized layerwise adjunction**: `G`
acts on every latent space `Vᵢ` commuting with `Kᵢ` and on every parameter space `Θᵢ`, such that
`g⁻¹ • fᵢ(g • x; θᵢ) = fᵢ(x; g⁻¹ • θᵢ)` for all `i`, `g`, `x`, `θᵢ`. -/
def HasLayerwiseAdjunction {L : ℕ} {M : DeepModel.{u, v} L} (KM : LatentSymmetry.{u, v, w} M)
    (G : Type*) [Group G] (actBase : (i : Fin (L + 1)) → MulAction G (M.V i)) : Prop :=
  (∀ (i : Fin (L + 1)) (g : G) (k : KM.K i) (x : M.V i),
    actSmul (actBase i) g (actSmul (KM.actionK i) k x) =
      actSmul (KM.actionK i) k (actSmul (actBase i) g x)) ∧
  (∃ actTheta : (i : Fin L) → MulAction G (M.Theta i),
    ∀ (i : Fin L) (g : G) (x : M.V i.castSucc) (θᵢ : M.Theta i),
      actSmul (actBase i.succ) g⁻¹ (M.layer i (actSmul (actBase i.castSucc) g x) θᵢ) =
        M.layer i x (actSmul (actTheta i) g⁻¹ θᵢ))

lemma hasLayerwiseAdjunction_iff {L : ℕ} {M : DeepModel.{u, v} L}
    (KM : LatentSymmetry.{u, v, w} M) (G : Type*) [Group G]
    (actBase : (i : Fin (L + 1)) → MulAction G (M.V i)) :
    HasLayerwiseAdjunction KM G actBase ↔
      (∀ (i : Fin (L + 1)) (g : G) (k : KM.K i) (x : M.V i),
        actSmul (actBase i) g (actSmul (KM.actionK i) k x) =
          actSmul (KM.actionK i) k (actSmul (actBase i) g x)) ∧
      (∃ actTheta : (i : Fin L) → MulAction G (M.Theta i),
        ∀ (i : Fin L) (g : G) (x : M.V i.castSucc) (θᵢ : M.Theta i),
          actSmul (actBase i.succ) g⁻¹ (M.layer i (actSmul (actBase i.castSucc) g x) θᵢ) =
            M.layer i x (actSmul (actTheta i) g⁻¹ θᵢ)) :=
  Iff.rfl

/-- Compatibility of a symmetric submodel `S` with generalized layerwise adjunction: `S.sub`
carries base `G`-actions on all latent spaces agreeing with `actBase`, commuting with
`S.subSymm.K i`, making `αᵢ` and `αᵢ*` `G`-equivariant, and satisfying layerwise adjunction. -/
def SubmodelHasLayerwiseAdjunction {L : ℕ} {M : DeepModel.{u, v} L}
    {KM : LatentSymmetry.{u, v, w} M} (G : Type*) [Group G]
    (actBase : (i : Fin (L + 1)) → MulAction G (M.V i)) (S : SymmSubmodel KM) : Prop :=
  ∃ actSubBase : (i : Fin (L + 1)) → MulAction G (S.toSubmodel.sub.V i),
    HasLayerwiseAdjunction S.subSymm G actSubBase ∧
    (∀ (i : Fin (L + 1)) (g : G) (x : S.toSubmodel.sub.V i),
      S.toSubmodel.alpha i (actSmul (actSubBase i) g x) =
        actSmul (actBase i) g (S.toSubmodel.alpha i x)) ∧
    (∀ (i : Fin (L + 1)) (g : G) (x : M.V i),
      actSmul (actSubBase i) g (S.toSubmodel.alphaStar i x) =
        S.toSubmodel.alphaStar i (actSmul (actBase i) g x))

lemma submodelHasLayerwiseAdjunction_iff {L : ℕ} {M : DeepModel.{u, v} L}
    {KM : LatentSymmetry.{u, v, w} M} (G : Type*) [Group G]
    (actBase : (i : Fin (L + 1)) → MulAction G (M.V i)) (S : SymmSubmodel KM) :
    SubmodelHasLayerwiseAdjunction G actBase S ↔
      ∃ actSubBase : (i : Fin (L + 1)) → MulAction G (S.toSubmodel.sub.V i),
        HasLayerwiseAdjunction S.subSymm G actSubBase ∧
        (∀ (i : Fin (L + 1)) (g : G) (x : S.toSubmodel.sub.V i),
          S.toSubmodel.alpha i (actSmul (actSubBase i) g x) =
            actSmul (actBase i) g (S.toSubmodel.alpha i x)) ∧
        (∀ (i : Fin (L + 1)) (g : G) (x : M.V i),
          actSmul (actSubBase i) g (S.toSubmodel.alphaStar i x) =
            S.toSubmodel.alphaStar i (actSmul (actBase i) g x)) :=
  Iff.rfl

end Papers.arxiv_2601_21645
