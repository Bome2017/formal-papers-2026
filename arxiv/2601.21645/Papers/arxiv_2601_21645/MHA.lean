module

public import Papers.arxiv_2601_21645.MainTheorem
public import PaperLib.InformationTheory.Entropy.Softmax.Basic
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Basic

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
# Multi-Head Attention Networks, Wreath Symmetries, and Layerwise Equivariance

This module formalizes Section 5.2 and the multi-head attention instantiation
of Remark 4.3 of *Identifiable Equivariant
Networks are Layerwise Equivariant* (`arXiv:2601.21645v2`). Positional encodings from Section 5.2
are formalized in `Papers.arxiv_2601_21645.MHAPosEnc`.

## Main declarations

- `Papers.arxiv_2601_21645.MHAWeights`, `mhaProject`, `mhaLayerMap`, `mhaModel`: multi-head
  attention weight tuples, cross-head projection, softmax attention layer map, and depth-`L`
  attention network model.
- `Papers.arxiv_2601_21645.glSeqAction`, `mhaWreathAction`, `mhaSymmSubgroup`,
  `mhaLatentSymmetry`: wreath-product latent symmetry actions `GL(dᵢ) ≀ S_{hᵢ}` on intermediate
  head-sequence spaces.
- `Papers.arxiv_2601_21645.mhaTokenwiseAction`, `mhaFirstLayerAction`, `mhaLastLayerAction`,
  `mha_hasEndpointAdjunction`, `mha_layer_equivariant_of_identifiable`: tokenwise linear endpoint
  actions, endpoint adjunction, and layerwise equivariance for identifiable MHA models.
- `Papers.arxiv_2601_21645.mhaTokenPermAction`, `mhaTokenPermAction_comm_wreath`,
  `mhaLayerMap_tokenPerm`, `mha_tokenPerm_hasLayerwiseAdjunction`, `mha_tokenPerm_isEquivariant`,
  `mha_tokenPerm_layer_equivariant_of_identifiable`: token-permutation equivariance and
  generalized layerwise adjunction.
- `Papers.arxiv_2601_21645.mha_endpoint_nonvacuous`, `mha_tokenPerm_nonvacuous`: concrete
  depth-2 joint non-vacuity witnesses for endpoint and token-permutation MHA equivariance.

## Source correspondence

From `Main_icml_camera_ready.tex` (`arXiv:2601.21645v2`):

- `\label{sec:MHA}`, `\label{eq:attnforward}`: `MHAWeights`, `mhaProject`, `mhaLayerMap`,
  `mhaModel`.
- `GL(d_i)^{h_i} \rtimes S_{h_i}` latent symmetries: `glSeqAction`, `mhaWreathAction`,
  `mhaSymmSubgroup`, `mhaLatentSymmetry`.
- Tokenwise linear endpoint equivariance: `mhaTokenwiseAction`, `mhaFirstLayerAction`,
  `mhaLastLayerAction`, `mha_hasEndpointAdjunction`, `mha_layer_equivariant_of_identifiable`.
- `\label{rem:adjunct}`, `\label{eq:adjunct_all}`: `mhaTokenPermAction`, `mhaLayerMap_tokenPerm`,
  `mha_tokenPerm_hasLayerwiseAdjunction`, `mha_tokenPerm_isEquivariant`,
  `mha_tokenPerm_layer_equivariant_of_identifiable`. (Positional encodings from Section 5.2 are
  formalized in `Papers.arxiv_2601_21645.MHAPosEnc`.)

## Formalization notes

None for the unencoded MHA results in this module; for the Section 5.2 positional-encoding
notes (`Main_icml_camera_ready.tex:731-732`), see `Papers.arxiv_2601_21645.MHAPosEnc` and
`Papers/arxiv_2601_21645/README.md` (`## Formalization Notes`). Standard Lean axioms apply
throughout.
-/

public section

namespace Papers.arxiv_2601_21645

open PaperLib
open scoped Matrix

section Architecture

/-- Weight tuple `(W_A, W_V, W_O)` of a single multi-head attention layer mapping `hPrev` heads
of `dPrev`-dimensional token sequences to `hCurr` heads of `dCurr`-dimensional token sequences. -/
abbrev MHAWeights (dPrev dCurr hPrev hCurr : ℕ) : Type :=
  (Fin hCurr → Matrix (Fin dPrev) (Fin dPrev) ℝ) ×
    (Fin hCurr → Matrix (Fin dPrev) (Fin dCurr) ℝ) ×
    Matrix (Fin hPrev × Fin dPrev) (Fin dPrev) ℝ

/-- Cross-head linear projection flattening `(q, s) : Fin dPrev × Fin hPrev` and multiplying
tokenwise on the right by `wO : Matrix (Fin hPrev × Fin dPrev) (Fin dPrev) ℝ`. -/
def mhaProject {n dPrev hPrev : ℕ} (x : Fin n → Fin dPrev → Fin hPrev → ℝ)
    (wO : Matrix (Fin hPrev × Fin dPrev) (Fin dPrev) ℝ) : Matrix (Fin n) (Fin dPrev) ℝ :=
  Matrix.of fun p r ↦ ∑ s : Fin hPrev, ∑ q : Fin dPrev, x p q s * wO (s, q) r

/-- Definitional unfolding of `mhaProject`. -/
lemma mhaProject_def {n dPrev hPrev : ℕ} (x : Fin n → Fin dPrev → Fin hPrev → ℝ)
    (wO : Matrix (Fin hPrev × Fin dPrev) (Fin dPrev) ℝ) :
    mhaProject x wO =
      Matrix.of fun p r ↦ ∑ s : Fin hPrev, ∑ q : Fin dPrev, x p q s * wO (s, q) r := by rfl

/-- Entrywise evaluation of `mhaProject`. -/
@[simp]
lemma mhaProject_apply {n dPrev hPrev : ℕ} (x : Fin n → Fin dPrev → Fin hPrev → ℝ)
    (wO : Matrix (Fin hPrev × Fin dPrev) (Fin dPrev) ℝ) (p : Fin n) (r : Fin dPrev) :
    mhaProject x wO p r = ∑ s : Fin hPrev, ∑ q : Fin dPrev, x p q s * wO (s, q) r := by rfl

/-- Multi-head self-attention layer map applying row-wise softmax to `Xbar * W_A^j * Xbarᵀ` and
multiplying by `Xbar * W_V^j`, where `Xbar = mhaProject x θ.2.2`. -/
noncomputable def mhaLayerMap {n dPrev dCurr hPrev hCurr : ℕ}
    (x : Fin n → Fin dPrev → Fin hPrev → ℝ) (θ : MHAWeights dPrev dCurr hPrev hCurr) :
    Fin n → Fin dCurr → Fin hCurr → ℝ :=
  fun p q j ↦ ∑ p' : Fin n,
    InformationTheory.softmax ((mhaProject x θ.2.2 * θ.1 j * (mhaProject x θ.2.2)ᵀ) p) p' *
      (mhaProject x θ.2.2 * θ.2.1 j) p' q

/-- Definitional unfolding of `mhaLayerMap`. -/
lemma mhaLayerMap_def {n dPrev dCurr hPrev hCurr : ℕ}
    (x : Fin n → Fin dPrev → Fin hPrev → ℝ) (θ : MHAWeights dPrev dCurr hPrev hCurr) :
    mhaLayerMap x θ = fun p q j ↦ ∑ p' : Fin n,
      InformationTheory.softmax ((mhaProject x θ.2.2 * θ.1 j * (mhaProject x θ.2.2)ᵀ) p) p' *
        (mhaProject x θ.2.2 * θ.2.1 j) p' q := by rfl

/-- Entrywise evaluation of `mhaLayerMap`. -/
@[simp]
lemma mhaLayerMap_apply {n dPrev dCurr hPrev hCurr : ℕ}
    (x : Fin n → Fin dPrev → Fin hPrev → ℝ) (θ : MHAWeights dPrev dCurr hPrev hCurr)
    (p : Fin n) (q : Fin dCurr) (j : Fin hCurr) :
    mhaLayerMap x θ p q j = ∑ p' : Fin n,
      InformationTheory.softmax ((mhaProject x θ.2.2 * θ.1 j * (mhaProject x θ.2.2)ᵀ) p) p' *
        (mhaProject x θ.2.2 * θ.2.1 j) p' q := by rfl

/-- Deep multi-head attention network of depth `L ≥ 1` on `n`-token sequences with per-layer token
dimensions `d` and head counts `h` satisfying `h 0 = 1` and `h (Fin.last L) = 1`. -/
@[expose] noncomputable def mhaModel {L : ℕ} (_hL : 1 ≤ L) (n : ℕ) (d h : Fin (L + 1) → ℕ)
    (_hh0 : h 0 = 1) (_hhL : h (Fin.last L) = 1) : DeepModel.{0, 0} L where
  V i := Fin n → Fin (d i) → Fin (h i) → ℝ
  Theta i := MHAWeights (d i.castSucc) (d i.succ) (h i.castSucc) (h i.succ)
  layer _ x θᵢ := mhaLayerMap x θᵢ

/-- Layer map evaluation for `mhaModel`. -/
@[simp]
lemma mhaModel_layer {L : ℕ} (hL : 1 ≤ L) (n : ℕ) (d h : Fin (L + 1) → ℕ)
    (hh0 : h 0 = 1) (hhL : h (Fin.last L) = 1) (i : Fin L)
    (x : (mhaModel hL n d h hh0 hhL).V i.castSucc)
    (θᵢ : (mhaModel hL n d h hh0 hhL).Theta i) :
    (mhaModel hL n d h hh0 hhL).layer i x θᵢ = mhaLayerMap x θᵢ := by rfl

end Architecture

section LatentSymmetries

/-- Left tokenwise action of `GL (Fin m) ℝ` on sequences `Fin n → Fin m → ℝ`. -/
@[instance_reducible]
def glSeqAction (m n : ℕ) :
    MulAction (Matrix.GeneralLinearGroup (Fin m) ℝ) (Fin n → Fin m → ℝ) where
  smul M seq p q := ((M : Matrix (Fin m) (Fin m) ℝ) *ᵥ seq p) q
  one_smul seq := by ext p q; simp
  mul_smul M₁ M₂ seq := by
    ext p q
    change (((M₁ * M₂ : Matrix.GeneralLinearGroup (Fin m) ℝ) :
      Matrix (Fin m) (Fin m) ℝ) *ᵥ seq p) q =
      ((M₁ : Matrix (Fin m) (Fin m) ℝ) *ᵥ
        fun q' ↦ ((M₂ : Matrix (Fin m) (Fin m) ℝ) *ᵥ seq p) q') q
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mulVec_mulVec]

/-- Definitional evaluation of `glSeqAction`. -/
@[simp]
lemma actSmul_glSeqAction (m n : ℕ) (M : Matrix.GeneralLinearGroup (Fin m) ℝ)
    (seq : Fin n → Fin m → ℝ) (p : Fin n) (q : Fin m) :
    actSmul (glSeqAction m n) M seq p q = ((M : Matrix (Fin m) (Fin m) ℝ) *ᵥ seq p) q := by
  rw [actSmul_def]; rfl

section WreathLocal

/-- Local `MulAction` instance enabling `TauCeti.WreathProduct` product-action synthesis. -/
local instance instGLSeqAction (m n : ℕ) :
    MulAction (Matrix.GeneralLinearGroup (Fin m) ℝ) (Fin n → Fin m → ℝ) :=
  glSeqAction m n

/-- Left action of the wreath product `GL (Fin d) ℝ ≀ Sym (Fin h)` on `Fin n → Fin d → Fin h → ℝ`,
obtained by transporting `TauCeti.WreathProduct`'s canonical product action across the
head-sequence equivalence `(Fin n → Fin d → Fin h → ℝ) ≃ (Fin h → Fin n → Fin d → ℝ)`. -/
@[instance_reducible]
def mhaWreathAction (n d h : ℕ) :
    MulAction (TauCeti.WreathProduct (Matrix.GeneralLinearGroup (Fin d) ℝ) (Fin h))
      (Fin n → Fin d → Fin h → ℝ) where
  smul w X p q s := (w • fun s' p' q' ↦ X p' q' s') s p q
  one_smul X := by
    ext p q s
    change ((1 : TauCeti.WreathProduct (Matrix.GeneralLinearGroup (Fin d) ℝ) (Fin h)) •
      fun s' p' q' ↦ X p' q' s') s p q = X p q s
    rw [one_smul]
  mul_smul w₁ w₂ X := by
    ext p q s
    change ((w₁ * w₂) • fun s' p' q' ↦ X p' q' s') s p q =
      (w₁ • fun s' p' q' ↦ (w₂ • fun s'' p'' q'' ↦ X p'' q'' s'') s' p' q') s p q
    rw [mul_smul]

/-- `mhaWreathAction` coincides per head with `TauCeti.WreathProduct`'s product action under
`glSeqAction`. -/
theorem mhaWreathAction_eq_product_smul (n d h : ℕ)
    (w : TauCeti.WreathProduct (Matrix.GeneralLinearGroup (Fin d) ℝ) (Fin h))
    (X : Fin n → Fin d → Fin h → ℝ) (s : Fin h) :
    (fun p q ↦ actSmul (mhaWreathAction n d h) w X p q s) = (w • fun s' p q ↦ X p q s') s := by
  ext p q; rw [actSmul_def]; rfl

end WreathLocal

/-- Coordinate evaluation formula for `mhaWreathAction`. -/
@[simp]
lemma actSmul_mhaWreathAction (n d h : ℕ)
    (w : TauCeti.WreathProduct (Matrix.GeneralLinearGroup (Fin d) ℝ) (Fin h))
    (X : Fin n → Fin d → Fin h → ℝ) (p : Fin n) (q : Fin d) (s : Fin h) :
    actSmul (mhaWreathAction n d h) w X p q s =
      ((w.left s : Matrix (Fin d) (Fin d) ℝ) *ᵥ (fun q' ↦ X p q' (w.right⁻¹ s))) q := by
  let _ : MulAction (Matrix.GeneralLinearGroup (Fin d) ℝ) (Fin n → Fin d → ℝ) := glSeqAction d n
  rw [actSmul_def]; change (w • fun s' p' q' ↦ X p' q' s') s p q = _
  rw [TauCeti.WreathProduct.product_smul]; rfl

/-- Latent symmetry subgroup at layer index `i`: the full wreath product for intermediate layers
`0 < i < L`, and the trivial subgroup `⊥` at the endpoints `i = 0` and `i = L`. -/
def mhaSymmSubgroup (L : ℕ) (d h : Fin (L + 1) → ℕ) (i : Fin (L + 1)) :
    Subgroup (TauCeti.WreathProduct (Matrix.GeneralLinearGroup (Fin (d i)) ℝ) (Fin (h i))) :=
  if 0 < i.val ∧ i.val < L then ⊤ else ⊥

/-- At the input index `0`, `mhaSymmSubgroup` is trivial. -/
@[simp]
lemma mhaSymmSubgroup_zero (L : ℕ) (d h : Fin (L + 1) → ℕ) :
    mhaSymmSubgroup L d h 0 = ⊥ := by simp [mhaSymmSubgroup]

/-- At the output index `Fin.last L`, `mhaSymmSubgroup` is trivial. -/
@[simp]
lemma mhaSymmSubgroup_last (L : ℕ) (d h : Fin (L + 1) → ℕ) :
    mhaSymmSubgroup L d h (Fin.last L) = ⊥ := by simp [mhaSymmSubgroup]

/-- At every intermediate index `0 < i.val < L`, `mhaSymmSubgroup` is `⊤`. -/
lemma mhaSymmSubgroup_mid (L : ℕ) (d h : Fin (L + 1) → ℕ) {i : Fin (L + 1)}
    (hi0 : 0 < i.val) (hiL : i.val < L) :
    mhaSymmSubgroup L d h i = ⊤ := by simp [mhaSymmSubgroup, hi0, hiL]

/-- Latent symmetry structure on `mhaModel` given by `mhaSymmSubgroup` and `mhaWreathAction`. -/
@[expose] def mhaLatentSymmetry {L : ℕ} (hL : 1 ≤ L) (n : ℕ) (d h : Fin (L + 1) → ℕ)
    (hh0 : h 0 = 1) (hhL : h (Fin.last L) = 1) :
    LatentSymmetry.{0, 0, 0} (mhaModel hL n d h hh0 hhL) where
  K i := ↥(mhaSymmSubgroup L d h i)
  groupK _ := inferInstance
  actionK i := pullMulActionHom (mhaWreathAction n (d i) (h i)) (mhaSymmSubgroup L d h i).subtype
  trivial_zero := by rw [mhaSymmSubgroup_zero]; infer_instance
  trivial_last := by rw [mhaSymmSubgroup_last]; infer_instance

/-- Action of `(mhaLatentSymmetry ...).actionK i` reduces to `mhaWreathAction` on the underlying
wreath-product element. -/
@[simp]
lemma mhaLatentSymmetry_actSmul {L : ℕ} (hL : 1 ≤ L) (n : ℕ) (d h : Fin (L + 1) → ℕ)
    (hh0 : h 0 = 1) (hhL : h (Fin.last L) = 1) (i : Fin (L + 1))
    (k : (mhaLatentSymmetry hL n d h hh0 hhL).K i)
    (X : (mhaModel hL n d h hh0 hhL).V i) :
    actSmul ((mhaLatentSymmetry hL n d h hh0 hhL).actionK i) k X =
      actSmul (mhaWreathAction n (d i) (h i)) k.1 X :=
  actSmul_pullMulActionHom (mhaWreathAction n (d i) (h i))
    (mhaSymmSubgroup L d h i).subtype k X

end LatentSymmetries

section TokenwiseEndpointAdjunction

/-- Diagonal tokenwise linear action of `G` on `Fin n → Fin d → Fin h → ℝ` induced by a linear
representation `ρ : Representation ℝ G (Fin d → ℝ)`. -/
@[instance_reducible]
def mhaTokenwiseAction {G : Type*} [Group G] (n d h : ℕ)
    (ρ : Representation ℝ G (Fin d → ℝ)) :
    MulAction G (Fin n → Fin d → Fin h → ℝ) where
  smul g X p q s := (ρ g (fun q' ↦ X p q' s)) q
  one_smul X := by ext p q s; change (ρ 1 (fun q' ↦ X p q' s)) q = X p q s; rw [map_one]; rfl
  mul_smul g₁ g₂ X := by
    ext p q s
    change (ρ (g₁ * g₂) (fun q' ↦ X p q' s)) q =
      (ρ g₁ (fun q' ↦ (ρ g₂ (fun q'' ↦ X p q'' s)) q')) q
    rw [map_mul]; rfl

/-- Evaluation formula for `mhaTokenwiseAction`. -/
@[simp]
lemma actSmul_mhaTokenwiseAction {G : Type*} [Group G] (n d h : ℕ)
    (ρ : Representation ℝ G (Fin d → ℝ)) (g : G) (X : Fin n → Fin d → Fin h → ℝ)
    (p : Fin n) (q : Fin d) (s : Fin h) :
    actSmul (mhaTokenwiseAction n d h ρ) g X p q s = (ρ g (fun q' ↦ X p q' s)) q := by
  rw [actSmul_def]; rfl

private lemma rep_apply_eq_sum {G : Type*} [Group G] {d : ℕ}
    (ρ : Representation ℝ G (Fin d → ℝ)) (g : G) (v : Fin d → ℝ) (q : Fin d) :
    (ρ g v) q = ∑ q' : Fin d, LinearMap.toMatrix' (ρ g) q q' * v q' := by
  rw [← LinearMap.toMatrix'_mulVec (ρ g) v]; rfl

/-- Left `G`-action on first-layer MHA weights induced by a token representation `ρIn`,
multiplying `wO` on the left head-wise block by `(LinearMap.toMatrix' (ρIn g⁻¹))ᵀ`. -/
@[instance_reducible]
def mhaFirstLayerAction {G : Type*} [Group G] (dPrev dCurr hPrev hCurr : ℕ)
    (ρIn : Representation ℝ G (Fin dPrev → ℝ)) :
    MulAction G (MHAWeights dPrev dCurr hPrev hCurr) where
  smul g θ := (θ.1, θ.2.1, Matrix.of fun (sq : Fin hPrev × Fin dPrev) r ↦
    ∑ q : Fin dPrev, (LinearMap.toMatrix' (ρIn g⁻¹))ᵀ sq.2 q * θ.2.2 (sq.1, q) r)
  one_smul θ := by
    refine Prod.ext rfl (Prod.ext rfl ?_); ext ⟨s, q'⟩ r
    change (∑ q : Fin dPrev,
      (LinearMap.toMatrix' (ρIn (1 : G)⁻¹))ᵀ q' q * θ.2.2 (s, q) r) = θ.2.2 (s, q') r
    rw [inv_one, map_one]; simp [LinearMap.toMatrix'_one, Matrix.one_apply]
  mul_smul g₁ g₂ θ := by
    refine Prod.ext rfl (Prod.ext rfl ?_); ext ⟨s, q'⟩ r
    change (∑ q : Fin dPrev,
      (LinearMap.toMatrix' (ρIn (g₁ * g₂)⁻¹))ᵀ q' q * θ.2.2 (s, q) r) =
      ∑ q : Fin dPrev, (LinearMap.toMatrix' (ρIn g₁⁻¹))ᵀ q' q *
        (∑ q'' : Fin dPrev, (LinearMap.toMatrix' (ρIn g₂⁻¹))ᵀ q q'' * θ.2.2 (s, q'') r)
    rw [show (LinearMap.toMatrix' (ρIn (g₁ * g₂)⁻¹))ᵀ =
        (LinearMap.toMatrix' (ρIn g₁⁻¹))ᵀ * (LinearMap.toMatrix' (ρIn g₂⁻¹))ᵀ by
      rw [mul_inv_rev, map_mul, Module.End.mul_eq_comp, LinearMap.toMatrix'_comp,
        Matrix.transpose_mul]]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluation of `mhaFirstLayerAction` on the weight tuple components. -/
@[simp]
lemma actSmul_mhaFirstLayerAction {G : Type*} [Group G] (dPrev dCurr hPrev hCurr : ℕ)
    (ρIn : Representation ℝ G (Fin dPrev → ℝ)) (g : G) (θ : MHAWeights dPrev dCurr hPrev hCurr) :
    actSmul (mhaFirstLayerAction dPrev dCurr hPrev hCurr ρIn) g θ =
      (θ.1, θ.2.1, Matrix.of fun (sq : Fin hPrev × Fin dPrev) r ↦
        ∑ q : Fin dPrev, (LinearMap.toMatrix' (ρIn g⁻¹))ᵀ sq.2 q * θ.2.2 (sq.1, q) r) := by
  rw [actSmul_def]; rfl

/-- Left `G`-action on last-layer MHA weights induced by an output token representation `ρOut`,
multiplying each value matrix `wV j` on the right by `(LinearMap.toMatrix' (ρOut g))ᵀ`. -/
@[instance_reducible]
def mhaLastLayerAction {G : Type*} [Group G] (dPrev dCurr hPrev hCurr : ℕ)
    (ρOut : Representation ℝ G (Fin dCurr → ℝ)) :
    MulAction G (MHAWeights dPrev dCurr hPrev hCurr) where
  smul g θ := (θ.1, fun j ↦ θ.2.1 j * (LinearMap.toMatrix' (ρOut g))ᵀ, θ.2.2)
  one_smul θ := by
    refine Prod.ext rfl (Prod.ext ?_ rfl); funext j
    change θ.2.1 j * (LinearMap.toMatrix' (ρOut 1))ᵀ = θ.2.1 j
    rw [map_one]; simp [LinearMap.toMatrix'_one]
  mul_smul g₁ g₂ θ := by
    refine Prod.ext rfl (Prod.ext ?_ rfl); funext j
    change θ.2.1 j * (LinearMap.toMatrix' (ρOut (g₁ * g₂)))ᵀ =
      (θ.2.1 j * (LinearMap.toMatrix' (ρOut g₂))ᵀ) * (LinearMap.toMatrix' (ρOut g₁))ᵀ
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.toMatrix'_comp, Matrix.transpose_mul,
      Matrix.mul_assoc]

/-- Evaluation of `mhaLastLayerAction` on the weight tuple components. -/
@[simp]
lemma actSmul_mhaLastLayerAction {G : Type*} [Group G] (dPrev dCurr hPrev hCurr : ℕ)
    (ρOut : Representation ℝ G (Fin dCurr → ℝ)) (g : G) (θ : MHAWeights dPrev dCurr hPrev hCurr) :
    actSmul (mhaLastLayerAction dPrev dCurr hPrev hCurr ρOut) g θ =
      (θ.1, fun j ↦ θ.2.1 j * (LinearMap.toMatrix' (ρOut g))ᵀ, θ.2.2) := by
  rw [actSmul_def]; rfl

private lemma mhaProject_tokenwise {G : Type*} [Group G] (n : ℕ) {dPrev hPrev : ℕ}
    (ρIn : Representation ℝ G (Fin dPrev → ℝ)) (g : G)
    (X : Fin n → Fin dPrev → Fin hPrev → ℝ)
    (wO : Matrix (Fin hPrev × Fin dPrev) (Fin dPrev) ℝ) :
    mhaProject (actSmul (mhaTokenwiseAction n dPrev hPrev ρIn) g X) wO =
      mhaProject X (Matrix.of fun (sq : Fin hPrev × Fin dPrev) r ↦
        ∑ q : Fin dPrev, (LinearMap.toMatrix' (ρIn g⁻¹⁻¹))ᵀ sq.2 q * wO (sq.1, q) r) := by
  ext p r
  simp only [mhaProject_apply, actSmul_mhaTokenwiseAction, Matrix.of_apply, inv_inv,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hterm : ∀ q : Fin dPrev, (ρIn g (fun q' ↦ X p q' s)) q * wO (s, q) r =
      ∑ q' : Fin dPrev, X p q' s * (LinearMap.toMatrix' (ρIn g) q q' * wO (s, q) r) := fun q ↦ by
    rw [rep_apply_eq_sum ρIn g (fun q' ↦ X p q' s) q, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q' _ ↦ (Finset.mul_sum _ _ _).symm

private lemma mhaLayerMap_firstLayerAdj {G : Type*} [Group G] (n : ℕ)
    {dPrev dCurr hPrev hCurr : ℕ} (ρIn : Representation ℝ G (Fin dPrev → ℝ)) (g : G)
    (X : Fin n → Fin dPrev → Fin hPrev → ℝ) (θ : MHAWeights dPrev dCurr hPrev hCurr) :
    mhaLayerMap (actSmul (mhaTokenwiseAction n dPrev hPrev ρIn) g X) θ =
      mhaLayerMap X (actSmul (mhaFirstLayerAction dPrev dCurr hPrev hCurr ρIn) g⁻¹ θ) := by
  ext p q j; simp only [mhaLayerMap_apply, actSmul_mhaFirstLayerAction]; rw [mhaProject_tokenwise]

private lemma mhaLayerMap_lastLayerAdj {G : Type*} [Group G] (n : ℕ)
    {dPrev dCurr hPrev hCurr : ℕ} (ρOut : Representation ℝ G (Fin dCurr → ℝ)) (g : G)
    (X : Fin n → Fin dPrev → Fin hPrev → ℝ) (θ : MHAWeights dPrev dCurr hPrev hCurr) :
    actSmul (mhaTokenwiseAction n dCurr hCurr ρOut) g (mhaLayerMap X θ) =
      mhaLayerMap X (actSmul (mhaLastLayerAction dPrev dCurr hPrev hCurr ρOut) g θ) := by
  ext p q j; rw [actSmul_mhaTokenwiseAction, rep_apply_eq_sum]
  simp only [mhaLayerMap_apply, Finset.mul_sum, actSmul_mhaLastLayerAction]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p' _ ↦ ?_
  simp only [Matrix.mul_apply, Finset.mul_sum, Matrix.transpose_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mhaLastAdj_aux {G : Type*} [Group G] (n : ℕ) {L : ℕ}
    (d h : Fin (L + 1) → ℕ) {i : Fin L} {endIdx : Fin (L + 1)} (hi : i.succ = endIdx)
    (ρOut : Representation ℝ G (Fin (d endIdx) → ℝ)) :
    ∃ actLast : MulAction G (MHAWeights (d i.castSucc) (d i.succ) (h i.castSucc) (h i.succ)),
      ∀ (g : G) (x : Fin n → Fin (d i.castSucc) → Fin (h i.castSucc) → ℝ)
        (θ : MHAWeights (d i.castSucc) (d i.succ) (h i.castSucc) (h i.succ)),
        actSmul (mhaTokenwiseAction n (d endIdx) (h endIdx) ρOut) g
          (cast (congrArg (fun k ↦ Fin n → Fin (d k) → Fin (h k) → ℝ) hi) (mhaLayerMap x θ)) =
          cast (congrArg (fun k ↦ Fin n → Fin (d k) → Fin (h k) → ℝ) hi)
            (mhaLayerMap x (actSmul actLast g θ)) := by
  subst hi
  exact ⟨mhaLastLayerAction _ _ _ _ ρOut, fun g x θ ↦ mhaLayerMap_lastLayerAdj n ρOut g x θ⟩

/-- Multi-head attention networks satisfy the endpoint adjunction property for arbitrary tokenwise
linear representations at the input and output endpoints. -/
theorem mha_hasEndpointAdjunction {L : ℕ} (hL : 1 ≤ L) (n : ℕ) (d h : Fin (L + 1) → ℕ)
    (hh0 : h 0 = 1) (hhL : h (Fin.last L) = 1) {G : Type*} [Group G]
    (ρIn : Representation ℝ G (Fin (d 0) → ℝ))
    (ρOut : Representation ℝ G (Fin (d (Fin.last L)) → ℝ)) :
    HasEndpointAdjunction hL (mhaModel hL n d h hh0 hhL) G
      (mhaTokenwiseAction n (d 0) (h 0) ρIn)
      (mhaTokenwiseAction n (d (Fin.last L)) (h (Fin.last L)) ρOut) :=
  (hasEndpointAdjunction_iff hL (mhaModel hL n d h hh0 hhL) G
    (mhaTokenwiseAction n (d 0) (h 0) ρIn)
    (mhaTokenwiseAction n (d (Fin.last L)) (h (Fin.last L)) ρOut)).mpr
    ⟨⟨mhaFirstLayerAction (d 0) (d (⟨0, hL⟩ : Fin L).succ) (h 0)
        (h (⟨0, hL⟩ : Fin L).succ) ρIn,
      fun g x θ₁ ↦ mhaLayerMap_firstLayerAdj n ρIn g x θ₁⟩,
     mhaLastAdj_aux n d h (lastLayerIdx_succ hL) ρOut⟩

/-- If an identifiable parameter tuple of `mhaModel` realizes an end-to-end `G`-equivariant map
under tokenwise linear representations, then every layer is `G`-equivariant with intermediate
latent actions factoring through `G →* KM.K i`. -/
theorem mha_layer_equivariant_of_identifiable {L : ℕ} (hL : 1 ≤ L) (n : ℕ)
    (d h : Fin (L + 1) → ℕ) (hh0 : h 0 = 1) (hhL : h (Fin.last L) = 1) {G : Type*} [Group G]
    (ρIn : Representation ℝ G (Fin (d 0) → ℝ))
    (ρOut : Representation ℝ G (Fin (d (Fin.last L)) → ℝ))
    {θ : (mhaModel hL n d h hh0 hhL).Param}
    (hId : IsIdentifiable (mhaLatentSymmetry hL n d h hh0 hhL) θ)
    (hEq : IsEquivariant (mhaModel hL n d h hh0 hhL) G
      (mhaTokenwiseAction n (d 0) (h 0) ρIn)
      (mhaTokenwiseAction n (d (Fin.last L)) (h (Fin.last L)) ρOut) θ) :
    ∃ ρ : (i : Fin (L + 1)) → (G →* (mhaLatentSymmetry hL n d h hh0 hhL).K i),
      let M := mhaModel hL n d h hh0 hhL
      let KM := mhaLatentSymmetry hL n d h hh0 hhL
      let actIn := mhaTokenwiseAction n (d 0) (h 0) ρIn
      let actOut := mhaTokenwiseAction n (d (Fin.last L)) (h (Fin.last L)) ρOut
      let actLatent : (i : Fin (L + 1)) → MulAction G (M.V i) := fun i ↦
        if h0 : i = 0 then h0 ▸ actIn
        else if hlast : i = Fin.last L then hlast ▸ actOut
        else pullMulActionHom (KM.actionK i) (ρ i)
      ∀ i : Fin L, IsLayerEquivariant M i (actLatent i.castSucc) (actLatent i.succ) (θ i) :=
  mainTheorem_of_identifiable hL (mhaLatentSymmetry hL n d h hh0 hhL)
    (mhaTokenwiseAction n (d 0) (h 0) ρIn)
    (mhaTokenwiseAction n (d (Fin.last L)) (h (Fin.last L)) ρOut)
    (mha_hasEndpointAdjunction hL n d h hh0 hhL ρIn ρOut) hId hEq

end TokenwiseEndpointAdjunction

section TokenPermutations

/-- Left token-permutation action of `G` on `Fin n → Fin d → Fin h → ℝ` via a homomorphism
`π : G →* Equiv.Perm (Fin n)`. -/
@[instance_reducible]
def mhaTokenPermAction {G : Type*} [Group G] (n d h : ℕ) (π : G →* Equiv.Perm (Fin n)) :
    MulAction G (Fin n → Fin d → Fin h → ℝ) where
  smul g X p q s := X ((π g)⁻¹ p) q s
  one_smul X := by
    ext p q s; change X ((π 1)⁻¹ p) q s = X p q s
    rw [map_one, inv_one, Equiv.Perm.coe_one, id_eq]
  mul_smul g₁ g₂ X := by
    ext p q s; change X ((π (g₁ * g₂))⁻¹ p) q s = X ((π g₂)⁻¹ ((π g₁)⁻¹ p)) q s
    rw [map_mul, mul_inv_rev, Equiv.Perm.mul_apply]

/-- Evaluation formula for `mhaTokenPermAction`. -/
@[simp]
lemma actSmul_mhaTokenPermAction {G : Type*} [Group G] (n d h : ℕ)
    (π : G →* Equiv.Perm (Fin n)) (g : G) (X : Fin n → Fin d → Fin h → ℝ)
    (p : Fin n) (q : Fin d) (s : Fin h) :
    actSmul (mhaTokenPermAction n d h π) g X p q s = X ((π g)⁻¹ p) q s := by
  rw [actSmul_def]; rfl

/-- Token permutations commute with the wreath-product latent action `mhaWreathAction`. -/
theorem mhaTokenPermAction_comm_wreath {G : Type*} [Group G] (n d h : ℕ)
    (π : G →* Equiv.Perm (Fin n)) (g : G)
    (w : TauCeti.WreathProduct (Matrix.GeneralLinearGroup (Fin d) ℝ) (Fin h))
    (X : Fin n → Fin d → Fin h → ℝ) :
    actSmul (mhaTokenPermAction n d h π) g (actSmul (mhaWreathAction n d h) w X) =
      actSmul (mhaWreathAction n d h) w (actSmul (mhaTokenPermAction n d h π) g X) := by
  ext p q s; simp only [actSmul_mhaTokenPermAction, actSmul_mhaWreathAction]

private lemma mhaProject_tokenPerm {G : Type*} [Group G] {n dPrev hPrev : ℕ}
    (π : G →* Equiv.Perm (Fin n)) (g : G) (X : Fin n → Fin dPrev → Fin hPrev → ℝ)
    (wO : Matrix (Fin hPrev × Fin dPrev) (Fin dPrev) ℝ) (p : Fin n) (r : Fin dPrev) :
    mhaProject (actSmul (mhaTokenPermAction n dPrev hPrev π) g X) wO p r =
      mhaProject X wO ((π g)⁻¹ p) r := by
  simp only [mhaProject_apply, actSmul_mhaTokenPermAction]

/-- Every multi-head attention layer map is equivariant under token permutations. -/
theorem mhaLayerMap_tokenPerm {G : Type*} [Group G] {n dPrev dCurr hPrev hCurr : ℕ}
    (π : G →* Equiv.Perm (Fin n)) (g : G) (X : Fin n → Fin dPrev → Fin hPrev → ℝ)
    (θ : MHAWeights dPrev dCurr hPrev hCurr) :
    mhaLayerMap (actSmul (mhaTokenPermAction n dPrev hPrev π) g X) θ =
      actSmul (mhaTokenPermAction n dCurr hCurr π) g (mhaLayerMap X θ) := by
  ext p q j
  simp only [mhaLayerMap_apply, actSmul_mhaTokenPermAction]
  let σ : Equiv.Perm (Fin n) := π g
  have hattn : (mhaProject (actSmul (mhaTokenPermAction n dPrev hPrev π) g X) θ.2.2 * θ.1 j *
        (mhaProject (actSmul (mhaTokenPermAction n dPrev hPrev π) g X) θ.2.2)ᵀ) p =
      ((mhaProject X θ.2.2 * θ.1 j * (mhaProject X θ.2.2)ᵀ) (σ⁻¹ p)) ∘ ⇑(σ⁻¹) := by
    ext p'; simp only [Function.comp_apply, Matrix.mul_apply, Matrix.transpose_apply,
      mhaProject_tokenPerm]; rfl
  have hsmax : InformationTheory.softmax ((mhaProject (actSmul (mhaTokenPermAction n dPrev hPrev π)
        g X) θ.2.2 * θ.1 j *
      (mhaProject (actSmul (mhaTokenPermAction n dPrev hPrev π) g X) θ.2.2)ᵀ) p) =
      InformationTheory.softmax
        ((mhaProject X θ.2.2 * θ.1 j * (mhaProject X θ.2.2)ᵀ) (σ⁻¹ p)) ∘ ⇑(σ⁻¹) := by
    rw [hattn]; exact InformationTheory.softmax_comp_equiv (σ⁻¹ : Fin n ≃ Fin n) _
  have hval : ∀ p' : Fin n,
      (mhaProject (actSmul (mhaTokenPermAction n dPrev hPrev π) g X) θ.2.2 * θ.2.1 j) p' q =
        (mhaProject X θ.2.2 * θ.2.1 j) (σ⁻¹ p') q := fun p' ↦ by
    simp only [Matrix.mul_apply, mhaProject_tokenPerm]; rfl
  simp_rw [hsmax, hval, Function.comp_apply]
  exact Equiv.sum_comp (σ⁻¹ : Fin n ≃ Fin n) fun u ↦
    InformationTheory.softmax ((mhaProject X θ.2.2 * θ.1 j * (mhaProject X θ.2.2)ᵀ) (σ⁻¹ p)) u *
      (mhaProject X θ.2.2 * θ.2.1 j) u q

/-- `mhaModel` satisfies generalized layerwise adjunction under token permutations (with trivial
parameter actions on every layer). -/
theorem mha_tokenPerm_hasLayerwiseAdjunction {L : ℕ} (hL : 1 ≤ L) (n : ℕ)
    (d h : Fin (L + 1) → ℕ) (hh0 : h 0 = 1) (hhL : h (Fin.last L) = 1) {G : Type*} [Group G]
    (π : G →* Equiv.Perm (Fin n)) :
    HasLayerwiseAdjunction (mhaLatentSymmetry hL n d h hh0 hhL) G
      (fun i ↦ mhaTokenPermAction n (d i) (h i) π) := by
  refine (hasLayerwiseAdjunction_iff (mhaLatentSymmetry hL n d h hh0 hhL) G
    (fun i ↦ mhaTokenPermAction n (d i) (h i) π)).mpr
    ⟨?_, fun i ↦ trivialMulAction G ((mhaModel hL n d h hh0 hhL).Theta i), ?_⟩
  · intro i g k x
    have h1 := mhaLatentSymmetry_actSmul hL n d h hh0 hhL i k x
    have h2 := mhaLatentSymmetry_actSmul hL n d h hh0 hhL i k
      (actSmul (X := (mhaModel hL n d h hh0 hhL).V i)
        (mhaTokenPermAction n (d i) (h i) π) g x)
    rw [h1, h2]; exact mhaTokenPermAction_comm_wreath n (d i) (h i) π g k.1 x
  · intro i g x θᵢ
    have hstep : (mhaModel hL n d h hh0 hhL).layer i
          (actSmul (mhaTokenPermAction n (d i.castSucc) (h i.castSucc) π) g x) θᵢ =
        actSmul (X := (mhaModel hL n d h hh0 hhL).V i.succ)
          (mhaTokenPermAction n (d i.succ) (h i.succ) π) g
          ((mhaModel hL n d h hh0 hhL).layer i x θᵢ) := mhaLayerMap_tokenPerm π g x θᵢ
    rw [hstep]
    exact (actSmul_inv_smul (X := (mhaModel hL n d h hh0 hhL).V i.succ) _ g _).trans
      (by rw [actSmul_trivialMulAction])

private lemma mha_tokenPerm_evalUpTo {L : ℕ} (hL : 1 ≤ L) (n : ℕ) (d h : Fin (L + 1) → ℕ)
    (hh0 : h 0 = 1) (hhL : h (Fin.last L) = 1) {G : Type*} [Group G]
    (π : G →* Equiv.Perm (Fin n)) (θ : (mhaModel hL n d h hh0 hhL).Param) (g : G) :
    ∀ (k : ℕ) (hk : k ≤ L) (x : (mhaModel hL n d h hh0 hhL).V 0),
      (mhaModel hL n d h hh0 hhL).evalUpTo θ k hk
          (actSmul (mhaTokenPermAction n (d 0) (h 0) π) g x) =
        actSmul (mhaTokenPermAction n (d ⟨k, Nat.lt_succ_of_le hk⟩)
          (h ⟨k, Nat.lt_succ_of_le hk⟩) π) g ((mhaModel hL n d h hh0 hhL).evalUpTo θ k hk x)
  | 0, _, x => by rw [DeepModel.evalUpTo_zero, DeepModel.evalUpTo_zero]; rfl
  | k + 1, hk, x => by
    rw [DeepModel.evalUpTo_succ, DeepModel.evalUpTo_succ,
      mha_tokenPerm_evalUpTo hL n d h hh0 hhL π θ g k (Nat.le_of_succ_le hk) x]
    exact mhaLayerMap_tokenPerm π g _ (θ ⟨k, hk⟩)

/-- Unconditional end-to-end token-permutation equivariance of `mhaModel` for any parameter
tuple `θ`. -/
theorem mha_tokenPerm_isEquivariant {L : ℕ} (hL : 1 ≤ L) (n : ℕ) (d h : Fin (L + 1) → ℕ)
    (hh0 : h 0 = 1) (hhL : h (Fin.last L) = 1) {G : Type*} [Group G]
    (π : G →* Equiv.Perm (Fin n)) (θ : (mhaModel hL n d h hh0 hhL).Param) :
    IsEquivariant (mhaModel hL n d h hh0 hhL) G
      (mhaTokenPermAction n (d 0) (h 0) π)
      (mhaTokenPermAction n (d (Fin.last L)) (h (Fin.last L)) π) θ :=
  (isEquivariant_iff (mhaModel hL n d h hh0 hhL) G (mhaTokenPermAction n (d 0) (h 0) π)
    (mhaTokenPermAction n (d (Fin.last L)) (h (Fin.last L)) π) θ).mpr fun g x ↦ by
      rw [DeepModel.eval_def, DeepModel.eval_def]
      exact mha_tokenPerm_evalUpTo hL n d h hh0 hhL π θ g L (Nat.le_refl L) x

/-- For an identifiable parameter tuple of `mhaModel`, token-permutation equivariance yields
layerwise equivariance with combined actions `g •_perm (ρᵢ(g) •_K _)`. -/
theorem mha_tokenPerm_layer_equivariant_of_identifiable {L : ℕ} (hL : 1 ≤ L) (n : ℕ)
    (d h : Fin (L + 1) → ℕ) (hh0 : h 0 = 1) (hhL : h (Fin.last L) = 1) {G : Type*} [Group G]
    (π : G →* Equiv.Perm (Fin n)) {θ : (mhaModel hL n d h hh0 hhL).Param}
    (hId : IsIdentifiable (mhaLatentSymmetry hL n d h hh0 hhL) θ) :
    ∃ ρ : (i : Fin (L + 1)) → (G →* (mhaLatentSymmetry hL n d h hh0 hhL).K i),
      let M := mhaModel hL n d h hh0 hhL
      let KM := mhaLatentSymmetry hL n d h hh0 hhL
      let actBase : (i : Fin (L + 1)) → MulAction G (M.V i) :=
        fun i ↦ mhaTokenPermAction n (d i) (h i) π
      let actLatent : (i : Fin (L + 1)) → MulAction G (M.V i) := fun i ↦
        combinedMulAction (actBase i) (KM.actionK i)
          (((hasLayerwiseAdjunction_iff KM G actBase).mp
            (mha_tokenPerm_hasLayerwiseAdjunction hL n d h hh0 hhL π)).1 i) (ρ i)
      (∀ g x, actSmul (actLatent 0) g x = actSmul (actBase 0) g x) ∧
      (∀ g x, actSmul (actLatent (Fin.last L)) g x = actSmul (actBase (Fin.last L)) g x) ∧
      (∀ i : Fin L, IsLayerEquivariant M i (actLatent i.castSucc) (actLatent i.succ) (θ i)) :=
  mainTheorem_generalized_of_identifiable (mhaLatentSymmetry hL n d h hh0 hhL)
    (fun i ↦ mhaTokenPermAction n (d i) (h i) π)
    (mha_tokenPerm_hasLayerwiseAdjunction hL n d h hh0 hhL π)
    hId (mha_tokenPerm_isEquivariant hL n d h hh0 hhL π θ)

end TokenPermutations

section NonVacuity

/-- Coordinate-permutation representation of `Equiv.Perm (Fin d)` on `Fin d → ℝ`. -/
def mhaPermCoordRep (d : ℕ) : Representation ℝ (Equiv.Perm (Fin d)) (Fin d → ℝ) where
  toFun g :=
    { toFun := fun v q ↦ v (g⁻¹ q), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext v q; simp
  map_mul' g₁ g₂ := by ext v q; simp [mul_inv_rev]

/-- Evaluation formula for `mhaPermCoordRep`. -/
@[simp]
lemma mhaPermCoordRep_apply (d : ℕ) (g : Equiv.Perm (Fin d)) (v : Fin d → ℝ) (q : Fin d) :
    mhaPermCoordRep d g v q = v (g⁻¹ q) := by rfl

/-- Concrete identity-map weights (`wA = 0`, `wV = 1`, standard `wO`) for `d = 2, h = 1`. -/
def mhaIdWeights : MHAWeights 2 2 1 1 :=
  (0, (fun _ ↦ 1), Matrix.of fun (_, q) r ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) q r)

private lemma softmax_finOne (z : Fin 1 → ℝ) : InformationTheory.softmax z 0 = 1 := by
  rw [congrFun (InformationTheory.softmax_def z) 0,
    show (∑ y' : Fin 1, Real.exp (z y')) = Real.exp (z 0) by simp,
    div_self (Real.exp_pos (z 0)).ne']

private noncomputable def effMat22 (w : MHAWeights 2 2 1 1) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun q q' ↦ ∑ r : Fin 2, w.2.2 (0, q') r * w.2.1 0 r q

private lemma mhaLayerMap_fin1_eq_effMat22 (w : MHAWeights 2 2 1 1)
    (x : Fin 1 → Fin 2 → Fin 1 → ℝ) (q : Fin 2) :
    mhaLayerMap x w 0 q 0 = (effMat22 w *ᵥ (fun q' ↦ x 0 q' 0)) q := by
  simp only [mhaLayerMap_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    softmax_finOne, one_mul, Matrix.mul_apply, mhaProject_apply, Matrix.mulVec, dotProduct,
    effMat22, Matrix.of_apply]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mhaLayerMap_idWeights (x : Fin 1 → Fin 2 → Fin 1 → ℝ) :
    mhaLayerMap x mhaIdWeights = x := by
  ext p q s; fin_cases p; fin_cases s
  change mhaLayerMap x mhaIdWeights 0 q 0 = x 0 q 0
  rw [mhaLayerMap_fin1_eq_effMat22, show effMat22 mhaIdWeights = 1 by
    ext a b; dsimp [effMat22, mhaIdWeights]; simp [Matrix.one_apply, eq_comm], Matrix.one_mulVec]

private lemma fin2_ind {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨_ + 2, hn⟩ => absurd hn (by omega)

private lemma fin3_ind {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨_ + 3, hn⟩ => absurd hn (by omega)

private lemma mha_eval_two {M : DeepModel.{0, 0} 2} (θ : M.Param) (x : M.V 0) :
    M.eval θ x = M.layer 1 (M.layer 0 x (θ 0)) (θ 1) := by
  rw [DeepModel.eval_def, DeepModel.evalUpTo_succ, DeepModel.evalUpTo_succ,
    DeepModel.evalUpTo_zero]; rfl

private lemma mulVec_piSingle {A : Matrix (Fin 2) (Fin 2) ℝ} (q j : Fin 2) :
    (A *ᵥ (Pi.single j (1 : ℝ) : Fin 2 → ℝ)) q = A q j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma nonvac_actionK1
    (k : (mhaLatentSymmetry (by decide : 1 ≤ 2) 1 (fun _ ↦ 2) (fun _ ↦ 1) rfl rfl).K 1)
    (x : (mhaModel (by decide : 1 ≤ 2) 1 (fun _ ↦ 2) (fun _ ↦ 1) rfl rfl).V 1) (q : Fin 2) :
    actSmul ((mhaLatentSymmetry (by decide : 1 ≤ 2) 1 (fun _ ↦ 2) (fun _ ↦ 1) rfl rfl).actionK 1)
        k x 0 q 0 =
      ((k.1.left 0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun q' ↦ x 0 q' 0)) q := by
  have h1 := congrFun (congrFun (congrFun
    (mhaLatentSymmetry_actSmul (by decide : 1 ≤ 2) 1 (fun _ ↦ 2) (fun _ ↦ 1) rfl rfl 1 k x)
    0) q) 0
  have h2 := actSmul_mhaWreathAction 1 2 1 k.1 x 0 q 0
  have hright : k.1.right⁻¹ 0 = 0 := Subsingleton.elim _ _
  rw [h1, h2, hright]

/-- **Joint non-vacuity for endpoint tokenwise MHA equivariance**: a concrete depth-2 single-head
attention network (`n = 1`, `d = 2`, `h = 1`) with nontrivial coordinate-permutation action of
`Equiv.Perm (Fin 2)` satisfies `HasEndpointAdjunction`, `IsIdentifiable`, `IsEquivariant`, and the
layerwise equivariance conclusion of `mainTheorem_of_identifiable`. -/
theorem mha_endpoint_nonvacuous :
    let d : Fin 3 → ℕ := fun _ ↦ 2
    let h : Fin 3 → ℕ := fun _ ↦ 1
    let M := mhaModel (by decide : 1 ≤ 2) 1 d h rfl rfl
    let KM := mhaLatentSymmetry (by decide : 1 ≤ 2) 1 d h rfl rfl
    let G := Equiv.Perm (Fin 2)
    let actIn := mhaTokenwiseAction 1 2 1 (mhaPermCoordRep 2)
    let actOut := mhaTokenwiseAction 1 2 1 (mhaPermCoordRep 2)
    let θ : M.Param := fun _ ↦ mhaIdWeights
    HasEndpointAdjunction (by decide : 1 ≤ 2) M G actIn actOut ∧
      IsIdentifiable KM θ ∧ IsEquivariant M G actIn actOut θ ∧
      (∃ (g : G) (x : M.V 0), actSmul actIn g x ≠ x) ∧
      (∃ ρ : (i : Fin 3) → (G →* KM.K i),
        let actLatent : (i : Fin 3) → MulAction G (M.V i) := fun i ↦
          if h0 : i = 0 then h0 ▸ actIn
          else if hlast : i = Fin.last 2 then hlast ▸ actOut
          else pullMulActionHom (KM.actionK i) (ρ i)
        ∀ i : Fin 2, IsLayerEquivariant M i (actLatent i.castSucc) (actLatent i.succ) (θ i)) := by
  dsimp only
  let d : Fin 3 → ℕ := fun _ ↦ 2; let h : Fin 3 → ℕ := fun _ ↦ 1
  let M := mhaModel (by decide : 1 ≤ 2) 1 d h rfl rfl
  let KM := mhaLatentSymmetry (by decide : 1 ≤ 2) 1 d h rfl rfl
  let actIn := mhaTokenwiseAction 1 2 1 (mhaPermCoordRep 2)
  let actOut := mhaTokenwiseAction 1 2 1 (mhaPermCoordRep 2)
  let θ : M.Param := fun _ ↦ mhaIdWeights
  have hAdj := mha_hasEndpointAdjunction (by decide : 1 ≤ 2) 1 d h rfl rfl
    (mhaPermCoordRep 2) (mhaPermCoordRep 2)
  have hId : IsIdentifiable KM θ := by
    refine (isIdentifiable_iff KM θ).mpr fun θ' hEq ↦ ?_
    let w0 : MHAWeights 2 2 1 1 := θ' 0; let w1 : MHAWeights 2 2 1 1 := θ' 1
    have hmul : effMat22 w1 * effMat22 w0 = 1 := by
      ext q j
      let x : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ q' _ ↦ (Pi.single j (1 : ℝ) : Fin 2 → ℝ) q'
      have hx := congrFun (congrFun (congrFun (hEq x).symm 0) q) 0
      have hE1 := mha_eval_two θ' x; have hE2 := mha_eval_two θ x
      have hL0 : M.layer 0 x (θ 0) = x := mhaLayerMap_idWeights x
      have hL1 : M.layer 1 x (θ 1) = x := mhaLayerMap_idWeights x
      have hvec : (fun q' ↦ M.layer 0 x (θ' 0) 0 q' 0) =
          effMat22 w0 *ᵥ (Pi.single j (1 : ℝ) : Fin 2 → ℝ) :=
        funext fun q' ↦ mhaLayerMap_fin1_eq_effMat22 w0 x q'
      have hR1 := mhaLayerMap_fin1_eq_effMat22 w1 (M.layer 0 x (θ' 0)) q
      rw [hE1, hE2, hL0, hL1] at hx
      change (mhaLayerMap (M.layer 0 x (θ' 0)) w1 0 q 0) = x 0 q 0 at hx
      rw [hR1, hvec, Matrix.mulVec_mulVec, mulVec_piSingle] at hx
      simpa [x, Matrix.one_apply, Pi.single_apply, eq_comm] using hx
    have hdet : (effMat22 w1).det * (effMat22 w0).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    have hdet0 : (effMat22 w0).det ≠ 0 := fun hz ↦ by simp [hz] at hdet
    let u₁ := Matrix.GeneralLinearGroup.mkOfDetNeZero (effMat22 w0) hdet0
    have hu₁_val : (u₁ : Matrix (Fin 2) (Fin 2) ℝ) = effMat22 w0 := rfl
    have hu₁_inv : (↑(u₁⁻¹) : Matrix (Fin 2) (Fin 2) ℝ) = effMat22 w1 := by
      have h1 : (↑u₁ : Matrix (Fin 2) (Fin 2) ℝ) * (↑(u₁⁻¹) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [← Matrix.one_mul (↑(u₁⁻¹) : Matrix (Fin 2) (Fin 2) ℝ), ← hmul, ← hu₁_val,
        Matrix.mul_assoc, h1, Matrix.mul_one]
    let w₁ : TauCeti.WreathProduct (Matrix.GeneralLinearGroup (Fin 2) ℝ) (Fin 1) :=
      SemidirectProduct.inl (fun _ ↦ u₁)
    let k₁ : KM.K 1 := ⟨w₁, by rw [mhaSymmSubgroup_mid 2 _ _ (by decide) (by decide)]; trivial⟩
    let k0 : (i : Fin 3) → KM.K i | 0 => 1 | 1 => k₁ | 2 => 1
    refine ⟨k0, fin2_ind ?_ ?_, fun k' hk' ↦ ?_⟩
    · intro x
      change M.layer 0 x (θ' 0) =
        actSmul (KM.actionK 1) (k0 1) (M.layer 0 (actSmul (KM.actionK 0) (k0 0)⁻¹ x) (θ 0))
      have hx0 : (k0 0)⁻¹ = 1 := @Subsingleton.elim (KM.K 0) KM.trivial_zero _ _
      have hx1 : M.layer 0 x (θ 0) = x := mhaLayerMap_idWeights x
      rw [hx0, actSmul_one, hx1]
      let x1 : M.V 1 := x; funext p q s
      obtain rfl : p = 0 := Subsingleton.elim p 0; obtain rfl : s = 0 := Subsingleton.elim s 0
      change mhaLayerMap x1 w0 0 q 0 = actSmul (KM.actionK 1) k₁ x1 0 q 0
      rw [nonvac_actionK1 k₁ x1 q, mhaLayerMap_fin1_eq_effMat22 w0 x1 q]
      change _ = (↑u₁ *ᵥ (fun q' ↦ x1 0 q' 0)) q; rw [hu₁_val]
    · intro x
      change M.layer 1 x (θ' 1) =
        actSmul (KM.actionK 2) (k0 2) (M.layer 1 (actSmul (KM.actionK 1) (k0 1)⁻¹ x) (θ 1))
      have hx1 : actSmul (KM.actionK 1) (k0 1)⁻¹ x = M.layer 1 x (θ' 1) := by
        let x1 : M.V 1 := x; funext p q s
        obtain rfl : p = 0 := Subsingleton.elim p 0; obtain rfl : s = 0 := Subsingleton.elim s 0
        have hwinv : (k₁⁻¹).1 = SemidirectProduct.inl (fun _ ↦ u₁⁻¹) := by
          change w₁⁻¹ = SemidirectProduct.inl (fun _ ↦ u₁⁻¹); rw [← map_inv]; rfl
        change actSmul (KM.actionK 1) k₁⁻¹ x1 0 q 0 = mhaLayerMap x1 w1 0 q 0
        rw [nonvac_actionK1 k₁⁻¹ x1 q, mhaLayerMap_fin1_eq_effMat22 w1 x1 q, hwinv]
        change (↑(u₁⁻¹) *ᵥ (fun q' ↦ x1 0 q' 0)) q = _; rw [hu₁_inv]
      have hx2 : M.layer 1 (M.layer 1 x (θ' 1)) (θ 1) = M.layer 1 x (θ' 1) :=
        mhaLayerMap_idWeights _
      rw [show k0 2 = 1 from rfl, actSmul_one, hx1, hx2]
    · funext i; revert i
      refine fin3_ind (@Subsingleton.elim (KM.K 0) KM.trivial_zero _ _) ?_
        (@Subsingleton.elim (KM.K 2) KM.trivial_last _ _)
      refine Subtype.ext (SemidirectProduct.ext ?_ (Subsingleton.elim _ _))
      funext s; obtain rfl : s = 0 := Subsingleton.elim s 0
      apply Matrix.GeneralLinearGroup.ext; intro q j
      let x : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ q' _ ↦ (Pi.single j (1 : ℝ) : Fin 2 → ℝ) q'
      let x0 : M.V (0 : Fin 2).castSucc := x; have h0 := hk' 0 x0
      have hk0_id : (k' (0 : Fin 2).castSucc)⁻¹ = 1 :=
        @Subsingleton.elim (KM.K 0) KM.trivial_zero _ _
      have hid : M.layer 0 (actSmul (KM.actionK (0 : Fin 2).castSucc)
          (k' (0 : Fin 2).castSucc)⁻¹ x0) (θ 0) = (x0 : M.V (0 : Fin 2).succ) := by
        rw [hk0_id, actSmul_one]; exact mhaLayerMap_idWeights x
      rw [hid] at h0
      have h0q := congrFun (congrFun (congrFun h0 0) q) 0
      have hact : actSmul (KM.actionK (0 : Fin 2).succ) (k' (0 : Fin 2).succ)
          (x0 : M.V (0 : Fin 2).succ) 0 q 0 =
          (((k' 1).1.left 0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
            (Pi.single j (1 : ℝ) : Fin 2 → ℝ)) q := nonvac_actionK1 (k' 1) x0 q
      have hlay : M.layer 0 x0 (θ' 0) 0 q 0 =
          (effMat22 w0 *ᵥ (Pi.single j (1 : ℝ) : Fin 2 → ℝ)) q :=
        mhaLayerMap_fin1_eq_effMat22 w0 x q
      rw [hact, hlay, mulVec_piSingle, mulVec_piSingle] at h0q
      change ((k' 1).1.left 0 : Matrix (Fin 2) (Fin 2) ℝ) q j = (u₁ : Matrix (Fin 2) (Fin 2) ℝ) q j
      rw [hu₁_val, ← h0q]
  have hEq : IsEquivariant M (Equiv.Perm (Fin 2)) actIn actOut θ :=
    (isEquivariant_iff M (Equiv.Perm (Fin 2)) actIn actOut θ).mpr fun g x ↦ by
      have hL : M.eval θ (actSmul actIn g x) = actSmul actIn g x := by
        rw [mha_eval_two]; exact (mhaLayerMap_idWeights _).trans (mhaLayerMap_idWeights _)
      have hR : M.eval θ x = x := by
        rw [mha_eval_two]; exact (mhaLayerMap_idWeights _).trans (mhaLayerMap_idWeights _)
      rw [hL, hR]; rfl
  have hNontriv : ∃ (g : Equiv.Perm (Fin 2)) (x : M.V 0), actSmul actIn g x ≠ x := by
    refine ⟨Equiv.swap 0 1, (fun _ q _ ↦ if q = 0 then (1 : ℝ) else 0), fun hsame ↦ ?_⟩
    have h0 := congrFun (congrFun (congrFun hsame 0) 0) 0
    rw [actSmul_mhaTokenwiseAction] at h0; simp at h0
  exact ⟨hAdj, hId, hEq, hNontriv, mha_layer_equivariant_of_identifiable (by decide : 1 ≤ 2) 1 d h
    rfl rfl (mhaPermCoordRep 2) (mhaPermCoordRep 2) hId hEq⟩

/-- **Joint non-vacuity for token-permutation MHA equivariance**: a depth-2 multi-head attention
network (`n = 2`, `d = 2`, `h = [1, 2, 1]`) with nontrivial `Equiv.Perm (Fin 2)` token-permutation
action and nontrivial intermediate wreath-product symmetry satisfies `HasLayerwiseAdjunction`,
unconditional end-to-end `IsEquivariant`, and unconditional `IsLayerEquivariant` for every
parameter tuple. -/
theorem mha_tokenPerm_nonvacuous :
    let d : Fin 3 → ℕ := fun _ ↦ 2
    let h : Fin 3 → ℕ | 0 => 1 | 1 => 2 | 2 => 1
    let M := mhaModel (by decide : 1 ≤ 2) 2 d h rfl rfl
    let KM := mhaLatentSymmetry (by decide : 1 ≤ 2) 2 d h rfl rfl
    let G := Equiv.Perm (Fin 2)
    let π : G →* Equiv.Perm (Fin 2) := MonoidHom.id G
    let actBase : (i : Fin 3) → MulAction G (M.V i) :=
      fun i ↦ mhaTokenPermAction 2 (d i) (h i) π
    HasLayerwiseAdjunction KM G actBase ∧
      (∀ θ : M.Param, IsEquivariant M G (actBase 0) (actBase (Fin.last 2)) θ) ∧
      (∀ (θ : M.Param) (i : Fin 2),
        IsLayerEquivariant M i (actBase i.castSucc) (actBase i.succ) (θ i)) ∧
      (∃ (g : G) (x : M.V 0), actSmul (actBase 0) g x ≠ x) ∧
      (∃ (k : KM.K 1) (x : M.V 1), actSmul (KM.actionK 1) k x ≠ x) := by
  dsimp only
  let d : Fin 3 → ℕ := fun _ ↦ 2; let h : Fin 3 → ℕ | 0 => 1 | 1 => 2 | 2 => 1
  let M := mhaModel (by decide : 1 ≤ 2) 2 d h rfl rfl
  let KM := mhaLatentSymmetry (by decide : 1 ≤ 2) 2 d h rfl rfl
  let π : Equiv.Perm (Fin 2) →* Equiv.Perm (Fin 2) := MonoidHom.id _
  let actBase : (i : Fin 3) → MulAction (Equiv.Perm (Fin 2)) (M.V i) :=
    fun i ↦ mhaTokenPermAction 2 (d i) (h i) π
  refine ⟨mha_tokenPerm_hasLayerwiseAdjunction (by decide : 1 ≤ 2) 2 d h rfl rfl π,
    fun θ ↦ mha_tokenPerm_isEquivariant (by decide : 1 ≤ 2) 2 d h rfl rfl π θ,
    fun θ i ↦ (isLayerEquivariant_iff M i (actBase i.castSucc) (actBase i.succ) (θ i)).mpr
      fun g x ↦ mhaLayerMap_tokenPerm π g x (θ i), ?_, ?_⟩
  · refine ⟨Equiv.swap 0 1, (fun p _ _ ↦ if p = 0 then (1 : ℝ) else 0), fun hsame ↦ ?_⟩
    have h0 : actSmul (mhaTokenPermAction 2 2 1 π) (Equiv.swap 0 1)
        (fun p _ _ ↦ if p = 0 then (1 : ℝ) else 0) 0 0 0 =
        if (0 : Fin 2) = 0 then (1 : ℝ) else 0 := congrFun (congrFun (congrFun hsame 0) 0) 0
    rw [actSmul_mhaTokenPermAction] at h0
    change (if (Equiv.swap (0 : Fin 2) 1)⁻¹ 0 = 0 then (1 : ℝ) else 0) = 1 at h0
    rw [show (Equiv.swap (0 : Fin 2) 1)⁻¹ 0 = 1 by decide] at h0; norm_num at h0
  · let wSwap : TauCeti.WreathProduct (Matrix.GeneralLinearGroup (Fin 2) ℝ) (Fin 2) :=
      SemidirectProduct.inr (Equiv.swap 0 1)
    let kSwap : KM.K 1 :=
      ⟨wSwap, by rw [mhaSymmSubgroup_mid 2 _ _ (by decide) (by decide)]; trivial⟩
    refine ⟨kSwap, (fun _ _ s ↦ if s = 0 then (1 : ℝ) else 0), fun hsame ↦ ?_⟩
    have h0 := congrFun (congrFun (congrFun hsame 0) 0) 0
    have hw : actSmul (KM.actionK 1) kSwap (fun _ _ s ↦ if s = 0 then (1 : ℝ) else 0) =
        actSmul (mhaWreathAction 2 2 2) wSwap (fun _ _ s ↦ if s = 0 then (1 : ℝ) else 0) :=
      mhaLatentSymmetry_actSmul (by decide : 1 ≤ 2) 2 d h rfl rfl 1 kSwap _
    rw [hw, actSmul_mhaWreathAction] at h0; simp [wSwap, Matrix.one_mulVec] at h0

end NonVacuity

end Papers.arxiv_2601_21645
