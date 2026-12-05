module

public import Papers.arxiv_2601_21645.MHA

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
# Multi-Head Attention with Positional Encodings (Section 5.2)

This module formalizes the positional-encoding analysis of Section 5.2 (`\label{sec:MHA}`,
`Main_icml_camera_ready.tex:731-732`, `arXiv:2601.21645v2`), together with the generalized
layerwise adjunction, a counterexample showing
why `HasEndpointAdjunction` (`\eqref{eq:adjunct}`) fails under nontrivial token permutations, a
degeneracy counterexample (`W_O = 0`) where `IsIdentifiable` and `IsEquivariant` fail to force
`g • P = P`, positive theorems proving `g • P = P` under layer-0 shift separation, and a joint
non-vacuity witness.

## Main declarations

- `Papers.arxiv_2601_21645.mhaPosEncTheta`, `mhaPosEncLayer`, `mhaPosEncModel`,
  `mhaPosEncLatentSymmetry`, `mhaPosEncLatentSymmetry_actSmul`: positional-encoded MHA deep model
  and wreath latent symmetry structure.
- `Papers.arxiv_2601_21645.mhaPosEnc_hasLayerwiseAdjunction`,
  `mhaPosEnc_layer_equivariant_of_identifiable`: generalized layerwise adjunction and layerwise
  `G`-equivariance under token permutations.
- `Papers.arxiv_2601_21645.mhaPosEnc_not_hasEndpointAdjunction`: counterexample disproving
  `HasEndpointAdjunction` (`\eqref{eq:adjunct}`) for `mhaPosEncModel` for all `L ≥ 1`.
- `Papers.arxiv_2601_21645.mhaPosEnc_posEnc_equivariant_of_identifiable`,
  `mhaPosEnc_posEnc_equivariant_of_depth_one`: positional-encoding `G`-invariance `g • P = P`
  under layer-0 shift separation modulo `K₁`.
- `Papers.arxiv_2601_21645.mhaPosEnc_posEnc_not_equivariant_of_degenerate`,
  `mhaPosEnc_posEnc_nonvacuous`, `mhaUnitWeights1`: degenerate `W_O = 0` counterexample and
  nondegenerate joint non-vacuity witness.

## Source correspondence

From `Main_icml_camera_ready.tex` (`arXiv:2601.21645v2`):

- Section 5.2 (`Main_icml_camera_ready.tex:731-732`) and `\label{eq:adjunct_all}`:
  `mhaPosEncModel`, `mhaPosEncLatentSymmetry`, `mhaPosEnc_hasLayerwiseAdjunction`,
  `mhaPosEnc_layer_equivariant_of_identifiable`, `mhaPosEnc_not_hasEndpointAdjunction`,
  `mhaPosEnc_posEnc_equivariant_of_identifiable`, `mhaPosEnc_posEnc_equivariant_of_depth_one`,
  `mhaPosEnc_posEnc_not_equivariant_of_degenerate`, `mhaPosEnc_posEnc_nonvacuous`.

## Formalization notes

- Section 5.2 (`Main_icml_camera_ready.tex:732`, `arXiv:2601.21645v2`) states that with
  positional encodings, the endpoint adjunction `\eqref{eq:adjunct}` holds so equivariance under
  `G ⊆ S_n` of an identifiable model implies equivariance of the positional encodings. Under
  `mhaTokenPermAction`, layer `0` (`mhaLayerMap (x + P) θ₁`) retains an outer `g`-action on `V₁`,
  so `HasEndpointAdjunction` (`\eqref{eq:adjunct}`) fails (`mhaPosEnc_not_hasEndpointAdjunction`),
  and instead `HasLayerwiseAdjunction` (`\eqref{eq:adjunct_all}`) holds
  (`mhaPosEnc_hasLayerwiseAdjunction`). Furthermore, bare `IsIdentifiable` + `IsEquivariant` does
  not force `g • P = P` without layer-0 nondegeneracy (when `L = 1` and `W_O = 0`, see
  `mhaPosEnc_posEnc_not_equivariant_of_degenerate`), whereas `g • P = P` follows under layer-0
  shift separation modulo `K₁` (`mhaPosEnc_posEnc_equivariant_of_identifiable`).
-/

public section

namespace Papers.arxiv_2601_21645

open PaperLib
open scoped Matrix

section PositionalEncodings

/-- Parameter type for `mhaPosEncModel`: the first layer carries `(θ₁, P)` with an additive
absolute positional encoding `P`, while subsequent layers carry standard `MHAWeights`. -/
@[expose] def mhaPosEncTheta {L : ℕ} (n : ℕ) (d h : Fin (L + 1) → ℕ) : Fin L → Type
  | ⟨0, h0⟩ =>
    MHAWeights (d (⟨0, h0⟩ : Fin L).castSucc) (d (⟨0, h0⟩ : Fin L).succ)
      (h (⟨0, h0⟩ : Fin L).castSucc) (h (⟨0, h0⟩ : Fin L).succ) ×
    (Fin n → Fin (d (⟨0, h0⟩ : Fin L).castSucc) → Fin (h (⟨0, h0⟩ : Fin L).castSucc) → ℝ)
  | ⟨k + 1, hk⟩ =>
    MHAWeights (d (⟨k + 1, hk⟩ : Fin L).castSucc) (d (⟨k + 1, hk⟩ : Fin L).succ)
      (h (⟨k + 1, hk⟩ : Fin L).castSucc) (h (⟨k + 1, hk⟩ : Fin L).succ)

/-- Layer map for `mhaPosEncModel`: layer `0` adds positional encoding `P` to the input before
applying `mhaLayerMap`, while layers `i ≥ 1` apply `mhaLayerMap` directly. -/
@[expose] noncomputable def mhaPosEncLayer {L : ℕ} (n : ℕ) (d h : Fin (L + 1) → ℕ) :
    (i : Fin L) → (Fin n → Fin (d i.castSucc) → Fin (h i.castSucc) → ℝ) →
    mhaPosEncTheta n d h i → (Fin n → Fin (d i.succ) → Fin (h i.succ) → ℝ)
  | ⟨0, _⟩, x, (θ₁, P) => mhaLayerMap (x + P) θ₁
  | ⟨_ + 1, _⟩, x, θᵢ => mhaLayerMap x θᵢ

/-- Multi-head attention network equipped with a learnable absolute positional encoding added to
the input of the first layer. -/
@[expose] noncomputable def mhaPosEncModel {L : ℕ} (_hL : 1 ≤ L) (n : ℕ) (d h : Fin (L + 1) → ℕ)
    (_hh0 : h 0 = 1) (_hhL : h (Fin.last L) = 1) : DeepModel.{0, 0} L where
  V i := Fin n → Fin (d i) → Fin (h i) → ℝ
  Theta i := mhaPosEncTheta n d h i
  layer i x θᵢ := mhaPosEncLayer n d h i x θᵢ

/-- Latent symmetry structure on `mhaPosEncModel` using `mhaSymmSubgroup` and
`mhaWreathAction`. -/
@[expose] def mhaPosEncLatentSymmetry {L : ℕ} (hL : 1 ≤ L) (n : ℕ) (d h : Fin (L + 1) → ℕ)
    (hh0 : h 0 = 1) (hhL : h (Fin.last L) = 1) :
    LatentSymmetry.{0, 0, 0} (mhaPosEncModel hL n d h hh0 hhL) where
  K i := ↥(mhaSymmSubgroup L d h i)
  groupK _ := inferInstance
  actionK i := pullMulActionHom (mhaWreathAction n (d i) (h i)) (mhaSymmSubgroup L d h i).subtype
  trivial_zero := by rw [mhaSymmSubgroup_zero]; infer_instance
  trivial_last := by rw [mhaSymmSubgroup_last]; infer_instance

/-- Action of `mhaPosEncLatentSymmetry` reduces to `mhaWreathAction` on the underlying
wreath-product element. -/
@[simp]
lemma mhaPosEncLatentSymmetry_actSmul {L : ℕ} (hL : 1 ≤ L) (n : ℕ) (d h : Fin (L + 1) → ℕ)
    (hh0 : h 0 = 1) (hhL : h (Fin.last L) = 1) (i : Fin (L + 1))
    (k : (mhaPosEncLatentSymmetry hL n d h hh0 hhL).K i)
    (X : (mhaPosEncModel hL n d h hh0 hhL).V i) :
    actSmul ((mhaPosEncLatentSymmetry hL n d h hh0 hhL).actionK i) k X =
      actSmul (mhaWreathAction n (d i) (h i)) k.1 X :=
  actSmul_pullMulActionHom (mhaWreathAction n (d i) (h i))
    (mhaSymmSubgroup L d h i).subtype k X

@[instance_reducible]
private def mhaPosEncParamAction {L : ℕ} {G : Type*} [Group G] (n : ℕ)
    (d h : Fin (L + 1) → ℕ) (π : G →* Equiv.Perm (Fin n)) :
    (i : Fin L) → MulAction G (mhaPosEncTheta n d h i)
  | ⟨0, h0⟩ =>
    let actP := mhaTokenPermAction n (d (⟨0, h0⟩ : Fin L).castSucc)
      (h (⟨0, h0⟩ : Fin L).castSucc) π
    { smul := fun g θp ↦ (θp.1, actSmul actP g θp.2)
      one_smul := fun θp ↦ Prod.ext rfl (actSmul_one actP θp.2)
      mul_smul := fun g₁ g₂ θp ↦ Prod.ext rfl (actSmul_mul actP g₁ g₂ θp.2) }
  | ⟨k + 1, hk⟩ => trivialMulAction G (mhaPosEncTheta n d h ⟨k + 1, hk⟩)

private lemma mhaPosEncParamAction_zero {L : ℕ} {G : Type*} [Group G] (n : ℕ)
    (d h : Fin (L + 1) → ℕ) (π : G →* Equiv.Perm (Fin n)) (hk : 0 < L) (g : G)
    (θ : mhaPosEncTheta n d h ⟨0, hk⟩) :
    actSmul (mhaPosEncParamAction n d h π ⟨0, hk⟩) g θ =
      (θ.1, actSmul (mhaTokenPermAction n (d (⟨0, hk⟩ : Fin L).castSucc)
        (h (⟨0, hk⟩ : Fin L).castSucc) π) g θ.2) := by
  conv_lhs => rw [actSmul_def]
  rfl

private lemma mhaTokenPermAction_add {G : Type*} [Group G] (n d h : ℕ)
    (π : G →* Equiv.Perm (Fin n)) (g : G) (X Y : Fin n → Fin d → Fin h → ℝ) :
    actSmul (mhaTokenPermAction n d h π) g (X + Y) =
      actSmul (mhaTokenPermAction n d h π) g X + actSmul (mhaTokenPermAction n d h π) g Y := by
  ext p q s; simp [actSmul_mhaTokenPermAction]

/-- `mhaPosEncModel` satisfies generalized layerwise adjunction under token permutations, where
`g` acts on `(θ₁, P)` by `(θ₁, g • P)` and trivially on higher-layer weights `θᵢ` (`i ≥ 1`). -/
theorem mhaPosEnc_hasLayerwiseAdjunction {L : ℕ} (hL : 1 ≤ L) (n : ℕ)
    (d h : Fin (L + 1) → ℕ) (hh0 : h 0 = 1) (hhL : h (Fin.last L) = 1) {G : Type*} [Group G]
    (π : G →* Equiv.Perm (Fin n)) :
    HasLayerwiseAdjunction (mhaPosEncLatentSymmetry hL n d h hh0 hhL) G
      (fun i ↦ mhaTokenPermAction n (d i) (h i) π) := by
  refine (hasLayerwiseAdjunction_iff (mhaPosEncLatentSymmetry hL n d h hh0 hhL) G
    (fun i ↦ mhaTokenPermAction n (d i) (h i) π)).mpr ⟨?_, mhaPosEncParamAction n d h π, ?_⟩
  · intro i g k x
    have h1 := mhaPosEncLatentSymmetry_actSmul hL n d h hh0 hhL i k x
    have h2 := mhaPosEncLatentSymmetry_actSmul hL n d h hh0 hhL i k
      (actSmul (X := (mhaPosEncModel hL n d h hh0 hhL).V i)
        (mhaTokenPermAction n (d i) (h i) π) g x)
    rw [h1, h2]; exact mhaTokenPermAction_comm_wreath n (d i) (h i) π g k.1 x
  · rintro ⟨_ | k, hk⟩ g x θᵢ
    · let x' : Fin n → Fin (d (⟨0, hk⟩ : Fin L).castSucc) →
          Fin (h (⟨0, hk⟩ : Fin L).castSucc) → ℝ := x
      let actC := mhaTokenPermAction n (d (⟨0, hk⟩ : Fin L).castSucc)
        (h (⟨0, hk⟩ : Fin L).castSucc) π
      have hL0a : (mhaPosEncModel hL n d h hh0 hhL).layer ⟨0, hk⟩
          (actSmul (X := (mhaPosEncModel hL n d h hh0 hhL).V (⟨0, hk⟩ : Fin L).castSucc)
            actC g x) θᵢ = mhaLayerMap (actSmul actC g x' + θᵢ.2) θᵢ.1 := rfl
      have hL0b : (mhaPosEncModel hL n d h hh0 hhL).layer ⟨0, hk⟩ x (θᵢ.1, actSmul actC g⁻¹ θᵢ.2) =
          mhaLayerMap (x' + actSmul actC g⁻¹ θᵢ.2) θᵢ.1 := rfl
      have hact : actSmul (X := (mhaPosEncModel hL n d h hh0 hhL).Theta ⟨0, hk⟩)
          (mhaPosEncParamAction n d h π ⟨0, hk⟩) g⁻¹ θᵢ = (θᵢ.1, actSmul actC g⁻¹ θᵢ.2) :=
        mhaPosEncParamAction_zero n d h π hk g⁻¹ θᵢ
      have hsum : actSmul actC g x' + θᵢ.2 = actSmul actC g (x' + actSmul actC g⁻¹ θᵢ.2) := by
        rw [mhaTokenPermAction_add, actSmul_smul_inv]
      have hstep : mhaLayerMap (actSmul actC g (x' + actSmul actC g⁻¹ θᵢ.2)) θᵢ.1 =
          actSmul (X := (mhaPosEncModel hL n d h hh0 hhL).V (⟨0, hk⟩ : Fin L).succ)
            (mhaTokenPermAction n (d (⟨0, hk⟩ : Fin L).succ) (h (⟨0, hk⟩ : Fin L).succ) π) g
            (mhaLayerMap (x' + actSmul actC g⁻¹ θᵢ.2) θᵢ.1) := mhaLayerMap_tokenPerm π g _ θᵢ.1
      rw [hL0a, hact, hL0b, hsum, hstep]
      exact actSmul_inv_smul
        (X := (mhaPosEncModel hL n d h hh0 hhL).V (⟨0, hk⟩ : Fin L).succ) _ g _
    · have hstep : (mhaPosEncModel hL n d h hh0 hhL).layer ⟨k + 1, hk⟩
          (actSmul (X := (mhaPosEncModel hL n d h hh0 hhL).V (⟨k + 1, hk⟩ : Fin L).castSucc)
            (mhaTokenPermAction n (d (⟨k + 1, hk⟩ : Fin L).castSucc)
              (h (⟨k + 1, hk⟩ : Fin L).castSucc) π) g x) θᵢ =
          actSmul (X := (mhaPosEncModel hL n d h hh0 hhL).V (⟨k + 1, hk⟩ : Fin L).succ)
            (mhaTokenPermAction n (d (⟨k + 1, hk⟩ : Fin L).succ)
              (h (⟨k + 1, hk⟩ : Fin L).succ) π) g
            ((mhaPosEncModel hL n d h hh0 hhL).layer ⟨k + 1, hk⟩ x θᵢ) :=
        mhaLayerMap_tokenPerm π g x θᵢ
      rw [show actSmul (X := (mhaPosEncModel hL n d h hh0 hhL).Theta ⟨k + 1, hk⟩)
          (mhaPosEncParamAction n d h π ⟨k + 1, hk⟩) g⁻¹ θᵢ = θᵢ from
          actSmul_trivialMulAction g⁻¹ θᵢ, hstep]
      exact actSmul_inv_smul
        (X := (mhaPosEncModel hL n d h hh0 hhL).V (⟨k + 1, hk⟩ : Fin L).succ) _ g _

/-- For an identifiable parameter of `mhaPosEncModel`, end-to-end `G`-equivariance under token
permutations implies layerwise equivariance with combined actions `g •_perm (ρᵢ(g) •_K _)`. -/
theorem mhaPosEnc_layer_equivariant_of_identifiable {L : ℕ} (hL : 1 ≤ L) (n : ℕ)
    (d h : Fin (L + 1) → ℕ) (hh0 : h 0 = 1) (hhL : h (Fin.last L) = 1) {G : Type*} [Group G]
    (π : G →* Equiv.Perm (Fin n)) {θ : (mhaPosEncModel hL n d h hh0 hhL).Param}
    (hId : IsIdentifiable (mhaPosEncLatentSymmetry hL n d h hh0 hhL) θ)
    (hEq : IsEquivariant (mhaPosEncModel hL n d h hh0 hhL) G
      (mhaTokenPermAction n (d 0) (h 0) π)
      (mhaTokenPermAction n (d (Fin.last L)) (h (Fin.last L)) π) θ) :
    ∃ ρ : (i : Fin (L + 1)) → (G →* (mhaPosEncLatentSymmetry hL n d h hh0 hhL).K i),
      let M := mhaPosEncModel hL n d h hh0 hhL
      let KM := mhaPosEncLatentSymmetry hL n d h hh0 hhL
      let actBase : (i : Fin (L + 1)) → MulAction G (M.V i) :=
        fun i ↦ mhaTokenPermAction n (d i) (h i) π
      let actLatent : (i : Fin (L + 1)) → MulAction G (M.V i) := fun i ↦
        combinedMulAction (actBase i) (KM.actionK i)
          (((hasLayerwiseAdjunction_iff KM G actBase).mp
            (mhaPosEnc_hasLayerwiseAdjunction hL n d h hh0 hhL π)).1 i) (ρ i)
      (∀ g x, actSmul (actLatent 0) g x = actSmul (actBase 0) g x) ∧
      (∀ g x, actSmul (actLatent (Fin.last L)) g x = actSmul (actBase (Fin.last L)) g x) ∧
      (∀ i : Fin L, IsLayerEquivariant M i (actLatent i.castSucc) (actLatent i.succ) (θ i)) :=
  mainTheorem_generalized_of_identifiable (mhaPosEncLatentSymmetry hL n d h hh0 hhL)
    (fun i ↦ mhaTokenPermAction n (d i) (h i) π)
    (mhaPosEnc_hasLayerwiseAdjunction hL n d h hh0 hhL π) hId hEq

private lemma mhaLayerMap_dim1_apply (w : MHAWeights 1 1 1 1)
    (z : Fin 2 → Fin 1 → Fin 1 → ℝ) (p : Fin 2) :
    let o : ℝ := w.2.2 (0, 0) 0
    let v : ℝ := w.2.1 0 0 0
    let a : ℝ := w.1 0 0 0
    mhaLayerMap z w p 0 0 =
      (o * v) *
        (Real.exp (o * o * a * z p 0 0 * z 0 0 0) * z 0 0 0 +
          Real.exp (o * o * a * z p 0 0 * z 1 0 0) * z 1 0 0) /
        (Real.exp (o * o * a * z p 0 0 * z 0 0 0) +
          Real.exp (o * o * a * z p 0 0 * z 1 0 0)) := by
  dsimp only
  simp only [mhaLayerMap_apply, Fin.sum_univ_two, InformationTheory.softmax_def]
  have hproj (p' : Fin 2) : mhaProject z w.2.2 p' 0 = z p' 0 0 * w.2.2 (0, 0) 0 := by
    simp [mhaProject_apply]
  have hattn (q' : Fin 2) :
      (mhaProject z w.2.2 * w.1 0 * (mhaProject z w.2.2)ᵀ) p q' =
        w.2.2 (0, 0) 0 * w.2.2 (0, 0) 0 * w.1 0 0 0 * z p 0 0 * z q' 0 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hproj]
    ring
  have hval (q' : Fin 2) :
      (mhaProject z w.2.2 * w.2.1 0) q' 0 = w.2.2 (0, 0) 0 * w.2.1 0 0 0 * z q' 0 0 := by
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hproj]
    ring
  rw [hattn 0, hattn 1, hval 0, hval 1]
  ring

/-- Unit attention, value, and projection weights (`wA = 1`, `wV = 1`, `wO = 1`) for
`d = 1`, `h = 1`. -/
def mhaUnitWeights1 : MHAWeights 1 1 1 1 :=
  (fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, Matrix.of fun _ _ ↦ 1)

private lemma mhaLayerMap_unitWeights_const (u : ℝ) (p : Fin 2) :
    mhaLayerMap (fun _ _ _ ↦ u) mhaUnitWeights1 p 0 0 = u := by
  rw [mhaLayerMap_dim1_apply]
  dsimp only [mhaUnitWeights1, Matrix.of_apply]
  have hden : Real.exp (1 * 1 * 1 * u * u) + Real.exp (1 * 1 * 1 * u * u) ≠ 0 := by positivity
  field_simp [hden]

private lemma mhaLayerMap_unitWeights_e0 :
    let e0 : Fin 2 → Fin 1 → Fin 1 → ℝ := fun p _ _ ↦ if p = 0 then 1 else 0
    mhaLayerMap e0 mhaUnitWeights1 0 0 0 = Real.exp 1 / (Real.exp 1 + 1) ∧
    mhaLayerMap e0 mhaUnitWeights1 1 0 0 = 1 / 2 := by
  intro e0
  refine ⟨?_, ?_⟩
  · rw [mhaLayerMap_dim1_apply]
    dsimp only [mhaUnitWeights1, Matrix.of_apply, e0]
    simp only [↓reduceIte, one_ne_zero, mul_one, mul_zero, Real.exp_zero, add_zero]
    ring
  · rw [mhaLayerMap_dim1_apply]
    dsimp only [mhaUnitWeights1, Matrix.of_apply, e0]
    simp only [one_ne_zero, ↓reduceIte, mul_zero, zero_mul, Real.exp_zero, one_mul]
    ring

/-- **Positional-encoding endpoint-adjunction counterexample (`Main_icml_camera_ready.tex:732`)**:
`mhaPosEncModel` fails the standard endpoint adjunction property `HasEndpointAdjunction`
(`\eqref{eq:adjunct}`) under nontrivial token permutations `G = Equiv.Perm (Fin 2)` for every
depth `L ≥ 1`, because layer `0` (`mhaLayerMap (x + P) θ₁`) retains an uncancelled outer
token-permutation action on its output. -/
theorem mhaPosEnc_not_hasEndpointAdjunction {L : ℕ} (hL : 1 ≤ L) :
    let d : Fin (L + 1) → ℕ := fun _ ↦ 1
    let h : Fin (L + 1) → ℕ := fun _ ↦ 1
    let G := Equiv.Perm (Fin 2)
    let π : G →* Equiv.Perm (Fin 2) := MonoidHom.id G
    ¬ HasEndpointAdjunction hL (mhaPosEncModel hL 2 d h rfl rfl) G
        (mhaTokenPermAction 2 (d 0) (h 0) π)
        (mhaTokenPermAction 2 (d (Fin.last L)) (h (Fin.last L)) π) := by
  intro d h G π hAdj
  obtain ⟨⟨actFirst, hfirst⟩, _⟩ := (hasEndpointAdjunction_iff hL _ _ _ _).mp hAdj
  let g : G := Equiv.swap 0 1
  let θ₁ : (mhaPosEncModel hL 2 d h rfl rfl).Theta ⟨0, hL⟩ :=
    (mhaUnitWeights1, (0 : Fin 2 → Fin 1 → Fin 1 → ℝ))
  let θ' : MHAWeights 1 1 1 1 × (Fin 2 → Fin 1 → Fin 1 → ℝ) := actSmul actFirst g⁻¹ θ₁
  have hrel (y : Fin 2 → Fin 1 → Fin 1 → ℝ) (p : Fin 2) :
      mhaLayerMap y mhaUnitWeights1 p 0 0 =
        mhaLayerMap (actSmul (mhaTokenPermAction 2 1 1 π) g⁻¹ y + θ'.2) θ'.1 p 0 0 := by
    let act0 : MulAction G (Fin 2 → Fin 1 → Fin 1 → ℝ) :=
      mhaTokenPermAction 2 (d 0) (h 0) π
    have hf := hfirst g (actSmul act0 g⁻¹ y) θ₁
    change mhaLayerMap (actSmul act0 g (actSmul act0 g⁻¹ y) + 0) mhaUnitWeights1 =
      mhaLayerMap (actSmul act0 g⁻¹ y + θ'.2) θ'.1 at hf
    have hact : actSmul act0 g (actSmul act0 g⁻¹ y) = y := actSmul_smul_inv act0 g y
    rw [hact, add_zero] at hf
    have h0 := congrFun (congrFun (congrFun hf p) 0) 0
    simpa [act0] using h0
  let o := θ'.1.2.2 (0, 0) 0
  let v := θ'.1.2.1 0 0 0
  let a := θ'.1.1 0 0 0
  let c := o * v
  let α := o * o * a
  let p0 := θ'.2 0 0 0
  let p1 := θ'.2 1 0 0
  have hconst (u : ℝ) (p : Fin 2) :
      u = c *
        (Real.exp (α * (u + θ'.2 p 0 0) * (u + p0)) * (u + p0) +
          Real.exp (α * (u + θ'.2 p 0 0) * (u + p1)) * (u + p1)) /
        (Real.exp (α * (u + θ'.2 p 0 0) * (u + p0)) +
          Real.exp (α * (u + θ'.2 p 0 0) * (u + p1))) := by
    have h1 := hrel (fun _ _ _ ↦ u) p
    rw [mhaLayerMap_unitWeights_const, mhaLayerMap_dim1_apply] at h1
    have hperm : ∀ q : Fin 2,
        (actSmul (mhaTokenPermAction 2 1 1 π) g⁻¹ (fun _ _ _ ↦ u) + θ'.2) q 0 0 =
          u + θ'.2 q 0 0 := fun q ↦ by
      simp [actSmul_mhaTokenPermAction]
    simpa only [hperm 0, hperm 1, hperm p, o, v, a, c, α, p0, p1] using h1
  have hc0 : c ≠ 0 := by
    intro hc
    have h1 := hconst 1 0
    rw [hc] at h1
    simp at h1
  have hp01_or_α : p0 = p1 ∨ α = 0 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hpne, hαne⟩
    have hu0 := hconst 0 0
    have hu1 := hconst 0 1
    change 0 = c *
        (Real.exp (α * (0 + p0) * (0 + p0)) * (0 + p0) +
          Real.exp (α * (0 + p0) * (0 + p1)) * (0 + p1)) /
        (Real.exp (α * (0 + p0) * (0 + p0)) +
          Real.exp (α * (0 + p0) * (0 + p1))) at hu0
    change 0 = c *
        (Real.exp (α * (0 + p1) * (0 + p0)) * (0 + p0) +
          Real.exp (α * (0 + p1) * (0 + p1)) * (0 + p1)) /
        (Real.exp (α * (0 + p1) * (0 + p0)) +
          Real.exp (α * (0 + p1) * (0 + p1))) at hu1
    simp only [zero_add] at hu0 hu1
    have hd0 : Real.exp (α * p0 * p0) + Real.exp (α * p0 * p1) ≠ 0 := by positivity
    have hd1 : Real.exp (α * p1 * p0) + Real.exp (α * p1 * p1) ≠ 0 := by positivity
    have h0eq : c * (Real.exp (α * p0 * p0) * p0 + Real.exp (α * p0 * p1) * p1) = 0 := by
      have hh := hu0.symm
      rw [div_eq_zero_iff] at hh
      exact hh.resolve_right hd0
    have h1eq : c * (Real.exp (α * p1 * p0) * p0 + Real.exp (α * p1 * p1) * p1) = 0 := by
      have hh := hu1.symm
      rw [div_eq_zero_iff] at hh
      exact hh.resolve_right hd1
    have hs0 : Real.exp (α * p0 * p0) * p0 + Real.exp (α * p0 * p1) * p1 = 0 :=
      (mul_eq_zero.mp h0eq).resolve_left hc0
    have hs1 : Real.exp (α * p1 * p0) * p0 + Real.exp (α * p1 * p1) * p1 = 0 :=
      (mul_eq_zero.mp h1eq).resolve_left hc0
    have hdiff : (Real.exp (α * p0 * p0) * Real.exp (α * p1 * p1) -
        Real.exp (α * p0 * p1) * Real.exp (α * p1 * p0)) * (p0 - p1) = 0 := by
      calc (Real.exp (α * p0 * p0) * Real.exp (α * p1 * p1) -
              Real.exp (α * p0 * p1) * Real.exp (α * p1 * p0)) * (p0 - p1)
          = (Real.exp (α * p0 * p0) * p0 + Real.exp (α * p0 * p1) * p1) *
              (Real.exp (α * p1 * p0) + Real.exp (α * p1 * p1)) -
            (Real.exp (α * p1 * p0) * p0 + Real.exp (α * p1 * p1) * p1) *
              (Real.exp (α * p0 * p0) + Real.exp (α * p0 * p1)) := by ring
        _ = 0 := by rw [hs0, hs1]; ring
    have hexp : Real.exp (α * p0 * p0 + α * p1 * p1) =
        Real.exp (α * p0 * p1 + α * p1 * p0) := by
      rw [Real.exp_add, Real.exp_add]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hpne))
    have hsq : α * (p0 - p1) ^ 2 = 0 := by
      have harg := Real.exp_injective hexp
      linarith
    exact (mul_ne_zero hαne (pow_ne_zero 2 (sub_ne_zero.mpr hpne))) hsq
  have he_ne : Real.exp 1 / (Real.exp 1 + 1) ≠ 1 / 2 := by
    intro heq
    have hd : Real.exp 1 + 1 ≠ 0 := by positivity
    have he1 : Real.exp 1 = 1 := by
      field_simp [hd] at heq
      linarith
    have hgt : (1 : ℝ) + 1 < Real.exp 1 := Real.add_one_lt_exp (by norm_num)
    linarith
  rcases hp01_or_α with hp01 | hα
  · have hcu (u : ℝ) : u = c * (u + p0) := by
      have h0 := hconst u 0
      change u = c *
          (Real.exp (α * (u + p0) * (u + p0)) * (u + p0) +
            Real.exp (α * (u + p0) * (u + p1)) * (u + p1)) /
          (Real.exp (α * (u + p0) * (u + p0)) +
            Real.exp (α * (u + p0) * (u + p1))) at h0
      rw [← hp01] at h0
      have hd : Real.exp (α * (u + p0) * (u + p0)) + Real.exp (α * (u + p0) * (u + p0)) ≠ 0 := by
        positivity
      have hs : (Real.exp (α * (u + p0) * (u + p0)) * (u + p0) +
          Real.exp (α * (u + p0) * (u + p0)) * (u + p0)) /
          (Real.exp (α * (u + p0) * (u + p0)) + Real.exp (α * (u + p0) * (u + p0))) =
          u + p0 := by
        field_simp [hd]
      rw [mul_div_assoc, hs] at h0
      exact h0
    have hp0_zero : p0 = 0 := by
      have h0 := hcu 0
      simp only [zero_add] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left hc0
    have hp1_zero : p1 = 0 := hp01.symm.trans hp0_zero
    have hc1 : c = 1 := by
      have h1 := hcu 1
      rw [hp0_zero, add_zero, mul_one] at h1
      exact h1.symm
    have hLHS := mhaLayerMap_unitWeights_e0.1
    have hRHS := hrel (fun p _ _ ↦ if p = 0 then (1 : ℝ) else 0) 0
    rw [hLHS, mhaLayerMap_dim1_apply] at hRHS
    have hz0 : (actSmul (mhaTokenPermAction 2 1 1 π) g⁻¹
        (fun p _ _ ↦ if p = 0 then (1 : ℝ) else 0) + θ'.2) 0 0 0 = 0 := by
      change (actSmul (mhaTokenPermAction 2 1 1 π) g⁻¹
        (fun p _ _ ↦ if p = 0 then (1 : ℝ) else 0)) 0 0 0 + p0 = 0
      rw [hp0_zero, add_zero]
      simp [actSmul_mhaTokenPermAction, g, π]
    have hz1 : (actSmul (mhaTokenPermAction 2 1 1 π) g⁻¹
        (fun p _ _ ↦ if p = 0 then (1 : ℝ) else 0) + θ'.2) 1 0 0 = 1 := by
      change (actSmul (mhaTokenPermAction 2 1 1 π) g⁻¹
        (fun p _ _ ↦ if p = 0 then (1 : ℝ) else 0)) 1 0 0 + p1 = 1
      rw [hp1_zero, add_zero]
      simp [actSmul_mhaTokenPermAction, g, π]
    rw [hz0, hz1] at hRHS
    change Real.exp 1 / (Real.exp 1 + 1) =
        c * (Real.exp (o * o * a * 0 * 0) * 0 + Real.exp (o * o * a * 0 * 1) * 1) /
          (Real.exp (o * o * a * 0 * 0) + Real.exp (o * o * a * 0 * 1)) at hRHS
    rw [hc1] at hRHS
    simp only [mul_zero, zero_mul, Real.exp_zero, one_mul] at hRHS
    norm_num at hRHS
    exact he_ne hRHS
  · have hLHS := mhaLayerMap_unitWeights_e0
    have h0 := hrel (fun p _ _ ↦ if p = 0 then (1 : ℝ) else 0) 0
    have h1 := hrel (fun p _ _ ↦ if p = 0 then (1 : ℝ) else 0) 1
    rw [hLHS.1, mhaLayerMap_dim1_apply] at h0
    rw [hLHS.2, mhaLayerMap_dim1_apply] at h1
    change Real.exp 1 / (Real.exp 1 + 1) =
        c * (Real.exp (α * _ * _) * _ + Real.exp (α * _ * _) * _) /
          (Real.exp (α * _ * _) + Real.exp (α * _ * _)) at h0
    change 1 / 2 =
        c * (Real.exp (α * _ * _) * _ + Real.exp (α * _ * _) * _) /
          (Real.exp (α * _ * _) + Real.exp (α * _ * _)) at h1
    simp only [hα, zero_mul, Real.exp_zero, one_mul] at h0 h1
    exact he_ne (h0.trans h1.symm)

/-- For an identifiable positional-encoded MHA parameter `θ` (`(w₁, P)` at layer `0`),
end-to-end token-permutation equivariance forces `mhaLayerMap (x + g⁻¹ • P) w₁ = ρ₁(g) •
mhaLayerMap (x + P) w₁`. Under layer-0 shift separation modulo `K₁`, the positional encoding
itself is `G`-invariant (`g • P = P` for all `g ∈ G`). -/
theorem mhaPosEnc_posEnc_equivariant_of_identifiable {L : ℕ} (hL : 1 ≤ L) (n : ℕ)
    (d h : Fin (L + 1) → ℕ) (hh0 : h 0 = 1) (hhL : h (Fin.last L) = 1) {G : Type*} [Group G]
    (π : G →* Equiv.Perm (Fin n)) {θ : (mhaPosEncModel hL n d h hh0 hhL).Param}
    (hId : IsIdentifiable (mhaPosEncLatentSymmetry hL n d h hh0 hhL) θ)
    (hEq : IsEquivariant (mhaPosEncModel hL n d h hh0 hhL) G
      (mhaTokenPermAction n (d 0) (h 0) π)
      (mhaTokenPermAction n (d (Fin.last L)) (h (Fin.last L)) π) θ)
    (hSep : ∀ (k : (mhaPosEncLatentSymmetry hL n d h hh0 hhL).K (⟨0, hL⟩ : Fin L).succ)
      (P₁ P₂ : Fin n → Fin (d 0) → Fin (h 0) → ℝ),
      (∀ x : Fin n → Fin (d 0) → Fin (h 0) → ℝ,
        mhaLayerMap (x + P₁) (θ ⟨0, hL⟩).1 =
          actSmul ((mhaPosEncLatentSymmetry hL n d h hh0 hhL).actionK
            (⟨0, hL⟩ : Fin L).succ) k (mhaLayerMap (x + P₂) (θ ⟨0, hL⟩).1)) →
      P₁ = P₂) :
    ∀ g : G, actSmul (mhaTokenPermAction n (d 0) (h 0) π) g (θ ⟨0, hL⟩).2 = (θ ⟨0, hL⟩).2 := by
  obtain ⟨ρ, hEq0, _, hLayer⟩ :=
    mhaPosEnc_layer_equivariant_of_identifiable hL n d h hh0 hhL π hId hEq
  intro g
  let θ₀ : MHAWeights (d 0) (d (⟨0, hL⟩ : Fin L).succ) (h 0) (h (⟨0, hL⟩ : Fin L).succ) ×
      (Fin n → Fin (d 0) → Fin (h 0) → ℝ) := θ ⟨0, hL⟩
  let P₀ : Fin n → Fin (d 0) → Fin (h 0) → ℝ := θ₀.2
  have hInv : ∀ g' : G,
      actSmul (mhaTokenPermAction n (d 0) (h 0) π) g'⁻¹ P₀ = P₀ := by
    intro g'
    refine hSep (ρ (⟨0, hL⟩ : Fin L).succ g')
      (actSmul (mhaTokenPermAction n (d 0) (h 0) π) g'⁻¹ P₀) P₀ fun x ↦ ?_
    let M := mhaPosEncModel hL n d h hh0 hhL
    let KM := mhaPosEncLatentSymmetry hL n d h hh0 hhL
    let actBase : (i : Fin (L + 1)) → MulAction G (M.V i) :=
      fun i ↦ mhaTokenPermAction n (d i) (h i) π
    let actLatent : (i : Fin (L + 1)) → MulAction G (M.V i) := fun i ↦
      combinedMulAction (actBase i) (KM.actionK i)
        (((hasLayerwiseAdjunction_iff KM G actBase).mp
          (mhaPosEnc_hasLayerwiseAdjunction hL n d h hh0 hhL π)).1 i) (ρ i)
    let actP0 : MulAction G (Fin n → Fin (d 0) → Fin (h 0) → ℝ) :=
      mhaTokenPermAction n (d 0) (h 0) π
    let actP1 : MulAction G (Fin n → Fin (d (⟨0, hL⟩ : Fin L).succ) →
        Fin (h (⟨0, hL⟩ : Fin L).succ) → ℝ) :=
      mhaTokenPermAction n (d (⟨0, hL⟩ : Fin L).succ) (h (⟨0, hL⟩ : Fin L).succ) π
    let yLat : Fin n → Fin (d 0) → Fin (h 0) → ℝ := actSmul (actLatent 0) g' x
    have h0 :
        mhaLayerMap (yLat + P₀) θ₀.1 =
          actSmul actP1 g'
            (actSmul (KM.actionK (⟨0, hL⟩ : Fin L).succ) (ρ (⟨0, hL⟩ : Fin L).succ g')
              (mhaLayerMap (x + P₀) θ₀.1)) := by
      have hL0 := (isLayerEquivariant_iff M ⟨0, hL⟩ (actLatent (⟨0, hL⟩ : Fin L).castSucc)
        (actLatent (⟨0, hL⟩ : Fin L).succ) (θ ⟨0, hL⟩)).mp (hLayer ⟨0, hL⟩) g' x
      exact hL0.trans (actSmul_combinedMulAction _ _ _ _ _ _)
    have hEq0' : yLat = actSmul actP0 g' x := hEq0 g' x
    have h1 :
        mhaLayerMap (actSmul actP0 g' x + P₀) θ₀.1 =
          actSmul actP1 g'
            (actSmul (KM.actionK (⟨0, hL⟩ : Fin L).succ) (ρ (⟨0, hL⟩ : Fin L).succ g')
              (mhaLayerMap (x + P₀) θ₀.1)) :=
      (congrArg (fun y : Fin n → Fin (d 0) → Fin (h 0) → ℝ ↦ mhaLayerMap (y + P₀) θ₀.1)
        hEq0').symm.trans h0
    have hsum : actSmul actP0 g' x + P₀ =
        actSmul actP0 g' (x + actSmul actP0 g'⁻¹ P₀) := by
      rw [mhaTokenPermAction_add, actSmul_smul_inv]
    rw [hsum, mhaLayerMap_tokenPerm π g'] at h1
    have h2 := congrArg (actSmul actP1 g'⁻¹) h1
    rw [actSmul_inv_smul, actSmul_inv_smul] at h2
    exact h2
  simpa [θ₀, P₀] using hInv g⁻¹

/-- Depth-1 specialization of `mhaPosEnc_posEnc_equivariant_of_identifiable`: since `K₁ = K_L`
is trivial when `L = 1`, bare layer-0 translation injectivity suffices to force `g • P = P`. -/
theorem mhaPosEnc_posEnc_equivariant_of_depth_one (n : ℕ) (d h : Fin 2 → ℕ)
    (hh0 : h 0 = 1) (hh1 : h (Fin.last 1) = 1) {G : Type*} [Group G]
    (π : G →* Equiv.Perm (Fin n)) {θ : (mhaPosEncModel (by decide : 1 ≤ 1) n d h hh0 hh1).Param}
    (hId : IsIdentifiable (mhaPosEncLatentSymmetry (by decide : 1 ≤ 1) n d h hh0 hh1) θ)
    (hEq : IsEquivariant (mhaPosEncModel (by decide : 1 ≤ 1) n d h hh0 hh1) G
      (mhaTokenPermAction n (d 0) (h 0) π)
      (mhaTokenPermAction n (d (Fin.last 1)) (h (Fin.last 1)) π) θ)
    (hSep : ∀ P₁ P₂ : Fin n → Fin (d 0) → Fin (h 0) → ℝ,
      (∀ x : Fin n → Fin (d 0) → Fin (h 0) → ℝ,
        mhaLayerMap (x + P₁) (θ ⟨0, Nat.zero_lt_one⟩).1 =
          mhaLayerMap (x + P₂) (θ ⟨0, Nat.zero_lt_one⟩).1) →
      P₁ = P₂) :
    ∀ g : G, actSmul (mhaTokenPermAction n (d 0) (h 0) π) g (θ ⟨0, Nat.zero_lt_one⟩).2 =
      (θ ⟨0, Nat.zero_lt_one⟩).2 := by
  refine mhaPosEnc_posEnc_equivariant_of_identifiable (by decide : 1 ≤ 1) n d h hh0 hh1 π hId hEq
    fun k P₁ P₂ hsame ↦ hSep P₁ P₂ fun x ↦ ?_
  have hk : k = 1 := @Subsingleton.elim _
    (mhaPosEncLatentSymmetry (by decide : 1 ≤ 1) n d h hh0 hh1).trivial_last k 1
  exact (hsame x).trans (hk.symm ▸ actSmul_one _ _)

/-- Degeneracy counterexample (`W_O = 0`, `L = 1`): without layer-0 nondegeneracy,
`IsIdentifiable` and `IsEquivariant` for `mhaPosEncModel` hold even when `P` is NOT
`G`-equivariant (`g • P ≠ P`). -/
theorem mhaPosEnc_posEnc_not_equivariant_of_degenerate :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let h : Fin 2 → ℕ := fun _ ↦ 1
    let G := Equiv.Perm (Fin 2)
    let π : G →* Equiv.Perm (Fin 2) := MonoidHom.id G
    let M := mhaPosEncModel (by decide : 1 ≤ 1) 2 d h rfl rfl
    let KM := mhaPosEncLatentSymmetry (by decide : 1 ≤ 1) 2 d h rfl rfl
    let P : Fin 2 → Fin 1 → Fin 1 → ℝ := fun p _ _ ↦ if p = 0 then (1 : ℝ) else 0
    let θ : M.Param := fun ⟨k, hk⟩ ↦ match k, hk with
      | 0, _ => ((0, 0, 0), P)
      | n + 1, hn => absurd hn (Nat.not_lt.mpr (Nat.le_add_left 1 n))
    IsIdentifiable KM θ ∧
      IsEquivariant M G (mhaTokenPermAction 2 1 1 π) (mhaTokenPermAction 2 1 1 π) θ ∧
      ¬ (∀ g : G, actSmul (mhaTokenPermAction 2 1 1 π) g P = P) := by
  dsimp only
  let d : Fin 2 → ℕ := fun _ ↦ 1
  let h : Fin 2 → ℕ := fun _ ↦ 1
  let G := Equiv.Perm (Fin 2)
  let π : G →* Equiv.Perm (Fin 2) := MonoidHom.id G
  let M := mhaPosEncModel (by decide : 1 ≤ 1) 2 d h rfl rfl
  let KM := mhaPosEncLatentSymmetry (by decide : 1 ≤ 1) 2 d h rfl rfl
  let P : Fin 2 → Fin 1 → Fin 1 → ℝ := fun p _ _ ↦ if p = 0 then (1 : ℝ) else 0
  let θ : M.Param := fun ⟨k, hk⟩ ↦ match k, hk with
    | 0, _ => ((0, 0, 0), P)
    | n + 1, hn => absurd hn (Nat.not_lt.mpr (Nat.le_add_left 1 n))
  refine ⟨?_, ?_, ?_⟩
  · refine (isIdentifiable_iff KM θ).mpr fun θ' hEq ↦ ?_
    refine ⟨fun _ ↦ 1, ?_, fun k _ ↦ ?_⟩
    · rintro ⟨_ | n, hn⟩ x
      · have hx := hEq x
        rw [DeepModel.eval_one, DeepModel.eval_one] at hx
        change (mhaPosEncModel (by decide : 1 ≤ 1) 2 d h rfl rfl).layer 0 x (θ' 0) =
          actSmul (KM.actionK (0 : Fin 1).succ) 1
            ((mhaPosEncModel (by decide : 1 ≤ 1) 2 d h rfl rfl).layer 0
              (actSmul (KM.actionK 0) (1 : KM.K 0)⁻¹ x) (θ 0))
        rw [inv_one, actSmul_one, actSmul_one, hx]
      · exact absurd hn (Nat.not_lt.mpr (Nat.le_add_left 1 n))
    · funext i
      fin_cases i
      · exact @Subsingleton.elim (KM.K 0) KM.trivial_zero _ _
      · exact @Subsingleton.elim (KM.K 1) KM.trivial_last _ _
  · refine (isEquivariant_iff M G (mhaTokenPermAction 2 1 1 π)
        (mhaTokenPermAction 2 1 1 π) θ).mpr fun g x ↦ ?_
    rw [DeepModel.eval_one, DeepModel.eval_one]
    let x' : Fin 2 → Fin 1 → Fin 1 → ℝ := x
    have hzero (y : Fin 2 → Fin 1 → Fin 1 → ℝ) :
        mhaLayerMap (y + P) (0 : MHAWeights 1 1 1 1) = 0 := by
      ext p q j
      simp [mhaLayerMap_apply, Matrix.mul_apply]
    change mhaLayerMap (actSmul (mhaTokenPermAction 2 1 1 π) g x' + P) (0 : MHAWeights 1 1 1 1) =
      actSmul (mhaTokenPermAction 2 1 1 π) g (mhaLayerMap (x' + P) (0 : MHAWeights 1 1 1 1))
    rw [hzero, hzero]
    ext p q j
    simp [actSmul_mhaTokenPermAction]
  · intro hinv
    have h0 := congrFun (congrFun (congrFun (hinv (Equiv.swap 0 1)) 0) 0) 0
    rw [actSmul_mhaTokenPermAction] at h0
    simp at h0

private lemma mhaLayerMap_unitWeights_eq_zero_imp (z : Fin 2 → Fin 1 → Fin 1 → ℝ)
    (hz : mhaLayerMap z mhaUnitWeights1 = 0) : z = 0 := by
  let z0 : ℝ := z 0 0 0
  let z1 : ℝ := z 1 0 0
  have hrow (p : Fin 2) :
      Real.exp (z p 0 0 * z0) * z0 + Real.exp (z p 0 0 * z1) * z1 = 0 := by
    have hp := congrFun (congrFun (congrFun hz p) 0) 0
    rw [mhaLayerMap_dim1_apply] at hp
    dsimp only [mhaUnitWeights1, Matrix.of_apply] at hp
    simp only [Pi.zero_apply] at hp
    have hd : Real.exp (1 * 1 * 1 * z p 0 0 * z0) +
        Real.exp (1 * 1 * 1 * z p 0 0 * z1) ≠ 0 := by positivity
    rw [div_eq_zero_iff] at hp
    have hmul := hp.resolve_right hd
    have hleft : (1 : ℝ) * 1 ≠ 0 := by norm_num
    simpa [z0, z1] using (mul_eq_zero.mp hmul).resolve_left hleft
  have h0 := hrow 0
  have h1 := hrow 1
  have hdiff : (Real.exp (z0 * z0) - Real.exp (z1 * z0)) * z0 +
      (Real.exp (z0 * z1) - Real.exp (z1 * z1)) * z1 = 0 := by
    change Real.exp (z0 * z0) * z0 + Real.exp (z0 * z1) * z1 = 0 at h0
    change Real.exp (z1 * z0) * z0 + Real.exp (z1 * z1) * z1 = 0 at h1
    linarith
  have hmono : ∀ a b t : ℝ, a < b → 0 ≤ (Real.exp (b * t) - Real.exp (a * t)) * t ∧
      (t ≠ 0 → 0 < (Real.exp (b * t) - Real.exp (a * t)) * t) := by
    intro a b t hab
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hlt : b * t < a * t := mul_lt_mul_of_neg_right hab ht
      have hexp : Real.exp (b * t) < Real.exp (a * t) := Real.exp_lt_exp.mpr hlt
      have hpos : 0 < (Real.exp (b * t) - Real.exp (a * t)) * t :=
        mul_pos_of_neg_of_neg (sub_neg.mpr hexp) ht
      exact ⟨hpos.le, fun _ ↦ hpos⟩
    · simp
    · have hlt : a * t < b * t := mul_lt_mul_of_pos_right hab ht
      have hexp : Real.exp (a * t) < Real.exp (b * t) := Real.exp_lt_exp.mpr hlt
      have hpos : 0 < (Real.exp (b * t) - Real.exp (a * t)) * t :=
        mul_pos (sub_pos.mpr hexp) ht
      exact ⟨hpos.le, fun _ ↦ hpos⟩
  have hzeq : z0 = z1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha := hmono z0 z1 z0 hlt
      have hb := hmono z0 z1 z1 hlt
      have hsum_neg : (Real.exp (z0 * z0) - Real.exp (z1 * z0)) * z0 +
          (Real.exp (z0 * z1) - Real.exp (z1 * z1)) * z1 < 0 := by
        have hsum_pos : 0 < (Real.exp (z1 * z0) - Real.exp (z0 * z0)) * z0 +
            (Real.exp (z1 * z1) - Real.exp (z0 * z1)) * z1 := by
          rcases eq_or_ne z0 0 with hz0 | hz0
          · have hz1 : z1 ≠ 0 := by intro h; exact hne (hz0.trans h.symm)
            have := ha.1; have := hb.2 hz1; linarith
          · have := ha.2 hz0; have := hb.1; linarith
        linarith
      linarith
    · have ha := hmono z1 z0 z0 hgt
      have hb := hmono z1 z0 z1 hgt
      have hsum_pos : 0 < (Real.exp (z0 * z0) - Real.exp (z1 * z0)) * z0 +
          (Real.exp (z0 * z1) - Real.exp (z1 * z1)) * z1 := by
        rcases eq_or_ne z0 0 with hz0 | hz0
        · have hz1 : z1 ≠ 0 := by intro h; exact hne (hz0.trans h.symm)
          have := ha.1; have := hb.2 hz1; linarith
        · have := ha.2 hz0; have := hb.1; linarith
      linarith
  rw [← hzeq] at h0
  have hmul : (Real.exp (z0 * z0) + Real.exp (z0 * z0)) * z0 = 0 := by
    change Real.exp (z0 * z0) * z0 + Real.exp (z0 * z0) * z0 = 0 at h0
    linarith
  have hsum_ne : Real.exp (z0 * z0) + Real.exp (z0 * z0) ≠ 0 := by positivity
  have hz0_zero : z0 = 0 := (mul_eq_zero.mp hmul).resolve_left hsum_ne
  have hz1_zero : z1 = 0 := hzeq.symm.trans hz0_zero
  change z 0 0 0 = 0 at hz0_zero
  change z 1 0 0 = 0 at hz1_zero
  ext p q j
  fin_cases p <;> fin_cases q <;> fin_cases j
  · exact hz0_zero
  · exact hz1_zero

/-- **Joint non-vacuity for positional-encoding invariance**: a concrete depth-1 MHA network
(`n = 2`, `d = 1`, `h = 1`) with nondegenerate unit weights `mhaUnitWeights1`, `P = 0`, and
nontrivial `Equiv.Perm (Fin 2)` token-permutation action satisfies `IsIdentifiable`,
`IsEquivariant`, and layer-0 translation separation. -/
theorem mhaPosEnc_posEnc_nonvacuous :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let h : Fin 2 → ℕ := fun _ ↦ 1
    let G := Equiv.Perm (Fin 2)
    let π : G →* Equiv.Perm (Fin 2) := MonoidHom.id G
    let M := mhaPosEncModel (by decide : 1 ≤ 1) 2 d h rfl rfl
    let KM := mhaPosEncLatentSymmetry (by decide : 1 ≤ 1) 2 d h rfl rfl
    let θ : M.Param := fun ⟨k, hk⟩ ↦ match k, hk with
      | 0, _ => (mhaUnitWeights1, 0)
      | n + 1, hn => absurd hn (Nat.not_lt.mpr (Nat.le_add_left 1 n))
    IsIdentifiable KM θ ∧
      IsEquivariant M G (mhaTokenPermAction 2 1 1 π) (mhaTokenPermAction 2 1 1 π) θ ∧
      (∀ P₁ P₂ : Fin 2 → Fin 1 → Fin 1 → ℝ,
        (∀ x : Fin 2 → Fin 1 → Fin 1 → ℝ,
          mhaLayerMap (x + P₁) (θ ⟨0, Nat.zero_lt_one⟩).1 =
            mhaLayerMap (x + P₂) (θ ⟨0, Nat.zero_lt_one⟩).1) →
        P₁ = P₂) ∧
      (∃ (g : G) (x : M.V 0), actSmul (mhaTokenPermAction 2 1 1 π) g x ≠ x) := by
  dsimp only
  let d : Fin 2 → ℕ := fun _ ↦ 1
  let h : Fin 2 → ℕ := fun _ ↦ 1
  let G := Equiv.Perm (Fin 2)
  let π : G →* Equiv.Perm (Fin 2) := MonoidHom.id G
  let M := mhaPosEncModel (by decide : 1 ≤ 1) 2 d h rfl rfl
  let KM := mhaPosEncLatentSymmetry (by decide : 1 ≤ 1) 2 d h rfl rfl
  let θ : M.Param := fun ⟨k, hk⟩ ↦ match k, hk with
    | 0, _ => (mhaUnitWeights1, 0)
    | n + 1, hn => absurd hn (Nat.not_lt.mpr (Nat.le_add_left 1 n))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (isIdentifiable_iff KM θ).mpr fun θ' hEq ↦ ?_
    refine ⟨fun _ ↦ 1, ?_, fun k _ ↦ ?_⟩
    · rintro ⟨_ | n, hn⟩ x
      · have hx := hEq x
        rw [DeepModel.eval_one, DeepModel.eval_one] at hx
        change (mhaPosEncModel (by decide : 1 ≤ 1) 2 d h rfl rfl).layer 0 x (θ' 0) =
          actSmul (KM.actionK (0 : Fin 1).succ) 1
            ((mhaPosEncModel (by decide : 1 ≤ 1) 2 d h rfl rfl).layer 0
              (actSmul (KM.actionK 0) (1 : KM.K 0)⁻¹ x) (θ 0))
        rw [inv_one, actSmul_one, actSmul_one, hx]
      · exact absurd hn (Nat.not_lt.mpr (Nat.le_add_left 1 n))
    · funext i
      fin_cases i
      · exact @Subsingleton.elim (KM.K 0) KM.trivial_zero _ _
      · exact @Subsingleton.elim (KM.K 1) KM.trivial_last _ _
  · refine (isEquivariant_iff M G (mhaTokenPermAction 2 1 1 π)
        (mhaTokenPermAction 2 1 1 π) θ).mpr fun g x ↦ ?_
    rw [DeepModel.eval_one, DeepModel.eval_one]
    let x' : Fin 2 → Fin 1 → Fin 1 → ℝ := x
    change mhaLayerMap (actSmul (mhaTokenPermAction 2 1 1 π) g x' +
        (0 : Fin 2 → Fin 1 → Fin 1 → ℝ)) mhaUnitWeights1 =
      actSmul (mhaTokenPermAction 2 1 1 π) g
        (mhaLayerMap (x' + (0 : Fin 2 → Fin 1 → Fin 1 → ℝ)) mhaUnitWeights1)
    rw [add_zero, add_zero]
    exact mhaLayerMap_tokenPerm π g x' mhaUnitWeights1
  · intro P₁ P₂ hsame
    have h0 := hsame (-P₂)
    rw [neg_add_cancel] at h0
    have hz : mhaLayerMap (0 : Fin 2 → Fin 1 → Fin 1 → ℝ) mhaUnitWeights1 = 0 := by
      ext p q j
      simp [mhaLayerMap_apply, Matrix.mul_apply]
    change mhaLayerMap (-P₂ + P₁) mhaUnitWeights1 =
      mhaLayerMap (0 : Fin 2 → Fin 1 → Fin 1 → ℝ) mhaUnitWeights1 at h0
    rw [hz] at h0
    exact sub_eq_zero.mp (mhaLayerMap_unitWeights_eq_zero_imp (P₁ - P₂) (by
      simpa [sub_eq_add_neg, add_comm] using h0))
  · refine ⟨Equiv.swap 0 1, (fun p _ _ ↦ if p = 0 then (1 : ℝ) else 0), fun hsame ↦ ?_⟩
    have h0 := congrFun (congrFun (congrFun hsame 0) 0) 0
    rw [actSmul_mhaTokenPermAction] at h0
    simp at h0

end PositionalEncodings

end Papers.arxiv_2601_21645
