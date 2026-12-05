module

public import Papers.arxiv_2601_21645.MLP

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
# Appendix B: Small Example of a Submodel, Non-Weak-Identifiability, and Layerwise Recovery

This module formalizes Appendix B (`\label{ex:small}`,
`Main_icml_camera_ready.tex:1912-1983`) of *Identifiable
Equivariant Networks are Layerwise Equivariant* (`arXiv:2601.21645v2`).

## Main declarations

- `Papers.arxiv_2601_21645.shallowBiasFreeMLP`,
  `Papers.arxiv_2601_21645.shallowBiasFreeLatentSymmetry`: depth-2 bias-free MLP architecture
  and its hidden intertwiner latent symmetry.
- `Papers.arxiv_2601_21645.smallTheta0`, `smallTheta0_equivariant`,
  `smallTheta0_layer0_not_equivariant`, `smallTheta0_not_identifiable`,
  `smallTheta0_not_weaklyIdentifiableIn`: formalization of the degenerate `(2, 2, 1)` parameter
  `θ₀ = ([[1, 1], [2, 3]], [-2, 0])` showing end-to-end `S₂`-invariance despite non-equivariance
  of layer 1 and failure of weak identifiability.
- `Papers.arxiv_2601_21645.smallThetaPrime0`, `smallExampleSymmSubmodel`,
  `smallDiagramLayer1_comm`, `smallDiagramLayer2_comm`,
  `smallDiagramLayer2_literal_counterexample`: the `(2, 1, 1)` symmetric submodel, explicit
  commutative diagrams for `θ'₀ = ([[1, 1], [0, 0]], [-2, 0])`, and a counterexample
  refuting the literal `-2σ(z₁)` output label printed in `\label{eq:diagram_layer2_final}`.
- `Papers.arxiv_2601_21645.smallThetaTildePrime0_identifiable`,
  `smallThetaPrime0_weaklyIdentifiable`, `smallThetaPrime0_layerwise_equivariant`: identifiability
  in `(2, 1, 1)` for `σ(t) = t + t ^ 2`, weak identifiability of `θ'₀`, and layerwise
  `S₂`-equivariance with trivial hidden action.

## Source correspondence

From `Main_icml_camera_ready.tex` (`arXiv:2601.21645v2`):

- `\label{ex:small}`: `shallowBiasFreeMLP`, `smallTheta0`, `smallTheta0_layer0_not_equivariant`,
  `smallTheta0_not_weaklyIdentifiableIn`, `smallThetaPrime0`,
  `smallThetaTildePrime0_identifiable`, `smallThetaPrime0_weaklyIdentifiable`,
  `smallThetaPrime0_layerwise_equivariant`.
- `\label{eq:diagram_layer1_final}`, `\label{eq:diagram_layer2_final}`: `smallExampleSymmSubmodel`,
  `smallDiagramLayer1_comm`, `smallDiagramLayer2_comm`,
  `smallDiagramLayer2_literal_counterexample`.

## Formalization notes

- In `Main_icml_camera_ready.tex:1965,1974`, the output
  node of layer 2 is written `-2\sigma(z_1)`, whereas the layer-2 map `f_2` is linear and
  evaluates to `-2 z_1` (formalized in `smallDiagramLayer2_comm` and refuted for the literal
  `-2\sigma(z_1)` output with `σ(t) = t + t ^ 2` in `smallDiagramLayer2_literal_counterexample`).
-/

public section

namespace Papers.arxiv_2601_21645

open NeuralNetwork
open scoped Matrix

section ShallowBiasFree

/-- Depth-2 bias-free MLP with layer widths `d : Fin 3 → ℕ` and hidden activation `σ : ℝ → ℝ`. -/
abbrev shallowBiasFreeMLP (d : Fin 3 → ℕ) (σ : ℝ → ℝ) : DeepModel.{0, 0} 2 where
  V i := Fin (d i) → ℝ
  Theta i := Matrix (Fin (d i.succ)) (Fin (d i.castSucc)) ℝ
  layer i x W := if i.val + 1 < 2 then multidimAct σ (W *ᵥ x) else W *ᵥ x

/-- First-layer evaluation of `shallowBiasFreeMLP`. -/
lemma shallowBiasFreeMLP_layer_zero (d : Fin 3 → ℕ) (σ : ℝ → ℝ)
    (x : Fin (d 0) → ℝ) (W : Matrix (Fin (d 1)) (Fin (d 0)) ℝ) :
    (shallowBiasFreeMLP d σ).layer 0 x W = multidimAct σ (W *ᵥ x) := by rfl

/-- Second-layer evaluation of `shallowBiasFreeMLP`. -/
lemma shallowBiasFreeMLP_layer_one (d : Fin 3 → ℕ) (σ : ℝ → ℝ)
    (x : Fin (d 1) → ℝ) (W : Matrix (Fin (d 2)) (Fin (d 1)) ℝ) :
    (shallowBiasFreeMLP d σ).layer 1 x W = W *ᵥ x := by rfl

/-- End-to-end evaluation of `shallowBiasFreeMLP`. -/
lemma shallowBiasFreeMLP_eval (d : Fin 3 → ℕ) (σ : ℝ → ℝ)
    (θ : (shallowBiasFreeMLP d σ).Param) (x : Fin (d 0) → ℝ) :
    (shallowBiasFreeMLP d σ).eval θ x = θ 1 *ᵥ multidimAct σ (θ 0 *ᵥ x) := by
  rw [DeepModel.eval_def, DeepModel.evalUpTo_succ, DeepModel.evalUpTo_succ,
    DeepModel.evalUpTo_zero]
  rfl

/-- Zero-bias embedding of a `shallowBiasFreeMLP` parameter tuple into `mlpModel`. -/
def shallowBiasFreeToMLPParam {d : Fin 3 → ℕ} {σ : ℝ → ℝ}
    (θ : (shallowBiasFreeMLP d σ).Param) :
    (mlpModel (by decide : 1 ≤ 2) d σ).Param :=
  fun i ↦ ⟨θ i, 0⟩

/-- `shallowBiasFreeMLP` agrees end-to-end with `mlpModel` on zero-bias parameters. -/
theorem shallowBiasFreeMLP_eval_eq_mlpModel (d : Fin 3 → ℕ) (σ : ℝ → ℝ)
    (θ : (shallowBiasFreeMLP d σ).Param) (x : Fin (d 0) → ℝ) :
    (shallowBiasFreeMLP d σ).eval θ x =
      (mlpModel (by decide : 1 ≤ 2) d σ).eval (shallowBiasFreeToMLPParam θ) x := by
  erw [shallowBiasFreeMLP_eval, DeepModel.eval_def, DeepModel.evalUpTo_succ,
    DeepModel.evalUpTo_succ, DeepModel.evalUpTo_zero, mlpModel_layer_def, mlpModel_layer_def]
  dsimp only [shallowBiasFreeToMLPParam]
  have hlt : (0 : ℕ) + 1 < 2 := by decide
  have hge : ¬((1 : ℕ) + 1 < 2) := by decide
  simp only [hlt, hge, ↓reduceIte, AffineLayer.eval_def, add_zero]
  rfl

/-- Latent symmetry structure on `shallowBiasFreeMLP`, using `mlpSymmSubgroup 2 d σ`. -/
@[expose] def shallowBiasFreeLatentSymmetry (d : Fin 3 → ℕ) (σ : ℝ → ℝ) :
    LatentSymmetry.{0, 0, 0} (shallowBiasFreeMLP d σ) where
  K i := ↥(mlpSymmSubgroup 2 d σ i)
  groupK _ := inferInstance
  actionK _ :=
    { smul := fun k x ↦ k.1 x
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  trivial_zero := by rw [mlpSymmSubgroup_zero]; infer_instance
  trivial_last := by rw [mlpSymmSubgroup_last]; infer_instance

/-- Action of `shallowBiasFreeLatentSymmetry` applies the underlying linear equivalence. -/
@[simp]
lemma actSmul_shallowBiasFreeLatentSymmetry (d : Fin 3 → ℕ) (σ : ℝ → ℝ) (i : Fin 3)
    (k : (shallowBiasFreeLatentSymmetry d σ).K i) (x : (shallowBiasFreeMLP d σ).V i) :
    actSmul ((shallowBiasFreeLatentSymmetry d σ).actionK i) k x = k.1 x := by
  rw [actSmul_def]; rfl

/-- Left `G`-action on bias-free first-layer matrices induced by `ρIn`. -/
@[instance_reducible] noncomputable def shallowFirstLayerAction {G : Type*} [Group G]
    {m n : ℕ} (ρIn : Representation ℝ G (Fin m → ℝ)) : MulAction G (Matrix (Fin n) (Fin m) ℝ) where
  smul g W := W * LinearMap.toMatrix' (ρIn g⁻¹)
  one_smul W := by
    change W * LinearMap.toMatrix' (ρIn 1⁻¹) = W
    rw [inv_one, map_one]; erw [LinearMap.toMatrix'_id, Matrix.mul_one]
  mul_smul g h W := by
    change W * LinearMap.toMatrix' (ρIn (g * h)⁻¹) =
      (W * LinearMap.toMatrix' (ρIn h⁻¹)) * LinearMap.toMatrix' (ρIn g⁻¹)
    rw [mul_inv_rev, map_mul, Module.End.mul_eq_comp, LinearMap.toMatrix'_comp, Matrix.mul_assoc]

/-- Evaluation formula for `shallowFirstLayerAction`. -/
@[simp]
lemma actSmul_shallowFirstLayerAction {G : Type*} [Group G] {m n : ℕ}
    (ρIn : Representation ℝ G (Fin m → ℝ)) (g : G) (W : Matrix (Fin n) (Fin m) ℝ) :
    actSmul (shallowFirstLayerAction ρIn) g W = W * LinearMap.toMatrix' (ρIn g⁻¹) := by
  rw [actSmul_def]; rfl

/-- Left `G`-action on bias-free final-layer matrices induced by `ρOut`. -/
@[instance_reducible] noncomputable def shallowLastLayerAction {G : Type*} [Group G]
    {m n : ℕ} (ρOut : Representation ℝ G (Fin n → ℝ)) : MulAction G (Matrix (Fin n) (Fin m) ℝ) where
  smul g W := LinearMap.toMatrix' (ρOut g) * W
  one_smul W := by
    change LinearMap.toMatrix' (ρOut 1) * W = W
    rw [map_one]; erw [LinearMap.toMatrix'_id, Matrix.one_mul]
  mul_smul g h W := by
    change LinearMap.toMatrix' (ρOut (g * h)) * W =
      LinearMap.toMatrix' (ρOut g) * (LinearMap.toMatrix' (ρOut h) * W)
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.toMatrix'_comp, Matrix.mul_assoc]

/-- Evaluation formula for `shallowLastLayerAction`. -/
@[simp]
lemma actSmul_shallowLastLayerAction {G : Type*} [Group G] {m n : ℕ}
    (ρOut : Representation ℝ G (Fin n → ℝ)) (g : G) (W : Matrix (Fin n) (Fin m) ℝ) :
    actSmul (shallowLastLayerAction ρOut) g W = LinearMap.toMatrix' (ρOut g) * W := by
  rw [actSmul_def]; rfl

/-- Any `shallowBiasFreeMLP` satisfies `HasEndpointAdjunction` for linear endpoint actions. -/
theorem shallowBiasFree_hasEndpointAdjunction (d : Fin 3 → ℕ) (σ : ℝ → ℝ)
    {G : Type*} [Group G] (ρIn : Representation ℝ G (Fin (d 0) → ℝ))
    (ρOut : Representation ℝ G (Fin (d 2) → ℝ)) :
    HasEndpointAdjunction (by decide : 1 ≤ 2) (shallowBiasFreeMLP d σ) G
      (repToMulAction (V := Fin (d 0) → ℝ) ρIn)
      (repToMulAction (V := Fin (d 2) → ℝ) ρOut) := by
  refine (hasEndpointAdjunction_iff (by decide : 1 ≤ 2) (shallowBiasFreeMLP d σ) G _ _).mpr
    ⟨⟨shallowFirstLayerAction ρIn, fun g x W ↦ ?_⟩,
     ⟨shallowLastLayerAction ρOut, fun g x W ↦ ?_⟩⟩
  · erw [shallowBiasFreeMLP_layer_zero, shallowBiasFreeMLP_layer_zero]
    simp only [actSmul_repToMulAction, actSmul_shallowFirstLayerAction, inv_inv,
      ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  · change actSmul (repToMulAction (V := Fin (d 2) → ℝ) ρOut) g
        ((shallowBiasFreeMLP d σ).layer 1 x W) =
      (shallowBiasFreeMLP d σ).layer 1 x (actSmul (shallowLastLayerAction ρOut) g W)
    erw [shallowBiasFreeMLP_layer_one, shallowBiasFreeMLP_layer_one]
    erw [actSmul_repToMulAction, actSmul_shallowLastLayerAction, ← LinearMap.toMatrix'_mulVec,
      Matrix.mulVec_mulVec]

end ShallowBiasFree

section ExampleSetup

/-- Architecture widths `(2, 2, 1)` for the ambient shallow MLP of Appendix B. -/
abbrev smallAmbientDims (i : Fin 3) : ℕ := if i.val = 2 then 1 else 2

/-- Architecture widths `(2, 1, 1)` for the active-neuron submodel of Appendix B. -/
abbrev smallSubDims (i : Fin 3) : ℕ := if i.val = 0 then 2 else 1

/-- Quadratic-plus-linear generic activation `σ(t) = t + t ^ 2` with intertwiner group `S₂`. -/
@[expose] def smallQuadAddId (t : ℝ) : ℝ := t + t ^ 2

private def smallVec2 (a b : ℝ) : Fin 2 → ℝ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨_ + 2, hn⟩ => absurd hn (by omega)

@[simp]
private lemma smallVec2_zero (a b : ℝ) : smallVec2 a b 0 = a := rfl

@[simp]
private lemma smallVec2_one (a b : ℝ) : smallVec2 a b 1 = b := rfl

/-- Input permutation representation of `Equiv.Perm (Fin 2)` on `ℝ²`. -/
def smallPermInRep : Representation ℝ (Equiv.Perm (Fin 2)) (Fin 2 → ℝ) where
  toFun g :=
    { toFun := fun x i ↦ x (g⁻¹ i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; simp [mul_inv_rev]

/-- Coordinate evaluation of `smallPermInRep`. -/
@[simp]
lemma smallPermInRep_apply (g : Equiv.Perm (Fin 2)) (x : Fin 2 → ℝ) (i : Fin 2) :
    smallPermInRep g x i = x (g⁻¹ i) := by rfl

/-- Trivial output representation of `Equiv.Perm (Fin 2)` on `ℝ¹`. -/
def smallTrivialOutRep : Representation ℝ (Equiv.Perm (Fin 2)) (Fin 1 → ℝ) := 1

private lemma smallTrivialOutRep_apply (g : Equiv.Perm (Fin 2)) (y : Fin 1 → ℝ) :
    smallTrivialOutRep g y = y := rfl

private def smallMatW1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 2
    | _, _ => 3

private def smallMatW1Prime : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i _ ↦ if i.val = 0 then 1 else 0

private def smallMatW2 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j.val = 0 then -2 else 0

private def smallMatW1Tilde : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1

private def smallMatW2Tilde : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ -2

/-- Ambient parameter `θ₀ = ([[1, 1], [2, 3]], [-2, 0])` in `(2, 2, 1)`. -/
def smallTheta0 (σ : ℝ → ℝ) : (shallowBiasFreeMLP smallAmbientDims σ).Param
  | ⟨0, _⟩ => smallMatW1
  | ⟨1, _⟩ => smallMatW2
  | ⟨_ + 2, hn⟩ => absurd hn (by omega)

/-- Equivalent sparse parameter `θ'₀ = ([[1, 1], [0, 0]], [-2, 0])` in `(2, 2, 1)`. -/
def smallThetaPrime0 (σ : ℝ → ℝ) : (shallowBiasFreeMLP smallAmbientDims σ).Param
  | ⟨0, _⟩ => smallMatW1Prime
  | ⟨1, _⟩ => smallMatW2
  | ⟨_ + 2, hn⟩ => absurd hn (by omega)

/-- Submodel parameter `θ̃'₀ = ([1, 1], -2)` in `(2, 1, 1)`. -/
def smallThetaTildePrime0 (σ : ℝ → ℝ) : (shallowBiasFreeMLP smallSubDims σ).Param
  | ⟨0, _⟩ => smallMatW1Tilde
  | ⟨1, _⟩ => smallMatW2Tilde
  | ⟨_ + 2, hn⟩ => absurd hn (by omega)

private lemma mulVec_W1 (x : Fin 2 → ℝ) :
    (smallMatW1 *ᵥ x) 0 = x 0 + x 1 ∧ (smallMatW1 *ᵥ x) 1 = 2 * x 0 + 3 * x 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, smallMatW1, Matrix.of_apply]
  norm_num

private lemma mulVec_W1Prime (x : Fin 2 → ℝ) :
    (smallMatW1Prime *ᵥ x) 0 = x 0 + x 1 ∧ (smallMatW1Prime *ᵥ x) 1 = 0 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, smallMatW1Prime, Matrix.of_apply]
  norm_num

private lemma mulVec_W2 (z : Fin 2 → ℝ) : (smallMatW2 *ᵥ z) 0 = -2 * z 0 := by
  simp [Matrix.mulVec, dotProduct, smallMatW2]

/-- End-to-end evaluation of `smallTheta0` equals `-2 * σ (x 0 + x 1)`. -/
theorem smallTheta0_eval (σ : ℝ → ℝ) (x : Fin 2 → ℝ) :
    (shallowBiasFreeMLP smallAmbientDims σ).eval (smallTheta0 σ) x 0 = -2 * σ (x 0 + x 1) := by
  rw [shallowBiasFreeMLP_eval]
  change (smallMatW2 *ᵥ multidimAct σ (smallMatW1 *ᵥ x)) 0 = _
  rw [mulVec_W2, multidimAct_apply, (mulVec_W1 x).1]

/-- `smallTheta0` is end-to-end `Equiv.Perm (Fin 2)`-invariant for every activation `σ`. -/
theorem smallTheta0_equivariant (σ : ℝ → ℝ) :
    IsEquivariant (shallowBiasFreeMLP smallAmbientDims σ) (Equiv.Perm (Fin 2))
      (repToMulAction smallPermInRep) (repToMulAction smallTrivialOutRep) (smallTheta0 σ) := by
  refine (isEquivariant_iff _ (Equiv.Perm (Fin 2)) _ _ _).mpr fun g x ↦ ?_
  ext r
  rcases r with ⟨_ | _, hr⟩
  · change (shallowBiasFreeMLP smallAmbientDims σ).eval (smallTheta0 σ)
        (actSmul (repToMulAction smallPermInRep) g x) 0 =
      actSmul (repToMulAction smallTrivialOutRep) g
        ((shallowBiasFreeMLP smallAmbientDims σ).eval (smallTheta0 σ) x) 0
    erw [actSmul_repToMulAction, actSmul_repToMulAction, smallTrivialOutRep_apply,
      smallTheta0_eval, smallTheta0_eval]
    have hsum : smallPermInRep g x 0 + smallPermInRep g x 1 = x 0 + x 1 := by
      simpa only [Fin.sum_univ_two, smallPermInRep_apply] using Equiv.sum_comp g⁻¹ x
    rw [hsum]
  · exact absurd hr (by simp [smallAmbientDims])

/-- Layer 1 of `smallTheta0` with `σ(t) = t + t ^ 2` is NOT `Equiv.Perm (Fin 2)`-equivariant with
respect to ANY group action `actMid` on `ℝ²`. -/
theorem smallTheta0_layer0_not_equivariant :
    ¬ ∃ actMid : MulAction (Equiv.Perm (Fin 2)) (Fin 2 → ℝ),
      IsLayerEquivariant (shallowBiasFreeMLP smallAmbientDims smallQuadAddId) 0
        (repToMulAction smallPermInRep) actMid (smallTheta0 smallQuadAddId 0) := by
  rintro ⟨actMid, hEq⟩
  rw [isLayerEquivariant_iff] at hEq
  let x : Fin 2 → ℝ := smallVec2 (-2) 1
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hfx0 : (shallowBiasFreeMLP smallAmbientDims smallQuadAddId).layer 0 x
      (smallTheta0 smallQuadAddId 0) = 0 := by
    rw [shallowBiasFreeMLP_layer_zero]
    ext i
    change smallQuadAddId ((smallMatW1 *ᵥ x) i) = 0
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · rw [(mulVec_W1 x).1]; norm_num [x, smallQuadAddId]
    · rw [(mulVec_W1 x).2]; norm_num [x, smallQuadAddId]
  have hf0 : (shallowBiasFreeMLP smallAmbientDims smallQuadAddId).layer 0 0
      (smallTheta0 smallQuadAddId 0) = 0 := by
    rw [shallowBiasFreeMLP_layer_zero]
    ext i
    change smallQuadAddId ((smallMatW1 *ᵥ 0) i) = 0
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · rw [(mulVec_W1 0).1]; norm_num [smallQuadAddId]
    · rw [(mulVec_W1 0).2]; norm_num [smallQuadAddId]
  have hs0 : actSmul (repToMulAction smallPermInRep) s (0 : Fin 2 → ℝ) = 0 := by
    ext i; rw [actSmul_repToMulAction]; rfl
  have hlhs := hEq s x
  have hrhs := hEq s 0
  rw [hs0, hf0] at hrhs
  rw [hfx0, ← hrhs] at hlhs
  have h1 := congrFun hlhs 1
  rw [shallowBiasFreeMLP_layer_zero, multidimAct_apply] at h1
  change smallQuadAddId ((smallMatW1 *ᵥ actSmul (repToMulAction smallPermInRep) s x) 1) = 0 at h1
  rw [(mulVec_W1 _).2] at h1
  have hsw0 : (Equiv.swap (0 : Fin 2) 1)⁻¹ 0 = 1 := by simp
  have hsw1 : (Equiv.swap (0 : Fin 2) 1)⁻¹ 1 = 0 := by simp
  have hsx0 : actSmul (repToMulAction smallPermInRep) s x 0 = 1 := by
    rw [actSmul_repToMulAction, smallPermInRep_apply]
    change x ((Equiv.swap (0 : Fin 2) 1)⁻¹ 0) = 1
    rw [hsw0]; norm_num [x]
  have hsx1 : actSmul (repToMulAction smallPermInRep) s x 1 = -2 := by
    rw [actSmul_repToMulAction, smallPermInRep_apply]
    change x ((Equiv.swap (0 : Fin 2) 1)⁻¹ 1) = -2
    rw [hsw1]; norm_num [x]
  rw [hsx0, hsx1] at h1
  norm_num [smallQuadAddId] at h1

/-- `smallTheta0` is not identifiable with `σ(t) = t + t ^ 2`. -/
theorem smallTheta0_not_identifiable :
    ¬ IsIdentifiable (shallowBiasFreeLatentSymmetry smallAmbientDims smallQuadAddId)
      (smallTheta0 smallQuadAddId) := by
  intro hId
  rw [isIdentifiable_iff] at hId
  let W1Alt : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => 5
      | _, _ => 7
  let θAlt : (shallowBiasFreeMLP smallAmbientDims smallQuadAddId).Param
    | ⟨0, _⟩ => W1Alt
    | ⟨1, _⟩ => smallMatW2
    | ⟨_ + 2, hn⟩ => absurd hn (by omega)
  have hSame : ∀ x : Fin 2 → ℝ,
      (shallowBiasFreeMLP smallAmbientDims smallQuadAddId).eval (smallTheta0 smallQuadAddId) x =
        (shallowBiasFreeMLP smallAmbientDims smallQuadAddId).eval θAlt x := by
    intro x
    ext r
    rcases r with ⟨_ | _, hr⟩
    · change (shallowBiasFreeMLP smallAmbientDims smallQuadAddId).eval
          (smallTheta0 smallQuadAddId) x 0 =
        (shallowBiasFreeMLP smallAmbientDims smallQuadAddId).eval θAlt x 0
      rw [smallTheta0_eval, shallowBiasFreeMLP_eval]
      change -2 * smallQuadAddId (x 0 + x 1) =
        (smallMatW2 *ᵥ multidimAct smallQuadAddId (W1Alt *ᵥ x)) 0
      rw [mulVec_W2, multidimAct_apply]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, W1Alt]
    · exact absurd hr (by simp [smallAmbientDims])
  obtain ⟨k, hk, _⟩ := hId θAlt hSame
  let x : Fin 2 → ℝ := smallVec2 1 (-2)
  have hk0 : (shallowBiasFreeMLP smallAmbientDims smallQuadAddId).layer 0 x (θAlt 0) =
      actSmul ((shallowBiasFreeLatentSymmetry smallAmbientDims smallQuadAddId).actionK 1)
        (k 1)
        ((shallowBiasFreeMLP smallAmbientDims smallQuadAddId).layer 0
          (actSmul ((shallowBiasFreeLatentSymmetry smallAmbientDims smallQuadAddId).actionK 0)
            (k 0)⁻¹ x)
          (smallTheta0 smallQuadAddId 0)) := hk 0 x
  have hk0inv : (k 0)⁻¹ = 1 :=
    @Subsingleton.elim _
      (shallowBiasFreeLatentSymmetry smallAmbientDims smallQuadAddId).trivial_zero _ _
  rw [hk0inv, actSmul_one, shallowBiasFreeMLP_layer_zero,
    shallowBiasFreeMLP_layer_zero, actSmul_shallowBiasFreeLatentSymmetry] at hk0
  have hk1perm : (k 1).1 ∈ TauCeti.permutationGroup ℝ (Fin 2) := by
    have hm : (k 1).1 ∈ mlpSymmSubgroup 2 smallAmbientDims (fun t ↦ t + t ^ 2) 1 :=
      (k 1).2
    rw [mlpSymmSubgroup_quadAddId_eq_permutationGroup smallAmbientDims
      (by simp : 0 < (1 : Fin 3).val) (by simp : (1 : Fin 3).val < 2)] at hm
    exact hm
  obtain ⟨e, he⟩ := TauCeti.mem_permutationGroup.mp hk1perm
  have h1 := congrFun hk0 1
  rw [← he, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply] at h1
  change smallQuadAddId ((W1Alt *ᵥ x) 1) =
    smallQuadAddId ((smallMatW1 *ᵥ x) (e.symm 1)) at h1
  have hW1Alt1 : (W1Alt *ᵥ x) 1 = -9 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, W1Alt, x]; norm_num
  rw [hW1Alt1] at h1
  have he1 : e.symm 1 = 0 ∨ e.symm 1 = 1 := by
    rw [Fin.ext_iff, Fin.ext_iff]
    simp only [Fin.val_zero, Fin.val_one]
    omega
  rcases he1 with he1 | he1 <;> rw [he1] at h1
  · rw [(mulVec_W1 x).1] at h1; norm_num [x, smallQuadAddId] at h1
  · rw [(mulVec_W1 x).2] at h1; norm_num [x, smallQuadAddId] at h1

/-- Following Theorem 4.1 (`mainTheorem`), `smallTheta0` is not weakly identifiable among
symmetric submodels satisfying endpoint adjunction. -/
theorem smallTheta0_not_weaklyIdentifiableIn :
    ¬ IsWeaklyIdentifiableIn (shallowBiasFreeLatentSymmetry smallAmbientDims smallQuadAddId)
      (SubmodelHasEndpointAdjunction (by decide : 1 ≤ 2) (Equiv.Perm (Fin 2))
        (repToMulAction smallPermInRep) (repToMulAction smallTrivialOutRep))
      (smallTheta0 smallQuadAddId) := by
  intro hWeak
  obtain ⟨actMid, hact0, _, hlayers⟩ := mainTheorem (by decide : 1 ≤ 2)
    (shallowBiasFreeLatentSymmetry smallAmbientDims smallQuadAddId)
    (repToMulAction smallPermInRep) (repToMulAction smallTrivialOutRep) hWeak
    (smallTheta0_equivariant smallQuadAddId)
  have h0 : IsLayerEquivariant (shallowBiasFreeMLP smallAmbientDims smallQuadAddId) 0
      (repToMulAction smallPermInRep) (actMid 1) (smallTheta0 smallQuadAddId 0) := by
    rw [isLayerEquivariant_iff]
    intro g x
    have hlayer0 := (isLayerEquivariant_iff _ 0 _ _ _).mp (hlayers 0) g x
    change _ = actSmul (actMid 1) g _
    rw [← hact0 g x]
    exact hlayer0
  exact smallTheta0_layer0_not_equivariant ⟨actMid 1, h0⟩

end ExampleSetup

section SubmodelAndRecovery

/-- Explicit `(2, 1, 1)` symmetric submodel of the `(2, 2, 1)` bias-free shallow MLP for any
origin-passing activation `σ` (`σ 0 = 0`). -/
@[expose] def smallExampleSymmSubmodel {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) :
    SymmSubmodel (shallowBiasFreeLatentSymmetry smallAmbientDims σ) :=
  let alpha1 : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun z i ↦ if i.val = 0 then z 0 else 0
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp }
  let alpha1Star : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun z _ ↦ z 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let extMap (f : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    alpha1.comp ((f - LinearMap.id).comp alpha1Star) + LinearMap.id
  let gamma1 :
      (shallowBiasFreeLatentSymmetry smallSubDims σ).K 1 →*
        (shallowBiasFreeLatentSymmetry smallAmbientDims σ).K 1 :=
    { toFun := fun k ↦
        ⟨LinearEquiv.ofLinearMap (extMap k.1.toLinearMap) (extMap k.1.symm.toLinearMap)
          (LinearMap.ext fun z ↦ funext fun i ↦ by
            have hz : (fun _ : Fin 1 ↦ k.1.symm (fun _ ↦ z 0) 0) = k.1.symm (fun _ ↦ z 0) :=
              funext fun j ↦ congrArg (k.1.symm (fun _ ↦ z 0)) (Subsingleton.elim 0 j)
            fin_cases i
            · dsimp [extMap, alpha1, alpha1Star]
              simp only [sub_add_cancel]
              erw [hz]
              simp
            · dsimp [extMap, alpha1, alpha1Star]; norm_num)
          (LinearMap.ext fun z ↦ funext fun i ↦ by
            have hz : (fun _ : Fin 1 ↦ k.1 (fun _ ↦ z 0) 0) = k.1 (fun _ ↦ z 0) :=
              funext fun j ↦ congrArg (k.1 (fun _ ↦ z 0)) (Subsingleton.elim 0 j)
            fin_cases i
            · dsimp [extMap, alpha1, alpha1Star]
              simp only [sub_add_cancel]
              erw [hz]
              simp
            · dsimp [extMap, alpha1, alpha1Star]; norm_num),
          by
            rw [mlpSymmSubgroup_mid smallAmbientDims σ (by decide) (by decide)]
            let e : (Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ) := k.1
            have hk2 : e ∈ intertwinerSubgroup ℝ (multidimAct σ (d := 1)) := by
              have hm : e ∈ mlpSymmSubgroup 2 smallSubDims σ 1 := k.2
              rwa [mlpSymmSubgroup_mid smallSubDims σ (by decide) (by decide)] at hm
            obtain ⟨B, hB⟩ := (mem_intertwinerSubgroup_iff ℝ).mp hk2
            refine (mem_intertwinerSubgroup_iff ℝ).mpr
              ⟨LinearEquiv.ofLinearMap (extMap B.toLinearMap) (extMap B.symm.toLinearMap)
                (LinearMap.ext fun z ↦ funext fun i ↦ by
                  have hz : (fun _ : Fin 1 ↦ B.symm (fun _ ↦ z 0) 0) = B.symm (fun _ ↦ z 0) :=
                    funext fun j ↦ congrArg (B.symm (fun _ ↦ z 0)) (Subsingleton.elim 0 j)
                  fin_cases i
                  · dsimp [extMap, alpha1, alpha1Star]
                    simp only [sub_add_cancel]
                    erw [hz]
                    simp
                  · dsimp [extMap, alpha1, alpha1Star]; norm_num)
                (LinearMap.ext fun z ↦ funext fun i ↦ by
                  have hz : (fun _ : Fin 1 ↦ B (fun _ ↦ z 0) 0) = B (fun _ ↦ z 0) :=
                    funext fun j ↦ congrArg (B (fun _ ↦ z 0)) (Subsingleton.elim 0 j)
                  fin_cases i
                  · dsimp [extMap, alpha1, alpha1Star]
                    simp only [sub_add_cancel]
                    erw [hz]
                    simp
                  · dsimp [extMap, alpha1, alpha1Star]; norm_num),
                funext fun y ↦ funext fun r ↦ ?_⟩
            fin_cases r
            · have h0 := congrFun (congrFun hB (fun _ ↦ y 0)) 0
              have hma : multidimAct σ (fun _ : Fin 1 ↦ y 0) = fun _ ↦ σ (y 0) :=
                funext fun _ ↦ multidimAct_apply σ _ _
              dsimp only [Function.comp_apply] at h0
              rw [hma, multidimAct_apply] at h0
              dsimp [extMap, alpha1, alpha1Star]
              simpa [sub_add_cancel] using h0
            · dsimp [extMap, alpha1, alpha1Star]
              norm_num⟩
      map_one' := Subtype.ext (LinearEquiv.ext fun z ↦ funext fun r ↦ by
        have h1Sub : ∀ w : Fin 1 → ℝ,
            ((1 : (shallowBiasFreeLatentSymmetry smallSubDims σ).K 1).1) w = w := fun _ ↦ rfl
        have h1Amb : ∀ w : Fin 2 → ℝ,
            ((1 : (shallowBiasFreeLatentSymmetry smallAmbientDims σ).K 1).1) w = w := fun _ ↦ rfl
        fin_cases r <;> simp [extMap, alpha1, alpha1Star, h1Sub, h1Amb])
      map_mul' := fun k₁ k₂ ↦ Subtype.ext (LinearEquiv.ext fun z ↦ funext fun r ↦ by
        have hmulSub : ∀ w : Fin 1 → ℝ, (k₁ * k₂).1 w = k₁.1 (k₂.1 w) := fun _ ↦ rfl
        have hmulAmb : ∀ (a b : (shallowBiasFreeLatentSymmetry smallAmbientDims σ).K 1)
            (w : Fin 2 → ℝ), (a * b).1 w = a.1 (b.1 w) := fun _ _ _ ↦ rfl
        fin_cases r
        · erw [hmulAmb]
          change (extMap (k₁ * k₂).1.toLinearMap) z 0 =
            (extMap k₁.1.toLinearMap) ((extMap k₂.1.toLinearMap) z) 0
          simp only [extMap, alpha1, alpha1Star, hmulSub, LinearMap.add_apply,
            LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
            LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, Fin.val_zero, ↓reduceIte,
            sub_add_cancel]
          exact congrArg (fun v : Fin (smallSubDims 1) → ℝ ↦ k₁.1 v 0)
            (funext fun j : Fin 1 ↦ congrArg (k₂.1 (fun _ ↦ z 0)) (Subsingleton.elim j 0))
        · erw [hmulAmb]; simp [extMap, alpha1, alpha1Star]) }
  { toSubmodel :=
      { sub := shallowBiasFreeMLP smallSubDims σ
        alpha := fun i ↦ match i with
          | ⟨0, _⟩ => id
          | ⟨1, _⟩ => alpha1
          | ⟨2, _⟩ => id
          | ⟨_ + 3, hn⟩ => absurd hn (by omega)
        alphaStar := fun i ↦ match i with
          | ⟨0, _⟩ => id
          | ⟨1, _⟩ => alpha1Star
          | ⟨2, _⟩ => id
          | ⟨_ + 3, hn⟩ => absurd hn (by omega)
        beta := fun i ↦ match i with
          | ⟨0, _⟩ => fun W ↦ Matrix.of fun r c ↦ if r.val = 0 then W 0 c else 0
          | ⟨1, _⟩ => fun W ↦ Matrix.of fun _ c ↦ if c.val = 0 then W 0 0 else 0
          | ⟨_ + 2, hn⟩ => absurd hn (by omega)
        hV0 := rfl
        hVL := rfl
        alpha_zero := fun _ ↦ rfl
        alphaStar_zero := fun _ ↦ rfl
        alpha_last := fun _ ↦ rfl
        alphaStar_last := fun _ ↦ rfl
        left_inv := fun i x ↦ by
          rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          · rfl
          · ext j
            rcases j with ⟨_ | _, hj⟩
            · rfl
            · exact absurd hj (by simp [smallSubDims])
          · rfl
        comm := fun i x W ↦ by
          rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
          · ext r
            rw [shallowBiasFreeMLP_layer_zero, shallowBiasFreeMLP_layer_zero]
            dsimp only [alpha1]
            simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, multidimAct_apply]
            fin_cases r
            · rfl
            · simp [hσ0]
          · ext r
            rcases r with ⟨_ | _, hr⟩
            · change (Matrix.of (fun (_ : Fin 1) (c : Fin 2) ↦ if c.val = 0 then W 0 0 else 0) *ᵥ
                  x) 0 =
                (W *ᵥ alpha1Star x) 0
              simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, alpha1Star, LinearMap.coe_mk,
                AddHom.coe_mk, smallSubDims, Fin.val_castSucc, Fin.val_one]
              simp
            · exact absurd hr (by simp [smallAmbientDims]) }
    subSymm := shallowBiasFreeLatentSymmetry smallSubDims σ
    gamma := fun i ↦ if hi : i = 1 then hi ▸ gamma1 else 1
    gamma_injective := fun i ↦ by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · let : Subsingleton ((shallowBiasFreeLatentSymmetry smallSubDims σ).K 0) :=
          (shallowBiasFreeLatentSymmetry smallSubDims σ).trivial_zero
        exact Function.injective_of_subsingleton _
      · intro k₁ k₂ h
        have h1 : gamma1 k₁ = gamma1 k₂ := by
          change (if hi : (1 : Fin 3) = 1 then hi ▸ gamma1 else 1) k₁ =
            (if hi : (1 : Fin 3) = 1 then hi ▸ gamma1 else 1) k₂ at h
          simpa using h
        have hval := congrArg (fun k ↦ (k.1 : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (fun _ ↦ 1)) h1
        have h0 := congrFun hval 0
        have h0' : k₁.1 (fun _ ↦ 1) 0 = k₂.1 (fun _ ↦ 1) 0 := by
          have hcalc : ∀ k : (shallowBiasFreeLatentSymmetry smallSubDims σ).K 1,
              (gamma1 k).1 (fun _ ↦ 1) 0 = k.1 (fun _ ↦ 1) 0 := by
            intro k
            change (extMap k.1.toLinearMap) (fun _ ↦ 1) 0 = k.1 (fun _ ↦ 1) 0
            simp only [extMap, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
              LinearMap.id_apply, LinearEquiv.coe_coe, alpha1, alpha1Star, LinearMap.coe_mk,
              AddHom.coe_mk]
            have hite : (if (0 : Fin 2).val = 0 then k.1 (fun _ ↦ 1) 0 - (1 : ℝ) else 0) + 1 =
                k.1 (fun _ ↦ 1) 0 := by
              have hz : (0 : Fin 2).val = 0 := rfl
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
              exact sub_add_cancel _ 1
            exact hite
          rw [← hcalc k₁, ← hcalc k₂]
          exact h0
        refine Subtype.ext (LinearEquiv.ext fun z ↦ funext fun j ↦ ?_)
        rcases j with ⟨_ | _, hj⟩
        · have hz : z = z 0 • fun _ : Fin (smallSubDims 1) ↦ (1 : ℝ) := by
            ext q
            rcases q with ⟨_ | _, hq⟩
            · simp
            · exact absurd hq (by simp [smallSubDims])
          rw [hz, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          exact congrArg (z 0 * ·) h0'
        · exact absurd hj (by simp [smallSubDims])
      · let : Subsingleton ((shallowBiasFreeLatentSymmetry smallSubDims σ).K 2) :=
          (shallowBiasFreeLatentSymmetry smallSubDims σ).trivial_last
        exact Function.injective_of_subsingleton _
    alpha_smul := fun i k x ↦ by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · have hk : k = 1 := @Subsingleton.elim _
          (shallowBiasFreeLatentSymmetry smallSubDims σ).trivial_zero k 1
        subst hk; rw [map_one, actSmul_one, actSmul_one]
      · rw [actSmul_shallowBiasFreeLatentSymmetry, actSmul_shallowBiasFreeLatentSymmetry]
        have hx : (fun _ : Fin 1 ↦ x 0) = x :=
          funext fun j ↦ congrArg x (Subsingleton.elim 0 j)
        have hg : ∀ r : Fin 2, (gamma1 k).1 (alpha1 x) r = if r.val = 0 then k.1 x 0 else 0 := by
          intro r
          change (extMap k.1.toLinearMap) (alpha1 x) r = _
          fin_cases r <;> simp [extMap, alpha1, alpha1Star, hx]
        ext r
        change alpha1 (k.1 x) r =
          ((if hi : (1 : Fin 3) = 1 then hi ▸ gamma1 else 1) k).1 (alpha1 x) r
        simp only [↓reduceDIte]
        rw [hg r]
        rfl
      · have hk : k = 1 := @Subsingleton.elim _
          (shallowBiasFreeLatentSymmetry smallSubDims σ).trivial_last k 1
        subst hk; rw [map_one, actSmul_one, actSmul_one]
    alphaStar_smul := fun i k x ↦ by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · have hk : k = 1 := @Subsingleton.elim _
          (shallowBiasFreeLatentSymmetry smallSubDims σ).trivial_zero k 1
        subst hk; rw [map_one, actSmul_one, actSmul_one]
      · rw [actSmul_shallowBiasFreeLatentSymmetry, actSmul_shallowBiasFreeLatentSymmetry]
        ext j
        rcases j with ⟨_ | _, hj⟩
        · have hg : (gamma1 k).1 x 0 = k.1 (fun _ ↦ x 0) 0 := by
            change (extMap k.1.toLinearMap) x 0 = _
            simp [extMap, alpha1, alpha1Star]
            rfl
          change k.1 (fun _ ↦ x 0) 0 =
            ((if hi : (1 : Fin 3) = 1 then hi ▸ gamma1 else 1) k).1 x 0
          simp only [↓reduceDIte]
          rw [hg]
        · exact absurd hj (by simp [smallSubDims])
      · have hk : k = 1 := @Subsingleton.elim _
          (shallowBiasFreeLatentSymmetry smallSubDims σ).trivial_last k 1
        subst hk; rw [map_one, actSmul_one, actSmul_one] }

/-- `smallThetaPrime0` is the parameter image of `smallThetaTildePrime0` under
`smallExampleSymmSubmodel`. -/
theorem smallThetaPrime0_eq_liftParam {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) :
    smallThetaPrime0 σ =
      (smallExampleSymmSubmodel hσ0).toSubmodel.liftParam (smallThetaTildePrime0 σ) := by
  funext i
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · erw [Submodel.liftParam_apply]
    ext r c
    dsimp only [smallThetaPrime0, smallExampleSymmSubmodel]
    simp [smallMatW1Prime, smallThetaTildePrime0, smallMatW1Tilde]
  · erw [Submodel.liftParam_apply]
    ext r c
    dsimp only [smallThetaPrime0, smallExampleSymmSubmodel]
    simp [smallMatW2, smallThetaTildePrime0, smallMatW2Tilde]

/-- End-to-end equality `f(x; θ₀) = f(x; θ'₀)` between the degenerate and sparse parameters. -/
theorem smallThetaPrime0_eval_eq_smallTheta0 (σ : ℝ → ℝ) (x : Fin 2 → ℝ) :
    (shallowBiasFreeMLP smallAmbientDims σ).eval (smallThetaPrime0 σ) x =
      (shallowBiasFreeMLP smallAmbientDims σ).eval (smallTheta0 σ) x := by
  ext r
  rcases r with ⟨_ | _, hr⟩
  · change (shallowBiasFreeMLP smallAmbientDims σ).eval (smallThetaPrime0 σ) x 0 =
      (shallowBiasFreeMLP smallAmbientDims σ).eval (smallTheta0 σ) x 0
    rw [shallowBiasFreeMLP_eval, smallTheta0_eval]
    change (smallMatW2 *ᵥ multidimAct σ (smallMatW1Prime *ᵥ x)) 0 = _
    rw [mulVec_W2, multidimAct_apply, (mulVec_W1Prime x).1]
  · exact absurd hr (by simp [smallAmbientDims])

/-- First-layer submodel diagram: for any `σ` with `σ 0 = 0`,
both paths around the commuting square send `(x, [1, 1])` to `[σ(x₀ + x₁), 0]`. -/
theorem smallDiagramLayer1_comm {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (x : Fin 2 → ℝ) :
    let S := (smallExampleSymmSubmodel hσ0).toSubmodel
    (shallowBiasFreeMLP smallAmbientDims σ).layer 0 x (S.beta 0 (smallThetaTildePrime0 σ 0)) =
      (fun r ↦ if r.val = 0 then σ (x 0 + x 1) else 0) ∧
    S.alpha 1 (S.sub.layer 0 (S.alphaStar 0 x) (smallThetaTildePrime0 σ 0)) =
      (fun r ↦ if r.val = 0 then σ (x 0 + x 1) else 0) := by
  intro S
  have hcomm := S.comm 0 x (smallThetaTildePrime0 σ 0)
  have hRHS : S.alpha 1 (S.sub.layer 0 (S.alphaStar 0 x) (smallThetaTildePrime0 σ 0)) =
      fun r ↦ if r.val = 0 then σ (x 0 + x 1) else 0 := by
    ext r
    dsimp only [S, smallExampleSymmSubmodel, id_eq, shallowBiasFreeMLP, smallSubDims,
      smallThetaTildePrime0, smallMatW1Tilde]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hr : r.val = 0
    · simp [hr, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [hr]
  exact ⟨hcomm.trans hRHS, hRHS⟩

/-- Second-layer submodel diagram: both paths around the
commuting square send `(z, [-2])` to `-2 * z 0`. -/
theorem smallDiagramLayer2_comm {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (z : Fin 2 → ℝ) :
    let S := (smallExampleSymmSubmodel hσ0).toSubmodel
    (shallowBiasFreeMLP smallAmbientDims σ).layer 1 z (S.beta 1 (smallThetaTildePrime0 σ 1)) =
      (fun _ ↦ -2 * z 0) ∧
    S.alpha 2 (S.sub.layer 1 (S.alphaStar 1 z) (smallThetaTildePrime0 σ 1)) =
      (fun _ ↦ -2 * z 0) := by
  intro S
  have hcomm := S.comm 1 z (smallThetaTildePrime0 σ 1)
  have hRHS : S.alpha 2 (S.sub.layer 1 (S.alphaStar 1 z) (smallThetaTildePrime0 σ 1)) =
      fun _ ↦ -2 * z 0 := by
    ext r
    rcases r with ⟨_ | _, hr⟩
    · dsimp only [S, smallExampleSymmSubmodel, id_eq, shallowBiasFreeMLP,
        smallThetaTildePrime0, smallMatW2Tilde]
      simp [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
    · exact absurd hr (by simp [smallAmbientDims])
  exact ⟨hcomm.trans hRHS, hRHS⟩

/-- Evaluation of `smallQuadAddId` (`t ↦ t + t ^ 2`) at `0`. -/
lemma smallQuadAddId_zero : smallQuadAddId 0 = 0 := by norm_num [smallQuadAddId]

/-- Counterexample refuting the literal `-2σ(z₁)` output printed in
`\label{eq:diagram_layer2_final}` (`Main_icml_camera_ready.tex:1965,1974`, `arXiv:2601.21645v2`):
for `σ(t) = t + t ^ 2` at `z = ![1, 0]`, both layer-2 paths evaluate to `-2`, whereas
`-2 * σ (z 0) = -4`. -/
theorem smallDiagramLayer2_literal_counterexample :
    ∃ z : Fin 2 → ℝ,
      let S := (smallExampleSymmSubmodel smallQuadAddId_zero).toSubmodel
      (shallowBiasFreeMLP smallAmbientDims smallQuadAddId).layer 1 z
          (S.beta 1 (smallThetaTildePrime0 smallQuadAddId 1)) ≠
        (fun _ ↦ -2 * smallQuadAddId (z 0)) ∧
      S.alpha 2 (S.sub.layer 1 (S.alphaStar 1 z) (smallThetaTildePrime0 smallQuadAddId 1)) ≠
        (fun _ ↦ -2 * smallQuadAddId (z 0)) := by
  refine ⟨smallVec2 1 0, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    rw [(smallDiagramLayer2_comm smallQuadAddId_zero (smallVec2 1 0)).1] at h0
    norm_num [smallQuadAddId] at h0
  · intro h
    have h0 := congrFun h 0
    rw [(smallDiagramLayer2_comm smallQuadAddId_zero (smallVec2 1 0)).2] at h0
    norm_num [smallQuadAddId] at h0

/-- `smallExampleSymmSubmodel` satisfies `SubmodelHasEndpointAdjunction` for any `G`-actions
induced by linear endpoint representations `ρIn`, `ρOut`. -/
theorem smallExampleSubmodel_hasEndpointAdjunction {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    {G : Type*} [Group G] (ρIn : Representation ℝ G (Fin 2 → ℝ))
    (ρOut : Representation ℝ G (Fin 1 → ℝ)) :
    SubmodelHasEndpointAdjunction (by decide : 1 ≤ 2) G
      (repToMulAction (V := Fin 2 → ℝ) ρIn) (repToMulAction (V := Fin 1 → ℝ) ρOut)
      (smallExampleSymmSubmodel hσ0) := by
  rw [submodelHasEndpointAdjunction_iff]
  rcases (hasEndpointAdjunction_iff (by decide : 1 ≤ 2) (shallowBiasFreeMLP smallSubDims σ) G
      (repToMulAction (V := Fin 2 → ℝ) ρIn) (repToMulAction (V := Fin 1 → ℝ) ρOut)).mp
      (shallowBiasFree_hasEndpointAdjunction smallSubDims σ ρIn ρOut) with ⟨⟨a1, h1⟩, ⟨a2, h2⟩⟩
  refine (hasEndpointAdjunction_iff (by decide : 1 ≤ 2)
      (smallExampleSymmSubmodel hσ0).toSubmodel.sub G _ _).mpr
    ⟨⟨a1, fun g x W ↦ ?_⟩, ⟨a2, fun g x W ↦ ?_⟩⟩
  · have hpull := (smallExampleSymmSubmodel hσ0).toSubmodel.alpha_zero_pullInAction
      (repToMulAction (V := Fin 2 → ℝ) ρIn) g x
    have ha0 : ∀ y, (smallExampleSymmSubmodel hσ0).toSubmodel.alpha 0 y = y := fun _ ↦ rfl
    rw [ha0, ha0] at hpull
    rw [hpull]
    exact h1 g x W
  · have ha2 : ∀ y, (smallExampleSymmSubmodel hσ0).toSubmodel.alpha (Fin.last 2) y = y :=
      fun _ ↦ rfl
    have hpull := (smallExampleSymmSubmodel hσ0).toSubmodel.alpha_last_pullOutAction
      (repToMulAction (V := Fin 1 → ℝ) ρOut) g
      (cast (congrArg (smallExampleSymmSubmodel hσ0).toSubmodel.sub.V
        (lastLayerIdx_succ (by decide : 1 ≤ 2)))
        ((smallExampleSymmSubmodel hσ0).toSubmodel.sub.layer
          (lastLayerIdx (by decide : 1 ≤ 2)) x W))
    rw [ha2, ha2] at hpull
    rw [hpull]
    exact h2 g x W

private lemma smallSub_K1_subsingleton
    (k : (shallowBiasFreeLatentSymmetry smallSubDims smallQuadAddId).K 1) : k = 1 := by
  have hmem : k.1 ∈ TauCeti.permutationGroup ℝ (Fin 1) := by
    have hm : k.1 ∈ mlpSymmSubgroup 2 smallSubDims (fun t ↦ t + t ^ 2) 1 := k.2
    rwa [mlpSymmSubgroup_quadAddId_eq_permutationGroup smallSubDims
      (by simp : 0 < (1 : Fin 3).val) (by simp : (1 : Fin 3).val < 2)] at hm
  obtain ⟨e, he⟩ := TauCeti.mem_permutationGroup.mp hmem
  have he1 : e = 1 := Subsingleton.elim e 1
  subst he1
  exact Subtype.ext (LinearEquiv.ext fun z ↦ funext fun i ↦ by
    rcases i with ⟨_ | _, hi⟩
    · rw [← he]; rfl
    · exact absurd hi (by simp [smallSubDims]))

/-- For `σ(t) = t + t ^ 2`, `θ̃'₀ = ([1, 1], -2)` is identifiable in the `(2, 1, 1)` submodel. -/
theorem smallThetaTildePrime0_identifiable :
    IsIdentifiable (shallowBiasFreeLatentSymmetry smallSubDims smallQuadAddId)
      (smallThetaTildePrime0 smallQuadAddId) := by
  rw [isIdentifiable_iff]
  intro θ' hEq
  have hθ' : θ' = smallThetaTildePrime0 smallQuadAddId := by
    set a := θ' 0 0 0 with ha
    set b := θ' 0 0 1 with hb
    set e := θ' 1 0 0 with he
    have heval (x₀ x₁ : ℝ) :
        (shallowBiasFreeMLP smallSubDims smallQuadAddId).eval θ' (smallVec2 x₀ x₁) 0 =
          e * ((a * x₀ + b * x₁) + (a * x₀ + b * x₁) ^ 2) := by
      rw [shallowBiasFreeMLP_eval]
      simp only [Matrix.mulVec, dotProduct, multidimAct_apply, smallSubDims, Fin.val_castSucc,
        Fin.val_zero]
      simp [Fin.sum_univ_two, smallQuadAddId, ha, hb, he]
    have h0eval (x₀ x₁ : ℝ) :
        (shallowBiasFreeMLP smallSubDims smallQuadAddId).eval
            (smallThetaTildePrime0 smallQuadAddId) (smallVec2 x₀ x₁) 0 =
          -2 * ((x₀ + x₁) + (x₀ + x₁) ^ 2) := by
      rw [shallowBiasFreeMLP_eval]
      simp only [Matrix.mulVec, dotProduct, multidimAct_apply, smallSubDims, Fin.val_castSucc,
        Fin.val_zero]
      simp [Fin.sum_univ_two, smallThetaTildePrime0, smallMatW1Tilde, smallMatW2Tilde,
        smallQuadAddId]
    have hpt (x₀ x₁ : ℝ) :
        -2 * ((x₀ + x₁) + (x₀ + x₁) ^ 2) =
          e * ((a * x₀ + b * x₁) + (a * x₀ + b * x₁) ^ 2) := by
      have h := congrFun (hEq (smallVec2 x₀ x₁)) 0
      rwa [h0eval, heval] at h
    have hp1 := hpt 1 0
    have hm1 := hpt (-1) 0
    have hq1 := hpt 0 1
    have hqm1 := hpt 0 (-1)
    ring_nf at hp1 hm1 hq1 hqm1
    have hea : e * a = -2 := by linarith
    have hea2 : e * a ^ 2 = -2 := by linarith
    have ha1 : a = 1 := by
      have hne : e * a ≠ 0 := by rw [hea]; norm_num
      have hmul : (e * a) * (a - 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
    have he2 : e = -2 := by rw [ha1, mul_one] at hea; exact hea
    rw [he2] at hq1 hqm1
    have hb1 : b = 1 := by linarith
    funext i
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · ext r c
      rcases r with ⟨_ | _, hr⟩
      · rcases c with ⟨_ | _ | _, hc⟩
        · simp [smallThetaTildePrime0, smallMatW1Tilde, ← ha, ha1]
        · simp [smallThetaTildePrime0, smallMatW1Tilde, ← hb, hb1]
        · exact absurd hc (by simp [smallSubDims])
      · exact absurd hr (by simp [smallSubDims])
    · ext r c
      rcases r with ⟨_ | _, hr⟩
      · rcases c with ⟨_ | _, hc⟩
        · simp [smallThetaTildePrime0, smallMatW2Tilde, ← he, he2]
        · exact absurd hc (by simp [smallSubDims])
      · exact absurd hr (by simp [smallSubDims])
  subst hθ'
  refine ⟨fun _ ↦ 1, fun _ _ ↦ by simp [actSmul_one], fun k _ ↦ ?_⟩
  funext i
  fin_cases i
  · exact @Subsingleton.elim _
      (shallowBiasFreeLatentSymmetry smallSubDims smallQuadAddId).trivial_zero _ _
  · exact smallSub_K1_subsingleton (k 1)
  · exact @Subsingleton.elim _
      (shallowBiasFreeLatentSymmetry smallSubDims smallQuadAddId).trivial_last _ _

/-- `smallThetaPrime0` is both weakly identifiable and weakly identifiable within
`SubmodelHasEndpointAdjunction`. -/
theorem smallThetaPrime0_weaklyIdentifiable :
    IsWeaklyIdentifiable (shallowBiasFreeLatentSymmetry smallAmbientDims smallQuadAddId)
      (smallThetaPrime0 smallQuadAddId) ∧
    IsWeaklyIdentifiableIn (shallowBiasFreeLatentSymmetry smallAmbientDims smallQuadAddId)
      (SubmodelHasEndpointAdjunction (by decide : 1 ≤ 2) (Equiv.Perm (Fin 2))
        (repToMulAction smallPermInRep) (repToMulAction smallTrivialOutRep))
      (smallThetaPrime0 smallQuadAddId) := by
  refine ⟨(isWeaklyIdentifiable_iff _ _).mpr
      ⟨smallExampleSymmSubmodel smallQuadAddId_zero, smallThetaTildePrime0 smallQuadAddId,
        smallThetaTildePrime0_identifiable, smallThetaPrime0_eq_liftParam smallQuadAddId_zero⟩,
    (isWeaklyIdentifiableIn_iff _ _ _).mpr
      ⟨smallExampleSymmSubmodel smallQuadAddId_zero, smallThetaTildePrime0 smallQuadAddId,
        smallExampleSubmodel_hasEndpointAdjunction smallQuadAddId_zero smallPermInRep
          smallTrivialOutRep,
        smallThetaTildePrime0_identifiable, smallThetaPrime0_eq_liftParam smallQuadAddId_zero⟩⟩

/-- Both layers of `smallThetaPrime0` are `Equiv.Perm (Fin 2)`-equivariant with respect to the
trivial intermediate action induced by `1 : Equiv.Perm (Fin 2) →* K₁`. -/
theorem smallThetaPrime0_layerwise_equivariant (σ : ℝ → ℝ) :
    let actMid : MulAction (Equiv.Perm (Fin 2)) (Fin 2 → ℝ) :=
      pullMulActionHom ((shallowBiasFreeLatentSymmetry smallAmbientDims σ).actionK 1)
        (1 : Equiv.Perm (Fin 2) →*
          (shallowBiasFreeLatentSymmetry smallAmbientDims σ).K 1)
    IsEquivariant (shallowBiasFreeMLP smallAmbientDims σ) (Equiv.Perm (Fin 2))
      (repToMulAction smallPermInRep) (repToMulAction smallTrivialOutRep)
      (smallThetaPrime0 σ) ∧
    IsLayerEquivariant (shallowBiasFreeMLP smallAmbientDims σ) 0
      (repToMulAction smallPermInRep) actMid (smallThetaPrime0 σ 0) ∧
    IsLayerEquivariant (shallowBiasFreeMLP smallAmbientDims σ) 1
      actMid (repToMulAction smallTrivialOutRep) (smallThetaPrime0 σ 1) := by
  intro actMid
  have hMid (g : Equiv.Perm (Fin 2)) (z : Fin 2 → ℝ) : actSmul actMid g z = z := by
    dsimp only [actMid]
    rw [actSmul_pullMulActionHom, MonoidHom.one_apply, actSmul_one]
  refine ⟨?_, ?_, ?_⟩
  · refine (isEquivariant_iff _ (Equiv.Perm (Fin 2)) _ _ _).mpr fun g x ↦ ?_
    rw [smallThetaPrime0_eval_eq_smallTheta0, smallThetaPrime0_eval_eq_smallTheta0]
    exact (isEquivariant_iff _ (Equiv.Perm (Fin 2)) _ _ _).mp
      (smallTheta0_equivariant σ) g x
  · refine (isLayerEquivariant_iff _ 0 _ _ _).mpr fun g x ↦ ?_
    rw [hMid, shallowBiasFreeMLP_layer_zero, shallowBiasFreeMLP_layer_zero]
    ext r
    simp only [multidimAct_apply, smallThetaPrime0, actSmul_repToMulAction]
    rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl
    · rw [(mulVec_W1Prime _).1, (mulVec_W1Prime x).1]
      have hsum : smallPermInRep g x 0 + smallPermInRep g x 1 = x 0 + x 1 := by
        simpa only [Fin.sum_univ_two, smallPermInRep_apply] using Equiv.sum_comp g⁻¹ x
      rw [hsum]
    · rw [(mulVec_W1Prime _).2, (mulVec_W1Prime x).2]
  · refine (isLayerEquivariant_iff _ 1 _ _ _).mpr fun g z ↦ ?_
    rw [hMid, actSmul_repToMulAction, smallTrivialOutRep_apply]

end SubmodelAndRecovery

end Papers.arxiv_2601_21645
