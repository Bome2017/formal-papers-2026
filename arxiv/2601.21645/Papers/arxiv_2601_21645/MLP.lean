module

public import Papers.arxiv_2601_21645.MainTheorem
public import PaperLib.NumericalAnalysis.NeuralNetwork.Intertwiner
public import Mathlib.RepresentationTheory.Basic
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
# Multi-Layer Perceptrons: Symmetries, Submodels, Equivariance, and Conjecture 5.1

This module formalizes Section 5.1 of *Identifiable Equivariant Networks are
Layerwise Equivariant* (`arXiv:2601.21645v2`), including the `DeepModel` instantiation for MLPs,
intertwiner latent symmetries, submodels arising from rectangular intertwiners and inactive or
redundant neurons, linear endpoint adjunction, Conjecture 5.1 as an explicit
predicate, a concrete depth-2 joint non-vacuity witness, and the ReLU nonlinear-bypass
non-identifiability obstruction.

## Main declarations

- `Papers.arxiv_2601_21645.mlpModel`, `mlpToANN`, `mlpModel_eval_eq_annRealize`: MLP deep model
  instantiation and realization equivalence with `NeuralNetwork.ANN`.
- `Papers.arxiv_2601_21645.mlpSymmSubgroup`, `mlpLatentSymmetry`: hidden intertwiner latent
  symmetries and coordinatewise subgroup inclusions.
- `Papers.arxiv_2601_21645.mlpSubmodelOfRectangularIntertwiner`, `mlpSubmodelOfRowMonomial`,
  `mlpSymmSubmodelOfCoordInjection`: submodels from rectangular intertwiners and row-monomial
  embeddings, inactive neuron zeroing, and proportional rows.
- `Papers.arxiv_2601_21645.mlp_hasEndpointAdjunction`, `isMLPSubmodel_hasEndpointAdjunction`,
  `MLPWeakIdentifiabilityConjecture`, `mlp_equivariant_corollary_of_conjecture`,
  `mlp_nonvacuous_identifiable`: linear endpoint adjunction, Conjecture 5.1,
  its layerwise equivariance corollary, and depth-2 joint non-vacuity witness.
- `Papers.arxiv_2601_21645.relu_sub_neg_eq`, `mlpBypassParam`, `mlp_bypass_identity`,
  `mlp_relu_bypass_not_identifiable`: Section 5.1 nonlinear-bypass identity and concrete ReLU MLP
  non-identifiability witness (`Main_icml_camera_ready.tex:543-544`).

## Source correspondence

From `Main_icml_camera_ready.tex` (`arXiv:2601.21645v2`):

- `\label{sec:MLP}`, `\label{eq:intertw}`: `mlpModel`, `mlpToANN`, `mlpModel_eval_eq_annRealize`,
  `mlpSymmSubgroup`, `mlpLatentSymmetry`, `permutationGroup_le_mlpSymmSubgroup`,
  `monomialEquiv_mem_mlpSymmSubgroup_of_odd`, `monomialEquiv_mem_mlpSymmSubgroup_of_even`,
  `monomialGroup_le_mlpSymmSubgroup_pow`, `posMonomialEquiv_mem_mlpSymmSubgroup_relu`,
  `mlpSymmSubgroup_quadAddId_eq_permutationGroup`.
- `\label{eq:comm_mlp_explicit}`: `mlpSubmodelOfRectangularIntertwiner`,
  `mlpSubmodelOfRowMonomial`, `mlpSubmodelOfRowMonomial_inactive_row`,
  `mlpSubmodelOfRowMonomial_inactive_col`, `mlpSubmodelOfRowMonomial_redundant_rows`,
  `mlpSymmSubmodelOfCoordInjection`.
- `\label{conj:main}`: `mlp_hasEndpointAdjunction`, `isMLPSubmodel_hasEndpointAdjunction`,
  `MLPWeakIdentifiabilityConjecture`, `mlp_equivariant_corollary_of_conjecture`,
  `mlp_nonvacuous_identifiable`.
- Section 5.1 (`Main_icml_camera_ready.tex:543-544`, `σ(x) - σ(-x) = x` obstruction):
  `relu_sub_neg_eq`, `mlpBypassParam`, `mlp_bypass_identity`, `mlp_relu_bypass_not_identifiable`.

## Formalization notes

- In Section 5.1 (`Main_icml_camera_ready.tex:481`, `arXiv:2601.21645v2`), the rectangular
  intertwiner equation `A_i σ(y) = σ(B_i y)` writes `y ∈ ℝ^{d_i}` whereas `A_i` and `B_i` have
  domain `ℝ^{d̃_i}`; `mlpSubmodelOfRectangularIntertwiner` uses the well-typed domain
  `Fin (dSub i) → ℝ`.
-/

public section

namespace Papers.arxiv_2601_21645

/-! ### MLP Deep Model and ANN Realization Bridge -/
section MLPModel
open NeuralNetwork
/-- A Multi-Layer Perceptron of depth `L ≥ 1` with widths `d : Fin (L + 1) → ℕ` and activation
`σ : ℝ → ℝ` applied coordinatewise after every hidden layer (`i + 1 < L`). -/
@[expose] def mlpModel {L : ℕ} (_hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) :
    DeepModel.{0, 0} L where
  V i := Fin (d i) → ℝ
  Theta i := AffineLayer (d i.castSucc) (d i.succ)
  layer i x θᵢ := if i.val + 1 < L then multidimAct σ (θᵢ.eval x) else θᵢ.eval x

/-- Definitional unfolding of `(mlpModel hL d σ).layer`. -/
theorem mlpModel_layer_def {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) (i : Fin L)
    (x : Fin (d i.castSucc) → ℝ) (θᵢ : NeuralNetwork.AffineLayer (d i.castSucc) (d i.succ)) :
    (mlpModel hL d σ).layer i x θᵢ =
      if i.val + 1 < L then NeuralNetwork.multidimAct σ (θᵢ.eval x) else θᵢ.eval x := by rfl

/-- Evaluation of a hidden MLP layer (`i + 1 < L`) applies `multidimAct σ` after `θᵢ.eval`. -/
@[simp] theorem mlpModel_layer_of_lt {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ)
    {i : Fin L} (hi : i.val + 1 < L) (x : Fin (d i.castSucc) → ℝ)
    (θᵢ : NeuralNetwork.AffineLayer (d i.castSucc) (d i.succ)) :
    (mlpModel hL d σ).layer i x θᵢ = NeuralNetwork.multidimAct σ (θᵢ.eval x) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hi h

/-- Evaluation of the final MLP layer (`i = L - 1`) omits the activation `σ`. -/
@[simp] theorem mlpModel_layer_last {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ)
    (x : Fin (d (lastLayerIdx hL).castSucc) → ℝ)
    (θᵢ : NeuralNetwork.AffineLayer (d (lastLayerIdx hL).castSucc) (d (lastLayerIdx hL).succ)) :
    (mlpModel hL d σ).layer (lastLayerIdx hL) x θᵢ = θᵢ.eval x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [lastLayerIdx_val]; omega)

private def mlpToANNChainAux {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : (i : Fin L) → AffineLayer (d i.castSucc) (d i.succ)) :
    (m k : ℕ) → (hkm : k + 1 + m = L) → ANNChain (d ⟨k, by omega⟩) (d (Fin.last L))
  | 0, k, hkm => (ANNChain.single (θ ⟨k, by omega⟩)).cast rfl
      (congrArg d (Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)))
  | m + 1, k, hkm => ANNChain.cons (θ ⟨k, by omega⟩) (mlpToANNChainAux d θ m (k + 1) (by omega))
private lemma mlpToANNChainAux_length {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : (i : Fin L) → AffineLayer (d i.castSucc) (d i.succ)) :
    ∀ m k hkm, (mlpToANNChainAux d θ m k hkm).length = m + 1
  | 0, _, _ => by simp only [mlpToANNChainAux, ANNChain.length_cast, ANNChain.length_single]
  | m + 1, k, _ => by simp only [mlpToANNChainAux, ANNChain.length_cons, mlpToANNChainAux_length]
private lemma mlpToANNChainAux_realize {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ)
    (θ : (mlpModel hL d σ).Param) (x : Fin (d 0) → ℝ) :
    ∀ (m k : ℕ) (hkm : k + 1 + m = L),
      (mlpToANNChainAux d θ m k hkm).realize σ ((mlpModel hL d σ).evalUpTo θ k (by omega) x) =
        (mlpModel hL d σ).eval θ x
  | 0, k, hkm => by
    have hkL : k + 1 = L := by omega
    have hstep := DeepModel.evalUpTo_succ (M := mlpModel hL d σ) θ k (by omega) x
    dsimp only [mlpModel] at hstep; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at hstep
    dsimp only [mlpToANNChainAux]
    erw [ANNChain.realize_cast, ANNChain.realize_single, castVec_rfl, ← hstep]
    subst hkL; exact (DeepModel.eval_def (mlpModel hL d σ) θ x).symm
  | m + 1, k, _ => by
    have hstep := DeepModel.evalUpTo_succ (M := mlpModel hL d σ) θ k (by omega) x
    dsimp only [mlpModel] at hstep
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k + 1 < L) h] at hstep
    dsimp only [mlpToANNChainAux]; erw [ANNChain.realize_cons, ← hstep]
    exact mlpToANNChainAux_realize hL d σ θ x m (k + 1) (by omega)

/-- Convert an MLP parameter tuple `θ` into a bundled `NeuralNetwork.ANN` affine chain. -/
def mlpToANN {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) {σ : ℝ → ℝ}
    (θ : (mlpModel hL d σ).Param) : NeuralNetwork.ANN :=
  ⟨d 0, d (Fin.last L),
    (mlpToANNChainAux d θ (L - 1) 0 (by omega)).cast (congrArg d (Fin.ext rfl)) rfl⟩

/-- The input dimension of `mlpToANN hL d θ` is `d 0`. -/
@[simp] theorem mlpToANN_inDim {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) {σ : ℝ → ℝ}
    (θ : (mlpModel hL d σ).Param) : (mlpToANN hL d θ).inDim = d 0 := by rfl

/-- The output dimension of `mlpToANN hL d θ` is `d (Fin.last L)`. -/
@[simp] theorem mlpToANN_outDim {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) {σ : ℝ → ℝ}
    (θ : (mlpModel hL d σ).Param) : (mlpToANN hL d θ).outDim = d (Fin.last L) := by rfl

/-- The layer count of `mlpToANN hL d θ` equals the MLP depth `L`. -/
@[simp] theorem mlpToANN_length {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) {σ : ℝ → ℝ}
    (θ : (mlpModel hL d σ).Param) : (mlpToANN hL d θ).length = L := by
  dsimp only [mlpToANN]; rw [ANN.length_mk]; erw [ANNChain.length_cast, mlpToANNChainAux_length]
  omega

/-- Realizing `mlpToANN hL d θ` with activation `σ` agrees with `(mlpModel hL d σ).eval θ`. -/
theorem mlpModel_eval_eq_annRealize {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ)
    (θ : (mlpModel hL d σ).Param) (x : Fin (d 0) → ℝ) :
    (mlpToANN hL d θ).realizeAt σ (mlpToANN_inDim hL d θ) (mlpToANN_outDim hL d θ) x =
      (mlpModel hL d σ).eval θ x := by
  dsimp only [mlpToANN]; rw [ANN.realizeAt_rfl, ANN.realize_mk]
  erw [ANNChain.realize_cast, castVec_rfl]
  have h := mlpToANNChainAux_realize hL d σ θ x (L - 1) 0 (by omega)
  erw [DeepModel.evalUpTo_zero] at h; exact h
end MLPModel

/-! ### MLP Latent Symmetry Group (Intertwiner Group) -/
section MLPSymmetry
open NeuralNetwork
/-- Latent symmetry subgroup at layer `i`: `intertwinerSubgroup ℝ (multidimAct σ)` for hidden
layers `0 < i < L`, and `⊥` at endpoints `i = 0` and `i = L`. -/
def mlpSymmSubgroup (L : ℕ) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) (i : Fin (L + 1)) :
    Subgroup ((Fin (d i) → ℝ) ≃ₗ[ℝ] (Fin (d i) → ℝ)) :=
  if 0 < i.val ∧ i.val < L then
    NeuralNetwork.intertwinerSubgroup ℝ (NeuralNetwork.multidimAct σ (d := d i)) else ⊥

/-- On hidden layers (`0 < i < L`), `mlpSymmSubgroup` is `intertwinerSubgroup`. -/
theorem mlpSymmSubgroup_mid {L : ℕ} (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) {i : Fin (L + 1)}
    (hi0 : 0 < i.val) (hiL : i.val < L) :
    mlpSymmSubgroup L d σ i =
      NeuralNetwork.intertwinerSubgroup ℝ (NeuralNetwork.multidimAct σ (d := d i)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi0, hiL⟩ h

/-- At input index `0`, `mlpSymmSubgroup` is `⊥`. -/
@[simp] theorem mlpSymmSubgroup_zero (L : ℕ) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) :
    mlpSymmSubgroup L d σ 0 = ⊥ := by simp [mlpSymmSubgroup]

/-- At output index `Fin.last L`, `mlpSymmSubgroup` is `⊥`. -/
@[simp] theorem mlpSymmSubgroup_last (L : ℕ) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) :
    mlpSymmSubgroup L d σ (Fin.last L) = ⊥ := by simp [mlpSymmSubgroup]

/-- Latent symmetry structure on `mlpModel hL d σ`. -/
@[expose] def mlpLatentSymmetry {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) :
    LatentSymmetry.{0, 0, 0} (mlpModel hL d σ) where
  K i := ↥(mlpSymmSubgroup L d σ i); groupK _ := inferInstance
  actionK _ := { smul := fun k x ↦ k.1 x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  trivial_zero := by rw [mlpSymmSubgroup_zero]; infer_instance
  trivial_last := by rw [mlpSymmSubgroup_last]; infer_instance

/-- Action of `mlpLatentSymmetry` applies `k.1` to `x`. -/
@[simp] theorem actSmul_mlpLatentSymmetry {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ)
    (i : Fin (L + 1)) (k : (mlpLatentSymmetry hL d σ).K i) (x : (mlpModel hL d σ).V i) :
    actSmul ((mlpLatentSymmetry hL d σ).actionK i) k x = k.1 x := by rw [actSmul_def]; rfl
private lemma mlpSymmSubgroup_mid_comp {L : ℕ} (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ)
    {i : Fin (L + 1)} (hi0 : 0 < i.val) (hiL : i.val < L) :
    mlpSymmSubgroup L d σ i = intertwinerSubgroup ℝ (fun x : Fin (d i) → ℝ ↦ σ ∘ x) := by
  rw [mlpSymmSubgroup_mid d σ hi0 hiL]; congr 1

/-- Every coordinate permutation lies in `mlpSymmSubgroup` at hidden layers for any `σ`. -/
theorem permutationGroup_le_mlpSymmSubgroup {L : ℕ} (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ)
    {i : Fin (L + 1)} (hi0 : 0 < i.val) (hiL : i.val < L) :
    TauCeti.permutationGroup ℝ (Fin (d i)) ≤ mlpSymmSubgroup L d σ i :=
  (mlpSymmSubgroup_mid d σ hi0 hiL).symm ▸ permutationGroup_le_intertwinerSubgroup_multidimAct _ σ

/-- Signed permutations belong to `mlpSymmSubgroup` for any odd activation `σ`. -/
theorem monomialEquiv_mem_mlpSymmSubgroup_of_odd {L : ℕ} (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ)
    (hodd : ∀ t : ℝ, σ (-t) = -σ t) {i : Fin (L + 1)} (hi0 : 0 < i.val) (hiL : i.val < L)
    (u : Fin (d i) → ℝˣ) (hu : ∀ j, (u j : ℝ) = 1 ∨ (u j : ℝ) = -1)
    (e : Equiv.Perm (Fin (d i))) : TauCeti.monomialEquiv u e ∈ mlpSymmSubgroup L d σ i := by
  rw [mlpSymmSubgroup_mid_comp d σ hi0 hiL]
  exact monomialEquiv_mem_intertwinerSubgroup_of_odd ℝ (Fin (d i)) σ hodd u hu e

/-- Signed permutations belong to `mlpSymmSubgroup` for any even activation `σ`. -/
theorem monomialEquiv_mem_mlpSymmSubgroup_of_even {L : ℕ} (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ)
    (heven : ∀ t : ℝ, σ (-t) = σ t) {i : Fin (L + 1)} (hi0 : 0 < i.val) (hiL : i.val < L)
    (u : Fin (d i) → ℝˣ) (hu : ∀ j, (u j : ℝ) = 1 ∨ (u j : ℝ) = -1)
    (e : Equiv.Perm (Fin (d i))) : TauCeti.monomialEquiv u e ∈ mlpSymmSubgroup L d σ i := by
  rw [mlpSymmSubgroup_mid_comp d σ hi0 hiL]
  exact monomialEquiv_mem_intertwinerSubgroup_of_even ℝ (Fin (d i)) σ heven u hu e

/-- For power activations `σ(t) = t ^ m`, `TauCeti.monomialGroup` lies in `mlpSymmSubgroup`. -/
theorem monomialGroup_le_mlpSymmSubgroup_pow {L : ℕ} (d : Fin (L + 1) → ℕ) (m : ℕ)
    {i : Fin (L + 1)} (hi0 : 0 < i.val) (hiL : i.val < L) :
    TauCeti.monomialGroup ℝ (Fin (d i)) ≤ mlpSymmSubgroup L d (fun t : ℝ ↦ t ^ m) i := by
  rw [mlpSymmSubgroup_mid_comp d _ hi0 hiL]
  exact monomialGroup_le_intertwinerSubgroup_pow ℝ (Fin (d i)) m

/-- Positive monomial transformations belong to the hidden-layer symmetry group of a ReLU MLP. -/
theorem posMonomialEquiv_mem_mlpSymmSubgroup_relu {L : ℕ} (d : Fin (L + 1) → ℕ)
    {i : Fin (L + 1)} (hi0 : 0 < i.val) (hiL : i.val < L)
    (u : Fin (d i) → ℝˣ) (hu : ∀ j, 0 < (u j : ℝ)) (e : Equiv.Perm (Fin (d i))) :
    TauCeti.monomialEquiv u e ∈ mlpSymmSubgroup L d (fun t : ℝ ↦ max 0 t) i :=
  (mlpSymmSubgroup_mid d _ hi0 hiL).symm ▸ posMonomialEquiv_mem_intertwinerSubgroup_relu _ u hu e

/-- For `σ(t) = t + t ^ 2`, hidden-layer symmetry groups equal `TauCeti.permutationGroup`. -/
theorem mlpSymmSubgroup_quadAddId_eq_permutationGroup {L : ℕ} (d : Fin (L + 1) → ℕ)
    {i : Fin (L + 1)} (hi0 : 0 < i.val) (hiL : i.val < L) :
    mlpSymmSubgroup L d (fun t : ℝ ↦ t + t ^ 2) i = TauCeti.permutationGroup ℝ (Fin (d i)) := by
  rw [mlpSymmSubgroup_mid_comp d _ hi0 hiL]
  exact intertwinerSubgroup_quadAddId_eq_permutationGroup (Fin (d i))
end MLPSymmetry

/-! ### MLP Submodels from Rectangular Intertwiners and Row-Monomial Matrices -/
section MLPSubmodels
open NeuralNetwork
private lemma fin_eq_last_of_not_mid {L : ℕ} {i : Fin (L + 1)}
    (hnot : ¬ (0 < i.val ∧ i.val < L)) (h0 : i ≠ 0) : i = Fin.last L := Fin.ext (by
  have := i.isLt; have : i.val ≠ 0 := fun hv ↦ h0 (Fin.ext hv); simp [Fin.val_last]; omega)

/-- Construct a `Submodel (mlpModel hL d σ)` from rectangular intertwiners `Aᵢ`, left inverses
`Aᵢ*`, and companion maps `Bᵢ`. -/
def mlpSubmodelOfRectangularIntertwiner {L : ℕ} (hL : 1 ≤ L) {d dSub : Fin (L + 1) → ℕ}
    {σ : ℝ → ℝ} (hd0 : dSub 0 = d 0) (hdL : dSub (Fin.last L) = d (Fin.last L))
    (A : ∀ i : Fin (L + 1), (Fin (dSub i) → ℝ) →ₗ[ℝ] (Fin (d i) → ℝ))
    (AStar : ∀ i : Fin (L + 1), (Fin (d i) → ℝ) →ₗ[ℝ] (Fin (dSub i) → ℝ))
    (hA0 : ∀ x, A 0 x = cast (congrArg (fun n ↦ Fin n → ℝ) hd0) x)
    (hAStar0 : ∀ x, AStar 0 x = cast (congrArg (fun n ↦ Fin n → ℝ) hd0).symm x)
    (hAL : ∀ x, A (Fin.last L) x = cast (congrArg (fun n ↦ Fin n → ℝ) hdL) x)
    (hAStarL : ∀ x, AStar (Fin.last L) x = cast (congrArg (fun n ↦ Fin n → ℝ) hdL).symm x)
    (hleft : ∀ i x, AStar i (A i x) = x)
    (B : ∀ i : Fin L, (Fin (dSub i.succ) → ℝ) →ₗ[ℝ] (Fin (d i.succ) → ℝ))
    (hB_inter : ∀ (i : Fin L), i.val + 1 < L → ∀ y,
      A i.succ (NeuralNetwork.multidimAct σ y) = NeuralNetwork.multidimAct σ (B i y))
    (hB_last : ∀ (i : Fin L), ¬ (i.val + 1 < L) → B i = A i.succ) :
    Submodel (mlpModel hL d σ) where
  sub := mlpModel hL dSub σ; alpha i x := A i x; alphaStar i x := AStar i x
  beta i LTilde := ⟨LinearMap.toMatrix' (B i) * LTilde.weight *
    LinearMap.toMatrix' (AStar i.castSucc), (B i) LTilde.bias⟩
  hV0 := congrArg (fun n ↦ Fin n → ℝ) hd0; hVL := congrArg (fun n ↦ Fin n → ℝ) hdL
  alpha_zero := hA0; alphaStar_zero := hAStar0; alpha_last := hAL; alphaStar_last := hAStarL
  left_inv := hleft
  comm i := fun (x : Fin (d i.castSucc) → ℝ)
      (LTilde : AffineLayer (dSub i.castSucc) (dSub i.succ)) ↦ by
    have heval : (AffineLayer.mk (LinearMap.toMatrix' (B i) * LTilde.weight *
        LinearMap.toMatrix' (AStar i.castSucc)) ((B i) LTilde.bias)).eval x =
        (B i) (LTilde.eval (AStar i.castSucc x)) := by
      rw [AffineLayer.eval_def, AffineLayer.eval_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, map_add]
    by_cases hi : i.val + 1 < L
    · rw [mlpModel_layer_of_lt hL d σ hi, mlpModel_layer_of_lt hL dSub σ hi, heval, hB_inter i hi]
    · rw [mlpModel_layer_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi,
        mlpModel_layer_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi, heval, hB_last i hi]

section RectIntertwiner
variable {L : ℕ} (hL : 1 ≤ L) {d dSub : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
  (hd0 : dSub 0 = d 0) (hdL : dSub (Fin.last L) = d (Fin.last L))
  (A : ∀ i : Fin (L + 1), (Fin (dSub i) → ℝ) →ₗ[ℝ] (Fin (d i) → ℝ))
  (AStar : ∀ i : Fin (L + 1), (Fin (d i) → ℝ) →ₗ[ℝ] (Fin (dSub i) → ℝ))
  (hA0 : ∀ x, A 0 x = cast (congrArg (fun n ↦ Fin n → ℝ) hd0) x)
  (hAStar0 : ∀ x, AStar 0 x = cast (congrArg (fun n ↦ Fin n → ℝ) hd0).symm x)
  (hAL : ∀ x, A (Fin.last L) x = cast (congrArg (fun n ↦ Fin n → ℝ) hdL) x)
  (hAStarL : ∀ x, AStar (Fin.last L) x = cast (congrArg (fun n ↦ Fin n → ℝ) hdL).symm x)
  (hleft : ∀ i x, AStar i (A i x) = x)
  (B : ∀ i : Fin L, (Fin (dSub i.succ) → ℝ) →ₗ[ℝ] (Fin (d i.succ) → ℝ))
  (hB_inter : ∀ (i : Fin L), i.val + 1 < L → ∀ y,
    A i.succ (NeuralNetwork.multidimAct σ y) = NeuralNetwork.multidimAct σ (B i y))
  (hB_last : ∀ (i : Fin L), ¬ (i.val + 1 < L) → B i = A i.succ)

/-- The underlying deep model of `mlpSubmodelOfRectangularIntertwiner` is `mlpModel hL dSub σ`. -/
@[simp] theorem mlpSubmodelOfRectangularIntertwiner_sub :
    (mlpSubmodelOfRectangularIntertwiner hL hd0 hdL A AStar hA0 hAStar0 hAL hAStarL hleft B
      hB_inter hB_last).sub = mlpModel hL dSub σ := by rfl

/-- Parameter map formula of `mlpSubmodelOfRectangularIntertwiner`. -/
@[simp] theorem mlpSubmodelOfRectangularIntertwiner_beta (i : Fin L)
    (LTilde : NeuralNetwork.AffineLayer (dSub i.castSucc) (dSub i.succ)) :
    (mlpSubmodelOfRectangularIntertwiner hL hd0 hdL A AStar hA0 hAStar0 hAL hAStarL hleft B
        hB_inter hB_last).beta i (cast (congrArg (fun M ↦ M.Theta i)
          (mlpSubmodelOfRectangularIntertwiner_sub hL hd0 hdL A AStar hA0 hAStar0 hAL hAStarL
            hleft B hB_inter hB_last).symm) LTilde) =
      ⟨LinearMap.toMatrix' (B i) * LTilde.weight * LinearMap.toMatrix' (AStar i.castSucc),
        (B i) LTilde.bias⟩ := by rfl
end RectIntertwiner

/-- Every hidden-layer embedding `A i.succ` (`i + 1 < L`) in
`mlpSubmodelOfRectangularIntertwiner` is a `NeuralNetwork.IsRectangularIntertwiner`. -/
theorem mlpSubmodelOfRectangularIntertwiner_isRectangular {L : ℕ} {d dSub : Fin (L + 1) → ℕ}
    {σ : ℝ → ℝ} (A : ∀ i : Fin (L + 1), (Fin (dSub i) → ℝ) →ₗ[ℝ] (Fin (d i) → ℝ))
    (B : ∀ i : Fin L, (Fin (dSub i.succ) → ℝ) →ₗ[ℝ] (Fin (d i.succ) → ℝ))
    (hB_inter : ∀ (i : Fin L), i.val + 1 < L → ∀ y : Fin (dSub i.succ) → ℝ,
      A i.succ (NeuralNetwork.multidimAct σ y) = NeuralNetwork.multidimAct σ (B i y))
    {i : Fin L} (hi : i.val + 1 < L) :
    NeuralNetwork.IsRectangularIntertwiner ℝ (NeuralNetwork.multidimAct σ (d := dSub i.succ))
      (NeuralNetwork.multidimAct σ (d := d i.succ)) (A i.succ) :=
  (isRectangularIntertwiner_iff ℝ (multidimAct σ (d := dSub i.succ))
    (multidimAct σ (d := d i.succ)) (A i.succ)).mpr ⟨B i, funext (hB_inter i hi)⟩
private def castLinearMap {m n : ℕ} (h : m = n) : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  { toFun := cast (congrArg (fun k ↦ Fin k → ℝ) h)
    map_add' := fun _ _ ↦ by subst h; rfl, map_smul' := fun _ _ ↦ by subst h; rfl }
private lemma fin_last_ne_zero {L : ℕ} (hL : 1 ≤ L) : (Fin.last L : Fin (L + 1)) ≠ 0 :=
  fun h ↦ by have := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at this; omega
private noncomputable def layerWiseLinearMap {L : ℕ} {a b : Fin (L + 1) → ℕ}
    (h0 : a 0 = b 0) (hL : a (Fin.last L) = b (Fin.last L))
    (mid : ∀ i, (0 < i.val ∧ i.val < L) → (Fin (a i) → ℝ) →ₗ[ℝ] (Fin (b i) → ℝ))
    (i : Fin (L + 1)) : (Fin (a i) → ℝ) →ₗ[ℝ] (Fin (b i) → ℝ) :=
  if hi : 0 < i.val ∧ i.val < L then mid i hi
  else if h0i : i = 0 then castLinearMap (by subst h0i; exact h0)
  else castLinearMap (by rw [fin_eq_last_of_not_mid hi h0i]; exact hL)
private lemma layerWiseLinearMap_mid {L : ℕ} {a b : Fin (L + 1) → ℕ} {h0 : a 0 = b 0}
    {hL : a (Fin.last L) = b (Fin.last L)}
    {mid : ∀ i, (0 < i.val ∧ i.val < L) → (Fin (a i) → ℝ) →ₗ[ℝ] (Fin (b i) → ℝ)}
    {i : Fin (L + 1)} (hi : 0 < i.val ∧ i.val < L) :
    layerWiseLinearMap h0 hL mid i = mid i hi := by simp [layerWiseLinearMap, hi]
private lemma layerWiseLinearMap_left_inv {L : ℕ} (hL1 : 1 ≤ L) {a b : Fin (L + 1) → ℕ}
    (h0 : a 0 = b 0) (hL : a (Fin.last L) = b (Fin.last L))
    (f : ∀ i, (0 < i.val ∧ i.val < L) → (Fin (a i) → ℝ) →ₗ[ℝ] (Fin (b i) → ℝ))
    (fStar : ∀ i, (0 < i.val ∧ i.val < L) → (Fin (b i) → ℝ) →ₗ[ℝ] (Fin (a i) → ℝ))
    (hmid : ∀ i hi x, fStar i hi (f i hi x) = x) (i : Fin (L + 1)) (x : Fin (a i) → ℝ) :
    layerWiseLinearMap h0.symm hL.symm fStar i (layerWiseLinearMap h0 hL f i x) = x := by
  by_cases hi : 0 < i.val ∧ i.val < L
  · rw [layerWiseLinearMap_mid hi, layerWiseLinearMap_mid hi, hmid]
  · by_cases h0i : i = 0
    · subst h0i; simp [layerWiseLinearMap, castLinearMap]
    · obtain rfl := fin_eq_last_of_not_mid hi h0i
      simp [layerWiseLinearMap, fin_last_ne_zero hL1, castLinearMap]
private def rowMonomialMap {m n : ℕ} (rowMap : Fin n → Option (Fin m)) (s : Fin n → ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun y r := match rowMap r with | none => 0 | some j => s r * y j
  map_add' _ _ := by ext r; cases hrm : rowMap r <;> simp [hrm, mul_add]
  map_smul' _ _ := by ext r; cases hrm : rowMap r <;> simp [hrm, mul_left_comm]
private noncomputable def rowMonomialStar {m n : ℕ} (s : Fin n → ℝ) (sec : Fin m → Fin n) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x j := (s (sec j))⁻¹ * x (sec j)
  map_add' _ _ := by ext j; simp [mul_add]
  map_smul' _ _ := by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
section RowMonomialMaps
variable {L : ℕ} {d dSub : Fin (L + 1) → ℕ}
  (hd0 : dSub 0 = d 0) (hdL : dSub (Fin.last L) = d (Fin.last L))
  (rowMap : ∀ i : Fin (L + 1), (0 < i.val ∧ i.val < L) → Fin (d i) → Option (Fin (dSub i)))
  (scale preScale : ∀ i : Fin (L + 1), (0 < i.val ∧ i.val < L) → Fin (d i) → ℝ)
  (sec : ∀ i : Fin (L + 1), (0 < i.val ∧ i.val < L) → Fin (dSub i) → Fin (d i))
private noncomputable def rowMonomialA :=
  layerWiseLinearMap hd0 hdL fun i hi ↦ rowMonomialMap (rowMap i hi) (scale i hi)
private noncomputable def rowMonomialAStar :=
  layerWiseLinearMap hd0.symm hdL.symm fun i hi ↦ rowMonomialStar (scale i hi) (sec i hi)
private noncomputable def rowMonomialB (i : Fin L) := if hi : i.val + 1 < L then
  rowMonomialMap (rowMap i.succ ⟨Nat.succ_pos _, hi⟩) (preScale i.succ ⟨Nat.succ_pos _, hi⟩)
  else rowMonomialA hd0 hdL rowMap scale i.succ
private lemma rowMonomialB_mid {i : Fin L} (hi : i.val + 1 < L) :
    rowMonomialB hd0 hdL rowMap scale preScale i = rowMonomialMap
      (rowMap i.succ ⟨Nat.succ_pos _, hi⟩) (preScale i.succ ⟨Nat.succ_pos _, hi⟩) := by
  simp only [rowMonomialB, hi, ↓reduceDIte]
end RowMonomialMaps

/-- Construct an MLP submodel from row-monomial matrices on hidden layers (`rowMap` selecting
at most one column `some j` per row `r`, with output scaling `scale`, pre-activation scaling
`preScale`, and section `sec` picking one representative row per submodel neuron). -/
noncomputable def mlpSubmodelOfRowMonomial {L : ℕ} (hL : 1 ≤ L) {d dSub : Fin (L + 1) → ℕ}
    {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (hd0 : dSub 0 = d 0) (hdL : dSub (Fin.last L) = d (Fin.last L))
    (rowMap : ∀ i : Fin (L + 1), (0 < i.val ∧ i.val < L) → Fin (d i) → Option (Fin (dSub i)))
    (scale preScale : ∀ i : Fin (L + 1), (0 < i.val ∧ i.val < L) → Fin (d i) → ℝ)
    (sec : ∀ i : Fin (L + 1), (0 < i.val ∧ i.val < L) → Fin (dSub i) → Fin (d i))
    (hrow_sec : ∀ i hi j, rowMap i hi (sec i hi j) = some j)
    (hscale_nz : ∀ i hi j, scale i hi (sec i hi j) ≠ 0)
    (hinter : ∀ i hi r j t, rowMap i hi r = some j →
      scale i hi r * σ t = σ (preScale i hi r * t)) : Submodel (mlpModel hL d σ) :=
  mlpSubmodelOfRectangularIntertwiner hL hd0 hdL
    (rowMonomialA hd0 hdL rowMap scale) (rowMonomialAStar hd0 hdL scale sec)
    (fun _ ↦ by simp [rowMonomialA, layerWiseLinearMap, castLinearMap])
    (fun _ ↦ by simp [rowMonomialAStar, layerWiseLinearMap, castLinearMap])
    (fun _ ↦ by simp [rowMonomialA, layerWiseLinearMap, fin_last_ne_zero hL, castLinearMap])
    (fun _ ↦ by simp [rowMonomialAStar, layerWiseLinearMap, fin_last_ne_zero hL, castLinearMap])
    (layerWiseLinearMap_left_inv hL hd0 hdL _ _ fun i hi x ↦ by
      ext j; dsimp only [rowMonomialStar, rowMonomialMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hrow_sec i hi j]; exact inv_mul_cancel_left₀ (hscale_nz i hi j) _)
    (rowMonomialB hd0 hdL rowMap scale preScale)
    (fun i hi y ↦ by
      have hi' : 0 < i.succ.val ∧ i.succ.val < L := ⟨Nat.succ_pos _, hi⟩
      rw [rowMonomialA, layerWiseLinearMap_mid hi', rowMonomialB_mid _ _ _ _ _ hi]
      ext r; dsimp only [rowMonomialMap, LinearMap.coe_mk, AddHom.coe_mk]; rw [multidimAct_apply]
      cases hrm : rowMap i.succ hi' r with
      | none => exact hσ0.symm | some j => exact hinter i.succ hi' r j (y j) hrm)
    (fun i hnot ↦ by simp [rowMonomialB, hnot])

section RowMonomial
variable {L : ℕ} (hL : 1 ≤ L) {d dSub : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
  (hσ0 : σ 0 = 0) (hd0 : dSub 0 = d 0) (hdL : dSub (Fin.last L) = d (Fin.last L))
  (rowMap : ∀ i : Fin (L + 1), (0 < i.val ∧ i.val < L) → Fin (d i) → Option (Fin (dSub i)))
  (scale preScale : ∀ i : Fin (L + 1), (0 < i.val ∧ i.val < L) → Fin (d i) → ℝ)
  (sec : ∀ i : Fin (L + 1), (0 < i.val ∧ i.val < L) → Fin (dSub i) → Fin (d i))
  (hrow_sec : ∀ i hi j, rowMap i hi (sec i hi j) = some j)
  (hscale_nz : ∀ i hi j, scale i hi (sec i hi j) ≠ 0)
  (hinter : ∀ i hi r j t, rowMap i hi r = some j →
    scale i hi r * σ t = σ (preScale i hi r * t))

/-- The underlying deep model of `mlpSubmodelOfRowMonomial` is `mlpModel hL dSub σ`. -/
@[simp] theorem mlpSubmodelOfRowMonomial_sub :
    (mlpSubmodelOfRowMonomial hL hσ0 hd0 hdL rowMap scale preScale sec hrow_sec
      hscale_nz hinter).sub = mlpModel hL dSub σ := by rfl

/-- Any inactive hidden neuron (`rowMap ... r = none`) produces a zero row in `W_i` and zero
bias `b_i r = 0`. -/
theorem mlpSubmodelOfRowMonomial_inactive_row {i : Fin L} (hi : i.val + 1 < L)
    {r : Fin (d i.succ)} (hr : rowMap i.succ ⟨Nat.succ_pos _, hi⟩ r = none)
    (LTilde : (mlpSubmodelOfRowMonomial hL hσ0 hd0 hdL rowMap scale preScale sec hrow_sec
      hscale_nz hinter).sub.Theta i) :
    let S := mlpSubmodelOfRowMonomial hL hσ0 hd0 hdL rowMap scale preScale sec hrow_sec
      hscale_nz hinter
    (∀ c : Fin (d i.castSucc), (S.beta i LTilde).weight r c = 0) ∧
      (S.beta i LTilde).bias r = 0 := by
  intro S; let LT' : AffineLayer (dSub i.castSucc) (dSub i.succ) := LTilde
  change (∀ c, (S.beta i LT').weight r c = 0) ∧ (S.beta i LT').bias r = 0
  dsimp only [S, mlpSubmodelOfRowMonomial, mlpSubmodelOfRectangularIntertwiner]
  have hB y : rowMonomialB hd0 hdL rowMap scale preScale i y r = 0 := by
    rw [rowMonomialB_mid _ _ _ _ _ hi]
    dsimp only [rowMonomialMap, LinearMap.coe_mk, AddHom.coe_mk]; rw [hr]
  refine ⟨fun c ↦ ?_, hB LT'.bias⟩; rw [Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [LinearMap.toMatrix'_apply, hB _, zero_mul]

/-- Any non-selected hidden neuron (`r ∉ Set.range (sec ...)`) produces a zero column `r` in
the outgoing weight matrix `W_{i+1}`. -/
theorem mlpSubmodelOfRowMonomial_inactive_col {i : Fin L} (hi0 : 0 < i.val)
    {r : Fin (d i.castSucc)} (hr : r ∉ Set.range (sec i.castSucc ⟨hi0, i.isLt⟩))
    (LTilde : (mlpSubmodelOfRowMonomial hL hσ0 hd0 hdL rowMap scale preScale sec hrow_sec
      hscale_nz hinter).sub.Theta i) :
    let S := mlpSubmodelOfRowMonomial hL hσ0 hd0 hdL rowMap scale preScale sec hrow_sec
      hscale_nz hinter
    ∀ row : Fin (d i.succ), (S.beta i LTilde).weight row r = 0 := by
  intro S row; let LT' : AffineLayer (dSub i.castSucc) (dSub i.succ) := LTilde
  change (S.beta i LT').weight row r = 0
  dsimp only [S, mlpSubmodelOfRowMonomial, mlpSubmodelOfRectangularIntertwiner]
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [LinearMap.toMatrix'_apply, rowMonomialAStar, layerWiseLinearMap_mid ⟨hi0, i.isLt⟩]
  dsimp only [rowMonomialStar, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Pi.single_eq_of_ne (fun h ↦ hr ⟨k, h⟩), mul_zero, mul_zero]

/-- Any two redundant hidden neurons (`rowMap ... r₁ = some j` and `rowMap ... r₂ = some j`)
produce proportional rows in `W_i` and proportional biases `b_i`. -/
theorem mlpSubmodelOfRowMonomial_redundant_rows {i : Fin L} (hi : i.val + 1 < L)
    {r₁ r₂ : Fin (d i.succ)} {j : Fin (dSub i.succ)}
    (hr₁ : rowMap i.succ ⟨Nat.succ_pos _, hi⟩ r₁ = some j)
    (hr₂ : rowMap i.succ ⟨Nat.succ_pos _, hi⟩ r₂ = some j)
    (LTilde : (mlpSubmodelOfRowMonomial hL hσ0 hd0 hdL rowMap scale preScale sec hrow_sec
      hscale_nz hinter).sub.Theta i) :
    let S := mlpSubmodelOfRowMonomial hL hσ0 hd0 hdL rowMap scale preScale sec hrow_sec
      hscale_nz hinter
    let ps := preScale i.succ ⟨Nat.succ_pos _, hi⟩
    (ps r₂ • (S.beta i LTilde).weight r₁ = ps r₁ • (S.beta i LTilde).weight r₂) ∧
      ps r₂ * (S.beta i LTilde).bias r₁ = ps r₁ * (S.beta i LTilde).bias r₂ := by
  intro S ps; let LT' : AffineLayer (dSub i.castSucc) (dSub i.succ) := LTilde
  change (ps r₂ • (S.beta i LT').weight r₁ = ps r₁ • (S.beta i LT').weight r₂) ∧
    ps r₂ * (S.beta i LT').bias r₁ = ps r₁ * (S.beta i LT').bias r₂
  dsimp only [S, mlpSubmodelOfRowMonomial, mlpSubmodelOfRectangularIntertwiner]
  have hB r (hr : rowMap i.succ ⟨Nat.succ_pos _, hi⟩ r = some j) y :
      rowMonomialB hd0 hdL rowMap scale preScale i y r = ps r * y j := by
    rw [rowMonomialB_mid _ _ _ _ _ hi]
    dsimp only [rowMonomialMap, LinearMap.coe_mk, AddHom.coe_mk]; rw [hr]
  have hrowB r (hr : rowMap i.succ ⟨Nat.succ_pos _, hi⟩ r = some j)
      (M : Matrix (Fin (dSub i.succ)) (Fin (d i.castSucc)) ℝ) c :
      (LinearMap.toMatrix' (rowMonomialB hd0 hdL rowMap scale preScale i) * M) r c =
        ps r * M j c := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hkj ↦ by
      rw [LinearMap.toMatrix'_apply, hB r hr, Pi.single_eq_of_ne hkj.symm, mul_zero, zero_mul]]
    rw [LinearMap.toMatrix'_apply, hB r hr, Pi.single_eq_same, mul_one]
  refine ⟨funext fun c ↦ ?_, by rw [hB r₁ hr₁, hB r₂ hr₂]; ring⟩
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_assoc]; rw [hrowB r₁ hr₁, hrowB r₂ hr₂]; ring
end RowMonomial
section CoordExtend
variable {m n : ℕ} (e : Fin m ↪ Fin n)
private def coordAlpha : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun y r := ∑ j : Fin m, if e j = r then y j else 0
  map_add' _ _ := funext fun _ ↦ by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib, apply_ite₂, add_zero]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_ite, mul_zero]
private lemma coordAlpha_apply_emb (y : Fin m → ℝ) (j₀ : Fin m) :
    coordAlpha e y (e j₀) = y j₀ :=
  (Finset.sum_eq_single j₀ (fun _ _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (e.injective h) hj)
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
private lemma coordAlpha_apply_not_mem (y : Fin m → ℝ) {r : Fin n} (hr : r ∉ Set.range e) :
    coordAlpha e y r = 0 := show (∑ j : Fin m, if e j = r then y j else 0) = 0 from
  Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h fun h' ↦ hr ⟨j, h'⟩
private def coordAlphaStar : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  { toFun := fun x j ↦ x (e j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private lemma coordAlphaStar_coordAlpha (y : Fin m → ℝ) :
    coordAlphaStar e (coordAlpha e y) = y := funext fun j ↦ coordAlpha_apply_emb e y j
private def coordExtendLinearMap (ATilde : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (coordAlpha e).comp ((ATilde - LinearMap.id).comp (coordAlphaStar e)) + LinearMap.id
private lemma coordExtendLinearMap_apply_emb (ATilde : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (x : Fin n → ℝ) (j₀ : Fin m) :
    coordExtendLinearMap e ATilde x (e j₀) = ATilde (coordAlphaStar e x) j₀ := by
  simp only [coordExtendLinearMap, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, Pi.add_apply, Pi.sub_apply, coordAlpha_apply_emb, coordAlphaStar,
    LinearMap.coe_mk, AddHom.coe_mk, sub_add_cancel]
private lemma coordExtendLinearMap_apply_not_mem (ATilde : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (x : Fin n → ℝ) {r : Fin n} (hr : r ∉ Set.range e) :
    coordExtendLinearMap e ATilde x r = x r := by
  simp [coordExtendLinearMap, coordAlpha_apply_not_mem e _ hr]
private lemma coordExtendLinearMap_id : coordExtendLinearMap e LinearMap.id = LinearMap.id := by
  simp only [coordExtendLinearMap, sub_self, LinearMap.comp_zero, LinearMap.zero_comp, zero_add]
private lemma coordExtendLinearMap_comp (A B : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    (coordExtendLinearMap e A).comp (coordExtendLinearMap e B) =
      coordExtendLinearMap e (A.comp B) := LinearMap.ext fun x ↦ funext fun r ↦ by
  by_cases hr : r ∈ Set.range e
  · obtain ⟨_, rfl⟩ := hr
    have hs := funext fun j ↦ coordExtendLinearMap_apply_emb e B x j
    simp only [LinearMap.comp_apply, coordExtendLinearMap_apply_emb]; exact congrArg (A · _) hs
  · simp only [LinearMap.comp_apply, coordExtendLinearMap_apply_not_mem _ _ _ hr]
private def coordExtendEquiv (ATilde : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofLinearMap
  (coordExtendLinearMap e ATilde.toLinearMap) (coordExtendLinearMap e ATilde.symm.toLinearMap)
  (by rw [coordExtendLinearMap_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
    LinearEquiv.refl_toLinearMap, coordExtendLinearMap_id])
  (by rw [coordExtendLinearMap_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
    LinearEquiv.refl_toLinearMap, coordExtendLinearMap_id])
private lemma coordExtendEquiv_injective : Function.Injective (coordExtendEquiv e) :=
  fun _ _ h ↦ LinearEquiv.ext fun y ↦ funext fun j ↦ by
    have hy := congrFun (congrArg (fun f ↦ f (coordAlpha e y)) h) (e j)
    change coordExtendLinearMap e _ _ _ = coordExtendLinearMap e _ _ _ at hy
    rwa [coordExtendLinearMap_apply_emb, coordExtendLinearMap_apply_emb,
      coordAlphaStar_coordAlpha] at hy
private lemma coordExtendEquiv_mem_intertwiner (σ : ℝ → ℝ)
    {ATilde : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)}
    (hATilde : ATilde ∈ intertwinerSubgroup ℝ (multidimAct σ (d := m))) :
    coordExtendEquiv e ATilde ∈ intertwinerSubgroup ℝ (multidimAct σ (d := n)) := by
  obtain ⟨BTilde, hBTilde⟩ := (mem_intertwinerSubgroup_iff ℝ).mp hATilde
  refine (mem_intertwinerSubgroup_iff ℝ).mpr ⟨coordExtendEquiv e BTilde, funext fun x ↦ ?_⟩
  funext r; simp only [Function.comp_apply, multidimAct_apply]; by_cases hr : r ∈ Set.range e
  · obtain ⟨j₀, rfl⟩ := hr; erw [coordExtendLinearMap_apply_emb, coordExtendLinearMap_apply_emb]
    have hf := congrFun (congrFun hBTilde (coordAlphaStar e x)) j₀
    simp only [Function.comp_apply, multidimAct_apply] at hf; erw [hf]; rfl
  · erw [coordExtendLinearMap_apply_not_mem _ _ _ hr,
      coordExtendLinearMap_apply_not_mem _ _ _ hr]; rfl
end CoordExtend
private lemma mlpLatent_K_subsingleton {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ)
    {i : Fin (L + 1)} (hi : ¬ (0 < i.val ∧ i.val < L)) :
    Subsingleton ((mlpLatentSymmetry hL d σ).K i) := by
  change Subsingleton ↥(mlpSymmSubgroup L d σ i)
  rw [mlpSymmSubgroup, ite_eq_right_iff.mpr fun h ↦ absurd h hi]; infer_instance
section CoordInjMaps
variable {L : ℕ} (hL : 1 ≤ L) {d dSub : Fin (L + 1) → ℕ} {σ : ℝ → ℝ}
  (hd0 : dSub 0 = d 0) (hdL : dSub (Fin.last L) = d (Fin.last L))
  (emb : ∀ i : Fin (L + 1), (0 < i.val ∧ i.val < L) → Fin (dSub i) ↪ Fin (d i))
private noncomputable def coordInjA := layerWiseLinearMap hd0 hdL fun i hi ↦ coordAlpha (emb i hi)
private noncomputable def coordInjAStar :=
  layerWiseLinearMap hd0.symm hdL.symm fun i hi ↦ coordAlphaStar (emb i hi)
private noncomputable def coordInjGamma (i : Fin (L + 1)) :
    (mlpLatentSymmetry hL dSub σ).K i →* (mlpLatentSymmetry hL d σ).K i :=
  if hi : 0 < i.val ∧ i.val < L then
    { toFun := fun k ↦ ⟨coordExtendEquiv (emb i hi) k.1,
        (mlpSymmSubgroup_mid d σ hi.1 hi.2).symm ▸ coordExtendEquiv_mem_intertwiner
          (emb i hi) σ (mlpSymmSubgroup_mid dSub σ hi.1 hi.2 ▸ k.2)⟩
      map_one' := Subtype.ext (LinearEquiv.toLinearMap_injective (coordExtendLinearMap_id _))
      map_mul' := fun k₁ k₂ ↦ Subtype.ext (LinearEquiv.toLinearMap_injective
        (coordExtendLinearMap_comp (emb i hi) k₁.1.toLinearMap k₂.1.toLinearMap).symm) }
  else 1
end CoordInjMaps

/-- Construct a full `SymmSubmodel (mlpLatentSymmetry hL d σ)` from hidden-layer coordinate
injections `emb i : Fin (dSub i) ↪ Fin (d i)` (`σ 0 = 0`), extending submodel symmetries by the
identity on inactive coordinates. -/
noncomputable def mlpSymmSubmodelOfCoordInjection {L : ℕ} (hL : 1 ≤ L) {d dSub : Fin (L + 1) → ℕ}
    {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (hd0 : dSub 0 = d 0) (hdL : dSub (Fin.last L) = d (Fin.last L))
    (emb : ∀ i : Fin (L + 1), (0 < i.val ∧ i.val < L) → Fin (dSub i) ↪ Fin (d i)) :
    SymmSubmodel (mlpLatentSymmetry hL d σ) where
  toSubmodel := mlpSubmodelOfRectangularIntertwiner hL hd0 hdL
    (coordInjA hd0 hdL emb) (coordInjAStar hd0 hdL emb)
    (fun _ ↦ by simp [coordInjA, layerWiseLinearMap, castLinearMap])
    (fun _ ↦ by simp [coordInjAStar, layerWiseLinearMap, castLinearMap])
    (fun _ ↦ by simp [coordInjA, layerWiseLinearMap, fin_last_ne_zero hL, castLinearMap])
    (fun _ ↦ by simp [coordInjAStar, layerWiseLinearMap, fin_last_ne_zero hL, castLinearMap])
    (layerWiseLinearMap_left_inv hL hd0 hdL _ _ fun _ _ x ↦ coordAlphaStar_coordAlpha _ x)
    (fun k ↦ coordInjA hd0 hdL emb k.succ)
    (fun k hk y ↦ by
      have hk' : 0 < k.succ.val ∧ k.succ.val < L := ⟨Nat.succ_pos _, hk⟩
      rw [coordInjA, layerWiseLinearMap_mid hk']; ext r; rw [multidimAct_apply]
      by_cases hr : r ∈ Set.range (emb k.succ hk')
      · obtain ⟨j₀, rfl⟩ := hr; rw [coordAlpha_apply_emb, multidimAct_apply, coordAlpha_apply_emb]
      · rw [coordAlpha_apply_not_mem _ _ hr, coordAlpha_apply_not_mem _ _ hr, hσ0])
    (fun _ _ ↦ rfl)
  subSymm := mlpLatentSymmetry hL dSub σ; gamma := coordInjGamma hL emb
  gamma_injective i := by
    by_cases hi : 0 < i.val ∧ i.val < L
    · intro k₁ k₂ h; have h1 := congrArg Subtype.val h
      simp only [coordInjGamma, hi, and_self, ↓reduceDIte] at h1
      exact Subtype.ext (coordExtendEquiv_injective (emb i hi) h1)
    · have := mlpLatent_K_subsingleton hL dSub σ hi; exact Function.injective_of_subsingleton _
  alpha_smul i := fun (k : ↥(mlpSymmSubgroup L dSub σ i)) (x : Fin (dSub i) → ℝ) ↦ by
    by_cases hi : 0 < i.val ∧ i.val < L
    · erw [actSmul_mlpLatentSymmetry, actSmul_mlpLatentSymmetry]
      change coordInjA hd0 hdL emb i (k.1 x) =
        (coordInjGamma hL emb i k).1 (coordInjA hd0 hdL emb i x)
      dsimp only [coordInjA]; rw [layerWiseLinearMap_mid hi]
      simp only [coordInjGamma, hi, and_self, ↓reduceDIte]
      funext r; by_cases hr : r ∈ Set.range (emb i hi)
      · obtain ⟨j₀, rfl⟩ := hr
        erw [coordAlpha_apply_emb, coordExtendLinearMap_apply_emb, coordAlphaStar_coordAlpha]; rfl
      · erw [coordAlpha_apply_not_mem _ _ hr, coordExtendLinearMap_apply_not_mem _ _ _ hr,
          coordAlpha_apply_not_mem _ _ hr]
    · erw [@Subsingleton.elim ((mlpLatentSymmetry hL dSub σ).K i)
        (mlpLatent_K_subsingleton hL dSub σ hi) k 1, map_one, actSmul_one, actSmul_one]
  alphaStar_smul i := fun (k : ↥(mlpSymmSubgroup L dSub σ i)) (x : Fin (d i) → ℝ) ↦ by
    by_cases hi : 0 < i.val ∧ i.val < L
    · erw [actSmul_mlpLatentSymmetry, actSmul_mlpLatentSymmetry]
      change k.1 (coordInjAStar hd0 hdL emb i x) =
        coordInjAStar hd0 hdL emb i ((coordInjGamma hL emb i k).1 x)
      dsimp only [coordInjAStar]; rw [layerWiseLinearMap_mid hi]
      simp only [coordInjGamma, hi, and_self, ↓reduceDIte]
      funext j; erw [(coordExtendLinearMap_apply_emb (emb i hi) k.1.toLinearMap x j).symm]; rfl
    · erw [@Subsingleton.elim ((mlpLatentSymmetry hL dSub σ).K i)
        (mlpLatent_K_subsingleton hL dSub σ hi) k 1, map_one, actSmul_one, actSmul_one]

section CoordInjection
variable {L : ℕ} (hL : 1 ≤ L) {d dSub : Fin (L + 1) → ℕ} {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
  (hd0 : dSub 0 = d 0) (hdL : dSub (Fin.last L) = d (Fin.last L))
  (emb : ∀ i : Fin (L + 1), (0 < i.val ∧ i.val < L) → Fin (dSub i) ↪ Fin (d i))

/-- The underlying deep model of `mlpSymmSubmodelOfCoordInjection` is `mlpModel hL dSub σ`. -/
@[simp] theorem mlpSymmSubmodelOfCoordInjection_sub :
    (mlpSymmSubmodelOfCoordInjection hL hσ0 hd0 hdL emb).toSubmodel.sub =
      mlpModel hL dSub σ := by rfl

/-- The submodel latent symmetry of `mlpSymmSubmodelOfCoordInjection` equals
`mlpLatentSymmetry hL dSub σ` (heterogeneously along `mlpSymmSubmodelOfCoordInjection_sub`). -/
theorem mlpSymmSubmodelOfCoordInjection_subSymm :
    HEq (mlpSymmSubmodelOfCoordInjection hL hσ0 hd0 hdL emb).subSymm
      (mlpLatentSymmetry hL dSub σ) := by rfl
end CoordInjection
end MLPSubmodels

/-! ### Linear Equivariance, Adjunction, and Conjecture 5.1 -/
section MLPEquivarianceAndConjecture
open NeuralNetwork

/-- Convert a linear `ℝ`-representation `ρ` of `G` on `V` into a `MulAction G V`. -/
@[instance_reducible] def repToMulAction {G V : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    (ρ : Representation ℝ G V) : MulAction G V where
  smul g x := ρ g x
  one_smul x := by change ρ 1 x = x; simp
  mul_smul g h x := by change ρ (g * h) x = ρ g (ρ h x); simp [mul_apply_eq_comp]

/-- Application of `repToMulAction ρ` evaluates `ρ g`. -/
@[simp] theorem actSmul_repToMulAction {G V : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    (ρ : Representation ℝ G V) (g : G) (x : V) :
    actSmul (repToMulAction ρ) g x = ρ g x := by rw [actSmul_def]; rfl

/-- Left `G`-action on first-layer parameters `AffineLayer n m` induced by input representation
`ρIn`: `g • (W, b) = (W * ρIn(g⁻¹), b)`. -/
@[instance_reducible] noncomputable def mlpFirstLayerAction {G : Type*} [Group G] {n m : ℕ}
    (ρIn : Representation ℝ G (Fin n → ℝ)) : MulAction G (NeuralNetwork.AffineLayer n m) where
  smul g A := ⟨A.weight * LinearMap.toMatrix' (ρIn g⁻¹), A.bias⟩
  one_smul A := AffineLayer.ext (by
    change A.weight * LinearMap.toMatrix' (ρIn 1⁻¹) = A.weight
    rw [inv_one, map_one]; erw [LinearMap.toMatrix'_id, Matrix.mul_one]) rfl
  mul_smul g h A := AffineLayer.ext (by
    change A.weight * LinearMap.toMatrix' (ρIn (g * h)⁻¹) =
      (A.weight * LinearMap.toMatrix' (ρIn h⁻¹)) * LinearMap.toMatrix' (ρIn g⁻¹)
    rw [mul_inv_rev, map_mul, Module.End.mul_eq_comp, LinearMap.toMatrix'_comp, Matrix.mul_assoc])
    rfl

/-- Action of `mlpFirstLayerAction ρIn` on `(W, b)` yields `(W * ρIn(g⁻¹), b)`. -/
@[simp] theorem actSmul_mlpFirstLayerAction {G : Type*} [Group G] {n m : ℕ}
    (ρIn : Representation ℝ G (Fin n → ℝ)) (g : G) (A : NeuralNetwork.AffineLayer n m) :
    actSmul (mlpFirstLayerAction ρIn) g A =
      ⟨A.weight * LinearMap.toMatrix' (ρIn g⁻¹), A.bias⟩ := by rw [actSmul_def]; rfl

/-- Left `G`-action on final-layer parameters `AffineLayer m n` induced by output representation
`ρOut`: `g • (W, b) = (ρOut(g) * W, ρOut(g)(b))`. -/
@[instance_reducible] noncomputable def mlpLastLayerAction {G : Type*} [Group G] {m n : ℕ}
    (ρOut : Representation ℝ G (Fin n → ℝ)) : MulAction G (NeuralNetwork.AffineLayer m n) where
  smul g A := ⟨LinearMap.toMatrix' (ρOut g) * A.weight, ρOut g A.bias⟩
  one_smul A := AffineLayer.ext (by
    change LinearMap.toMatrix' (ρOut 1) * A.weight = A.weight
    rw [map_one]; erw [LinearMap.toMatrix'_id, Matrix.one_mul])
    (by change ρOut 1 A.bias = A.bias; rw [map_one]; rfl)
  mul_smul g h A := AffineLayer.ext (by
    change LinearMap.toMatrix' (ρOut (g * h)) * A.weight =
      LinearMap.toMatrix' (ρOut g) * (LinearMap.toMatrix' (ρOut h) * A.weight)
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.toMatrix'_comp, Matrix.mul_assoc])
    (by change ρOut (g * h) A.bias = ρOut g (ρOut h A.bias)
        rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply])

/-- Action of `mlpLastLayerAction ρOut` on `(W, b)` yields `(ρOut(g) * W, ρOut(g)(b))`. -/
@[simp] theorem actSmul_mlpLastLayerAction {G : Type*} [Group G] {m n : ℕ}
    (ρOut : Representation ℝ G (Fin n → ℝ)) (g : G) (A : NeuralNetwork.AffineLayer m n) :
    actSmul (mlpLastLayerAction ρOut) g A =
      ⟨LinearMap.toMatrix' (ρOut g) * A.weight, ρOut g A.bias⟩ := by rw [actSmul_def]; rfl

/-- Endpoint adjunction holds for any MLP when `G` acts linearly on the
input and output spaces via representations `ρIn` and `ρOut`. -/
theorem mlp_hasEndpointAdjunction {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ)
    {G : Type*} [Group G] (ρIn : Representation ℝ G (Fin (d 0) → ℝ))
    (ρOut : Representation ℝ G (Fin (d (Fin.last L)) → ℝ)) :
    HasEndpointAdjunction hL (mlpModel hL d σ) G
      (repToMulAction (V := Fin (d 0) → ℝ) ρIn)
      (repToMulAction (V := Fin (d (Fin.last L)) → ℝ) ρOut) := by
  have hlast (j : Fin (L + 1)) (hj : (lastLayerIdx hL).succ = j)
      (ρ : Representation ℝ G (Fin (d j) → ℝ)) : ∃ actLast : MulAction G
        (AffineLayer (d (lastLayerIdx hL).castSucc) (d (lastLayerIdx hL).succ)),
        ∀ g x θL, actSmul (repToMulAction ρ) g (cast (congrArg (fun k ↦ Fin (d k) → ℝ) hj)
            ((mlpModel hL d σ).layer (lastLayerIdx hL) x θL)) =
          cast (congrArg (fun k ↦ Fin (d k) → ℝ) hj)
            ((mlpModel hL d σ).layer (lastLayerIdx hL) x (actSmul actLast g θL)) := by
    subst hj; refine ⟨mlpLastLayerAction ρ, fun g (x : Fin _ → ℝ) (θL : AffineLayer _ _) ↦ ?_⟩
    change actSmul (repToMulAction ρ) g ((mlpModel hL d σ).layer (lastLayerIdx hL) x θL) =
      (mlpModel hL d σ).layer (lastLayerIdx hL) x (actSmul (mlpLastLayerAction ρ) g θL)
    erw [mlpModel_layer_last, mlpModel_layer_last, actSmul_repToMulAction,
      actSmul_mlpLastLayerAction, AffineLayer.eval_def, AffineLayer.eval_def]
    dsimp only; rw [map_add, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  refine (hasEndpointAdjunction_iff hL (mlpModel hL d σ) G _ _).mpr ⟨⟨mlpFirstLayerAction ρIn,
    fun g (x : Fin (d 0) → ℝ) (θ₁ : AffineLayer (d 0) (d (⟨0, hL⟩ : Fin L).succ)) ↦ ?_⟩,
    hlast _ (lastLayerIdx_succ hL) ρOut⟩
  have hev : θ₁.eval (actSmul (repToMulAction (V := Fin (d 0) → ℝ) ρIn) g x) =
      (actSmul (mlpFirstLayerAction ρIn) g⁻¹ θ₁).eval x := by
    rw [actSmul_repToMulAction, actSmul_mlpFirstLayerAction, inv_inv, AffineLayer.eval_def,
      AffineLayer.eval_def]; dsimp only; rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  dsimp only [mlpModel]; split_ifs <;> [exact congrArg (multidimAct σ) hev; exact hev]

/-- Predicate selecting symmetric submodels of `mlpLatentSymmetry hL d σ` that are either
`SymmSubmodel.refl` or whose underlying model is `mlpModel hL dSub σ` with matching endpoint
dimension casts. -/
def IsMLPSubmodel {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ)
    (S : SymmSubmodel (mlpLatentSymmetry hL d σ)) : Prop :=
  S = SymmSubmodel.refl (mlpLatentSymmetry hL d σ) ∨
  ∃ (dSub : Fin (L + 1) → ℕ) (hd0 : dSub 0 = d 0) (hdL : dSub (Fin.last L) = d (Fin.last L))
    (_ : S.toSubmodel.sub = mlpModel hL dSub σ),
    HEq S.toSubmodel.hV0 (congrArg (fun n ↦ Fin n → ℝ) hd0) ∧
    HEq S.toSubmodel.hVL (congrArg (fun n ↦ Fin n → ℝ) hdL)

/-- Characterizing lemma for `IsMLPSubmodel`. -/
theorem isMLPSubmodel_iff {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ)
    (S : SymmSubmodel (mlpLatentSymmetry hL d σ)) :
    IsMLPSubmodel hL d σ S ↔
      S = SymmSubmodel.refl (mlpLatentSymmetry hL d σ) ∨
      ∃ (dSub : Fin (L + 1) → ℕ) (hd0 : dSub 0 = d 0) (hdL : dSub (Fin.last L) = d (Fin.last L))
        (_ : S.toSubmodel.sub = mlpModel hL dSub σ),
        HEq S.toSubmodel.hV0 (congrArg (fun n ↦ Fin n → ℝ) hd0) ∧
        HEq S.toSubmodel.hVL (congrArg (fun n ↦ Fin n → ℝ) hdL) := Iff.rfl

/-- `SymmSubmodel.refl (mlpLatentSymmetry hL d σ)` satisfies `IsMLPSubmodel`. -/
theorem symmSubmodel_refl_isMLPSubmodel {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) (σ : ℝ → ℝ) :
    IsMLPSubmodel hL d σ (SymmSubmodel.refl (mlpLatentSymmetry hL d σ)) := Or.inl rfl

/-- Every `mlpSymmSubmodelOfCoordInjection` satisfies `IsMLPSubmodel`. -/
theorem symmSubmodel_coordInjection_isMLPSubmodel {L : ℕ} (hL : 1 ≤ L)
    {d dSub : Fin (L + 1) → ℕ} {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (hd0 : dSub 0 = d 0) (hdL : dSub (Fin.last L) = d (Fin.last L))
    (emb : ∀ i : Fin (L + 1), (0 < i.val ∧ i.val < L) → Fin (dSub i) ↪ Fin (d i)) :
    IsMLPSubmodel hL d σ (mlpSymmSubmodelOfCoordInjection hL hσ0 hd0 hdL emb) :=
  Or.inr ⟨dSub, hd0, hdL, rfl, HEq.rfl, HEq.rfl⟩

private def castLinearEquiv {m n : ℕ} (h : m = n) : (Fin m → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  { toFun := cast (congrArg (fun k ↦ Fin k → ℝ) h)
    invFun := cast (congrArg (fun k ↦ Fin k → ℝ) h).symm
    left_inv := fun _ ↦ by subst h; rfl, right_inv := fun _ ↦ by subst h; rfl
    map_add' := (castLinearMap h).map_add', map_smul' := (castLinearMap h).map_smul' }
private def conjRep {G V V' : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid V'] [Module ℝ V'] (e : V' ≃ₗ[ℝ] V) (ρ : Representation ℝ G V) :
    Representation ℝ G V' :=
  { toFun := fun g ↦ (e.symm.toLinearMap).comp ((ρ g).comp e.toLinearMap)
    map_one' := by ext x; simp, map_mul' := fun g h ↦ by ext x; simp [mul_apply_eq_comp] }
private lemma endpoint_pull_eq {G : Type*} [Group G] {m n : ℕ} (h : m = n)
    (ρ : Representation ℝ G (Fin n → ℝ)) (act : MulAction G (Fin m → ℝ))
    (hV : (Fin m → ℝ) = (Fin n → ℝ)) (f : (Fin m → ℝ) → (Fin n → ℝ))
    (fStar : (Fin n → ℝ) → (Fin m → ℝ)) (hf : ∀ y, f y = cast hV y)
    (hfStar : ∀ y, fStar y = cast hV.symm y) (hl : ∀ y, fStar (f y) = y)
    (hact : ∀ g y, f (actSmul act g y) = actSmul (repToMulAction ρ) g (f y)) (g : G) x :
    actSmul act g x = actSmul (repToMulAction (conjRep (castLinearEquiv h) ρ)) g x := by
  rw [← hl (actSmul act g x), hact]
  erw [hf, hfStar, actSmul_repToMulAction (V := Fin n → ℝ),
    actSmul_repToMulAction (V := Fin m → ℝ),
    Subsingleton.elim hV (congrArg (fun k ↦ Fin k → ℝ) h)]; rfl

/-- Every symmetric MLP submodel satisfies `SubmodelHasEndpointAdjunction` with respect to
linear input and output representations `ρIn` and `ρOut`. -/
theorem isMLPSubmodel_hasEndpointAdjunction {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ)
    (σ : ℝ → ℝ) {G : Type*} [Group G] (ρIn : Representation ℝ G (Fin (d 0) → ℝ))
    (ρOut : Representation ℝ G (Fin (d (Fin.last L)) → ℝ))
    {S : SymmSubmodel (mlpLatentSymmetry hL d σ)} (hS : IsMLPSubmodel hL d σ S) :
    SubmodelHasEndpointAdjunction (M := mlpModel hL d σ) hL G
      (repToMulAction (V := Fin (d 0) → ℝ) ρIn)
      (repToMulAction (V := Fin (d (Fin.last L)) → ℝ) ρOut) S := by
  rcases hS with rfl | ⟨dSub, hd0, hdL, hsub, _, _⟩
  · exact (submodelHasEndpointAdjunction_refl (M := mlpModel hL d σ) hL
      (mlpLatentSymmetry hL d σ) G _ _).mpr (mlp_hasEndpointAdjunction hL d σ ρIn ρOut)
  · refine (submodelHasEndpointAdjunction_iff hL G _ _ S).mpr ?_
    rcases S with ⟨⟨sub, a, aStar, b, hV0, hVL, a0, aStar0, aL, aStarL, linv, comm⟩,
      _, _, _, _, _⟩; dsimp only at hsub hV0 hVL; subst hsub
    let S' : Submodel (mlpModel hL d σ) :=
      ⟨mlpModel hL dSub σ, a, aStar, b, hV0, hVL, a0, aStar0, aL, aStarL, linv, comm⟩
    have hactIn g x := endpoint_pull_eq hd0 ρIn _ hV0 (a 0) (aStar 0) a0 aStar0 (linv 0)
      (S'.alpha_zero_pullInAction _) g x
    have hactOut g x := endpoint_pull_eq hdL ρOut _ hVL (a (Fin.last L)) (aStar (Fin.last L))
      aL aStarL (linv (Fin.last L)) (S'.alpha_last_pullOutAction _) g x
    rcases (hasEndpointAdjunction_iff hL (mlpModel hL dSub σ) G _ _).mp
      (mlp_hasEndpointAdjunction hL dSub σ (conjRep (castLinearEquiv hd0) ρIn)
        (conjRep (castLinearEquiv hdL) ρOut)) with ⟨⟨a1, h1⟩, ⟨a2, h2⟩⟩
    exact (hasEndpointAdjunction_iff hL (mlpModel hL dSub σ) G _ _).mpr
      ⟨⟨a1, fun g x θ₁ ↦ by erw [hactIn]; exact h1 g x θ₁⟩,
       ⟨a2, fun g x θL ↦ by erw [hactOut]; exact h2 g x θL⟩⟩

/-- **Conjecture 5.1**: every MLP parameter `θ` is functionally equivalent
to a parameter `θ'` that is weakly identifiable via a symmetric MLP submodel. -/
def MLPWeakIdentifiabilityConjecture (σ : ℝ → ℝ) : Prop :=
  ∀ {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) (θ : (mlpModel hL d σ).Param),
    ∃ θ' : (mlpModel hL d σ).Param,
      (∀ x, (mlpModel hL d σ).eval θ x = (mlpModel hL d σ).eval θ' x) ∧
      IsWeaklyIdentifiableIn (mlpLatentSymmetry hL d σ) (IsMLPSubmodel hL d σ) θ'

/-- Characterizing lemma for `MLPWeakIdentifiabilityConjecture`. -/
theorem mlpWeakIdentifiabilityConjecture_iff (σ : ℝ → ℝ) :
    MLPWeakIdentifiabilityConjecture σ ↔
      ∀ {L : ℕ} (hL : 1 ≤ L) (d : Fin (L + 1) → ℕ) (θ : (mlpModel hL d σ).Param),
        ∃ θ' : (mlpModel hL d σ).Param,
          (∀ x, (mlpModel hL d σ).eval θ x = (mlpModel hL d σ).eval θ' x) ∧
          IsWeaklyIdentifiableIn (mlpLatentSymmetry hL d σ) (IsMLPSubmodel hL d σ) θ' := Iff.rfl

/-- **Corollary of Conjecture 5.1**: assuming `MLPWeakIdentifiabilityConjecture σ`, any
`G`-equivariant MLP parameter `θ` (under `ρIn`, `ρOut`) admits a functionally equivalent `θ'`
and latent homomorphisms `ρᵢ : G →* Kᵢ` making every layer `G`-equivariant at `θ' i`. -/
theorem mlp_equivariant_corollary_of_conjecture {L : ℕ} (hL : 1 ≤ L)
    (d : Fin (L + 1) → ℕ) {σ : ℝ → ℝ} (hconj : MLPWeakIdentifiabilityConjecture σ)
    {G : Type*} [Group G] (ρIn : Representation ℝ G (Fin (d 0) → ℝ))
    (ρOut : Representation ℝ G (Fin (d (Fin.last L)) → ℝ)) {θ : (mlpModel hL d σ).Param}
    (hEq : IsEquivariant (mlpModel hL d σ) G
      (repToMulAction (V := Fin (d 0) → ℝ) ρIn)
      (repToMulAction (V := Fin (d (Fin.last L)) → ℝ) ρOut) θ) :
    ∃ (θ' : (mlpModel hL d σ).Param)
      (ρ : (i : Fin (L + 1)) → (G →* (mlpLatentSymmetry hL d σ).K i)),
      (∀ x, (mlpModel hL d σ).eval θ x = (mlpModel hL d σ).eval θ' x) ∧
      let actLatent : (i : Fin (L + 1)) → MulAction G ((mlpModel hL d σ).V i) := fun i ↦
        if h0 : i = 0 then h0 ▸ repToMulAction (V := Fin (d 0) → ℝ) ρIn
        else if hlast : i = Fin.last L then
          hlast ▸ repToMulAction (V := Fin (d (Fin.last L)) → ℝ) ρOut
        else pullMulActionHom ((mlpLatentSymmetry hL d σ).actionK i) (ρ i)
      (∀ i : Fin L, IsLayerEquivariant (mlpModel hL d σ) i
        (actLatent i.castSucc) (actLatent i.succ) (θ' i)) := by
  obtain ⟨θ', heval, hweak⟩ := hconj hL d θ
  have hEq' : IsEquivariant (mlpModel hL d σ) G (repToMulAction (V := Fin (d 0) → ℝ) ρIn)
      (repToMulAction (V := Fin (d (Fin.last L)) → ℝ) ρOut) θ' :=
    (isEquivariant_iff (mlpModel hL d σ) G _ _ θ').mpr fun g x ↦ by
      rw [← heval, ← heval, (isEquivariant_iff (mlpModel hL d σ) G _ _ θ).mp hEq]
  rcases (isWeaklyIdentifiableIn_iff _ _ _).mp hweak with ⟨S, θSub, hS, hId, hLift⟩
  obtain ⟨ρ, hlayer⟩ := mainTheorem_hom hL (mlpLatentSymmetry hL d σ) _ _
    ((isWeaklyIdentifiableIn_iff _ _ _).mpr ⟨S, θSub,
      isMLPSubmodel_hasEndpointAdjunction hL d σ ρIn ρOut hS, hId, hLift⟩) hEq'
  exact ⟨θ', ρ, heval, hlayer⟩
end MLPEquivarianceAndConjecture

/-! ### Joint Non-Vacuity Witness on a Depth-2 MLP -/
section MLPNonVacuity
open NeuralNetwork
private abbrev witnessDim (i : Fin 3) : ℕ := (if i.val = 0 then 1 else 0) + 1
private def witnessSigma (t : ℝ) : ℝ := t ^ 4 + t
private lemma witness_eval_eq (θp : (mlpModel (by decide : 1 ≤ 2) witnessDim witnessSigma).Param)
    (x₀ x₁ : ℝ) : (mlpModel (by decide : 1 ≤ 2) witnessDim witnessSigma).eval θp ![x₀, x₁] 0 =
      (θp 1).weight 0 0 * (((θp 0).weight 0 0 * x₀ + (θp 0).weight 0 1 * x₁ + (θp 0).bias 0) ^ 4 +
        ((θp 0).weight 0 0 * x₀ + (θp 0).weight 0 1 * x₁ + (θp 0).bias 0)) + (θp 1).bias 0 := by
  erw [DeepModel.eval_def, DeepModel.evalUpTo_succ, DeepModel.evalUpTo_succ,
    DeepModel.evalUpTo_zero]; dsimp only [mlpModel] at θp ⊢
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : 0 + 1 < 2) h,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  simp only [AffineLayer.eval_apply, multidimAct_apply, Matrix.mulVec, dotProduct, witnessSigma]
  erw [Fin.sum_univ_one, Fin.sum_univ_two]; rfl
private lemma witness_K1_subsingleton
    (k : (mlpLatentSymmetry (by decide : 1 ≤ 2) witnessDim witnessSigma).K 1) : k = 1 := by
  let kEq : (Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ) := k.1
  obtain ⟨B, hB⟩ := (mem_intertwinerSubgroup_iff ℝ).mp (by
    rw [← mlpSymmSubgroup_mid witnessDim witnessSigma (by decide) (by decide)]; exact k.2 :
    kEq ∈ intertwinerSubgroup ℝ (multidimAct witnessSigma (d := witnessDim 1)))
  set a := kEq (fun _ ↦ 1) 0
  have hm1 : kEq (fun _ ↦ -1) 0 = -a := congrFun (kEq.map_neg (fun _ ↦ (1 : ℝ))) 0
  have hz : multidimAct witnessSigma (fun _ : Fin (witnessDim 1) ↦ (-1 : ℝ)) = 0 := by
    ext; norm_num [witnessSigma]
  have heval := congrFun (congrFun hB (fun _ ↦ (-1 : ℝ))) 0
  change witnessSigma (kEq (fun _ ↦ -1) 0) = B (multidimAct witnessSigma _) 0 at heval
  rw [hm1, hz, map_zero, Pi.zero_apply] at heval
  dsimp only [witnessSigma] at heval; have ha4 : a ^ 4 - a = 0 := by linarith
  have ha0 : a ≠ 0 := fun haz ↦ one_ne_zero <| congrFun (kEq.injective
    (by rw [map_zero]; ext j; fin_cases j; exact haz : kEq (fun _ ↦ 1) = kEq 0)) 0
  have ha1 : a = 1 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      a * ((a - 1) * (a ^ 2 + a + 1)) = 0)).resolve_left ha0) with h | h <;>
      nlinarith [sq_nonneg (a + 1 / 2)]
  refine Subtype.ext (LinearEquiv.ext fun x ↦ funext fun j ↦ ?_); fin_cases j
  have hx : x = x 0 • fun _ : Fin 1 ↦ (1 : ℝ) := by ext i; fin_cases i; simp
  change kEq x 0 = x 0
  rw [hx, map_smul, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_one,
    show kEq (fun _ ↦ 1) 0 = a from rfl, ha1, mul_one]

/-- **Joint non-vacuity witness for Section 5.1**: a depth-2 MLP (`d = ![2, 1, 1]`,
`σ(t) = t ^ 4 + t`) with nontrivial `Equiv.Perm (Fin 2)` input representation and trivial output
representation satisfies `HasEndpointAdjunction`, `IsIdentifiable`, and `IsEquivariant`, to which
`mainTheorem_of_identifiable` applies cleanly. -/
theorem mlp_nonvacuous_identifiable :
    ∃ (d : Fin 3 → ℕ) (σ : ℝ → ℝ) (G : Type) (_ : Group G)
      (ρIn : Representation ℝ G (Fin (d 0) → ℝ))
      (ρOut : Representation ℝ G (Fin (d (Fin.last 2)) → ℝ))
      (θ : (mlpModel (by decide : 1 ≤ 2) d σ).Param),
      HasEndpointAdjunction (by decide : 1 ≤ 2) (mlpModel (by decide : 1 ≤ 2) d σ) G
        (repToMulAction (V := Fin (d 0) → ℝ) ρIn)
        (repToMulAction (V := Fin (d (Fin.last 2)) → ℝ) ρOut) ∧
      IsIdentifiable (mlpLatentSymmetry (by decide : 1 ≤ 2) d σ) θ ∧
      IsEquivariant (mlpModel (by decide : 1 ≤ 2) d σ) G
        (repToMulAction (V := Fin (d 0) → ℝ) ρIn)
        (repToMulAction (V := Fin (d (Fin.last 2)) → ℝ) ρOut) θ ∧
      (∃ (g : G) (x : Fin (d 0) → ℝ), actSmul (repToMulAction ρIn) g x ≠ x) ∧
      (∃ ρ : (i : Fin 3) → (G →* (mlpLatentSymmetry (by decide : 1 ≤ 2) d σ).K i),
        let actLatent : (i : Fin 3) → MulAction G ((mlpModel (by decide : 1 ≤ 2) d σ).V i) :=
          fun i ↦
            if h0 : i = 0 then h0 ▸ repToMulAction (V := Fin (d 0) → ℝ) ρIn
            else if hlast : i = Fin.last 2 then
              hlast ▸ repToMulAction (V := Fin (d (Fin.last 2)) → ℝ) ρOut
            else pullMulActionHom ((mlpLatentSymmetry (by decide : 1 ≤ 2) d σ).actionK i) (ρ i)
        ∀ i : Fin 2, IsLayerEquivariant (mlpModel (by decide : 1 ≤ 2) d σ) i
          (actLatent i.castSucc) (actLatent i.succ) (θ i)) := by
  let hL : 1 ≤ 2 := by decide
  let ρIn : Representation ℝ (Equiv.Perm (Fin 2)) (Fin (witnessDim 0) → ℝ) :=
    { toFun := fun g ↦ ⟨⟨fun x j ↦ x (g⁻¹ j), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      map_one' := by ext; rfl, map_mul' := fun _ _ ↦ by ext; simp [mul_inv_rev] }
  let ρOut : Representation ℝ (Equiv.Perm (Fin 2)) (Fin (witnessDim (Fin.last 2)) → ℝ) := 1
  let θ : (mlpModel hL witnessDim witnessSigma).Param
    | 0 => ⟨Matrix.of ![![1, 1]], 0⟩ | 1 => ⟨Matrix.of ![![-2]], 0⟩
  have hAdj := mlp_hasEndpointAdjunction hL witnessDim witnessSigma ρIn ρOut
  have hId : IsIdentifiable (mlpLatentSymmetry hL witnessDim witnessSigma) θ := by
    rw [isIdentifiable_iff]; intro θ' hEq
    have hθ'eq : θ' = θ := by
      set u := (θ' 0).weight 0 0 with hu; set v := (θ' 0).weight 0 1 with hv
      set c := (θ' 0).bias 0 with hc; set w := (θ' 1).weight 0 0 with hw
      set e := (θ' 1).bias 0 with he
      have hθe (a b : ℝ) : (mlpModel hL witnessDim witnessSigma).eval θ ![a, b] 0 =
          -2 * ((a + b) ^ 4 + (a + b)) := by rw [witness_eval_eq]; simp [θ]
      have hev (a b : ℝ) : -2 * ((a + b) ^ 4 + (a + b)) =
          w * ((u * a + v * b + c) ^ 4 + (u * a + v * b + c)) + e := by
        have h := congrFun (hEq ![a, b]) 0
        rw [hθe, witness_eval_eq] at h; rw [← hu, ← hv, ← hc, ← hw, ← he] at h; exact h
      have h0 := hev 0 0; have hp1 := hev 1 0; have hm1 := hev (-1) 0
      have hp2 := hev 2 0; have hm2 := hev (-2) 0; have hq1 := hev 0 1; have hqm1 := hev 0 (-1)
      ring_nf at h0 hp1 hm1 hp2 hm2 hq1 hqm1
      have hwu4 : w * u ^ 4 = -2 := by linarith
      have hc0 : c = 0 := mul_self_eq_zero.mp ((mul_eq_zero.mp
        (by linarith : (w * (u * u)) * (c * c) = 0)).resolve_left <| mul_ne_zero
        (fun h ↦ by simp [h] at hwu4) (mul_self_ne_zero.mpr fun h ↦ by simp [h] at hwu4))
      rw [hc0] at h0 hp1; ring_nf at h0 hp1; have he0 : e = 0 := h0.symm; rw [he0] at hp1
      have hwu : w * u = -2 := by linarith
      have hu1 : u = 1 := by
        rcases mul_eq_zero.mp ((mul_eq_zero.mp (by linarith :
          (w * u) * ((u - 1) * (u ^ 2 + u + 1)) = 0)).resolve_left (by rw [hwu]; norm_num))
          with h | h <;> nlinarith [sq_nonneg (u + 1 / 2)]
      rw [hu1] at hwu; have hw2 : w = -2 := by linarith
      rw [hc0, he0, hw2] at hq1 hqm1; ring_nf at hq1 hqm1; have hv1 : v = 1 := by linarith
      funext i; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
        refine AffineLayer.ext (funext fun r ↦ funext fun j ↦ ?_) (funext fun r ↦ ?_)
      · obtain rfl : r = 0 := Fin.ext (Nat.lt_one_iff.mp r.isLt)
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
          [rw [← hu, hu1]; rw [← hv, hv1]] <;> norm_num [θ]
      · obtain rfl : r = 0 := Fin.ext (Nat.lt_one_iff.mp r.isLt); rw [← hc, hc0]; rfl
      · obtain rfl : r = 0 := Fin.ext (Nat.lt_one_iff.mp r.isLt)
        obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt); rw [← hw, hw2]; norm_num [θ]
      · obtain rfl : r = 0 := Fin.ext (Nat.lt_one_iff.mp r.isLt); rw [← he, he0]; rfl
    subst hθ'eq; refine ⟨fun _ ↦ 1, fun _ _ ↦ by simp [actSmul_one], fun k _ ↦ ?_⟩
    funext i; fin_cases i <;>
      [exact @Subsingleton.elim _ (mlpLatentSymmetry _ _ _).trivial_zero _ _;
       exact witness_K1_subsingleton (k 1);
       exact @Subsingleton.elim _ (mlpLatentSymmetry _ _ _).trivial_last _ _]
  have hEq : IsEquivariant (mlpModel hL witnessDim witnessSigma) (Equiv.Perm (Fin 2))
      (repToMulAction (V := Fin (witnessDim 0) → ℝ) ρIn)
      (repToMulAction (V := Fin (witnessDim (Fin.last 2)) → ℝ) ρOut) θ :=
    (isEquivariant_iff _ (Equiv.Perm (Fin 2)) _ _ θ).mpr fun g (x : Fin (witnessDim 0) → ℝ) ↦ by
    funext r; obtain rfl : r = 0 := Fin.ext (Nat.lt_one_iff.mp r.isLt)
    erw [actSmul_repToMulAction (V := Fin (witnessDim 0) → ℝ),
      actSmul_repToMulAction (V := Fin (witnessDim (Fin.last 2)) → ℝ)]
    change (mlpModel hL witnessDim witnessSigma).eval θ ((ρIn g) x) 0 =
      (mlpModel hL witnessDim witnessSigma).eval θ x 0
    rw [show (ρIn g) x = ![x (g⁻¹ 0), x (g⁻¹ 1)] from by ext i; fin_cases i <;> rfl,
      witness_eval_eq]
    conv_rhs => rw [show x = ![x 0, x 1] from by ext i; fin_cases i <;> rfl, witness_eval_eq]
    simp only [θ, Matrix.of_apply, Pi.zero_apply, add_zero]; norm_num
    rw [show x (g.symm 0) + x (g.symm 1) = x 0 + x 1 from by
      simpa only [Fin.sum_univ_two] using Equiv.sum_comp g.symm x]
  have hNontriv : ∃ (g : Equiv.Perm (Fin 2)) (x : Fin (witnessDim 0) → ℝ),
      actSmul (repToMulAction ρIn) g x ≠ x := ⟨Equiv.swap 0 1, ![1, 0], fun h ↦ by
    have h0 := congrFun h 0; erw [actSmul_repToMulAction] at h0
    change (![1, 0] : Fin 2 → ℝ) ((Equiv.swap 0 1)⁻¹ 0) = 1 at h0; norm_num at h0⟩
  exact ⟨witnessDim, witnessSigma, Equiv.Perm (Fin 2), inferInstance, ρIn, ρOut, θ, hAdj, hId,
    hEq, hNontriv, mainTheorem_of_identifiable hL _ _ _ hAdj hId hEq⟩
end MLPNonVacuity

/-! ### Nonlinear-Bypass Obstruction for ReLU MLPs -/
section NonlinearBypass
open NeuralNetwork

/-- ReLU satisfies the linear-bypass identity `max 0 t - max 0 (-t) = t` for all `t : ℝ`. -/
theorem relu_sub_neg_eq (t : ℝ) : max 0 t - max 0 (-t) = t := by
  rcases le_total t 0 with ht | ht <;> simp [ht]

/-- Concrete depth-2 MLP parameter configuration on `![2, 4, 2]` bypassing `σ` whenever
`σ(t) - σ(-t) = t`. -/
@[expose] def mlpBypassParam (σ : ℝ → ℝ) : (mlpModel (by decide : 1 ≤ 2) ![2, 4, 2] σ).Param
  | 0 => ⟨![![1, 0], ![-1, 0], ![0, 1], ![0, -1]], 0⟩
  | 1 => ⟨![![1, -1, 0, 0], ![0, 0, 1, -1]], 0⟩

private lemma bypass_layer0_apply {hL : 1 ≤ 2} (σ : ℝ → ℝ) (W₀ : Matrix (Fin 4) (Fin 2) ℝ)
    (θ₀ : (mlpModel hL ![2, 4, 2] σ).Theta 0) (h0 : θ₀ = ⟨W₀, 0⟩) (x : Fin 2 → ℝ) (i : Fin 4) :
    (mlpModel hL ![2, 4, 2] σ).layer 0 x θ₀ i = σ (W₀ i 0 * x 0 + W₀ i 1 * x 1) := by
  dsimp only [mlpModel]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (0 : Fin 2).val + 1 < 2) h, h0]
  change σ ((W₀.mulVec x + 0) i) = σ (W₀ i 0 * x 0 + W₀ i 1 * x 1)
  rw [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma bypass_eval_coord {hL : 1 ≤ 2} (σ : ℝ → ℝ) (W₀ : Matrix (Fin 4) (Fin 2) ℝ)
    (W₁ : Matrix (Fin 2) (Fin 4) ℝ) (θ : (mlpModel hL ![2, 4, 2] σ).Param)
    (h0 : θ 0 = ⟨W₀, 0⟩) (h1 : θ 1 = ⟨W₁, 0⟩) (x : Fin 2 → ℝ) (i : Fin 2) :
    (mlpModel hL ![2, 4, 2] σ).eval θ x i =
      ∑ j : Fin 4, W₁ i j * σ (W₀ j 0 * x 0 + W₀ j 1 * x 1) := by
  erw [DeepModel.eval_def, DeepModel.evalUpTo_succ, DeepModel.evalUpTo_succ,
    DeepModel.evalUpTo_zero]; dsimp only [mlpModel]
  erw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), h1]
  change (W₁.mulVec (fun j ↦ (mlpModel hL ![2, 4, 2] σ).layer 0 x (θ 0) j) + 0) i = _
  rw [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [bypass_layer0_apply σ W₀ (θ 0) h0 x j]

/-- When `σ(t) - σ(-t) = t` for all `t : ℝ`, `(mlpModel ... σ).eval (mlpBypassParam σ)`
computes the identity map on `Fin 2 → ℝ`. -/
theorem mlp_bypass_identity {σ : ℝ → ℝ} (hlin : ∀ t : ℝ, σ t - σ (-t) = t) (x : Fin 2 → ℝ) :
    (mlpModel (by decide : 1 ≤ 2) ![2, 4, 2] σ).eval (mlpBypassParam σ) x = x := by
  refine funext fun (i : Fin 2) ↦ ?_
  erw [bypass_eval_coord σ _ _ (mlpBypassParam σ) rfl rfl, Fin.sum_univ_four]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul, neg_one_mul, zero_mul, add_zero, zero_add] <;> rw [← sub_eq_add_neg, hlin]

/-- For ReLU (`σ(t) = max 0 t`), `mlpBypassParam` is not identifiable under `mlpLatentSymmetry`:
a sheared bypass configuration realizes the same identity map on `Fin 2 → ℝ` without being
related by a linear hidden-layer symmetry. -/
theorem mlp_relu_bypass_not_identifiable :
    ¬ IsIdentifiable (mlpLatentSymmetry (by decide : 1 ≤ 2) ![2, 4, 2] (fun t ↦ max 0 t))
      (mlpBypassParam (fun t ↦ max 0 t)) := by
  intro hId
  let relu : ℝ → ℝ := fun t ↦ max 0 t; let θ := mlpBypassParam relu
  let θ' : (mlpModel (by decide : 1 ≤ 2) ![2, 4, 2] relu).Param
    | 0 => ⟨![![1, 1], ![-1, -1], ![0, 1], ![0, -1]], 0⟩
    | 1 => ⟨![![1, -1, -1, 1], ![0, 0, 1, -1]], 0⟩
  have heval' (x : Fin 2 → ℝ) : (mlpModel (by decide : 1 ≤ 2) ![2, 4, 2] relu).eval θ' x = x := by
    refine funext fun (i : Fin 2) ↦ ?_
    erw [bypass_eval_coord relu _ _ θ' rfl rfl, Fin.sum_univ_four]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        one_mul, neg_one_mul, zero_mul, zero_add, relu]
    · have h1 := relu_sub_neg_eq (x 0 + x 1); have h2 := relu_sub_neg_eq (x 1)
      rw [show -(x 0 + x 1) = -x 0 + -x 1 by ring] at h1; linarith
    · rw [← sub_eq_add_neg, relu_sub_neg_eq]
  obtain ⟨k, hk, _⟩ := (isIdentifiable_iff _ _).mp hId θ' fun x ↦ by
    erw [mlp_bypass_identity relu_sub_neg_eq, heval']
  let f0 (x : Fin 2 → ℝ) : Fin 4 → ℝ := (mlpModel _ ![2, 4, 2] relu).layer 0 x (θ 0)
  let f0' (x : Fin 2 → ℝ) : Fin 4 → ℝ := (mlpModel _ ![2, 4, 2] relu).layer 0 x (θ' 0)
  let k1 : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := (k 1).1
  have hlayer0 (x : Fin 2 → ℝ) : f0' x = k1 (f0 x) := by
    have hk0 : f0' x = actSmul ((mlpLatentSymmetry _ ![2, 4, 2] relu).actionK 1) (k 1)
        (f0 (actSmul ((mlpLatentSymmetry _ ![2, 4, 2] relu).actionK 0) (k 0)⁻¹ x)) := hk 0 x
    rw [@Subsingleton.elim _ (mlpLatentSymmetry _ ![2, 4, 2] relu).trivial_zero (k 0)⁻¹ 1] at hk0
    erw [actSmul_one, actSmul_mlpLatentSymmetry] at hk0; exact hk0
  have hsum : f0 ![1, 1] + f0 ![-1, -1] = f0 ![1, -1] + f0 ![-1, 1] := by
    refine funext fun (j : Fin 4) ↦ ?_; rw [Pi.add_apply, Pi.add_apply]
    have h0x (x) := bypass_layer0_apply relu _ (θ 0) rfl x j
    dsimp only [f0]; erw [h0x, h0x, h0x, h0x]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with
      rfl | rfl | rfl | rfl <;> norm_num [relu]
  have hsum' := congrArg k1 hsum
  rw [k1.map_add, k1.map_add, ← hlayer0, ← hlayer0, ← hlayer0, ← hlayer0] at hsum'
  have h0 := congrFun hsum' 0; rw [Pi.add_apply, Pi.add_apply] at h0
  have h0x' (x) := bypass_layer0_apply relu _ (θ' 0) rfl x 0
  dsimp only [f0'] at h0; erw [h0x', h0x', h0x', h0x'] at h0; norm_num [relu] at h0
end NonlinearBypass
end Papers.arxiv_2601_21645
