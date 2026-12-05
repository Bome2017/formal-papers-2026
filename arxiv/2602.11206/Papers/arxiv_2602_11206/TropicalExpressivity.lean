module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Marie Antonio Miñoza, "UltraLIF: Fully
   Differentiable Spiking Neural Networks via Ultradiscretization and Max-Plus Algebra",
   arXiv:2602.11206 (v1), https://arxiv.org/abs/2602.11206v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11206.Defs
public import PaperLib.Geometry.HyperplaneArrangement.Regions
public import PaperLib.Geometry.HyperplaneArrangement.Zuev

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith

/-!
# Tropical Geometry Expressivity and Temporal Composition for UltraLIF

Formalizes Appendix C.3.1 and Appendix C.3.2 of `arXiv:2602.11206v1` under standard Lean axioms:

1. Decision-boundary hyperplane arrangement: hidden potentials
   `tropicalHiddenPotential`, threshold hyperplanes `neuronHyperplane`, affine hyperplane
   arrangement `neuronArrangement`, binary spike patterns `tropicalSpikePattern`, piecewise-constant
   readouts `tropicalNetworkOutput`, and constancy across full-dimensional regions and connected
   components of the arrangement complement.
2. Hyperplane arrangement region bound:
   `regionCountBound h n := ∑ k ∈ Finset.range (min n h + 1), h.choose k` bounds the number of
   full-dimensional regions and connected components of the arrangement complement.
3. Temporal expressivity amplification: composition of
   `T` continuous piecewise-affine maps with at most `regionCountBound h n` open convex polyhedral
   regions yields at most `(regionCountBound h n) ^ T` regions.

## Main declarations

- `Papers.arxiv_2602_11206.tropicalHiddenPotential`, `neuronLinearForm`, `neuronHyperplane`,
  `neuronArrangement`, `tropicalSpikePattern`, `tropicalNetworkOutput`: tropical limit hidden
  layer and hyperplane arrangement definitions.
- `Papers.arxiv_2602_11206.tropicalSpikePattern_const_on_faceOfDim`,
  `tropicalNetworkOutput_const_on_faceOfDim`,
  `tropicalSpikePattern_const_on_connectedComponent`,
  `tropicalNetworkOutput_const_on_connectedComponent`: constancy on full-dimensional regions and
  connected components of the arrangement complement.
- `Papers.arxiv_2602_11206.regionCountBound`,
  `card_faceOfDim_neuronArrangement_le`,
  `natCard_connectedComponents_neuronComplement_le`: single-step arrangement region upper bound.
- `Papers.arxiv_2602_11206.HasAffineRegions`, `hasAffineRegions_id`,
  `HasAffineRegions.comp`, `hasAffineRegions_tropicalStep`, `hasAffineRegions_iter`:
  exponential region-count growth under `T`-step composition.

## Source correspondence

Compiled source: `main_arxiv.tex` (`arXiv:2602.11206v1`):
- Appendix C.3.1: `tropicalHiddenPotential`, `neuronHyperplane`,
  `neuronArrangement`, `tropicalSpikePattern`, `tropicalNetworkOutput`, `regionCountBound`,
  `card_faceOfDim_neuronArrangement_le`.
- Appendix C.3.2:
  `HasAffineRegions`, `hasAffineRegions_tropicalStep`, `hasAffineRegions_iter`.

## Formalization Notes
None.
-/

public section

open scoped Function

namespace Papers.arxiv_2602_11206

/-! ### Tropical decision boundaries and hyperplane arrangement -/

/-- Tropical-limit post-synaptic membrane potential `V_j^{(1)} = max(log τ₀, w_jᵀ x)` of hidden
neuron `j` starting from `V^{(0)} = 0`. -/
@[expose] noncomputable def tropicalHiddenPotential {h n : ℕ} (τ₀ : ℝ) (W : Fin h → Fin n → ℝ)
    (x : Fin n → ℝ) (j : Fin h) : ℝ :=
  max (Real.log τ₀) (∑ k : Fin n, W j k * x k)

lemma tropicalHiddenPotential_def {h n : ℕ} (τ₀ : ℝ) (W : Fin h → Fin n → ℝ)
    (x : Fin n → ℝ) (j : Fin h) :
    tropicalHiddenPotential τ₀ W x j = max (Real.log τ₀) (∑ k : Fin n, W j k * x k) := rfl

@[simp]
lemma tropicalHiddenPotential_apply {h n : ℕ} (τ₀ : ℝ) (W : Fin h → Fin n → ℝ)
    (x : Fin n → ℝ) (j : Fin h) :
    tropicalHiddenPotential τ₀ W x j = max (Real.log τ₀) (∑ k : Fin n, W j k * x k) := rfl

/-- Linear functional `x ↦ ∑ k, W j k * x k` associated with hidden neuron `j`. -/
@[expose] def neuronLinearForm {h n : ℕ} (W : Fin h → Fin n → ℝ) (j : Fin h) :
    (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ k : Fin n, W j k • LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k

lemma neuronLinearForm_def {h n : ℕ} (W : Fin h → Fin n → ℝ) (j : Fin h) :
    neuronLinearForm W j =
      ∑ k : Fin n, W j k • LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k := rfl

@[simp]
lemma neuronLinearForm_apply {h n : ℕ} (W : Fin h → Fin n → ℝ) (j : Fin h) (x : Fin n → ℝ) :
    neuronLinearForm W j x = ∑ k : Fin n, W j k * x k := by
  simp [neuronLinearForm_def]

/-- Threshold hyperplane `H_j = {x ∈ ℝⁿ | w_jᵀ x = log τ₀}` defined by hidden neuron `j`. -/
@[expose] def neuronHyperplane {h n : ℕ} (W : Fin h → Fin n → ℝ) (τ₀ : ℝ) (j : Fin h) :
    Set (Fin n → ℝ) :=
  {x | ∑ k : Fin n, W j k * x k = Real.log τ₀}

lemma neuronHyperplane_def {h n : ℕ} (W : Fin h → Fin n → ℝ) (τ₀ : ℝ) (j : Fin h) :
    neuronHyperplane W τ₀ j = {x | ∑ k : Fin n, W j k * x k = Real.log τ₀} := rfl

@[simp]
lemma mem_neuronHyperplane_iff {h n : ℕ} (W : Fin h → Fin n → ℝ) (τ₀ : ℝ) (j : Fin h)
    (x : Fin n → ℝ) :
    x ∈ neuronHyperplane W τ₀ j ↔ ∑ k : Fin n, W j k * x k = Real.log τ₀ := Iff.rfl

/-- Affine hyperplane arrangement `(w_jᵀ ·, log τ₀)_{j ∈ Fin h}` of a single-hidden-layer
tropical UltraLIF network. -/
@[expose] noncomputable def neuronArrangement {h n : ℕ} (W : Fin h → Fin n → ℝ) (τ₀ : ℝ) :
    Fin h → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ :=
  fun j ↦ (neuronLinearForm W j, Real.log τ₀)

lemma neuronArrangement_def {h n : ℕ} (W : Fin h → Fin n → ℝ) (τ₀ : ℝ) :
    neuronArrangement W τ₀ = fun j ↦ (neuronLinearForm W j, Real.log τ₀) := rfl

@[simp]
lemma eval_neuronArrangement {h n : ℕ} (W : Fin h → Fin n → ℝ) (τ₀ : ℝ) (j : Fin h)
    (x : Fin n → ℝ) :
    HyperplaneArrangement.eval (neuronArrangement W τ₀ j) x =
      (∑ k : Fin n, W j k * x k) - Real.log τ₀ := by
  simp [neuronArrangement_def, HyperplaneArrangement.eval_def]

lemma affineHyperplaneSet_neuronArrangement {h n : ℕ} (W : Fin h → Fin n → ℝ) (τ₀ : ℝ)
    (j : Fin h) :
    HyperplaneArrangement.affineHyperplaneSet (neuronArrangement W τ₀ j) =
      neuronHyperplane W τ₀ j := by
  ext x
  simp [HyperplaneArrangement.mem_affineHyperplaneSet_iff, neuronArrangement_def]

/-- Tropical binary spike pattern `s_j(x) = 1_{w_jᵀ x > log τ₀}` for hidden neuron `j`. -/
@[expose] noncomputable def tropicalSpikePattern {h n : ℕ} (W : Fin h → Fin n → ℝ) (τ₀ : ℝ)
    (x : Fin n → ℝ) (j : Fin h) : Bool :=
  decide (Real.log τ₀ < ∑ k : Fin n, W j k * x k)

lemma tropicalSpikePattern_def {h n : ℕ} (W : Fin h → Fin n → ℝ) (τ₀ : ℝ)
    (x : Fin n → ℝ) (j : Fin h) :
    tropicalSpikePattern W τ₀ x j = decide (Real.log τ₀ < ∑ k : Fin n, W j k * x k) := rfl

@[simp]
lemma tropicalSpikePattern_apply {h n : ℕ} (W : Fin h → Fin n → ℝ) (τ₀ : ℝ)
    (x : Fin n → ℝ) (j : Fin h) :
    tropicalSpikePattern W τ₀ x j = decide (Real.log τ₀ < ∑ k : Fin n, W j k * x k) := rfl

lemma tropicalSpikePattern_eq_decide_signVector {h n : ℕ} (W : Fin h → Fin n → ℝ) (τ₀ : ℝ)
    (x : Fin n → ℝ) (j : Fin h) :
    tropicalSpikePattern W τ₀ x j =
      decide (HyperplaneArrangement.signVector (neuronArrangement W τ₀) x j = 1) := by
  simp [sign_eq_one_iff, sub_pos]

/-- Tropical single-hidden-layer linear readout `ŷ_c(x) = ∑_{j : s_j(x) = 1} W_out[c, j]`. -/
@[expose] noncomputable def tropicalNetworkOutput {C h n : ℕ} (Wout : Matrix (Fin C) (Fin h) ℝ)
    (W : Fin h → Fin n → ℝ) (τ₀ : ℝ) (x : Fin n → ℝ) (c : Fin C) : ℝ :=
  ∑ j : Fin h, if tropicalSpikePattern W τ₀ x j then Wout c j else 0

lemma tropicalNetworkOutput_def {C h n : ℕ} (Wout : Matrix (Fin C) (Fin h) ℝ)
    (W : Fin h → Fin n → ℝ) (τ₀ : ℝ) (x : Fin n → ℝ) (c : Fin C) :
    tropicalNetworkOutput Wout W τ₀ x c =
      ∑ j : Fin h, if tropicalSpikePattern W τ₀ x j then Wout c j else 0 := rfl

@[simp]
lemma tropicalNetworkOutput_apply {C h n : ℕ} (Wout : Matrix (Fin C) (Fin h) ℝ)
    (W : Fin h → Fin n → ℝ) (τ₀ : ℝ) (x : Fin n → ℝ) (c : Fin C) :
    tropicalNetworkOutput Wout W τ₀ x c =
      ∑ j : Fin h, if tropicalSpikePattern W τ₀ x j then Wout c j else 0 := rfl

/-- The tropical spike pattern `s(x) ∈ {0, 1}^h` is constant on every full-dimensional region
`F : FaceOfDim (neuronArrangement W τ₀) n`. -/
theorem tropicalSpikePattern_const_on_faceOfDim {h n : ℕ} (W : Fin h → Fin n → ℝ) (τ₀ : ℝ)
    (F : HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) n)
    {x y : Fin n → ℝ} (hx : x ∈ F.1.1) (hy : y ∈ F.1.1) :
    tropicalSpikePattern W τ₀ x = tropicalSpikePattern W τ₀ y := by
  have hsig : HyperplaneArrangement.signVector (neuronArrangement W τ₀) x =
      HyperplaneArrangement.signVector (neuronArrangement W τ₀) y :=
    (HyperplaneArrangement.signOfFace_eq_signVector hx).symm.trans
      (HyperplaneArrangement.signOfFace_eq_signVector hy)
  funext j
  rw [tropicalSpikePattern_eq_decide_signVector, tropicalSpikePattern_eq_decide_signVector, hsig]

/-- The tropical network readout `ŷ(x) ∈ ℝ^C` is constant on every full-dimensional region
`F : FaceOfDim (neuronArrangement W τ₀) n`. -/
theorem tropicalNetworkOutput_const_on_faceOfDim {C h n : ℕ} (Wout : Matrix (Fin C) (Fin h) ℝ)
    (W : Fin h → Fin n → ℝ) (τ₀ : ℝ)
    (F : HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) n)
    {x y : Fin n → ℝ} (hx : x ∈ F.1.1) (hy : y ∈ F.1.1) :
    tropicalNetworkOutput Wout W τ₀ x = tropicalNetworkOutput Wout W τ₀ y := by
  funext c
  simp only [tropicalNetworkOutput_def,
    tropicalSpikePattern_const_on_faceOfDim W τ₀ F hx hy]

private lemma neuronArrangement_nonzero_of_mem_complement {h n : ℕ}
    (W : Fin h → Fin n → ℝ) (τ₀ : ℝ)
    (x : {x : Fin n → ℝ | ∀ j : Fin h, ∑ k : Fin n, W j k * x k ≠ Real.log τ₀}) :
    ∀ j : Fin h, (neuronArrangement W τ₀ j).1 ≠ 0 ∨ (neuronArrangement W τ₀ j).2 ≠ 0 := by
  intro j
  by_contra hzero
  push Not at hzero
  have hev : HyperplaneArrangement.eval (neuronArrangement W τ₀ j) x.1 = 0 := by
    rw [HyperplaneArrangement.eval_def, hzero.1, hzero.2, LinearMap.zero_apply, sub_self]
  rw [eval_neuronArrangement, sub_eq_zero] at hev
  exact x.2 j hev

private noncomputable def complementHomeomorph {h n : ℕ}
    (W : Fin h → Fin n → ℝ) (τ₀ : ℝ) :
    {x : Fin n → ℝ | ∀ j : Fin h, ∑ k : Fin n, W j k * x k ≠ Real.log τ₀} ≃ₜ
      {v : Fin n → ℝ | ∀ j : Fin h,
        HyperplaneArrangement.eval (neuronArrangement W τ₀ j) v ≠ 0} where
  toFun x := ⟨x.1, fun j ↦ by
    rw [eval_neuronArrangement, sub_ne_zero]; exact x.2 j⟩
  invFun v := ⟨v.1, fun j ↦ by
    have hv := v.2 j; rw [eval_neuronArrangement, sub_ne_zero] at hv; exact hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val

private noncomputable def connectedComponentsComplementEquiv {h n : ℕ}
    (W : Fin h → Fin n → ℝ) (τ₀ : ℝ) :
    ConnectedComponents
        {x : Fin n → ℝ | ∀ j : Fin h, ∑ k : Fin n, W j k * x k ≠ Real.log τ₀} ≃
      ConnectedComponents
        {v : Fin n → ℝ | ∀ j : Fin h,
          HyperplaneArrangement.eval (neuronArrangement W τ₀ j) v ≠ 0} :=
  let e := complementHomeomorph W τ₀
  { toFun := Quotient.lift (fun x ↦ ConnectedComponents.mk (e x)) fun x y hxy ↦ by
      rw [ConnectedComponents.coe_eq_coe]
      refine connectedComponent_eq
        (e.continuous.image_connectedComponent_subset x (Set.mem_image_of_mem e ?_))
      rw [hxy]; exact mem_connectedComponent
    invFun := Quotient.lift (fun v ↦ ConnectedComponents.mk (e.symm v)) fun u v huv ↦ by
      rw [ConnectedComponents.coe_eq_coe]
      refine connectedComponent_eq
        (e.symm.continuous.image_connectedComponent_subset u (Set.mem_image_of_mem e.symm ?_))
      rw [huv]; exact mem_connectedComponent
    left_inv := fun c ↦ by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      change ConnectedComponents.mk (e.symm (e x)) = ConnectedComponents.mk x
      rw [e.symm_apply_apply]
    right_inv := fun c ↦ by
      obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe c
      change ConnectedComponents.mk (e (e.symm v)) = ConnectedComponents.mk v
      rw [e.apply_symm_apply] }

/-- The tropical spike pattern `s(x)` is constant on every connected component of the arrangement
complement `{x ∈ ℝⁿ | ∀ j, w_jᵀ x ≠ log τ₀}`. -/
theorem tropicalSpikePattern_const_on_connectedComponent {h n : ℕ}
    (W : Fin h → Fin n → ℝ) (τ₀ : ℝ)
    {x y : {x : Fin n → ℝ | ∀ j : Fin h, ∑ k : Fin n, W j k * x k ≠ Real.log τ₀}}
    (hcomp : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    tropicalSpikePattern W τ₀ x.1 = tropicalSpikePattern W τ₀ y.1 := by
  have hA := neuronArrangement_nonzero_of_mem_complement W τ₀ x
  have hcomp' : ConnectedComponents.mk (complementHomeomorph W τ₀ x) =
      ConnectedComponents.mk (complementHomeomorph W τ₀ y) :=
    congrArg (connectedComponentsComplementEquiv W τ₀) hcomp
  have hface := congrArg
    (fun c ↦ ((HyperplaneArrangement.faceOfDimEquivConnectedComponents
      (neuronArrangement W τ₀) hA).symm c).1) hcomp'
  simp only [HyperplaneArrangement.faceOfDimEquivConnectedComponents_symm_apply] at hface
  have hsig := (HyperplaneArrangement.faceAt_eq_iff _ _ _).mp hface
  have hx : (x : Fin n → ℝ) = (complementHomeomorph W τ₀ x).1 := rfl
  have hy : (y : Fin n → ℝ) = (complementHomeomorph W τ₀ y).1 := rfl
  funext j
  rw [tropicalSpikePattern_eq_decide_signVector, tropicalSpikePattern_eq_decide_signVector,
    hx, hy, hsig]

/-- The tropical network readout `ŷ(x)` is constant on every connected component of the
arrangement complement `{x ∈ ℝⁿ | ∀ j, w_jᵀ x ≠ log τ₀}`. -/
theorem tropicalNetworkOutput_const_on_connectedComponent {C h n : ℕ}
    (Wout : Matrix (Fin C) (Fin h) ℝ) (W : Fin h → Fin n → ℝ) (τ₀ : ℝ)
    {x y : {x : Fin n → ℝ | ∀ j : Fin h, ∑ k : Fin n, W j k * x k ≠ Real.log τ₀}}
    (hcomp : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    tropicalNetworkOutput Wout W τ₀ x.1 = tropicalNetworkOutput Wout W τ₀ y.1 := by
  funext c
  simp only [tropicalNetworkOutput_def,
    tropicalSpikePattern_const_on_connectedComponent W τ₀ hcomp]

/-! ### Hyperplane arrangement region upper bound (`prop:app-tropical-arrangement`) -/

/-- Upper bound `R(h, n) = ∑_{k=0}^{min(n, h)} \binom{h}{k}` on the number of linear regions of
`h` hyperplanes in `ℝⁿ`. -/
@[expose] def regionCountBound (h n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (min n h + 1), h.choose k

lemma regionCountBound_def (h n : ℕ) :
    regionCountBound h n = ∑ k ∈ Finset.range (min n h + 1), h.choose k := rfl

lemma sum_choose_range_eq_regionCountBound (h n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), h.choose k = regionCountBound h n := by
  rw [regionCountBound_def]
  symm
  refine Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left n h))) ?_
  intro k hk hnot
  simp only [Finset.mem_range, not_lt] at hk hnot
  exact Nat.choose_eq_zero_of_lt (by omega)

/-- **Hyperplane Arrangement Bound** (`prop:app-tropical-arrangement`): a single-hidden-layer
tropical UltraLIF with `h` hidden neurons in `ℝⁿ` partitions `ℝⁿ` into at most
`regionCountBound h n` full-dimensional regions. -/
theorem card_faceOfDim_neuronArrangement_le {h n : ℕ} (W : Fin h → Fin n → ℝ) (τ₀ : ℝ) :
    Fintype.card (HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) n) ≤
      regionCountBound h n := by
  have hbuck := HyperplaneArrangement.card_faceOfDim_top_le (neuronArrangement W τ₀)
  have hfin : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  have hcard : @Fintype.card (Fin h) (Fintype.ofFinite (Fin h)) = h := by
    rw [Subsingleton.elim (Fintype.ofFinite (Fin h)) inferInstance, Fintype.card_fin]
  have hbuck' : Fintype.card (HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) n) ≤
      ∑ k ∈ Finset.range (n + 1), h.choose k := by
    simpa only [hfin, hcard] using hbuck
  exact hbuck'.trans_eq (sum_choose_range_eq_regionCountBound h n)

/-- Connected-component form of the hyperplane arrangement region bound: the arrangement complement
`{x ∈ ℝⁿ | ∀ j, w_jᵀ x ≠ log τ₀}` has at most `regionCountBound h n` connected components. -/
theorem natCard_connectedComponents_neuronComplement_le {h n : ℕ}
    (W : Fin h → Fin n → ℝ) (τ₀ : ℝ) :
    Nat.card (ConnectedComponents
      {x : Fin n → ℝ | ∀ j : Fin h, ∑ k : Fin n, W j k * x k ≠ Real.log τ₀}) ≤
      regionCountBound h n := by
  by_cases hne : Nonempty
      {x : Fin n → ℝ | ∀ j : Fin h, ∑ k : Fin n, W j k * x k ≠ Real.log τ₀}
  · obtain ⟨x₀⟩ := hne
    have hA := neuronArrangement_nonzero_of_mem_complement W τ₀ x₀
    have hcard_f :
        Nat.card (HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) n) =
          Fintype.card (HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) n) :=
      Nat.card_eq_fintype_card
    have hdim_eq :
        HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) n =
          HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀)
            (Module.finrank ℝ (Fin n → ℝ)) := by
      rw [Module.finrank_fin_fun ℝ]
    have heq : Nat.card (ConnectedComponents
        {x : Fin n → ℝ | ∀ j : Fin h, ∑ k : Fin n, W j k * x k ≠ Real.log τ₀}) =
        Fintype.card (HyperplaneArrangement.FaceOfDim (neuronArrangement W τ₀) n) := by
      rw [← hcard_f, hdim_eq]
      exact Nat.card_congr ((connectedComponentsComplementEquiv W τ₀).trans
        (HyperplaneArrangement.faceOfDimEquivConnectedComponents
          (neuronArrangement W τ₀) hA).symm)
    rw [heq]
    exact card_faceOfDim_neuronArrangement_le W τ₀
  · rw [not_nonempty_iff] at hne
    have : IsEmpty (ConnectedComponents
        {x : Fin n → ℝ | ∀ j : Fin h, ∑ k : Fin n, W j k * x k ≠ Real.log τ₀}) :=
      ⟨fun c ↦ ConnectedComponents.surjective_coe c |>.elim fun x _ ↦ hne.false x⟩
    simp

/-! ### Temporal expressivity amplification (`prop:app-temporal-expressivity`) -/

/-- A map `f : (Fin n → ℝ) → (Fin n → ℝ)` has at most `R` affine regions if `f` is continuous
and there exist `m ≤ R` pairwise disjoint open convex polyhedral regions
`U : Fin m → Set (Fin n → ℝ)` whose union is dense in `Fin n → ℝ` such that `f` restricts to an
affine map `x ↦ A r x + b r` on each `U r`. -/
@[expose] def HasAffineRegions {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (R : ℕ) : Prop :=
  Continuous f ∧
  ∃ (m : ℕ) (_ : m ≤ R) (U : Fin m → Set (Fin n → ℝ))
    (A : Fin m → (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (b : Fin m → (Fin n → ℝ)),
    (∀ r, IsOpen (U r)) ∧
    (∀ r, Convex ℝ (U r)) ∧
    (∀ r, ∃ (k : ℕ) (L : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
      U r = {x : Fin n → ℝ | ∀ i : Fin k, c i < L i x}) ∧
    Pairwise (Disjoint on U) ∧
    Dense (⋃ r, U r) ∧
    (∀ r, ∀ x ∈ U r, f x = A r x + b r)

lemma hasAffineRegions_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (R : ℕ) :
    HasAffineRegions f R ↔
      Continuous f ∧
      ∃ (m : ℕ) (_ : m ≤ R) (U : Fin m → Set (Fin n → ℝ))
        (A : Fin m → (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (b : Fin m → (Fin n → ℝ)),
        (∀ r, IsOpen (U r)) ∧
        (∀ r, Convex ℝ (U r)) ∧
        (∀ r, ∃ (k : ℕ) (L : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
          U r = {x : Fin n → ℝ | ∀ i : Fin k, c i < L i x}) ∧
        Pairwise (Disjoint on U) ∧
        Dense (⋃ r, U r) ∧
        (∀ r, ∀ x ∈ U r, f x = A r x + b r) := Iff.rfl

private lemma isOpen_openPolyhedron {n k : ℕ}
    (L : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : Fin k → ℝ) :
    IsOpen {x : Fin n → ℝ | ∀ i : Fin k, c i < L i x} := by
  have heq : {x : Fin n → ℝ | ∀ i : Fin k, c i < L i x} =
      ⋂ i : Fin k, (fun x : Fin n → ℝ ↦ L i x) ⁻¹' Set.Ioi (c i) := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage (L i).continuous_of_finiteDimensional

private lemma convex_openPolyhedron {n k : ℕ}
    (L : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : Fin k → ℝ) :
    Convex ℝ {x : Fin n → ℝ | ∀ i : Fin k, c i < L i x} := by
  intro x hx y hy a b ha hb hab i
  simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
  have hxi := hx i
  have hyi := hy i
  rcases lt_or_eq_of_le ha with ha' | rfl
  · have h1 : a * c i < a * L i x := mul_lt_mul_of_pos_left hxi ha'
    have h2 : b * c i ≤ b * L i y := mul_le_mul_of_nonneg_left hyi.le hb
    calc c i = (a + b) * c i := by rw [hab, one_mul]
      _ = a * c i + b * c i := by ring
      _ < a * L i x + b * L i y := by linarith
  · rw [zero_add] at hab
    subst hab
    simpa using hyi

private lemma closure_openPolyhedron_of_nonempty {n k : ℕ}
    (L : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : Fin k → ℝ)
    (hne : {x : Fin n → ℝ | ∀ i : Fin k, c i < L i x}.Nonempty) :
    closure {x : Fin n → ℝ | ∀ i : Fin k, c i < L i x} =
      {x : Fin n → ℝ | ∀ i : Fin k, c i ≤ L i x} := by
  apply le_antisymm
  · refine closure_minimal (fun x hx i ↦ (hx i).le) ?_
    have heq : {x : Fin n → ℝ | ∀ i : Fin k, c i ≤ L i x} =
        ⋂ i : Fin k, (fun x : Fin n → ℝ ↦ L i x) ⁻¹' Set.Ici (c i) := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (L i).continuous_of_finiteDimensional
  · obtain ⟨x₀, hx₀⟩ := hne
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2) (ε / (2 * (dist x x₀ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    let y : Fin n → ℝ := (1 - t) • x + t • x₀
    refine ⟨y, fun i ↦ ?_, ?_⟩
    · simp only [y, map_add, map_smul, smul_eq_mul]
      have h1 : (1 - t) * c i ≤ (1 - t) * L i x :=
        mul_le_mul_of_nonneg_left (hx i) (by linarith)
      have h2 : t * c i < t * L i x₀ := mul_lt_mul_of_pos_left (hx₀ i) ht_pos
      calc c i = (1 - t) * c i + t * c i := by ring
        _ < (1 - t) * L i x + t * L i x₀ := by linarith
    · have hsub : x - y = t • (x - x₀) := by
        dsimp only [y]
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
      have hbd : t * (2 * (dist x x₀ + 1)) ≤ ε :=
        (le_div_iff₀ (by positivity : 0 < 2 * (dist x x₀ + 1))).mp (min_le_right _ _)
      nlinarith [dist_nonneg (x := x) (y := x₀)]

lemma dense_compl_iUnion_hyperplanes {n : ℕ} {I : Type*} [Finite I]
    (L : I → (Fin n → ℝ) →ₗ[ℝ] ℝ) (hL : ∀ i : I, L i ≠ 0) (c : I → ℝ) :
    Dense {x : Fin n → ℝ | ∀ i : I, L i x ≠ c i} := by
  classical
  have hsingle : ∀ i : I, IsOpen {x : Fin n → ℝ | L i x ≠ c i} ∧
      Dense {x : Fin n → ℝ | L i x ≠ c i} := by
    intro i
    refine ⟨?_, ?_⟩
    · have heq : {x : Fin n → ℝ | L i x ≠ c i} = {x : Fin n → ℝ | L i x = c i}ᶜ := by
        ext x; simp
      rw [heq]
      exact (isClosed_singleton.preimage (L i).continuous_of_finiteDimensional).isOpen_compl
    · rw [Metric.dense_iff]
      intro x r hr
      by_cases hx : L i x = c i
      · obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, L i v ≠ 0 := by
          by_contra hall; push Not at hall; exact hL i (LinearMap.ext hall)
        let t : ℝ := (r / 2) / (‖v‖ + 1)
        have ht_pos : 0 < t := by positivity
        refine ⟨x + t • v, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht_pos.le]
          have hbd : t * (‖v‖ + 1) = r / 2 := div_mul_cancel₀ _ (by positivity)
          nlinarith [norm_nonneg v]
        · simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul, hx, ne_eq]
          intro heq
          exact mul_ne_zero ht_pos.ne' hv (add_eq_left.mp heq)
      · exact ⟨x, Metric.mem_ball_self hr, hx⟩
  have hfin : ∀ s : Finset I,
      IsOpen {x : Fin n → ℝ | ∀ i ∈ s, L i x ≠ c i} ∧
        Dense {x : Fin n → ℝ | ∀ i ∈ s, L i x ≠ c i} := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : {x : Fin n → ℝ | ∀ i ∈ (∅ : Finset I), L i x ≠ c i} = Set.univ := by
        ext x; simp
      rw [h0]
      exact ⟨isOpen_univ, dense_univ⟩
    | @insert a s' _ ih =>
      have heq : {x : Fin n → ℝ | ∀ i ∈ insert a s', L i x ≠ c i} =
          {x : Fin n → ℝ | L a x ≠ c a} ∩ {x : Fin n → ℝ | ∀ i ∈ s', L i x ≠ c i} := by
        ext x; simp
      rw [heq]
      exact ⟨(hsingle a).1.inter ih.1, (hsingle a).2.inter_of_isOpen_left ih.2 (hsingle a).1⟩
  cases nonempty_fintype I
  simpa using (hfin Finset.univ).2

private lemma exists_forall_linearMap_ne_zero {n : ℕ} {I : Type*} [Finite I]
    (L : I → (Fin n → ℝ) →ₗ[ℝ] ℝ) (hL : ∀ i : I, L i ≠ 0) :
    ∃ v : Fin n → ℝ, ∀ i : I, L i v ≠ 0 :=
  (dense_compl_iUnion_hyperplanes (n := n) (I := I) L hL (fun _ : I ↦ (0 : ℝ))).nonempty

/-- The identity map on `Fin n → ℝ` has `1` affine region. -/
theorem hasAffineRegions_id (n : ℕ) :
    HasAffineRegions (id : (Fin n → ℝ) → (Fin n → ℝ)) 1 := by
  refine ⟨continuous_id, 1, le_rfl, fun _ ↦ Set.univ, fun _ ↦ LinearMap.id, fun _ ↦ 0,
    fun _ ↦ isOpen_univ, fun _ ↦ convex_univ,
    fun _ ↦ ⟨0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by ext x; simp⟩,
    fun r₁ r₂ hne ↦ (hne (Subsingleton.elim r₁ r₂)).elim,
    ?_, fun _ x _ ↦ by simp⟩
  have huniv : (⋃ _ : Fin 1, (Set.univ : Set (Fin n → ℝ))) = Set.univ := by ext x; simp
  rw [huniv]
  exact dense_univ

/-- Composing a map with `R₂` affine regions after a map with `R₁` affine regions yields a map
with at most `R₂ * R₁` affine regions. -/
theorem HasAffineRegions.comp {n R₁ R₂ : ℕ} {f g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : HasAffineRegions f R₂) (hg : HasAffineRegions g R₁) :
    HasAffineRegions (f ∘ g) (R₂ * R₁) := by
  classical
  obtain ⟨hf_cont, m₂, hm₂, V, A₂, b₂, _, _, hVpoly, hVdisj, hVdense, hf_eq⟩ := hf
  obtain ⟨hg_cont, m₁, hm₁, U, A₁, b₁, hUopen, hUconv, hUpoly, hUdisj, hUdense, hg_eq⟩ := hg
  choose k₂ L₂ c₂ hVs_eq using hVpoly
  choose k₁ L₁ c₁ hUr_eq using hUpoly
  let I_nz := {p : Σ s : Fin m₂, Fin (k₂ s) // L₂ p.1 p.2 ≠ 0}
  obtain ⟨v, hv⟩ := exists_forall_linearMap_ne_zero
    (fun p : I_nz ↦ L₂ p.1.1 p.1.2) (fun p ↦ p.2)
  let T : Fin m₁ → (Fin n → ℝ) → (Fin n → ℝ) := fun r x ↦ A₁ r x + b₁ r
  let W : Fin m₁ × Fin m₂ → Set (Fin n → ℝ) := fun p ↦
    U p.1 ∩ {x : Fin n → ℝ | ∀ j : Fin (k₂ p.2),
      if (L₂ p.2 j).comp (A₁ p.1) ≠ 0 then
        c₂ p.2 j - L₂ p.2 j (b₁ p.1) < ((L₂ p.2 j).comp (A₁ p.1)) x
      else
        c₂ p.2 j < L₂ p.2 j (b₁ p.1) ∨
          (L₂ p.2 j (b₁ p.1) = c₂ p.2 j ∧ 0 < L₂ p.2 j v)}
  have hW_poly : ∀ p : Fin m₁ × Fin m₂,
      ∃ (k : ℕ) (L : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
        W p = {x : Fin n → ℝ | ∀ i : Fin k, c i < L i x} := by
    rintro ⟨r, s⟩
    by_cases hconst : ∀ j : Fin (k₂ s), (L₂ s j).comp (A₁ r) = 0 →
        c₂ s j < L₂ s j (b₁ r) ∨ (L₂ s j (b₁ r) = c₂ s j ∧ 0 < L₂ s j v)
    · refine ⟨k₁ r + k₂ s,
        Fin.addCases (L₁ r) (fun j ↦ if (L₂ s j).comp (A₁ r) ≠ 0 then
          (L₂ s j).comp (A₁ r) else 0),
        Fin.addCases (c₁ r) (fun j ↦ if (L₂ s j).comp (A₁ r) ≠ 0 then
          c₂ s j - L₂ s j (b₁ r) else -1), ?_⟩
      ext x
      simp only [W, hUr_eq r, Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [Fin.forall_fin_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
      by_cases hlj : (L₂ s j).comp (A₁ r) = 0
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h hlj).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h hlj).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h hlj).elim)]
        simp [hconst j hlj]
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlj).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hlj).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hlj).elim)]
    · refine ⟨1, fun _ ↦ 0, fun _ ↦ 1, ?_⟩
      ext x
      simp only [W, Set.mem_inter_iff, Set.mem_ofPred_eq, LinearMap.zero_apply,
        not_lt_of_ge zero_le_one, forall_const, iff_false, not_and, not_forall]
      intro _
      push Not at hconst
      obtain ⟨j, hlj, hle, hle2⟩ := hconst
      refine ⟨j, ?_⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ (h hlj).elim)]
      push Not
      exact ⟨hle, hle2⟩
  have hW_open : ∀ p, IsOpen (W p) := fun p ↦ by
    obtain ⟨k, L, c, hW⟩ := hW_poly p; rw [hW]; exact isOpen_openPolyhedron L c
  have hW_conv : ∀ p, Convex ℝ (W p) := fun p ↦ by
    obtain ⟨k, L, c, hW⟩ := hW_poly p; rw [hW]; exact convex_openPolyhedron L c
  have hray_fwd : ∀ (r : Fin m₁) (s : Fin m₂) (x : Fin n → ℝ),
      x ∈ W (r, s) →
        ∃ M : ℕ, ∀ m : ℕ, M ≤ m → T r x + (1 / ((m : ℝ) + 1)) • v ∈ V s := by
    intro r s x hxW
    have hfin : ∀ j : Fin (k₂ s), ∃ M_j : ℕ, ∀ m : ℕ, M_j ≤ m →
        c₂ s j < L₂ s j (T r x + (1 / ((m : ℝ) + 1)) • v) := by
      intro j
      have hj := hxW.2 j
      dsimp only at hj
      simp only [T, map_add, map_smul, smul_eq_mul]
      by_cases hlj : (L₂ s j).comp (A₁ r) = 0
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h hlj).elim)] at hj
        have hlin0 : L₂ s j (A₁ r x) = 0 := LinearMap.congr_fun hlj x
        rw [hlin0, zero_add]
        rcases hj with hlt | ⟨heq, hvpos⟩
        · have ht : Filter.Tendsto
              (fun m : ℕ ↦ L₂ s j (b₁ r) + (1 / ((m : ℝ) + 1)) * L₂ s j v)
              Filter.atTop (nhds (L₂ s j (b₁ r) + 0 * L₂ s j v)) :=
            tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.mul tendsto_const_nhds)
          rw [zero_mul, add_zero] at ht
          exact Filter.eventually_atTop.mp (ht.eventually (lt_mem_nhds hlt))
        · refine ⟨0, fun m _ ↦ ?_⟩
          have hpos : 0 < (1 / ((m : ℝ) + 1)) * L₂ s j v := by positivity
          linarith
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlj).elim), LinearMap.comp_apply,
          sub_lt_iff_lt_add] at hj
        have ht : Filter.Tendsto
            (fun m : ℕ ↦ L₂ s j (A₁ r x) + L₂ s j (b₁ r) + (1 / ((m : ℝ) + 1)) * L₂ s j v)
            Filter.atTop (nhds (L₂ s j (A₁ r x) + L₂ s j (b₁ r) + 0 * L₂ s j v)) :=
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.mul tendsto_const_nhds)
        rw [zero_mul, add_zero] at ht
        exact Filter.eventually_atTop.mp (ht.eventually (lt_mem_nhds hj))
    choose M_j hM_j using hfin
    refine ⟨Finset.univ.sup M_j, fun m hm ↦ ?_⟩
    rw [hVs_eq s]
    exact fun j ↦ hM_j j m (le_trans (Finset.le_sup (Finset.mem_univ j)) hm)
  let I_pull := {q : Σ (r : Fin m₁) (s : Fin m₂), Fin (k₂ s) //
    (L₂ q.2.1 q.2.2).comp (A₁ q.1) ≠ 0}
  have hdense_avoid : Dense {x : Fin n → ℝ | ∀ q : I_pull,
      ((L₂ q.1.2.1 q.1.2.2).comp (A₁ q.1.1)) x ≠
        c₂ q.1.2.1 q.1.2.2 - L₂ q.1.2.1 q.1.2.2 (b₁ q.1.1)} :=
    dense_compl_iUnion_hyperplanes
      (fun q : I_pull ↦ (L₂ q.1.2.1 q.1.2.2).comp (A₁ q.1.1))
      (fun q ↦ q.2)
      (fun q : I_pull ↦ c₂ q.1.2.1 q.1.2.2 - L₂ q.1.2.1 q.1.2.2 (b₁ q.1.1))
  have hray_bwd : ∀ (r : Fin m₁) (s : Fin m₂) (x : Fin n → ℝ),
      x ∈ U r →
      (∀ q : I_pull,
        ((L₂ q.1.2.1 q.1.2.2).comp (A₁ q.1.1)) x ≠
          c₂ q.1.2.1 q.1.2.2 - L₂ q.1.2.1 q.1.2.2 (b₁ q.1.1)) →
      (∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ T r x + (1 / ((m : ℝ) + 1)) • v ∈ V s) →
      x ∈ W (r, s) := by
    intro r s x hxU hx_avoid hinf
    refine ⟨hxU, fun j ↦ ?_⟩
    dsimp only
    have hle : c₂ s j ≤ L₂ s j (T r x) := by
      have ht : Filter.Tendsto
          (fun m : ℕ ↦ L₂ s j (T r x + (1 / ((m : ℝ) + 1)) • v))
          Filter.atTop (nhds (L₂ s j (T r x))) := by
        have hseq : Filter.Tendsto (fun m : ℕ ↦ T r x + (1 / ((m : ℝ) + 1)) • v)
            Filter.atTop (nhds (T r x + (0 : ℝ) • v)) :=
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.smul tendsto_const_nhds)
        rw [zero_smul, add_zero] at hseq
        exact (L₂ s j).continuous_of_finiteDimensional.continuousAt.tendsto.comp hseq
      refine ge_of_tendsto_of_frequently ht (Filter.frequently_atTop.mpr ?_)
      intro M
      obtain ⟨m, hm, hVm⟩ := hinf M
      rw [hVs_eq s] at hVm
      exact ⟨m, hm, (hVm j).le⟩
    by_cases hlj : (L₂ s j).comp (A₁ r) = 0
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h hlj).elim)]
      have hlin0 : L₂ s j (A₁ r x) = 0 := LinearMap.congr_fun hlj x
      have hle' : c₂ s j ≤ L₂ s j (b₁ r) := by
        simpa [T, map_add, hlin0] using hle
      rcases lt_or_eq_of_le hle' with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq.symm, ?_⟩
        obtain ⟨m, _, hVm⟩ := hinf 0
        rw [hVs_eq s] at hVm
        have hm := hVm j
        simp only [T, map_add, map_smul, smul_eq_mul, hlin0, zero_add, ← heq] at hm
        have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
        nlinarith
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlj).elim), LinearMap.comp_apply, sub_lt_iff_lt_add]
      have hne := hx_avoid ⟨⟨r, s, j⟩, hlj⟩
      simp only [LinearMap.comp_apply, ne_eq] at hne
      rw [eq_sub_iff_add_eq] at hne
      simp only [T, map_add] at hle
      exact lt_of_le_of_ne hle (Ne.symm hne)
  have hW_disj : Pairwise (Disjoint on W) := by
    rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ hne
    change Disjoint (W (r₁, s₁)) (W (r₂, s₂))
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hr : r₁ = r₂ := by
      by_contra hnr
      exact Set.disjoint_left.mp (hUdisj hnr) hx₁.1 hx₂.1
    subst hr
    have hs : s₁ ≠ s₂ := fun hns ↦ hne (congrArg (r₁, ·) hns)
    obtain ⟨x', hx'W, hx'av⟩ := hdense_avoid.inter_open_nonempty
      (W (r₁, s₁) ∩ W (r₁, s₂)) ((hW_open _).inter (hW_open _)) ⟨x, hx₁, hx₂⟩
    obtain ⟨M₁, hM₁⟩ := hray_fwd r₁ s₁ x' hx'W.1
    obtain ⟨M₂, hM₂⟩ := hray_fwd r₁ s₂ x' hx'W.2
    let m := max M₁ M₂
    exact Set.disjoint_left.mp (hVdisj hs) (hM₁ m (le_max_left _ _)) (hM₂ m (le_max_right _ _))
  have hW_dense : Dense (⋃ p : Fin m₁ × Fin m₂, W p) := by
    rw [dense_iff_inter_open]
    intro O hO hOne
    obtain ⟨x₀, hx₀O, hx₀U⟩ := hUdense.inter_open_nonempty O hO hOne
    obtain ⟨r, hx₀Ur⟩ := Set.mem_iUnion.mp hx₀U
    obtain ⟨x', ⟨hx'O, hx'Ur⟩, hx'av⟩ := hdense_avoid.inter_open_nonempty
      (O ∩ U r) (hO.inter (hUopen r)) ⟨x₀, hx₀O, hx₀Ur⟩
    let bad : Finset ℝ := (Finset.univ : Finset I_nz).image fun p ↦
      (c₂ p.1.1 p.1.2 - L₂ p.1.1 p.1.2 (T r x')) / L₂ p.1.1 p.1.2 v
    have hinj : Function.Injective (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) := by
      intro a b hab
      have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
      have h1 : (a : ℝ) + 1 = (b : ℝ) + 1 := by
        have := congrArg Inv.inv hab
        simpa using this
      exact Nat.cast_injective (add_right_cancel h1)
    have hfin_bad : ({m : ℕ | (1 : ℝ) / ((m : ℝ) + 1) ∈ bad}).Finite :=
      (bad.finite_toSet).preimage hinj.injOn
    obtain ⟨M₀, hM₀⟩ := hfin_bad.bddAbove
    have hmem_V : ∀ m : ℕ, M₀ + 1 ≤ m → T r x' + (1 / ((m : ℝ) + 1)) • v ∈ ⋃ s : Fin m₂, V s := by
      intro m hm
      have hnot_bad : (1 : ℝ) / ((m : ℝ) + 1) ∉ bad := fun hmem ↦ by
        have hle := hm.trans (hM₀ hmem)
        omega
      have hcl : T r x' + (1 / ((m : ℝ) + 1)) • v ∈ ⋃ s : Fin m₂, closure (V s) := by
        rw [← closure_iUnion_of_finite, hVdense.closure_eq]
        trivial
      obtain ⟨s, hs_cl⟩ := Set.mem_iUnion.mp hcl
      have hs_ne : (V s).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        simp [hempty] at hs_cl
      rw [hVs_eq s, closure_openPolyhedron_of_nonempty _ _ (by simpa [hVs_eq s] using hs_ne)]
        at hs_cl
      refine Set.mem_iUnion.mpr ⟨s, ?_⟩
      rw [hVs_eq s]
      intro j
      by_cases hlj0 : L₂ s j = 0
      · obtain ⟨y₀, hy₀⟩ := hs_ne
        rw [hVs_eq s] at hy₀
        have hy₀j := hy₀ j
        simp only [hlj0, LinearMap.zero_apply] at hy₀j ⊢
        exact hy₀j
      · refine lt_of_le_of_ne (hs_cl j) ?_
        intro heq
        apply hnot_bad
        refine Finset.mem_image.mpr ⟨⟨⟨s, j⟩, hlj0⟩, Finset.mem_univ _, ?_⟩
        have hvj := hv ⟨⟨s, j⟩, hlj0⟩
        simp only [map_add, map_smul, smul_eq_mul] at heq
        rw [div_eq_iff hvj]
        linarith
    let f_idx : {m : ℕ // M₀ + 1 ≤ m} → Fin m₂ := fun m ↦
      (Set.mem_iUnion.mp (hmem_V m.1 m.2)).choose
    obtain ⟨s, hs_inf⟩ := Finite.exists_infinite_fiber f_idx
    have hx'W : x' ∈ W (r, s) := by
      refine hray_bwd r s x' hx'Ur hx'av fun M ↦ ?_
      have hsub_inf : ((f_idx ⁻¹' {s}).image Subtype.val).Infinite :=
        (Set.infinite_coe_iff.mp hs_inf).image Subtype.val_injective.injOn
      obtain ⟨m, hm_mem, hm_gt⟩ := hsub_inf.exists_gt M
      obtain ⟨⟨m', hm'⟩, hfs, rfl⟩ := hm_mem
      refine ⟨m', hm_gt.le, ?_⟩
      have hspec := (Set.mem_iUnion.mp (hmem_V m' hm')).choose_spec
      change T r x' + (1 / ((m' : ℝ) + 1)) • v ∈ V (f_idx ⟨m', hm'⟩) at hspec
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hfs
      rwa [hfs] at hspec
    exact ⟨x', hx'O, Set.mem_iUnion.mpr ⟨(r, s), hx'W⟩⟩
  have hW_eq : ∀ p : Fin m₁ × Fin m₂, ∀ x ∈ W p,
      (f ∘ g) x = (A₂ p.2 ∘ₗ A₁ p.1) x + (A₂ p.2 (b₁ p.1) + b₂ p.2) := by
    rintro ⟨r, s⟩ x hxW
    obtain ⟨x', hx'W, _⟩ := hdense_avoid.inter_open_nonempty
      (W (r, s)) (hW_open (r, s)) ⟨x, hxW⟩
    obtain ⟨M, hM⟩ := hray_fwd r s x' hx'W
    have hVs_ne : (V s).Nonempty := ⟨_, hM M le_rfl⟩
    have hcl : T r x ∈ closure (V s) := by
      rw [hVs_eq s, closure_openPolyhedron_of_nonempty _ _ (by simpa [hVs_eq s] using hVs_ne)]
      intro j
      have hj := hxW.2 j
      dsimp only at hj
      simp only [T, map_add]
      by_cases hlj : (L₂ s j).comp (A₁ r) = 0
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h hlj).elim)] at hj
        have hlin0 : L₂ s j (A₁ r x) = 0 := LinearMap.congr_fun hlj x
        rw [hlin0, zero_add]
        rcases hj with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.ge
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlj).elim), LinearMap.comp_apply,
          sub_lt_iff_lt_add] at hj
        exact hj.le
    have hf_cl : f (T r x) = A₂ s (T r x) + b₂ s := by
      have heqOn : Set.EqOn f (fun y ↦ A₂ s y + b₂ s) (closure (V s)) :=
        Set.EqOn.closure (fun y hy ↦ hf_eq s y hy) hf_cont
          ((A₂ s).continuous_of_finiteDimensional.add continuous_const)
      exact heqOn hcl
    simp only [Function.comp_apply, hg_eq r x hxW.1]
    change f (T r x) = _
    rw [hf_cl]
    simp only [T, LinearMap.comp_apply, map_add]
    abel
  let e : Fin (m₁ * m₂) ≃ Fin m₁ × Fin m₂ :=
    (finCongr (by simp [Fintype.card_prod])).trans
      (Fintype.equivFin (Fin m₁ × Fin m₂)).symm
  refine ⟨hf_cont.comp hg_cont, m₁ * m₂, ?_, fun i ↦ W (e i),
    fun i ↦ A₂ (e i).2 ∘ₗ A₁ (e i).1, fun i ↦ A₂ (e i).2 (b₁ (e i).1) + b₂ (e i).2,
    fun i ↦ hW_open (e i), fun i ↦ hW_conv (e i), fun i ↦ hW_poly (e i),
    fun i₁ i₂ hne ↦ hW_disj (e.injective.ne hne), ?_, fun i x hx ↦ hW_eq (e i) x hx⟩
  · calc m₁ * m₂ ≤ R₁ * R₂ := Nat.mul_le_mul hm₁ hm₂
      _ = R₂ * R₁ := Nat.mul_comm R₁ R₂
  · convert hW_dense using 1
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨p, hp⟩ ↦ ⟨e.symm p, by simpa using hp⟩⟩

/-- A single-timestep tropical UltraLIF layer map
`x ↦ W_out · max(log τ₀, W x)` has at most `regionCountBound h n` affine regions. -/
theorem hasAffineRegions_tropicalStep {h n : ℕ} (Wout : Matrix (Fin n) (Fin h) ℝ)
    (W : Fin h → Fin n → ℝ) (τ₀ : ℝ) :
    HasAffineRegions
      (fun x : Fin n → ℝ ↦ fun i : Fin n ↦
        ∑ j : Fin h, Wout i j * tropicalHiddenPotential τ₀ W x j)
      (regionCountBound h n) := by
  classical
  have hcont : Continuous (fun x : Fin n → ℝ ↦ fun i : Fin n ↦
      ∑ j : Fin h, Wout i j * tropicalHiddenPotential τ₀ W x j) := by
    refine continuous_pi fun i ↦ ?_
    simpa [Finset.sum_eq_multiset_sum] using
      continuous_multiset_sum (Finset.univ : Finset (Fin h)).val fun j _ ↦
        continuous_const.mul (continuous_const.max (by
          simpa [Finset.sum_eq_multiset_sum] using
            continuous_multiset_sum (Finset.univ : Finset (Fin n)).val fun k _ ↦
              continuous_const.mul (continuous_apply k)))
  let I_nz := {j : Fin h // (neuronArrangement W τ₀ j).1 ≠ 0 ∨ (neuronArrangement W τ₀ j).2 ≠ 0}
  let A_nz : I_nz → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ := fun j ↦ neuronArrangement W τ₀ j.1
  let m := Fintype.card (HyperplaneArrangement.FaceOfDim A_nz n)
  have hm : m ≤ regionCountBound h n := by
    have hbuck := HyperplaneArrangement.card_faceOfDim_top_le A_nz
    have hfin : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    have hcard : @Fintype.card I_nz (Fintype.ofFinite I_nz) = Fintype.card I_nz := by
      rw [Subsingleton.elim (Fintype.ofFinite I_nz) inferInstance]
    have hbuck' : m ≤ ∑ k ∈ Finset.range (n + 1), (Fintype.card I_nz).choose k := by
      simpa only [m, hfin, hcard] using hbuck
    have hle_h : Fintype.card I_nz ≤ h := by
      simpa using Fintype.card_subtype_le
        (fun j : Fin h ↦ (neuronArrangement W τ₀ j).1 ≠ 0 ∨ (neuronArrangement W τ₀ j).2 ≠ 0)
    calc m ≤ ∑ k ∈ Finset.range (n + 1), (Fintype.card I_nz).choose k := hbuck'
      _ ≤ ∑ k ∈ Finset.range (n + 1), h.choose k :=
          Finset.sum_le_sum fun k _ ↦ Nat.choose_le_choose k hle_h
      _ = regionCountBound h n := sum_choose_range_eq_regionCountBound h n
  let e : Fin m ≃ HyperplaneArrangement.FaceOfDim A_nz n := (Fintype.equivFin _).symm
  let eI : Fin (Fintype.card I_nz) ≃ I_nz := (Fintype.equivFin I_nz).symm
  let toFinDim : HyperplaneArrangement.FaceOfDim A_nz n →
      HyperplaneArrangement.FaceOfDim A_nz (Module.finrank ℝ (Fin n → ℝ)) := fun F ↦
    ⟨F.1, F.2.trans (Module.finrank_fin_fun ℝ).symm⟩
  let signScalar : Fin m → I_nz → ℝ := fun r j ↦
    if HyperplaneArrangement.signOfFace A_nz (e r).1 j = 1 then 1 else -1
  let L_neuron : Fin m → Fin h → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun r j ↦
    if hj : (neuronArrangement W τ₀ j).1 ≠ 0 ∨ (neuronArrangement W τ₀ j).2 ≠ 0 then
      if HyperplaneArrangement.signOfFace A_nz (e r).1 ⟨j, hj⟩ = 1 then
        neuronLinearForm W j
      else 0
    else 0
  let d_neuron : Fin m → Fin h → ℝ := fun r j ↦
    if hj : (neuronArrangement W τ₀ j).1 ≠ 0 ∨ (neuronArrangement W τ₀ j).2 ≠ 0 then
      if HyperplaneArrangement.signOfFace A_nz (e r).1 ⟨j, hj⟩ = 1 then 0 else Real.log τ₀
    else 0
  refine ⟨hcont, ?_⟩
  refine ⟨m, hm, fun r ↦ (e r).1.1,
    fun r ↦ LinearMap.pi fun i : Fin n ↦ ∑ j : Fin h, Wout i j • L_neuron r j,
    fun r i ↦ ∑ j : Fin h, Wout i j * d_neuron r j,
    fun r ↦ HyperplaneArrangement.isOpen_faceOfDim A_nz (toFinDim (e r)),
    fun r ↦ (e r).1.2.convex,
    fun r ↦ ⟨Fintype.card I_nz,
      fun q ↦ signScalar r (eI q) • (A_nz (eI q)).1,
      fun q ↦ signScalar r (eI q) * (A_nz (eI q)).2, ?_⟩,
    fun r₁ r₂ hne ↦ (e r₁).1.2.disjoint_of_ne (e r₂).1.2
      (fun h ↦ hne (e.injective (HyperplaneArrangement.FaceOfDim.ext
        (HyperplaneArrangement.Face.ext h)))),
    ?_, ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, LinearMap.smul_apply, smul_eq_mul]
    rw [← HyperplaneArrangement.faceOfSign_signOfFace A_nz (e r).1,
      HyperplaneArrangement.mem_faceOfSign_iff, funext_iff]
    constructor
    · intro hsig q
      have hsq := hsig (eI q)
      have hnz : HyperplaneArrangement.signOfFace A_nz (e r).1 (eI q) ≠ 0 := by
        obtain ⟨x₀, hx₀⟩ := (e r).1.2.1
        have hc := HyperplaneArrangement.faceOfDim_subset_complement A_nz
          (fun j ↦ j.2) (toFinDim (e r)) hx₀ (eI q)
        rw [HyperplaneArrangement.signOfFace_eq_signVector hx₀,
          HyperplaneArrangement.signVector_apply]
        exact sign_ne_zero.mpr hc
      simp only [HyperplaneArrangement.signVector_apply] at hsq
      dsimp only [signScalar]
      cases hσ : HyperplaneArrangement.signOfFace A_nz (e r).1 (eI q) with
      | zero => exact (hnz hσ).elim
      | pos =>
        rw [hσ, SignType.pos_eq_one] at hsq
        rw [SignType.pos_eq_one, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          one_mul, one_mul]
        have hev : 0 < HyperplaneArrangement.eval (A_nz (eI q)) x :=
          sign_eq_one_iff.mp hsq
        rw [HyperplaneArrangement.eval_def, sub_pos] at hev
        exact hev
      | neg =>
        rw [hσ] at hsq
        rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), neg_mul, neg_mul]
        rw [SignType.neg_eq_neg_one] at hsq
        have hev : HyperplaneArrangement.eval (A_nz (eI q)) x < 0 :=
          sign_eq_neg_one_iff.mp hsq
        rw [HyperplaneArrangement.eval_def, sub_neg] at hev
        linarith
    · intro hineq j
      have hq := hineq (eI.symm j)
      simp only [Equiv.apply_symm_apply] at hq
      have hnz : HyperplaneArrangement.signOfFace A_nz (e r).1 j ≠ 0 := by
        obtain ⟨x₀, hx₀⟩ := (e r).1.2.1
        have hc := HyperplaneArrangement.faceOfDim_subset_complement A_nz
          (fun q ↦ q.2) (toFinDim (e r)) hx₀ j
        rw [HyperplaneArrangement.signOfFace_eq_signVector hx₀,
          HyperplaneArrangement.signVector_apply]
        exact sign_ne_zero.mpr hc
      simp only [HyperplaneArrangement.signVector_apply]
      dsimp only [signScalar] at hq
      cases hσ : HyperplaneArrangement.signOfFace A_nz (e r).1 j with
      | zero => exact (hnz hσ).elim
      | pos =>
        rw [hσ, SignType.pos_eq_one, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          one_mul, one_mul] at hq
        rw [SignType.pos_eq_one]
        exact sign_eq_one_iff.mpr (by rw [HyperplaneArrangement.eval_def, sub_pos]; exact hq)
      | neg =>
        rw [hσ, SignType.neg_eq_neg_one,
          ite_eq_right_iff.mpr (fun h ↦ by norm_num at h), neg_mul, neg_mul] at hq
        rw [SignType.neg_eq_neg_one]
        exact sign_eq_neg_one_iff.mpr
          (by rw [HyperplaneArrangement.eval_def, sub_neg]; linarith)
  · let I_lin := {j : I_nz // (A_nz j).1 ≠ 0}
    have hdense := dense_compl_iUnion_hyperplanes
      (fun q : I_lin ↦ (A_nz q.1).1) (fun q ↦ q.2) (fun q ↦ (A_nz q.1).2)
    refine hdense.mono fun x hx ↦ ?_
    have hx_all : ∀ j : I_nz, HyperplaneArrangement.eval (A_nz j) x ≠ 0 := by
      intro j
      by_cases hj1 : (A_nz j).1 = 0
      · have hj2 : (A_nz j).2 ≠ 0 := j.2.resolve_left (not_not.mpr hj1)
        rw [HyperplaneArrangement.eval_def, hj1, LinearMap.zero_apply, zero_sub, neg_ne_zero]
        exact hj2
      · rw [HyperplaneArrangement.eval_def, sub_ne_zero]
        exact hx ⟨j, hj1⟩
    let F : HyperplaneArrangement.FaceOfDim A_nz n :=
      ⟨HyperplaneArrangement.faceAt A_nz x,
        (HyperplaneArrangement.faceDim_faceAt_of_mem_complement A_nz hx_all).trans
          (Module.finrank_fin_fun ℝ)⟩
    refine Set.mem_iUnion.mpr ⟨e.symm F, ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact HyperplaneArrangement.self_mem_faceOfPoint A_nz x
  · intro r x hx
    ext i
    simp only [Pi.add_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    dsimp only [L_neuron, d_neuron]
    split_ifs with hj hpos
    · have hsig : HyperplaneArrangement.signVector A_nz x ⟨j, hj⟩ =
          HyperplaneArrangement.signOfFace A_nz (e r).1 ⟨j, hj⟩ :=
        congrFun (HyperplaneArrangement.signOfFace_eq_signVector hx).symm ⟨j, hj⟩
      simp only [HyperplaneArrangement.signVector_apply] at hsig
      rw [add_zero, neuronLinearForm_apply, tropicalHiddenPotential_apply, max_eq_right_iff]
      rw [hpos, sign_eq_one_iff] at hsig
      have hev : 0 < HyperplaneArrangement.eval (A_nz ⟨j, hj⟩) x := hsig
      simp only [A_nz, eval_neuronArrangement, sub_pos] at hev
      exact hev.le
    · have hsig : HyperplaneArrangement.signVector A_nz x ⟨j, hj⟩ =
          HyperplaneArrangement.signOfFace A_nz (e r).1 ⟨j, hj⟩ :=
        congrFun (HyperplaneArrangement.signOfFace_eq_signVector hx).symm ⟨j, hj⟩
      simp only [HyperplaneArrangement.signVector_apply] at hsig
      rw [LinearMap.zero_apply, zero_add, tropicalHiddenPotential_apply, max_eq_left_iff]
      have hnz : HyperplaneArrangement.signOfFace A_nz (e r).1 ⟨j, hj⟩ ≠ 0 := by
        have hc := HyperplaneArrangement.faceOfDim_subset_complement A_nz
          (fun q ↦ q.2) (toFinDim (e r)) hx ⟨j, hj⟩
        rw [← hsig]
        exact sign_ne_zero.mpr hc
      have hneg : HyperplaneArrangement.signOfFace A_nz (e r).1 ⟨j, hj⟩ = -1 := by
        cases hσ : HyperplaneArrangement.signOfFace A_nz (e r).1 ⟨j, hj⟩ with
        | zero => exact (hnz hσ).elim
        | pos => exact (hpos hσ).elim
        | neg => rfl
      rw [hneg, sign_eq_neg_one_iff] at hsig
      have hev : HyperplaneArrangement.eval (A_nz ⟨j, hj⟩) x < 0 := hsig
      simp only [A_nz, eval_neuronArrangement, sub_neg] at hev
      exact hev.le
    · rw [LinearMap.zero_apply, add_zero]
      push Not at hj
      have hlog0 : Real.log τ₀ = 0 := hj.2
      have hsum0 : ∑ k : Fin n, W j k * x k = 0 := by
        have hj1 : neuronLinearForm W j = 0 := hj.1
        rw [← neuronLinearForm_apply, hj1, LinearMap.zero_apply]
      simp [tropicalHiddenPotential_apply, hlog0, hsum0]

/-- **Exponential Growth** (`prop:app-temporal-expressivity`): if each single-timestep map
`φ t : (Fin n → ℝ) → (Fin n → ℝ)` has at most `regionCountBound h n` affine regions, then the
`T`-step composition `Nat.rec id (fun t acc ↦ φ t ∘ acc) T` has at most `(regionCountBound h n) ^ T`
affine regions. -/
theorem hasAffineRegions_iter {h n : ℕ} (φ : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (T : ℕ)
    (hφ : ∀ t < T, HasAffineRegions (φ t) (regionCountBound h n)) :
    HasAffineRegions (Nat.rec id (fun t acc ↦ φ t ∘ acc) T) ((regionCountBound h n) ^ T) := by
  induction T with
  | zero => simpa using hasAffineRegions_id n
  | succ T ih =>
    have hT := ih (fun t ht ↦ hφ t (Nat.lt_succ_of_lt ht))
    have hstep := hφ T (Nat.lt_succ_self T)
    simpa [pow_succ'] using hstep.comp hT

end Papers.arxiv_2602_11206
