module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Nurisso, Pierrick Leroy, Giovanni
   Petri, Francesco Vaccarino, "Topology and Geometry of the Learning Space of ReLU Networks:
   Connectivity and Singularities", arXiv:2602.00693 (v1), https://arxiv.org/abs/2602.00693.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00693.Defs
public import Papers.arxiv_2602_00693.ConservationLaws
public import Papers.arxiv_2602_00693.Singularities
public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Analysis.Matrix.EuclideanLin
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singularity Invariance and Unreachability Dynamics on `FeedForwardDAG`

Formalization of Proposition 5 (`prop:sing_invariant`) and Proposition 7 (`prop:no_reach`) from
`arXiv:2602.00693v1` (*Topology and Geometry of the Learning Space of ReLU Networks: Connectivity
and Singularities*), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Homogeneous activations & crossing-edge sensitivity**: `isPosHomogeneous_zero`,
   `isPosHomogeneous_eq_relu_comb`, `isPosHomogeneous_lipschitzWith`, `crossEdges`, `crossSumAbs`,
   `evalNode_eq_zero_of_isDisconnectedHiddenSet`, zero gradient / Clarke subgradient on
   `crossEdges`, `isLocallyLipschitzAt_empiricalLoss`, and quantitative crossing-edge bounds.
2. **Proposition 5 (`prop:sing_invariant`)**: `isDisconnectedHiddenSet_of_clarkeGradientFlow`,
   `isDisconnectedHiddenSet_of_gradientFlow`, and `isSingularity_of_clarkeGradientFlow`.
3. **Proposition 7 (`prop:no_reach`)**: smooth `ContDiff ℝ 2` Kunin Hessian / Dyson series
   (`hessianOp_rescalingTangent_add`, `invariantJacobian_mul_hessianMatrix_add`,
   `hasDerivWithinAt_invariantJacobian_gradientFlow`,
   `invariantJacobian_gradientFlow_eq_mul_dysonSeries`,
   `rank_invariantJacobian_eq_of_smoothGradientFlow`) and nonsmooth `IsPosHomogeneous` Clarke
   subgradient flow (`rank_invariantJacobian_eq_of_clarkeGradientFlow`).

## Source correspondence

- `main.tex` (`arXiv:2602.00693v1`, Sections 3.3 and Appendix F).
-/

public section

open Finset Matrix Relation Set SimpleGraph VariationalAnalysis Filter
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2602_00693

/-- Scoped `Fintype` instance on output vertices `G.outputs` induced by `[Fintype V]`. -/
noncomputable scoped instance instFintypeOutputs {V : Type*} [Fintype V]
    (G : FeedForwardDAG V) : Fintype {v : V // v ∈ G.outputs} := by
  classical
  exact Subtype.fintype _

/-! ### 1. Positively Homogeneous Activations and Crossing-Edge Sensitivity -/

section HomogeneousAndCrossEdges

universe u
variable {V : Type u}

private lemma wf_transGen_adj [Finite V] (G : FeedForwardDAG V) :
    WellFounded (fun u v : V ↦ TransGen G.graph.Adj u v) :=
  have : IsTrans V (TransGen G.graph.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  have : Std.Irrefl (TransGen G.graph.Adj) := ⟨G.acyclic⟩
  Finite.wellFounded_of_trans_of_irrefl _

/-- Every positively homogeneous activation satisfies `σ 0 = 0`. -/
theorem isPosHomogeneous_zero {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ) : σ 0 = 0 := by
  simpa using (isPosHomogeneous_def σ).mp hσ 0 le_rfl 0

/-- Every positively homogeneous activation decomposes as a linear combination of positive and
negative parts: `σ z = max z 0 * σ 1 + max (-z) 0 * σ (-1)`. -/
theorem isPosHomogeneous_eq_relu_comb {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ) (z : ℝ) :
    σ z = max z 0 * σ 1 + max (-z) 0 * σ (-1) := by
  have hσ' := (isPosHomogeneous_def σ).mp hσ
  rcases le_total 0 z with hz | hz
  · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), zero_mul, add_zero]
    simpa [mul_one] using hσ' z hz 1
  · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz), zero_mul, zero_add]
    simpa [mul_neg, mul_one] using hσ' (-z) (neg_nonneg.mpr hz) (-1)

/-- Every positively homogeneous activation is globally Lipschitz with sharp constant
`max ‖σ 1‖₊ ‖σ (-1)‖₊`. -/
theorem isPosHomogeneous_lipschitzWith {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ) :
    LipschitzWith (max ‖σ 1‖₊ ‖σ (-1)‖₊) σ := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, Real.dist_eq, isPosHomogeneous_eq_relu_comb hσ x,
    isPosHomogeneous_eq_relu_comb hσ y]
  set K : ℝ := (max ‖σ 1‖₊ ‖σ (-1)‖₊ : ℝ)
  have hK1 : |σ 1| ≤ K := by simp [K, Real.norm_eq_abs]
  have hKm1 : |σ (-1)| ≤ K := by simp [K, Real.norm_eq_abs]
  have h3 : |max x 0 - max y 0| + |max (-x) 0 - max (-y) 0| = |x - y| := by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · simp [hx, hy]
    · rw [max_eq_left hx, max_eq_right hy, max_eq_right (neg_nonpos.mpr hx),
        max_eq_left (neg_nonneg.mpr hy), sub_zero, zero_sub, abs_neg,
        abs_of_nonneg hx, abs_of_nonneg (neg_nonneg.mpr hy),
        abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]; ring
    · rw [max_eq_right hx, max_eq_left hy, max_eq_left (neg_nonneg.mpr hx),
        max_eq_right (neg_nonpos.mpr hy), zero_sub, abs_neg, sub_zero,
        abs_of_nonneg hy, abs_of_nonneg (neg_nonneg.mpr hx), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hx.trans hy))]; ring
    · rw [max_eq_right hx, max_eq_right hy, max_eq_left (neg_nonneg.mpr hx),
        max_eq_left (neg_nonneg.mpr hy), sub_self, abs_zero, zero_add,
        show -x - -y = -(x - y) by ring, abs_neg]
  calc |max x 0 * σ 1 + max (-x) 0 * σ (-1) - (max y 0 * σ 1 + max (-y) 0 * σ (-1))|
      = |(max x 0 - max y 0) * σ 1 + (max (-x) 0 - max (-y) 0) * σ (-1)| := by ring_nf
    _ ≤ |(max x 0 - max y 0) * σ 1| + |(max (-x) 0 - max (-y) 0) * σ (-1)| := abs_add_le _ _
    _ ≤ |max x 0 - max y 0| * K + |max (-x) 0 - max (-y) 0| * K := by rw [abs_mul, abs_mul]; gcongr
    _ = K * |x - y| := by rw [← add_mul, h3, mul_comm]

/-- Every positively homogeneous activation is continuous. -/
theorem isPosHomogeneous_continuous {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ) : Continuous σ :=
  (isPosHomogeneous_lipschitzWith hσ).continuous

/-- Set of edges crossing between a hidden neuron subset `W` and its complement `V \ W`. -/
def crossEdges (G : FeedForwardDAG V) (W : Set (Hidden G)) : Set (Edge G) :=
  {e : Edge G | (∃ u ∈ W, u.val = e.src) ↔ ¬ ∃ v ∈ W, v.val = e.dst}

theorem crossEdges_def (G : FeedForwardDAG V) (W : Set (Hidden G)) :
    crossEdges G W =
      {e : Edge G | (∃ u ∈ W, u.val = e.src) ↔ ¬ ∃ v ∈ W, v.val = e.dst} := by rfl

@[simp, grind =]
theorem mem_crossEdges_iff {G : FeedForwardDAG V} {W : Set (Hidden G)} {e : Edge G} :
    e ∈ crossEdges G W ↔ ((∃ u ∈ W, u.val = e.src) ↔ ¬ ∃ v ∈ W, v.val = e.dst) := Iff.rfl

theorem isDisconnectedHiddenSet_iff_crossEdges (G : FeedForwardDAG V) (θ : Edge G → ℝ)
    (W : Set (Hidden G)) :
    IsDisconnectedHiddenSet G θ W ↔ W.Nonempty ∧ ∀ e ∈ crossEdges G W, θ e = 0 := by
  rw [isDisconnectedHiddenSet_def]; rfl

/-- Sum `∑_{e ∈ crossEdges G W} |θ e|` of absolute weights on edges crossing `W`. -/
noncomputable def crossSumAbs [Fintype V] (G : FeedForwardDAG V) (W : Set (Hidden G))
    (θ : Edge G → ℝ) : ℝ :=
  let _ := Classical.propDecidable
  ∑ e ∈ Finset.univ.filter (· ∈ crossEdges G W), |θ e|

theorem crossSumAbs_def [Fintype V] (G : FeedForwardDAG V) (W : Set (Hidden G))
    (θ : Edge G → ℝ) :
    crossSumAbs G W θ =
      let _ := Classical.propDecidable
      ∑ e ∈ Finset.univ.filter (· ∈ crossEdges G W), |θ e| := by rfl

theorem crossSumAbs_nonneg [Fintype V] (G : FeedForwardDAG V) (W : Set (Hidden G))
    (θ : Edge G → ℝ) : 0 ≤ crossSumAbs G W θ :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem crossSumAbs_eq_zero_iff [Fintype V] (G : FeedForwardDAG V) (W : Set (Hidden G))
    (θ : Edge G → ℝ) : crossSumAbs G W θ = 0 ↔ ∀ e ∈ crossEdges G W, θ e = 0 := by
  classical
  rw [crossSumAbs_def]
  convert Finset.sum_eq_zero_iff_of_nonneg (fun (e : Edge G) _ ↦ abs_nonneg (θ e))
  simp [Finset.mem_filter]

theorem abs_le_crossSumAbs [Fintype V] (G : FeedForwardDAG V) (W : Set (Hidden G))
    (θ : Edge G → ℝ) {e : Edge G} (he : e ∈ crossEdges G W) : |θ e| ≤ crossSumAbs G W θ := by
  classical
  rw [crossSumAbs_def]
  refine Finset.single_le_sum (f := fun e' : Edge G ↦ |θ e'|) (fun _ _ ↦ abs_nonneg _) ?_
  convert Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩

theorem continuous_crossSumAbs [Fintype V] (G : FeedForwardDAG V) (W : Set (Hidden G)) :
    Continuous (crossSumAbs G W) := by
  rw [funext (crossSumAbs_def G W)]; dsimp only; fun_prop

theorem isDisconnectedHiddenSet_iff_crossSumAbs [Fintype V] (G : FeedForwardDAG V)
    (θ : Edge G → ℝ) (W : Set (Hidden G)) :
    IsDisconnectedHiddenSet G θ W ↔ W.Nonempty ∧ crossSumAbs G W θ = 0 := by
  rw [isDisconnectedHiddenSet_iff_crossEdges, crossSumAbs_eq_zero_iff]

private lemma evalNode_eq_zero_of_crossEdges_in [Fintype V] (G : FeedForwardDAG V)
    {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (θ : Edge G → ℝ) (W : Set (Hidden G))
    (hcut_in : ∀ e : Edge G, (¬ ∃ u ∈ W, u.val = e.src) → (∃ v ∈ W, v.val = e.dst) → θ e = 0)
    (x : {v : V // v ∈ G.inputs} → ℝ) :
    ∀ y : V, (∃ w ∈ W, w.val = y) → evalNode G σ θ x y = 0 := by
  intro y
  refine (wf_transGen_adj G).induction (C := fun y ↦
    (∃ w ∈ W, w.val = y) → evalNode G σ θ x y = 0) y fun v ih ⟨w, hwW, hwv⟩ ↦ ?_
  rw [evalNode_of_mem_hidden G σ θ x (hwv ▸ w.notMem_inputs) (hwv ▸ w.notMem_outputs)]
  have hpre : preact G σ θ x v = 0 := by
    rw [preact_def]; refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with hu
    · by_cases huW : ∃ u' ∈ W, u'.val = u
      · rw [ih u (.single hu) huW, mul_zero]
      · rw [hcut_in ⟨u, v, hu⟩ huW ⟨w, hwW, hwv⟩, zero_mul]
    · rfl
  rw [hpre, hσ0]

/-- **Appendix F.1 (`L1236`)**: if `σ` is positively homogeneous and `W` is disconnected at `θ`,
then every neuron `w ∈ W` has zero activation `evalNode G σ θ x w.val = 0`. -/
theorem evalNode_eq_zero_of_isDisconnectedHiddenSet [Fintype V] (G : FeedForwardDAG V)
    {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ) {θ : Edge G → ℝ} {W : Set (Hidden G)}
    (hW : IsDisconnectedHiddenSet G θ W) (x : {v : V // v ∈ G.inputs} → ℝ)
    {w : Hidden G} (hw : w ∈ W) : evalNode G σ θ x w.val = 0 :=
  evalNode_eq_zero_of_crossEdges_in G (isPosHomogeneous_zero hσ) θ W
    (fun e hu hv ↦ ((isDisconnectedHiddenSet_def G θ W).mp hW).2 e
      (iff_of_false hu (not_not.mpr hv))) x w.val ⟨w, hw, rfl⟩

/-- **Appendix F.1 (`L1220–1237`)**: if `W` is disconnected at `θ`, updating any crossing edge
`e₀ ∈ crossEdges G W` to an arbitrary real value `t` leaves `forwardMap G σ · x` invariant. -/
theorem forwardMap_update_crossEdge_eq_of_isDisconnectedHiddenSet [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ) {θ : Edge G → ℝ}
    {W : Set (Hidden G)} (hW : IsDisconnectedHiddenSet G θ W) {e₀ : Edge G}
    (he₀ : e₀ ∈ crossEdges G W) (t : ℝ) (x : {v : V // v ∈ G.inputs} → ℝ) :
    forwardMap G σ (Function.update θ e₀ t) x = forwardMap G σ θ x := by
  have hcut := ((isDisconnectedHiddenSet_def G θ W).mp hW).2
  let θ' := Function.update θ e₀ t
  have hnot : ∀ y : V, (¬ ∃ w ∈ W, w.val = y) → evalNode G σ θ' x y = evalNode G σ θ x y := by
    intro y
    refine (wf_transGen_adj G).induction (C := fun y ↦
      (¬ ∃ w ∈ W, w.val = y) → evalNode G σ θ' x y = evalNode G σ θ x y) y fun v ih hvW ↦ ?_
    by_cases hvi : v ∈ G.inputs
    · simp [hvi]
    · have hpre : preact G σ θ' x v = preact G σ θ x v := by
        rw [preact_def, preact_def]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        split_ifs with hu
        · let e : Edge G := ⟨u, v, hu⟩
          by_cases huW : ∃ u' ∈ W, u'.val = u
          · have hθe : θ e = 0 := hcut e (mem_crossEdges_iff.mpr (iff_of_true huW hvW))
            have hzeroL : θ' e * evalNode G σ θ' x u = 0 := by
              by_cases hee₀ : e = e₀
              · refine mul_eq_zero_of_right _ (evalNode_eq_zero_of_crossEdges_in G
                  (isPosHomogeneous_zero hσ) θ' W (fun e' hu' hv' ↦ ?_) x u huW)
                have he'_ne : e' ≠ e₀ := fun heq ↦ hvW (by rwa [heq, ← hee₀] at hv')
                rw [show θ' e' = θ e' from Function.update_of_ne he'_ne t θ]
                exact hcut e' (iff_of_false hu' (not_not.mpr hv'))
              · rw [show θ' e = θ e from Function.update_of_ne hee₀ t θ, hθe, zero_mul]
            rw [hzeroL, hθe, zero_mul]
          · have he_ne : e ≠ e₀ := fun heq ↦ huW ((mem_crossEdges_iff.mp (heq ▸ he₀)).mpr hvW)
            rw [show θ' e = θ e from Function.update_of_ne he_ne t θ, ih u (.single hu) huW]
        · rfl
      by_cases hvo : v ∈ G.outputs
      · simp [evalNode_of_mem_outputs _ _ _ _ hvo, hpre]
      · simp [evalNode_of_mem_hidden _ _ _ _ hvi hvo, hpre]
  ext v; rw [forwardMap_def, forwardMap_def]
  exact hnot v.1 fun ⟨w, _, hwv⟩ ↦ w.notMem_outputs (hwv ▸ v.2)

theorem empiricalLoss_update_crossEdge_eq_of_isDisconnectedHiddenSet [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ)
    (x : ι → {v : V // v ∈ G.inputs} → ℝ) (y : ι → {v : V // v ∈ G.outputs} → ℝ)
    (ℓ : ({v : V // v ∈ G.outputs} → ℝ) → ({v : V // v ∈ G.outputs} → ℝ) → ℝ)
    {θ : Edge G → ℝ} {W : Set (Hidden G)} (hW : IsDisconnectedHiddenSet G θ W)
    {e₀ : Edge G} (he₀ : e₀ ∈ crossEdges G W) (t : ℝ) :
    empiricalLoss G σ x y ℓ (Function.update θ e₀ t) = empiricalLoss G σ x y ℓ θ := by
  simp only [empiricalLoss_def,
    forwardMap_update_crossEdge_eq_of_isDisconnectedHiddenSet G hσ hW he₀ t]

private lemma inner_toLp_single_one [Fintype V] [DecidableEq V] {G : FeedForwardDAG V}
    (g : EuclideanSpace ℝ (Edge G)) (e₀ : Edge G) :
    ⟪g, WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) e₀ (1 : ℝ))⟫_ℝ = g.ofLp e₀ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single e₀]
  · simp
  · intro e _ he; simp [he]
  · intro h; exact False.elim (h (Finset.mem_univ e₀))

/-- Instantaneous Fréchet derivative vanishing on crossing edges at a disconnected set `W`. -/
theorem hasFDerivAt_crossEdge_eq_zero_of_isDisconnectedHiddenSet [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ)
    (x : ι → {v : V // v ∈ G.inputs} → ℝ) (y : ι → {v : V // v ∈ G.outputs} → ℝ)
    (ℓ : ({v : V // v ∈ G.outputs} → ℝ) → ({v : V // v ∈ G.outputs} → ℝ) → ℝ)
    {df : (Edge G → ℝ) →L[ℝ] ℝ} {θ : Edge G → ℝ} {W : Set (Hidden G)}
    (hW : IsDisconnectedHiddenSet G θ W) (hdf : HasFDerivAt (empiricalLoss G σ x y ℓ) df θ)
    {e₀ : Edge G} (he₀ : e₀ ∈ crossEdges G W) :
    df (Pi.single (M := fun _ ↦ ℝ) e₀ (1 : ℝ)) = 0 := by
  let u₀ : Edge G → ℝ := Pi.single (M := fun _ ↦ ℝ) e₀ (1 : ℝ)
  have hcomp : HasDerivAt (fun s : ℝ ↦ empiricalLoss G σ x y ℓ (θ + s • u₀)) (df u₀) 0 :=
    (by simpa using hdf : HasFDerivAt _ df (θ + (0 : ℝ) • u₀)).comp_hasDerivAt 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const u₀ |>.const_add θ)
  have hconst : (fun s : ℝ ↦ empiricalLoss G σ x y ℓ (θ + s • u₀)) =
      fun _ ↦ empiricalLoss G σ x y ℓ θ := funext fun s ↦ by
    rw [show θ + s • u₀ = Function.update θ e₀ (θ e₀ + s) from by
      ext e; by_cases he : e = e₀ <;> simp [u₀, he]]
    exact empiricalLoss_update_crossEdge_eq_of_isDisconnectedHiddenSet G hσ x y ℓ hW he₀ _
  exact hcomp.unique (hconst ▸ hasDerivAt_const (0 : ℝ) (empiricalLoss G σ x y ℓ θ))

/-- Instantaneous Euclidean gradient vanishing on crossing edges at a disconnected set `W`. -/
theorem hasGradientAt_crossEdge_eq_zero_of_isDisconnectedHiddenSet [Fintype V]
    {ι : Type*} [Fintype ι] (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ)
    (x : ι → {v : V // v ∈ G.inputs} → ℝ) (y : ι → {v : V // v ∈ G.outputs} → ℝ)
    (ℓ : ({v : V // v ∈ G.outputs} → ℝ) → ({v : V // v ∈ G.outputs} → ℝ) → ℝ)
    {θ : Edge G → ℝ} {g : EuclideanSpace ℝ (Edge G)} {W : Set (Hidden G)}
    (hW : IsDisconnectedHiddenSet G θ W)
    (hgrad : HasGradientAt (fun p : EuclideanSpace ℝ (Edge G) ↦
      empiricalLoss G σ x y ℓ p.ofLp) g (WithLp.toLp 2 θ))
    {e₀ : Edge G} (he₀ : e₀ ∈ crossEdges G W) : g.ofLp e₀ = 0 := by
  classical
  let eL := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Edge G ↦ ℝ)).symm
  have hdf : HasFDerivAt (empiricalLoss G σ x y ℓ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Edge G)) g).comp eL.toContinuousLinearMap)
      θ := by simpa [Function.comp_def, eL] using
    (hasGradientAt_iff_hasFDerivAt.mp hgrad).comp θ eL.hasFDerivAt
  have h0 := hasFDerivAt_crossEdge_eq_zero_of_isDisconnectedHiddenSet G hσ x y ℓ hW hdf he₀
  have heL : (eL : (Edge G → ℝ) →L[ℝ] EuclideanSpace ℝ (Edge G))
      (Pi.single (M := fun _ ↦ ℝ) e₀ (1 : ℝ)) =
      WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) e₀ (1 : ℝ)) := rfl
  rwa [ContinuousLinearMap.comp_apply, heL, InnerProductSpace.toDual_apply_apply,
    inner_toLp_single_one] at h0

/-- Every Fréchet derivative at `x` belongs to the Clarke subdifferential at `x`. -/
theorem hasFDerivAt_mem_clarkeSubdiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) : f' ∈ clarkeSubdiff f x := by
  rw [mem_clarkeSubdiff_iff]; intro v
  have hline : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (f' v) 0 := by
    simpa [Function.comp_def] using
      (by simpa using hf : HasFDerivAt f f' (x + (0 : ℝ) • v)).comp_hasDerivAt 0
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x)
  have htend : Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 (f' v)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hline).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr fun _ ↦ by simp [slope_def_field]
  rw [clarkeDirDeriv_def]; by_contra hlt; push Not at hlt
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
  have hev2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (f (x + t • v) - f x) / t < r := by
    filter_upwards [(tendsto_const_nhds.prodMk tendsto_id :
      Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] 0) _).eventually
      (Filter.eventually_lt_of_limsup_lt hr1)] with t ht
    exact EReal.coe_lt_coe_iff.mp ht
  obtain ⟨t, ht2, ht3⟩ := (hev2.and (htend.eventually
    (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mp hr2)))).exists
  exact (lt_asymm ht2 ht3).elim

/-- Every Hilbert gradient at `x` belongs to the Clarke generalized gradient at `x`. -/
theorem hasGradientAt_mem_clarkeGradSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g x : H} (hf : HasGradientAt f g x) :
    g ∈ clarkeGradSubdiff f x := by
  have hg := hasFDerivAt_mem_clarkeSubdiff (hasGradientAt_iff_hasFDerivAt.mp hf)
  rw [mem_clarkeGradSubdiff_iff]; convert hg using 1; ext v; rfl

private lemma isPosHomogeneous_abs_le {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ) (z : ℝ) :
    |σ z| ≤ max |σ 1| |σ (-1)| * |z| := by
  simpa [isPosHomogeneous_zero hσ, Real.dist_eq, Real.norm_eq_abs] using
    (isPosHomogeneous_lipschitzWith hσ).dist_le_mul z 0

private lemma isPosHomogeneous_abs_sub_le {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ) (z₁ z₂ : ℝ) :
    |σ z₁ - σ z₂| ≤ max |σ 1| |σ (-1)| * |z₁ - z₂| := by
  simpa [Real.dist_eq, Real.norm_eq_abs] using
    (isPosHomogeneous_lipschitzWith hσ).dist_le_mul z₁ z₂

private lemma exists_evalNode_abs_bound [Fintype V] (G : FeedForwardDAG V) {σ : ℝ → ℝ}
    (hσ : IsPosHomogeneous σ) (x : {v : V // v ∈ G.inputs} → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ p : Edge G → ℝ, (∀ e : Edge G, |p e| ≤ B) →
      ∀ v : V, |evalNode G σ p x v| ≤ C := by
  classical
  let Kσ : ℝ := max |σ 1| |σ (-1)|
  have hKσ0 : 0 ≤ Kσ := le_max_of_le_left (abs_nonneg _)
  have hv : ∀ v : V, ∃ C ≥ 0, ∀ p : Edge G → ℝ, (∀ e, |p e| ≤ B) →
      |evalNode G σ p x v| ≤ C := fun v ↦
    (wf_transGen_adj G).induction (C := fun v ↦ ∃ C ≥ 0, ∀ p : Edge G → ℝ,
      (∀ e, |p e| ≤ B) → |evalNode G σ p x v| ≤ C) v fun y ih ↦ by
    by_cases hyi : y ∈ G.inputs
    · exact ⟨|x ⟨y, hyi⟩|, abs_nonneg _, fun p _ ↦ by rw [evalNode_of_mem_inputs G σ p x hyi]⟩
    · choose Cu hCu0 hCu using fun u (hu : G.graph.Adj u y) ↦ ih u (.single hu)
      let Cpre : ℝ := ∑ u : V, if hu : G.graph.Adj u y then B * Cu u hu else 0
      have hCpre0 : 0 ≤ Cpre := Finset.sum_nonneg fun u _ ↦ by
        split_ifs with hu; exacts [mul_nonneg hB (hCu0 u hu), le_rfl]
      have hpre : ∀ p : Edge G → ℝ, (∀ e, |p e| ≤ B) → |preact G σ p x y| ≤ Cpre := fun p hp ↦ by
        rw [preact_def]; refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
        split_ifs with hu
        · rw [abs_mul]; exact mul_le_mul (hp _) (hCu u hu p hp) (abs_nonneg _) hB
        · simp
      by_cases hyo : y ∈ G.outputs
      · exact ⟨Cpre, hCpre0, fun p hp ↦ (evalNode_of_mem_outputs G σ p x hyo).symm ▸ hpre p hp⟩
      · exact ⟨Kσ * Cpre, mul_nonneg hKσ0 hCpre0, fun p hp ↦ by
          rw [evalNode_of_mem_hidden G σ p x hyi hyo]
          exact (isPosHomogeneous_abs_le hσ _).trans (mul_le_mul_of_nonneg_left (hpre p hp) hKσ0)⟩
  choose Cv hCv0 hCv using hv
  exact ⟨∑ v : V, Cv v, Finset.sum_nonneg fun v _ ↦ hCv0 v, fun p hp v ↦
    (hCv v p hp).trans (Finset.single_le_sum (f := Cv) (fun u _ ↦ hCv0 u) (Finset.mem_univ v))⟩

/-- On bounded weights `∀ e, |p e| ≤ B`, activations on a subset `W` satisfy
`|evalNode G σ p x w.val| ≤ C₁ * crossSumAbs G W p`. -/
theorem evalNode_abs_le_of_crossSumAbs [Fintype V] (G : FeedForwardDAG V) {σ : ℝ → ℝ}
    (hσ : IsPosHomogeneous σ) (W : Set (Hidden G)) (x : {v : V // v ∈ G.inputs} → ℝ)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ C₁ ≥ 0, ∀ p : Edge G → ℝ, (∀ e : Edge G, |p e| ≤ B) →
      ∀ w ∈ W, |evalNode G σ p x w.val| ≤ C₁ * crossSumAbs G W p := by
  classical
  obtain ⟨Ceval, hCeval0, hCeval⟩ := exists_evalNode_abs_bound G hσ x hB
  let Kσ : ℝ := max |σ 1| |σ (-1)|
  have hKσ0 : 0 ≤ Kσ := le_max_of_le_left (abs_nonneg _)
  have hv : ∀ v : V, ∃ C ≥ 0, ∀ p : Edge G → ℝ, (∀ e, |p e| ≤ B) →
      (∃ w ∈ W, w.val = v) → |evalNode G σ p x v| ≤ C * crossSumAbs G W p := fun v ↦
    (wf_transGen_adj G).induction (C := fun v ↦ ∃ C ≥ 0, ∀ p : Edge G → ℝ, (∀ e, |p e| ≤ B) →
      (∃ w ∈ W, w.val = v) → |evalNode G σ p x v| ≤ C * crossSumAbs G W p) v fun y ih ↦ by
    choose Cu hCu0 hCu using fun u (hu : G.graph.Adj u y) ↦ ih u (.single hu)
    let Cpre : ℝ := ∑ u : V, if hu : G.graph.Adj u y then B * Cu u hu + Ceval else 0
    have hCpre0 : 0 ≤ Cpre := Finset.sum_nonneg fun u _ ↦ by
      split_ifs with hu; exacts [add_nonneg (mul_nonneg hB (hCu0 u hu)) hCeval0, le_rfl]
    refine ⟨Kσ * Cpre, mul_nonneg hKσ0 hCpre0, fun p hp ⟨w, hwW, hwv⟩ ↦ ?_⟩
    rw [evalNode_of_mem_hidden G σ p x (hwv ▸ w.notMem_inputs) (hwv ▸ w.notMem_outputs)]
    have hc0 := crossSumAbs_nonneg G W p
    have hpre : |preact G σ p x y| ≤ Cpre * crossSumAbs G W p := by
      rw [preact_def, Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
      split_ifs with hu
      · rw [abs_mul]
        by_cases huW : ∃ u' ∈ W, u'.val = u
        · have h1 := mul_le_mul (hp ⟨u, y, hu⟩) (hCu u hu p hp huW) (abs_nonneg _) hB
          nlinarith [hCeval0, hc0]
        · have h1 := mul_le_mul (abs_le_crossSumAbs G W p (e := ⟨u, y, hu⟩) (mem_crossEdges_iff.mpr
            (iff_of_false huW (not_not.mpr ⟨w, hwW, hwv⟩)))) (hCeval p hp u) (abs_nonneg _) hc0
          nlinarith [mul_nonneg hB (hCu0 u hu), hc0]
      · simp
    exact (isPosHomogeneous_abs_le hσ _).trans
      ((mul_le_mul_of_nonneg_left hpre hKσ0).trans_eq (by ring))
  choose Cv hCv0 hCv using hv
  exact ⟨∑ v : V, Cv v, Finset.sum_nonneg fun v _ ↦ hCv0 v, fun p hp w hw ↦
    (hCv w.val p hp ⟨w, hw, rfl⟩).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := Cv) (fun u _ ↦ hCv0 u) (Finset.mem_univ w.val)) (crossSumAbs_nonneg G W p))⟩

private lemma exists_evalNode_lipschitz_bound [Fintype V] (G : FeedForwardDAG V) {σ : ℝ → ℝ}
    (hσ : IsPosHomogeneous σ) (x : {v : V // v ∈ G.inputs} → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ L ≥ 0, ∀ p₁ p₂ : Edge G → ℝ, (∀ e, |p₁ e| ≤ B) → (∀ e, |p₂ e| ≤ B) →
      ∀ v : V, |evalNode G σ p₁ x v - evalNode G σ p₂ x v| ≤ L * ∑ e : Edge G, |p₁ e - p₂ e| := by
  classical
  obtain ⟨Ceval, hCeval0, hCeval⟩ := exists_evalNode_abs_bound G hσ x hB
  let Kσ : ℝ := max |σ 1| |σ (-1)|
  have hKσ0 : 0 ≤ Kσ := le_max_of_le_left (abs_nonneg _)
  have hv : ∀ v : V, ∃ L ≥ 0, ∀ p₁ p₂ : Edge G → ℝ, (∀ e, |p₁ e| ≤ B) → (∀ e, |p₂ e| ≤ B) →
      |evalNode G σ p₁ x v - evalNode G σ p₂ x v| ≤ L * ∑ e : Edge G, |p₁ e - p₂ e| := fun v ↦
    (wf_transGen_adj G).induction (C := fun v ↦ ∃ L ≥ 0, ∀ p₁ p₂ : Edge G → ℝ,
      (∀ e, |p₁ e| ≤ B) → (∀ e, |p₂ e| ≤ B) → |evalNode G σ p₁ x v - evalNode G σ p₂ x v| ≤
        L * ∑ e : Edge G, |p₁ e - p₂ e|) v fun y ih ↦ by
    by_cases hyi : y ∈ G.inputs
    · exact ⟨0, le_rfl, fun p₁ p₂ _ _ ↦ by simp [hyi]⟩
    · choose Lu hLu0 hLu using fun u (hu : G.graph.Adj u y) ↦ ih u (.single hu)
      let Lpre : ℝ := ∑ u : V, if hu : G.graph.Adj u y then Ceval + B * Lu u hu else 0
      have hLpre0 : 0 ≤ Lpre := Finset.sum_nonneg fun u _ ↦ by
        split_ifs with hu; exacts [add_nonneg hCeval0 (mul_nonneg hB (hLu0 u hu)), le_rfl]
      have hpre : ∀ p₁ p₂ : Edge G → ℝ, (∀ e, |p₁ e| ≤ B) → (∀ e, |p₂ e| ≤ B) →
          |preact G σ p₁ x y - preact G σ p₂ x y| ≤ Lpre * ∑ e : Edge G, |p₁ e - p₂ e| := by
        intro p₁ p₂ hp₁ hp₂
        rw [preact_def, preact_def, ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
        split_ifs with hu
        · let e : Edge G := ⟨u, y, hu⟩
          have he_le : |p₁ e - p₂ e| ≤ ∑ e' : Edge G, |p₁ e' - p₂ e'| := Finset.single_le_sum
            (f := fun e' : Edge G ↦ |p₁ e' - p₂ e'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ e)
          rw [show p₁ e * evalNode G σ p₁ x u - p₂ e * evalNode G σ p₂ x u =
            (p₁ e - p₂ e) * evalNode G σ p₁ x u +
              p₂ e * (evalNode G σ p₁ x u - evalNode G σ p₂ x u) by ring]
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
          have h1 := mul_le_mul he_le (hCeval p₁ hp₁ u) (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          have h2 := mul_le_mul (hp₂ e) (hLu u hu p₁ p₂ hp₁ hp₂) (abs_nonneg _) hB; nlinarith
        · simp
      by_cases hyo : y ∈ G.outputs
      · exact ⟨Lpre, hLpre0, fun p₁ p₂ hp₁ hp₂ ↦ by
          simpa [evalNode_of_mem_outputs _ _ _ _ hyo] using hpre p₁ p₂ hp₁ hp₂⟩
      · exact ⟨Kσ * Lpre, mul_nonneg hKσ0 hLpre0, fun p₁ p₂ hp₁ hp₂ ↦ by
          rw [evalNode_of_mem_hidden _ _ _ _ hyi hyo, evalNode_of_mem_hidden _ _ _ _ hyi hyo]
          exact (isPosHomogeneous_abs_sub_le hσ _ _).trans
            ((mul_le_mul_of_nonneg_left (hpre p₁ p₂ hp₁ hp₂) hKσ0).trans_eq (by ring))⟩
  choose Lv hLv0 hLv using hv
  exact ⟨∑ v : V, Lv v, Finset.sum_nonneg fun v _ ↦ hLv0 v, fun p₁ p₂ hp₁ hp₂ v ↦
    (hLv v p₁ p₂ hp₁ hp₂).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := Lv) (fun u _ ↦ hLv0 u) (Finset.mem_univ v))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))⟩

private lemma crossSumAbs_le_add_of_agree_off [Fintype V] (G : FeedForwardDAG V)
    (W : Set (Hidden G)) {p₁ p₂ : Edge G → ℝ} {e₀ : Edge G}
    (hagree : ∀ e : Edge G, e ≠ e₀ → p₁ e = p₂ e) :
    crossSumAbs G W p₂ ≤ crossSumAbs G W p₁ + |p₁ e₀ - p₂ e₀| := by
  classical
  rw [crossSumAbs_def, crossSumAbs_def]
  refine (Finset.sum_le_sum (g := fun e ↦ |p₁ e| + if e = e₀ then |p₁ e₀ - p₂ e₀| else 0)
    fun e _ ↦ by
      by_cases he : e = e₀
      · subst he; simp only [↓reduceIte]
        simpa [sub_sub_cancel] using abs_sub (p₁ e) (p₁ e - p₂ e)
      · rw [← hagree e he, ite_eq_right_iff.mpr fun h ↦ absurd h he, add_zero]).trans ?_
  rw [Finset.sum_add_distrib]; gcongr
  rw [Finset.sum_ite_eq']; split_ifs <;> simp [abs_nonneg]

/-- Quantitative crossing-edge sensitivity bound: if `p₁, p₂` are bounded by `B` and agree off
`e₀ ∈ crossEdges G W`, then for every vertex `v` outside `W`,
`|evalNode G σ p₁ x v - evalNode G σ p₂ x v| ≤ C₂ * (crossSumAbs G W p₁ + |p₁ e₀ - p₂ e₀|) *
|p₁ e₀ - p₂ e₀|`. -/
theorem evalNode_update_sub_abs_le_of_not_mem [Fintype V] (G : FeedForwardDAG V)
    {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ) (W : Set (Hidden G))
    (x : {v : V // v ∈ G.inputs} → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C₂ ≥ 0, ∀ p₁ p₂ : Edge G → ℝ, (∀ e, |p₁ e| ≤ B) → (∀ e, |p₂ e| ≤ B) →
      ∀ e₀ ∈ crossEdges G W, (∀ e, e ≠ e₀ → p₁ e = p₂ e) →
      ∀ v : V, (¬ ∃ w ∈ W, w.val = v) →
        |evalNode G σ p₁ x v - evalNode G σ p₂ x v| ≤
          C₂ * (crossSumAbs G W p₁ + |p₁ e₀ - p₂ e₀|) * |p₁ e₀ - p₂ e₀| := by
  classical
  obtain ⟨C₁, hC₁0, hC₁⟩ := evalNode_abs_le_of_crossSumAbs G hσ W x hB
  obtain ⟨L, hL0, hL⟩ := exists_evalNode_lipschitz_bound G hσ x hB
  let Kσ : ℝ := max |σ 1| |σ (-1)|
  have hKσ0 : 0 ≤ Kσ := le_max_of_le_left (abs_nonneg _)
  have hv : ∀ v : V, ∃ C ≥ 0, ∀ p₁ p₂ : Edge G → ℝ, (∀ e, |p₁ e| ≤ B) → (∀ e, |p₂ e| ≤ B) →
      ∀ e₀ ∈ crossEdges G W, (∀ e, e ≠ e₀ → p₁ e = p₂ e) → (¬ ∃ w ∈ W, w.val = v) →
      |evalNode G σ p₁ x v - evalNode G σ p₂ x v| ≤
        C * (crossSumAbs G W p₁ + |p₁ e₀ - p₂ e₀|) * |p₁ e₀ - p₂ e₀| := fun v ↦
    (wf_transGen_adj G).induction (C := fun v ↦ ∃ C ≥ 0, ∀ p₁ p₂ : Edge G → ℝ,
      (∀ e, |p₁ e| ≤ B) → (∀ e, |p₂ e| ≤ B) → ∀ e₀ ∈ crossEdges G W,
      (∀ e, e ≠ e₀ → p₁ e = p₂ e) → (¬ ∃ w ∈ W, w.val = v) →
      |evalNode G σ p₁ x v - evalNode G σ p₂ x v| ≤
        C * (crossSumAbs G W p₁ + |p₁ e₀ - p₂ e₀|) * |p₁ e₀ - p₂ e₀|) v fun y ih ↦ by
    by_cases hyi : y ∈ G.inputs
    · exact ⟨0, le_rfl, fun p₁ p₂ _ _ _ _ _ _ ↦ by simp [hyi]⟩
    · choose Cu hCu0 hCu using fun u (hu : G.graph.Adj u y) ↦ ih u (.single hu)
      let Cpre : ℝ := ∑ u : V, if hu : G.graph.Adj u y then C₁ + L + B * Cu u hu else 0
      have hCpre0 : 0 ≤ Cpre := Finset.sum_nonneg fun u _ ↦ by
        split_ifs with hu; exacts [add_nonneg (add_nonneg hC₁0 hL0) (mul_nonneg hB (hCu0 u hu)),
          le_rfl]
      have hpre : ∀ p₁ p₂ : Edge G → ℝ, (∀ e, |p₁ e| ≤ B) → (∀ e, |p₂ e| ≤ B) →
          ∀ e₀ ∈ crossEdges G W, (∀ e, e ≠ e₀ → p₁ e = p₂ e) → (¬ ∃ w ∈ W, w.val = y) →
          |preact G σ p₁ x y - preact G σ p₂ x y| ≤
            Cpre * (crossSumAbs G W p₁ + |p₁ e₀ - p₂ e₀|) * |p₁ e₀ - p₂ e₀| := by
        intro p₁ p₂ hp₁ hp₂ e₀ he₀ hagree hyW
        have hsum_diff : ∑ e : Edge G, |p₁ e - p₂ e| = |p₁ e₀ - p₂ e₀| := Finset.sum_eq_single e₀
          (fun e _ he ↦ by rw [hagree e he, sub_self, abs_zero])
          fun h ↦ absurd (Finset.mem_univ e₀) h
        have hM_nn : 0 ≤ crossSumAbs G W p₁ + |p₁ e₀ - p₂ e₀| :=
          add_nonneg (crossSumAbs_nonneg G W p₁) (abs_nonneg _)
        rw [preact_def, preact_def, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
        refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
        split_ifs with hu
        · let e : Edge G := ⟨u, y, hu⟩
          by_cases huW : ∃ w ∈ W, w.val = u
          · obtain ⟨w, hwW, hwu⟩ := huW
            rw [show p₁ e * evalNode G σ p₁ x u - p₂ e * evalNode G σ p₂ x u =
              (p₁ e - p₂ e) * evalNode G σ p₁ x u +
                p₂ e * (evalNode G σ p₁ x u - evalNode G σ p₂ x u) by ring]
            have ha₁ : |evalNode G σ p₁ x u| ≤ C₁ * (crossSumAbs G W p₁ + |p₁ e₀ - p₂ e₀|) :=
              (hwu ▸ hC₁ p₁ hp₁ w hwW).trans (by nlinarith [abs_nonneg (p₁ e₀ - p₂ e₀), hC₁0])
            have hpdiff : |p₁ e - p₂ e| ≤ |p₁ e₀ - p₂ e₀| := if hee₀ : e = e₀ then hee₀ ▸ le_rfl
              else by rw [hagree e hee₀, sub_self, abs_zero]; exact abs_nonneg _
            have hterm1 : |(p₁ e - p₂ e) * evalNode G σ p₁ x u| ≤
                C₁ * (crossSumAbs G W p₁ + |p₁ e₀ - p₂ e₀|) * |p₁ e₀ - p₂ e₀| := by
              rw [abs_mul]; exact (mul_le_mul hpdiff ha₁ (abs_nonneg _) (abs_nonneg _)).trans_eq
                (by ring)
            have hterm2 : |p₂ e * (evalNode G σ p₁ x u - evalNode G σ p₂ x u)| ≤
                L * (crossSumAbs G W p₁ + |p₁ e₀ - p₂ e₀|) * |p₁ e₀ - p₂ e₀| := by
              rw [abs_mul]; exact (mul_le_mul ((abs_le_crossSumAbs G W p₂
                (mem_crossEdges_iff.mpr (iff_of_true ⟨w, hwW, hwu⟩ hyW))).trans
                (crossSumAbs_le_add_of_agree_off G W hagree))
                (hsum_diff ▸ hL p₁ p₂ hp₁ hp₂ u) (abs_nonneg _) hM_nn).trans_eq (by ring)
            have h3 : 0 ≤ B * Cu u hu := mul_nonneg hB (hCu0 u hu)
            exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans (by
              nlinarith [mul_nonneg hM_nn (abs_nonneg (p₁ e₀ - p₂ e₀))]))
          · have hee₀ : e ≠ e₀ := fun heq ↦ huW ((mem_crossEdges_iff.mp (heq ▸ he₀)).mpr hyW)
            rw [← hagree e hee₀, ← mul_sub, abs_mul]
            have h1 := mul_le_mul (hp₁ e)
              (hCu u hu p₁ p₂ hp₁ hp₂ e₀ he₀ hagree huW) (abs_nonneg _) hB
            nlinarith [add_nonneg hC₁0 hL0, mul_nonneg hM_nn (abs_nonneg (p₁ e₀ - p₂ e₀))]
        · simp
      by_cases hyo : y ∈ G.outputs
      · exact ⟨Cpre, hCpre0, fun p₁ p₂ hp₁ hp₂ e₀ he₀ hagree hyW ↦ by
          simpa [evalNode_of_mem_outputs _ _ _ _ hyo] using hpre p₁ p₂ hp₁ hp₂ e₀ he₀ hagree hyW⟩
      · exact ⟨Kσ * Cpre, mul_nonneg hKσ0 hCpre0, fun p₁ p₂ hp₁ hp₂ e₀ he₀ hagree hyW ↦ by
          rw [evalNode_of_mem_hidden _ _ _ _ hyi hyo, evalNode_of_mem_hidden _ _ _ _ hyi hyo]
          exact (isPosHomogeneous_abs_sub_le hσ _ _).trans ((mul_le_mul_of_nonneg_left
            (hpre p₁ p₂ hp₁ hp₂ e₀ he₀ hagree hyW) hKσ0).trans_eq (by ring))⟩
  choose Cv hCv0 hCv using hv
  exact ⟨∑ v : V, Cv v, Finset.sum_nonneg fun v _ ↦ hCv0 v,
    fun p₁ p₂ hp₁ hp₂ e₀ he₀ hagree v hvW ↦ (hCv v p₁ p₂ hp₁ hp₂ e₀ he₀ hagree hvW).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := Cv) (fun u _ ↦ hCv0 u) (Finset.mem_univ v))
        (add_nonneg (crossSumAbs_nonneg G W p₁) (abs_nonneg _))) (abs_nonneg _))⟩

private lemma isLocallyLipschitzWithAt_forwardMap [Fintype V] (G : FeedForwardDAG V)
    {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ) (x : {v : V // v ∈ G.inputs} → ℝ)
    (p₀ : EuclideanSpace ℝ (Edge G)) :
    ∃ K ≥ 0, ∃ U ∈ 𝓝 p₀, ∀ p₁ ∈ U, ∀ p₂ ∈ U,
      ‖forwardMap G σ p₁.ofLp x - forwardMap G σ p₂.ofLp x‖ ≤ K * ‖p₁ - p₂‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_evalNode_lipschitz_bound G hσ x (by positivity : 0 ≤ ‖p₀‖ + 1)
  refine ⟨L * (Fintype.card (Edge G) : ℝ), by positivity, Metric.ball p₀ 1,
    Metric.ball_mem_nhds p₀ one_pos, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  have hbound : ∀ p ∈ Metric.ball p₀ 1, ∀ e : Edge G, |p.ofLp e| ≤ ‖p₀‖ + 1 := fun p hp e ↦ by
    have h1 : |p.ofLp e| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p e
    linarith [show ‖p - p₀‖ < 1 by simpa [Metric.mem_ball, dist_eq_norm] using hp,
      show ‖p‖ ≤ ‖p - p₀‖ + ‖p₀‖ by simpa using norm_add_le (p - p₀) p₀]
  have hsum_le : ∑ e : Edge G, |p₁.ofLp e - p₂.ofLp e| ≤
      (Fintype.card (Edge G) : ℝ) * ‖p₁ - p₂‖ :=
    (Finset.sum_le_sum fun e _ ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p₁ - p₂) e).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro v; rw [Pi.sub_apply, Real.norm_eq_abs, forwardMap_def, forwardMap_def]
  exact (hL p₁.ofLp p₂.ofLp (hbound p₁ hp₁) (hbound p₂ hp₂) v.1).trans
    ((mul_le_mul_of_nonneg_left hsum_le hL0).trans_eq (by ring))

private lemma continuous_forwardMap [Fintype V] (G : FeedForwardDAG V) {σ : ℝ → ℝ}
    (hσ : IsPosHomogeneous σ) (x : {v : V // v ∈ G.inputs} → ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Edge G) ↦ forwardMap G σ p.ofLp x) := by
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK0, U, hU, hlip⟩ := isLocallyLipschitzWithAt_forwardMap G hσ x p₀
  obtain ⟨r, hr0, hrU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨min r (ε / (K + 1)), lt_min hr0 (div_pos hε (by linarith)), fun {p} hp ↦ ?_⟩
  rw [dist_eq_norm]
  calc _ ≤ K * ‖p - p₀‖ := hlip p (hrU (lt_of_lt_of_le hp (min_le_left _ _))) p₀
        (hrU (Metric.mem_ball_self hr0))
    _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left
        (dist_eq_norm p p₀ ▸ lt_of_lt_of_le hp (min_le_right _ _)).le hK0
    _ < (K + 1) * (ε / (K + 1)) := by nlinarith [div_pos hε (by linarith : 0 < K + 1)]
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Local Lipschitz continuity of `empiricalLoss` at `p` under positive homogeneity of `σ` and
local Lipschitz continuity of `ℓ (·, y i)` at `forwardMap G σ p.ofLp (x i)`. -/
theorem isLocallyLipschitzAt_empiricalLoss_at [Fintype V] {ι : Type*} [Fintype ι]
    (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ)
    (x : ι → {v : V // v ∈ G.inputs} → ℝ) (y : ι → {v : V // v ∈ G.outputs} → ℝ)
    (ℓ : ({v : V // v ∈ G.outputs} → ℝ) → ({v : V // v ∈ G.outputs} → ℝ) → ℝ)
    (p : EuclideanSpace ℝ (Edge G))
    (hℓ : ∀ i : ι, IsLocallyLipschitzAt (fun z ↦ ℓ z (y i)) (forwardMap G σ p.ofLp (x i))) :
    IsLocallyLipschitzAt
      (fun q : EuclideanSpace ℝ (Edge G) ↦ empiricalLoss G σ x y ℓ q.ofLp) p := by
  by_cases hι : IsEmpty ι
  · exact ⟨0, isLocallyLipschitzWithAt_iff.mpr ⟨le_rfl, Set.univ, univ_mem, fun _ _ _ _ ↦ by
      simp [empiricalLoss_def]⟩⟩
  · have hterm : ∀ i : ι, ∃ Ki ≥ 0, ∃ Ui ∈ 𝓝 p, ∀ q₁ ∈ Ui, ∀ q₂ ∈ Ui,
        |ℓ (forwardMap G σ q₁.ofLp (x i)) (y i) -
            ℓ (forwardMap G σ q₂.ofLp (x i)) (y i)| ≤ Ki * ‖q₁ - q₂‖ := fun i ↦ by
      obtain ⟨K₁, hK₁0, U₁, hU₁, hlip₁⟩ := isLocallyLipschitzWithAt_forwardMap G hσ (x i) p
      obtain ⟨K₂, hK₂⟩ := isLocallyLipschitzAt_iff.mp (hℓ i)
      obtain ⟨hK₂0, V₂, hV₂, hlip₂⟩ := isLocallyLipschitzWithAt_iff.mp hK₂
      refine ⟨K₂ * K₁, mul_nonneg hK₂0 hK₁0, U₁ ∩ _, Filter.inter_mem hU₁
        ((continuous_forwardMap G hσ (x i)).continuousAt.preimage_mem_nhds hV₂),
        fun q₁ hq₁ q₂ hq₂ ↦ (hlip₂ _ hq₁.2 _ hq₂.2).trans
          ((mul_le_mul_of_nonneg_left (hlip₁ q₁ hq₁.1 q₂ hq₂.1) hK₂0).trans_eq (by ring))⟩
    choose Ki hKi0 Ui hUi hlipi using hterm
    have hN0 : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
    refine ⟨(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Ki i, isLocallyLipschitzWithAt_iff.mpr
      ⟨mul_nonneg hN0 (Finset.sum_nonneg fun i _ ↦ hKi0 i),
       ⋂ i : ι, Ui i, Filter.iInter_mem.mpr hUi, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩⟩
    rw [Set.mem_iInter] at hq₁ hq₂
    simp only [empiricalLoss_def, ← mul_sub, abs_mul, ← Finset.sum_sub_distrib, abs_of_nonneg hN0]
    exact (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hlipi i q₁ (hq₁ i) q₂ (hq₂ i))) hN0).trans_eq
      (by rw [← Finset.sum_mul]; ring)

/-- Global local Lipschitz continuity of `empiricalLoss` when `σ` is positively homogeneous and
`ℓ (·, y i)` is everywhere locally Lipschitz. -/
theorem isLocallyLipschitzAt_empiricalLoss [Fintype V] {ι : Type*} [Fintype ι]
    (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ)
    (x : ι → {v : V // v ∈ G.inputs} → ℝ) (y : ι → {v : V // v ∈ G.outputs} → ℝ)
    (ℓ : ({v : V // v ∈ G.outputs} → ℝ) → ({v : V // v ∈ G.outputs} → ℝ) → ℝ)
    (hℓ : ∀ i : ι, ∀ z, IsLocallyLipschitzAt (fun z' ↦ ℓ z' (y i)) z)
    (p : EuclideanSpace ℝ (Edge G)) :
    IsLocallyLipschitzAt
      (fun q : EuclideanSpace ℝ (Edge G) ↦ empiricalLoss G σ x y ℓ q.ofLp) p :=
  isLocallyLipschitzAt_empiricalLoss_at G hσ x y ℓ p fun i ↦ hℓ i _

private lemma exists_crossEdge_clarke_bound_on_compact [Fintype V]
    {ι : Type*} [Fintype ι] (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ)
    (x : ι → {v : V // v ∈ G.inputs} → ℝ) (y : ι → {v : V // v ∈ G.outputs} → ℝ)
    (ℓ : ({v : V // v ∈ G.outputs} → ℝ) → ({v : V // v ∈ G.outputs} → ℝ) → ℝ)
    (W : Set (Hidden G)) {S : Set (EuclideanSpace ℝ (Edge G))} (hS : IsCompact S)
    (hℓ : ∀ p ∈ S, ∀ i : ι, IsLocallyLipschitzAt (fun z ↦ ℓ z (y i))
      (forwardMap G σ p.ofLp (x i))) :
    ∃ K ≥ 0, ∀ p ∈ S, ∀ g ∈ clarkeGradSubdiff
      (fun q : EuclideanSpace ℝ (Edge G) ↦ empiricalLoss G σ x y ℓ q.ofLp) p,
      ∀ e₀ ∈ crossEdges G W, |g.ofLp e₀| ≤ K * crossSumAbs G W p.ofLp := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, le_rfl, fun _ hp ↦ False.elim hp⟩
  by_cases hι : IsEmpty ι
  · refine ⟨0, le_rfl, fun p _ g hg e₀ _ ↦ ?_⟩
    have hf0 : (fun q : EuclideanSpace ℝ (Edge G) ↦ empiricalLoss G σ x y ℓ q.ofLp) = 0 :=
      funext fun q ↦ by simp [empiricalLoss_def]
    rw [hf0, clarkeGradSubdiff_zero, Set.mem_singleton_iff] at hg; simp [hg]
  · rw [not_isEmpty_iff] at hι
    have hi' : ∀ (p : {p : EuclideanSpace ℝ (Edge G) // p ∈ S}) (i : ι),
        ∃ (ri Ki : ℝ), 0 < ri ∧ 0 ≤ Ki ∧ ∀ q₁ ∈ Metric.ball p.1 ri, ∀ q₂ ∈ Metric.ball p.1 ri,
          |ℓ (forwardMap G σ q₁.ofLp (x i)) (y i) - ℓ (forwardMap G σ q₂.ofLp (x i)) (y i)| ≤
            Ki * ‖forwardMap G σ q₁.ofLp (x i) - forwardMap G σ q₂.ofLp (x i)‖ := fun p i ↦ by
      obtain ⟨Ki, hKi⟩ := isLocallyLipschitzAt_iff.mp (hℓ p.1 p.2 i)
      obtain ⟨hKi0, Vi, hVi, hlipi⟩ := isLocallyLipschitzWithAt_iff.mp hKi
      obtain ⟨ri, hri0, hri⟩ := Metric.mem_nhds_iff.mp
        ((continuous_forwardMap G hσ (x i)).continuousAt.preimage_mem_nhds hVi)
      exact ⟨ri, Ki, hri0, hKi0, fun q₁ hq₁ q₂ hq₂ ↦ hlipi _ (hri hq₁) _ (hri hq₂)⟩
    choose ri Ki hri0 hKi0 hlipi using hi'
    let i₀ : ι := Classical.arbitrary ι
    let rp (p : {p : EuclideanSpace ℝ (Edge G) // p ∈ S}) : ℝ :=
      Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ (ri p)
    have hrp0 : ∀ p, 0 < rp p := fun p ↦
      (Finset.lt_inf'_iff ⟨i₀, Finset.mem_univ i₀⟩).mpr fun i _ ↦ hri0 p i
    obtain ⟨T, hTcov⟩ := hS.elim_finite_subcover
      (fun p : {p : EuclideanSpace ℝ (Edge G) // p ∈ S} ↦ Metric.ball p.1 (rp p / 2))
      (fun _ ↦ Metric.isOpen_ball) fun p hp ↦
      Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (half_pos (hrp0 ⟨p, hp⟩))⟩
    have hTne : T.Nonempty := by
      obtain ⟨_, hp₀S⟩ := hSne
      obtain ⟨q, hqT, _⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hTcov hp₀S
      exact ⟨q, hqT⟩
    let rmin : ℝ := min 1 (T.inf' hTne fun q ↦ rp q / 2)
    have hrmin0 : 0 < rmin := lt_min one_pos
      ((Finset.lt_inf'_iff hTne).mpr fun q _ ↦ half_pos (hrp0 q))
    let Lmax : ℝ := ∑ q ∈ T, ∑ i : ι, Ki q i
    have hLmax0 : 0 ≤ Lmax := Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun i _ ↦ hKi0 q i
    obtain ⟨Mnorm, hMnorm⟩ := hS.exists_bound_of_continuousOn continuousOn_id
    let B : ℝ := Mnorm + 1
    have hB0 : 0 ≤ B := by
      obtain ⟨p₀, hp₀⟩ := hSne; have : ‖p₀‖ ≤ Mnorm := hMnorm p₀ hp₀; linarith [norm_nonneg p₀]
    choose C₂i hC₂i0 hC₂i using fun i : ι ↦
      evalNode_update_sub_abs_le_of_not_mem G hσ W (x i) (B := B) hB0
    let C₂ : ℝ := ∑ i : ι, C₂i i
    let K : ℝ := Lmax * C₂
    have hC₂_nn : 0 ≤ C₂ := Finset.sum_nonneg fun j _ ↦ hC₂i0 j
    refine ⟨K, mul_nonneg hLmax0 hC₂_nn, fun p hpS g hg e₀ he₀ ↦ ?_⟩
    have hbound_dir : ∀ s : ℝ, s = 1 ∨ s = -1 →
        clarkeDirDeriv (fun q : EuclideanSpace ℝ (Edge G) ↦ empiricalLoss G σ x y ℓ q.ofLp) p
          (s • WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) e₀ (1 : ℝ))) ≤
          ((K * crossSumAbs G W p.ofLp : ℝ) : EReal) := fun s hs ↦ by
      let v : EuclideanSpace ℝ (Edge G) :=
        s • WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) e₀ (1 : ℝ))
      obtain ⟨q₀, hq₀T, hpd⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hTcov hpS
      have hball_sub : Metric.ball p rmin ⊆ Metric.ball q₀.1 (rp q₀) := fun z hz ↦
        Metric.mem_ball.mpr ((dist_triangle z p q₀.1).trans_lt (by
          have hz1 : dist z p < rp q₀ / 2 := lt_of_lt_of_le (Metric.mem_ball.mp hz)
            ((min_le_right _ _).trans (Finset.inf'_le _ hq₀T))
          linarith [Metric.mem_ball.mp hpd]))
      have hq₂_tend : Tendsto (fun z : EuclideanSpace ℝ (Edge G) × ℝ ↦ z.1 + z.2 • v)
          (𝓝 p ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 p) := by
        have h : Tendsto (fun z : EuclideanSpace ℝ (Edge G) × ℝ ↦ z.1 + z.2 • v)
            (𝓝 (p, (0 : ℝ))) (𝓝 (p + (0 : ℝ) • v)) :=
          (continuous_fst.add (continuous_snd.smul continuous_const)).continuousAt.tendsto
        rw [zero_smul, add_zero, nhds_prod_eq] at h
        exact h.mono_left (prod_mono_right _ nhdsWithin_le_nhds)
      have hball_half : Metric.ball p (rmin / 2) ∈ 𝓝 p := Metric.ball_mem_nhds p (half_pos hrmin0)
      have hquot_ev : ∀ᶠ z : EuclideanSpace ℝ (Edge G) × ℝ in 𝓝 p ×ˢ 𝓝[>] (0 : ℝ),
          ((empiricalLoss G σ x y ℓ (z.1 + z.2 • v).ofLp -
              empiricalLoss G σ x y ℓ z.1.ofLp) / z.2 : ℝ) ≤
            K * (crossSumAbs G W z.1.ofLp + z.2) := by
        filter_upwards [tendsto_fst.eventually hball_half, hq₂_tend.eventually hball_half,
          prod_mem_prod univ_mem (Ioo_mem_nhdsGT (half_pos hrmin0))] with z hz₁ hz₂ ⟨_, ht_pos, _⟩
        have hz₁_r := Metric.ball_subset_ball (half_le_self hrmin0.le) hz₁
        have hz₂_r := Metric.ball_subset_ball (half_le_self hrmin0.le) hz₂
        have hballB : ∀ q ∈ Metric.ball p rmin, ∀ e : Edge G, |q.ofLp e| ≤ B := fun q hq e ↦ by
          have h1 : |q.ofLp e| ≤ ‖q‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q e
          have h2 : ‖q - p‖ < rmin := by simpa [Metric.mem_ball, dist_eq_norm] using hq
          have h3 : ‖q‖ ≤ ‖q - p‖ + ‖p‖ := by simpa using norm_add_le (q - p) p
          have h4 : ‖p‖ ≤ Mnorm := hMnorm p hpS
          linarith [min_le_left (1 : ℝ) (T.inf' hTne fun q ↦ rp q / 2)]
        have hagree : ∀ e : Edge G, e ≠ e₀ → z.1.ofLp e = (z.1 + z.2 • v).ofLp e := fun e he ↦ by
          change z.1.ofLp e = z.1.ofLp e + z.2 * (s * Pi.single (M := fun _ ↦ ℝ) e₀ (1 : ℝ) e)
          simp [he]
        have hdiff_e₀ : |z.1.ofLp e₀ - (z.1 + z.2 • v).ofLp e₀| = z.2 := by
          have hval : z.1.ofLp e₀ - (z.1 + z.2 • v).ofLp e₀ = -(z.2 * s) := by
            change z.1.ofLp e₀ -
              (z.1.ofLp e₀ + z.2 * (s * Pi.single (M := fun _ ↦ ℝ) e₀ (1 : ℝ) e₀)) = _
            simp
          rw [hval, abs_neg, abs_mul, abs_of_pos ht_pos]; rcases hs with rfl | rfl <;> simp
        have hN0 : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
        have hfac0 : 0 ≤ (crossSumAbs G W z.1.ofLp + z.2) * z.2 :=
          mul_nonneg (add_nonneg (crossSumAbs_nonneg G W z.1.ofLp) ht_pos.le) ht_pos.le
        have hsum_i : ∑ i : ι, |ℓ (forwardMap G σ (z.1 + z.2 • v).ofLp (x i)) (y i) -
              ℓ (forwardMap G σ z.1.ofLp (x i)) (y i)| ≤
            (Fintype.card ι : ℝ) * (K * (crossSumAbs G W z.1.ofLp + z.2) * z.2) := by
          calc _ ≤ ∑ i : ι, Lmax * ‖forwardMap G σ (z.1 + z.2 • v).ofLp (x i) -
                    forwardMap G σ z.1.ofLp (x i)‖ := Finset.sum_le_sum fun i _ ↦
                (hlipi q₀ i _ (Metric.ball_subset_ball (Finset.inf'_le (ri q₀)
                  (Finset.mem_univ i)) (hball_sub hz₂_r)) _ (Metric.ball_subset_ball
                  (Finset.inf'_le (ri q₀) (Finset.mem_univ i)) (hball_sub hz₁_r))).trans
                  (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (f := Ki q₀)
                    (fun j _ ↦ hKi0 q₀ j) (Finset.mem_univ i)).trans (Finset.single_le_sum
                    (f := fun q ↦ ∑ j : ι, Ki q j) (fun q _ ↦ Finset.sum_nonneg fun j _ ↦
                      hKi0 q j) hq₀T)) (norm_nonneg _))
            _ ≤ ∑ i : ι, Lmax * (C₂ * (crossSumAbs G W z.1.ofLp + z.2) * z.2) := by
                refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ hLmax0
                rw [pi_norm_le_iff_of_nonneg (by rw [mul_assoc]; exact mul_nonneg hC₂_nn hfac0)]
                intro out
                rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm, forwardMap_def, forwardMap_def]
                exact (hdiff_e₀ ▸ hC₂i i z.1.ofLp (z.1 + z.2 • v).ofLp (hballB _ hz₁_r)
                  (hballB _ hz₂_r) e₀ he₀ hagree out.1 fun ⟨w, _, hw⟩ ↦
                    w.notMem_outputs (hw ▸ out.2)).trans (by
                  rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right
                    (Finset.single_le_sum (f := C₂i) (fun j _ ↦ hC₂i0 j) (Finset.mem_univ i))
                    hfac0)
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        have hloss_diff : |empiricalLoss G σ x y ℓ (z.1 + z.2 • v).ofLp -
            empiricalLoss G σ x y ℓ z.1.ofLp| ≤ K * (crossSumAbs G W z.1.ofLp + z.2) * z.2 := by
          simp only [empiricalLoss_def, ← mul_sub, abs_mul, ← Finset.sum_sub_distrib,
            abs_of_nonneg hN0]
          exact (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans hsum_i) hN0).trans_eq
            (by rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),
              one_mul])
        exact (div_le_div_of_nonneg_right ((le_abs_self _).trans hloss_diff) ht_pos.le).trans_eq
          (mul_div_cancel_right₀ _ ht_pos.ne')
      have hrhs_tend : Tendsto (fun z : EuclideanSpace ℝ (Edge G) × ℝ ↦
            (K * (crossSumAbs G W z.1.ofLp + z.2) : ℝ))
          (𝓝 p ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (K * crossSumAbs G W p.ofLp)) := by
        have ht := (((continuous_crossSumAbs G W).comp
          (PiLp.continuous_ofLp 2 _)).continuousAt (x := p)).tendsto.comp
          (tendsto_fst : Tendsto Prod.fst (𝓝 p ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 p))
        simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x := K)).mul
          (ht.add ((tendsto_snd : Tendsto Prod.snd (𝓝 p ×ˢ 𝓝[>] (0 : ℝ)) _).mono_right
            nhdsWithin_le_nhds))
      obtain ⟨_, hKlip⟩ := isLocallyLipschitzAt_empiricalLoss_at G hσ x y ℓ p (hℓ p hpS)
      rw [← hKlip.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp ?_
      rw [hKlip.coe_toReal_clarkeDirDeriv v, clarkeDirDeriv_def]
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      exact (hquot_ev.and (hrhs_tend.eventually (Iic_mem_nhds (lt_add_of_pos_right _ hε)))).mono
        fun z ⟨hz1, hz2⟩ ↦ EReal.coe_le_coe_iff.mpr (hz1.trans hz2)
    have hsign : ∀ s : ℝ, s = 1 ∨ s = -1 → s * g.ofLp e₀ ≤ K * crossSumAbs G W p.ofLp := by
      intro s hs
      have h1 := EReal.coe_le_coe_iff.mp ((mem_clarkeGradSubdiff_iff_forall_inner_le.mp hg
        (s • WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) e₀ (1 : ℝ)))).trans (hbound_dir s hs))
      rwa [inner_smul_right, inner_toLp_single_one] at h1
    exact abs_le.mpr ⟨by linarith [hsign (-1) (Or.inr rfl)], by linarith [hsign 1 (Or.inl rfl)]⟩

/-- Instantaneous Clarke generalized gradient vanishing on crossing edges at a disconnected set
`W`. -/
theorem clarkeGradSubdiff_crossEdge_eq_zero_of_isDisconnectedHiddenSet [Fintype V]
    {ι : Type*} [Fintype ι] (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ)
    (x : ι → {v : V // v ∈ G.inputs} → ℝ) (y : ι → {v : V // v ∈ G.outputs} → ℝ)
    (ℓ : ({v : V // v ∈ G.outputs} → ℝ) → ({v : V // v ∈ G.outputs} → ℝ) → ℝ)
    {θ : Edge G → ℝ}
    (hℓ : ∀ i : ι, IsLocallyLipschitzAt (fun z ↦ ℓ z (y i)) (forwardMap G σ θ (x i)))
    {W : Set (Hidden G)} (hW : IsDisconnectedHiddenSet G θ W)
    {g : EuclideanSpace ℝ (Edge G)}
    (hg : g ∈ clarkeGradSubdiff (fun p : EuclideanSpace ℝ (Edge G) ↦
      empiricalLoss G σ x y ℓ p.ofLp) (WithLp.toLp 2 θ))
    {e₀ : Edge G} (he₀ : e₀ ∈ crossEdges G W) : g.ofLp e₀ = 0 := by
  obtain ⟨K, _, hK⟩ := exists_crossEdge_clarke_bound_on_compact G hσ x y ℓ W
    (S := {WithLp.toLp 2 θ}) isCompact_singleton fun p hp i ↦ Set.mem_singleton_iff.mp hp ▸ hℓ i
  simpa [(crossSumAbs_eq_zero_iff G W θ).mpr ((isDisconnectedHiddenSet_def G θ W).mp hW).2] using
    hK (WithLp.toLp 2 θ) (Set.mem_singleton _) g hg e₀ he₀

/-- Quantitative crossing-edge Clarke subgradient growth bound along any continuous parameter
curve `θ` on `[a, b]`. -/
theorem exists_crossEdge_clarkeGradSubdiff_bound_on_Icc [Fintype V]
    {ι : Type*} [Fintype ι] (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ)
    (x : ι → {v : V // v ∈ G.inputs} → ℝ) (y : ι → {v : V // v ∈ G.outputs} → ℝ)
    (ℓ : ({v : V // v ∈ G.outputs} → ℝ) → ({v : V // v ∈ G.outputs} → ℝ) → ℝ)
    (W : Set (Hidden G)) {θ : ℝ → Edge G → ℝ} {a b : ℝ}
    (hcont : ContinuousOn (fun t ↦ WithLp.toLp 2 (θ t)) (Set.Icc a b))
    (hℓ : ∀ t ∈ Set.Icc a b, ∀ i : ι, IsLocallyLipschitzAt (fun z ↦ ℓ z (y i))
      (forwardMap G σ (θ t) (x i))) :
    ∃ K ≥ 0, ∀ t ∈ Set.Icc a b, ∀ g ∈ clarkeGradSubdiff
      (fun p : EuclideanSpace ℝ (Edge G) ↦ empiricalLoss G σ x y ℓ p.ofLp)
      (WithLp.toLp 2 (θ t)), ∀ e₀ ∈ crossEdges G W,
        |g.ofLp e₀| ≤ K * crossSumAbs G W (θ t) := by
  obtain ⟨K, hK0, hK⟩ := exists_crossEdge_clarke_bound_on_compact G hσ x y ℓ W
    (isCompact_Icc.image_of_continuousOn hcont) fun p ⟨t, ht, hp⟩ i ↦ hp ▸ hℓ t ht i
  exact ⟨K, hK0, fun t ht ↦ hK (WithLp.toLp 2 (θ t)) (Set.mem_image_of_mem _ ht)⟩

end HomogeneousAndCrossEdges

/-! ### 2. Proposition 5 (`prop:sing_invariant`): Invariance of Singularities -/

section Proposition5

universe u
variable {V : Type u}

private lemma crossEdges_eq_zero_on_Icc_of_bound [Fintype V] (G : FeedForwardDAG V)
    (W : Set (Hidden G)) (θ θ' : ℝ → Edge G → ℝ) {a b K : ℝ} (hK : 0 ≤ K)
    (hcont : ∀ e : Edge G, ContinuousOn (fun t ↦ θ t e) (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ico a b, ∀ e : Edge G,
      HasDerivWithinAt (fun s ↦ θ s e) (θ' t e) (Set.Ici t) t)
    (hinit : ∀ e ∈ crossEdges G W, θ a e = 0)
    (hbound : ∀ t ∈ Set.Ico a b, ∀ e ∈ crossEdges G W, |θ' t e| ≤ K * crossSumAbs G W (θ t)) :
    ∀ t ∈ Set.Icc a b, ∀ e ∈ crossEdges G W, θ t e = 0 := by
  classical
  let f : ℝ → Edge G → ℝ := fun t e ↦ if e ∈ crossEdges G W then θ t e else 0
  let f' : ℝ → Edge G → ℝ := fun t e ↦ if e ∈ crossEdges G W then θ' t e else 0
  have hf_cont : ContinuousOn f (Set.Icc a b) := continuousOn_pi.mpr fun e ↦ by
    dsimp only [f]; split_ifs; exacts [hcont e, continuousOn_const]
  have hf_deriv : ∀ t ∈ Set.Ico a b, HasDerivWithinAt f (f' t) (Set.Ici t) t := fun t ht ↦ by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt,
      show ContinuousLinearMap.toSpanSingleton ℝ (f' t) =
        ContinuousLinearMap.pi fun e ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' t e) from
        by ext r; rfl]
    exact hasFDerivWithinAt_pi.mpr fun e ↦ hasDerivWithinAt_iff_hasFDerivWithinAt.mp
      (by dsimp only [f, f']; split_ifs; exacts [hderiv t ht e, hasDerivWithinAt_const t _ 0])
  have hfa : f a = 0 := by ext e; dsimp only [f]; split_ifs with he; exacts [hinit e he, rfl]
  have hbd : ∀ t ∈ Set.Ico a b, ‖f' t‖ ≤ (K * (Fintype.card (Edge G) : ℝ)) * ‖f t‖ := by
    intro t ht
    have hcross_le : crossSumAbs G W (θ t) ≤ (Fintype.card (Edge G) : ℝ) * ‖f t‖ := by
      rw [crossSumAbs_def]
      refine (Finset.sum_le_sum fun e he ↦ ?_).trans ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _).trans
        ((Finset.sum_le_sum fun e _ ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (f t) e)
          |>.trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))
      have heW : e ∈ crossEdges G W := by convert (Finset.mem_filter.mp he).2
      dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd heW h]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro e; rw [Real.norm_eq_abs]
    by_cases he : e ∈ crossEdges G W
    · rw [show f' t e = θ' t e from by dsimp only [f']; exact ite_eq_left_iff.mpr (absurd he)]
      exact (hbound t ht e he).trans ((mul_le_mul_of_nonneg_left hcross_le hK).trans_eq (by ring))
    · rw [show f' t e = 0 from by dsimp only [f']; exact ite_eq_right_iff.mpr fun h ↦ absurd h he,
        abs_zero]; positivity
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hf_cont hf_deriv hfa hbd
  intro t ht e he
  have hft : f t e = 0 := congrFun (hzero t ht) e
  dsimp only [f] at hft; rwa [ite_eq_left_iff.mpr fun h ↦ absurd he h] at hft

/-- **Proposition 5 (`prop:sing_invariant`, Clarke subgradient flow)**: under any Clarke
subgradient flow trajectory for a positively homogeneous activation `σ` and locally Lipschitz loss
`ℓ`, every hidden set `W` disconnected at `t₀` remains disconnected for all `t ≥ t₀`. -/
theorem isDisconnectedHiddenSet_of_clarkeGradientFlow [Fintype V]
    {ι : Type*} [Fintype ι] (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ)
    (x : ι → {v : V // v ∈ G.inputs} → ℝ) (y : ι → {v : V // v ∈ G.outputs} → ℝ)
    (ℓ : ({v : V // v ∈ G.outputs} → ℝ) → ({v : V // v ∈ G.outputs} → ℝ) → ℝ)
    (hℓ : ∀ i : ι, ∀ z, IsLocallyLipschitzAt (fun z' ↦ ℓ z' (y i)) z)
    (θ θ' : ℝ → Edge G → ℝ) (t₀ : ℝ)
    (hderiv : ∀ t : ℝ, t₀ ≤ t → ∀ e : Edge G,
      HasDerivWithinAt (fun s ↦ θ s e) (θ' t e) (Set.Ici t₀) t)
    (hflow : ∀ t : ℝ, t₀ ≤ t →
      -WithLp.toLp 2 (θ' t) ∈ clarkeGradSubdiff
        (fun p : EuclideanSpace ℝ (Edge G) ↦ empiricalLoss G σ x y ℓ p.ofLp)
        (WithLp.toLp 2 (θ t)))
    {W : Set (Hidden G)} (hW₀ : IsDisconnectedHiddenSet G (θ t₀) W) :
    ∀ t : ℝ, t₀ ≤ t → IsDisconnectedHiddenSet G (θ t) W := by
  intro t₁ ht₁
  have hcont_e : ∀ e : Edge G, ContinuousOn (fun s ↦ θ s e) (Set.Icc t₀ t₁) := fun e s hs ↦
    ((hderiv s hs.1 e).continuousWithinAt).mono Set.Icc_subset_Ici_self
  obtain ⟨K, hK0, hK⟩ := exists_crossEdge_clarkeGradSubdiff_bound_on_Icc G hσ x y ℓ W
    ((PiLp.continuous_toLp 2 (fun _ : Edge G ↦ ℝ)).comp_continuousOn
      (continuousOn_pi.mpr hcont_e)) fun s _ i ↦ hℓ i _
  have hzero := crossEdges_eq_zero_on_Icc_of_bound G W θ θ' hK0 hcont_e
    (fun s hs e ↦ (hderiv s hs.1 e).mono (Set.Ici_subset_Ici.mpr hs.1))
    ((isDisconnectedHiddenSet_iff_crossEdges G (θ t₀) W).mp hW₀).2 fun s hs e he ↦ by
      simpa using hK s (Set.Ico_subset_Icc_self hs) (-WithLp.toLp 2 (θ' s)) (hflow s hs.1) e he
  exact (isDisconnectedHiddenSet_iff_crossEdges G (θ t₁) W).mpr
    ⟨((isDisconnectedHiddenSet_iff_crossEdges G (θ t₀) W).mp hW₀).1, hzero t₁ ⟨ht₁, le_rfl⟩⟩

/-- **Proposition 5 (`prop:sing_invariant`, smooth gradient flow)**: along a Euclidean gradient
flow trajectory, any hidden set `W` disconnected at `t₀` remains disconnected for all `t ≥ t₀`. -/
theorem isDisconnectedHiddenSet_of_gradientFlow [Fintype V]
    {ι : Type*} [Fintype ι] (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ)
    (x : ι → {v : V // v ∈ G.inputs} → ℝ) (y : ι → {v : V // v ∈ G.outputs} → ℝ)
    (ℓ : ({v : V // v ∈ G.outputs} → ℝ) → ({v : V // v ∈ G.outputs} → ℝ) → ℝ)
    (hℓ : ∀ i : ι, ∀ z, IsLocallyLipschitzAt (fun z' ↦ ℓ z' (y i)) z)
    (θ : ℝ → Edge G → ℝ) (g : ℝ → EuclideanSpace ℝ (Edge G)) (t₀ : ℝ)
    (hderiv : ∀ t : ℝ, t₀ ≤ t → ∀ e : Edge G,
      HasDerivWithinAt (fun s ↦ θ s e) (-(g t).ofLp e) (Set.Ici t₀) t)
    (hgrad : ∀ t : ℝ, t₀ ≤ t → HasGradientAt
      (fun p : EuclideanSpace ℝ (Edge G) ↦ empiricalLoss G σ x y ℓ p.ofLp)
      (g t) (WithLp.toLp 2 (θ t)))
    {W : Set (Hidden G)} (hW₀ : IsDisconnectedHiddenSet G (θ t₀) W) :
    ∀ t : ℝ, t₀ ≤ t → IsDisconnectedHiddenSet G (θ t) W :=
  isDisconnectedHiddenSet_of_clarkeGradientFlow G hσ x y ℓ hℓ θ (fun t e ↦ -(g t).ofLp e) t₀
    hderiv (fun t ht ↦ by
      rw [show -WithLp.toLp 2 (fun e ↦ -(g t).ofLp e) = g t from by ext e; simp]
      exact hasGradientAt_mem_clarkeGradSubdiff (hgrad t ht)) hW₀

/-- **Proposition 5 (`prop:sing_invariant`, singularity form)**: if `θ 0` is a singularity of
`invariantSet G c`, then `θ t` remains a singularity of `invariantSet G c` for all `t ≥ 0` under
Clarke subgradient flow. -/
theorem isSingularity_of_clarkeGradientFlow [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ)
    (x : ι → {v : V // v ∈ G.inputs} → ℝ) (y : ι → {v : V // v ∈ G.outputs} → ℝ)
    (ℓ : ({v : V // v ∈ G.outputs} → ℝ) → ({v : V // v ∈ G.outputs} → ℝ) → ℝ)
    (hℓ : ∀ i : ι, ∀ z, IsLocallyLipschitzAt (fun z' ↦ ℓ z' (y i)) z)
    (c : Hidden G → ℝ) (θ θ' : ℝ → Edge G → ℝ)
    (hderiv : ∀ t : ℝ, 0 ≤ t → ∀ e : Edge G,
      HasDerivWithinAt (fun s ↦ θ s e) (θ' t e) (Set.Ici 0) t)
    (hflow : ∀ t : ℝ, 0 ≤ t →
      -WithLp.toLp 2 (θ' t) ∈ clarkeGradSubdiff
        (fun p : EuclideanSpace ℝ (Edge G) ↦ empiricalLoss G σ x y ℓ p.ofLp)
        (WithLp.toLp 2 (θ t)))
    (hsing₀ : IsSingularity G c (θ 0)) :
    ∀ t : ℝ, 0 ≤ t → IsSingularity G c (θ t) := by
  have : Nonempty V :=
    ⟨(Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt ((isSingularity_def _ _ _).mp hsing₀).2)).some.val⟩
  obtain ⟨hmem₀, W, hW₀⟩ := isSingularity_iff_exists_disconnectedHiddenSet.mp hsing₀
  exact fun t ht ↦ isSingularity_iff_exists_disconnectedHiddenSet.mpr
    ⟨mem_invariantSet_of_clarkeGradientFlow G c
      (fun v _ hα p ↦ empiricalLoss_rescaleNeuron G hσ v hα x y ℓ p.ofLp)
      (isLocallyLipschitzAt_empiricalLoss G hσ x y ℓ hℓ) θ θ' hderiv hflow hmem₀ t ht,
    W, isDisconnectedHiddenSet_of_clarkeGradientFlow G hσ x y ℓ hℓ θ θ' 0 hderiv hflow hW₀ t ht⟩

end Proposition5

/-! ### 3. Proposition 7 (`prop:no_reach`, Smooth `C²` Case): Kunin Hessian & Dyson Series -/

section Proposition7Smooth

universe u
variable {V : Type u}

/-- Hessian linear operator `H(p) = D(∇L)(p)` of a scalar objective `L` at `p`. -/
noncomputable def hessianOp [Fintype V] (G : FeedForwardDAG V)
    (L : EuclideanSpace ℝ (Edge G) → ℝ) (p : EuclideanSpace ℝ (Edge G)) :
    EuclideanSpace ℝ (Edge G) →L[ℝ] EuclideanSpace ℝ (Edge G) :=
  fderiv ℝ (gradient L) p

theorem hessianOp_def [Fintype V] (G : FeedForwardDAG V)
    (L : EuclideanSpace ℝ (Edge G) → ℝ) (p : EuclideanSpace ℝ (Edge G)) :
    hessianOp G L p = fderiv ℝ (gradient L) p := by rfl

/-- Hessian matrix representing `hessianOp G L p` on `EuclideanSpace ℝ (Edge G)`. -/
noncomputable def hessianMatrix [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (L : EuclideanSpace ℝ (Edge G) → ℝ) (p : EuclideanSpace ℝ (Edge G)) :
    Matrix (Edge G) (Edge G) ℝ :=
  (Matrix.toEuclideanCLM (n := Edge G) (𝕜 := ℝ)).symm (hessianOp G L p)

theorem hessianMatrix_def [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (L : EuclideanSpace ℝ (Edge G) → ℝ) (p : EuclideanSpace ℝ (Edge G)) :
    hessianMatrix G L p =
      (Matrix.toEuclideanCLM (n := Edge G) (𝕜 := ℝ)).symm (hessianOp G L p) := by rfl

private lemma contDiff_gradient_of_contDiff_two [Fintype V] (G : FeedForwardDAG V)
    {L : EuclideanSpace ℝ (Edge G) → ℝ} (hL : ContDiff ℝ 2 L) :
    ContDiff ℝ 1 (gradient L) := by
  let Φ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Edge G))).toContinuousLinearEquiv
  have hgrad : gradient L = fun p ↦ Φ.symm (fderiv ℝ L p) :=
    funext fun p ↦ Φ.symm_apply_eq.mpr toDual_gradient.symm
  rw [hgrad]
  exact Φ.symm.contDiff.comp (hL.fderiv_right (m := 1) le_rfl)

private lemma continuous_hessianOp_flow [Fintype V] (G : FeedForwardDAG V)
    {L : EuclideanSpace ℝ (Edge G) → ℝ} (hL : ContDiff ℝ 2 L)
    {θ : ℝ → EuclideanSpace ℝ (Edge G)}
    (hflow : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt θ (-gradient L (θ t)) (Set.Ici 0) t) :
    Continuous (fun s ↦ hessianOp G L (θ (max s 0))) :=
  have hcont : ContinuousOn θ (Set.Ici 0) := fun s hs ↦ (hflow s hs).continuousWithinAt
  ((contDiff_gradient_of_contDiff_two G hL).fderiv_right (m := 0) le_rfl).continuous.comp
    (hcont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0)

private lemma toEuclideanCLM_symm_apply [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (T : EuclideanSpace ℝ (Edge G) →L[ℝ] EuclideanSpace ℝ (Edge G)) (i j : Edge G) :
    (Matrix.toEuclideanCLM (n := Edge G) (𝕜 := ℝ)).symm T i j =
      ⟪T (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ))),
        WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ))⟫_ℝ := by
  set A := (Matrix.toEuclideanCLM (n := Edge G) (𝕜 := ℝ)).symm T
  rw [← (Matrix.toEuclideanCLM (n := Edge G) (𝕜 := ℝ)).apply_symm_apply T, inner_toLp_single_one]
  symm; rw [Matrix.toEuclideanCLM_apply_apply (𝕜 := ℝ) A _ i]
  dsimp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  exacts [by simp, fun _ _ hk ↦ by simp [hk], fun h ↦ absurd (Finset.mem_univ j) h]

/-- Symmetry of the Hessian operator `hessianOp G L p` for `C²` objectives. -/
theorem inner_hessianOp_eq [Fintype V] (G : FeedForwardDAG V)
    {L : EuclideanSpace ℝ (Edge G) → ℝ} (hL : ContDiff ℝ 2 L)
    (p u w : EuclideanSpace ℝ (Edge G)) :
    ⟪hessianOp G L p u, w⟫_ℝ = ⟪u, hessianOp G L p w⟫_ℝ := by
  let Φ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Edge G))).toContinuousLinearEquiv
  have hcomp : HasFDerivAt (fun q ↦ Φ (gradient L q))
      (Φ.toContinuousLinearMap.comp (hessianOp G L p)) p :=
    Φ.toContinuousLinearMap.hasFDerivAt.comp p
      ((((contDiff_gradient_of_contDiff_two G hL).differentiable one_ne_zero) p).hasFDerivAt)
  have heq : Φ.toContinuousLinearMap.comp (hessianOp G L p) = fderiv ℝ (fderiv ℝ L) p :=
    ((show (fun q ↦ Φ (gradient L q)) = fderiv ℝ L from funext fun _ ↦ toDual_gradient) ▸
      hcomp).unique (((hL.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero p).hasFDerivAt)
  have h12 : ∀ a b, ⟪hessianOp G L p a, b⟫_ℝ = fderiv ℝ (fderiv ℝ L) p a b := fun a b ↦ by
    rw [← heq]; exact InnerProductSpace.toDual_apply_apply.symm
  rw [h12 u w, (hL.contDiffAt.isSymmSndFDerivAt (by simp)).eq u w, ← h12 w u, real_inner_comm]

/-- Symmetry of the Hessian matrix `(hessianMatrix G L p)ᵀ = hessianMatrix G L p`. -/
theorem hessianMatrix_transpose [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    {L : EuclideanSpace ℝ (Edge G) → ℝ} (hL : ContDiff ℝ 2 L) (p : EuclideanSpace ℝ (Edge G)) :
    (hessianMatrix G L p)ᵀ = hessianMatrix G L p := by
  ext e₁ e₂
  rw [Matrix.transpose_apply, hessianMatrix_def, toEuclideanCLM_symm_apply,
    toEuclideanCLM_symm_apply, inner_hessianOp_eq G hL, real_inner_comm]

/-- **Kunin Hessian identity (`eq:hessian`, `L1259`)**: for any `C²`, positive-rescaling-invariant
objective `L` and hidden neuron `v`, `H(p)(p ⊙ b_v) + ∇L(p) ⊙ b_v = 0`. -/
theorem hessianOp_rescalingTangent_add [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    {L : EuclideanSpace ℝ (Edge G) → ℝ} (hL : ContDiff ℝ 2 L)
    (hinv : ∀ (v : Hidden G) (α : ℝ), 0 < α → ∀ p : EuclideanSpace ℝ (Edge G),
      L (WithLp.toLp 2 (rescaleNeuron G v α p.ofLp)) = L p)
    (v : Hidden G) (p : EuclideanSpace ℝ (Edge G)) :
    hessianOp G L p (WithLp.toLp 2 (rescalingTangent G v p.ofLp)) +
      WithLp.toLp 2 (rescalingTangent G v (gradient L p).ofLp) = 0 := by
  let Tv : EuclideanSpace ℝ (Edge G) →L[ℝ] EuclideanSpace ℝ (Edge G) :=
    Matrix.toEuclideanCLM (n := Edge G) (𝕜 := ℝ)
      (Matrix.diagonal (fun e : Edge G ↦ reducedIncidenceMatrix G v e))
  have hTv_apply : ∀ q : EuclideanSpace ℝ (Edge G),
      Tv q = WithLp.toLp 2 (rescalingTangent G v q.ofLp) := fun q ↦ by
    ext e
    change (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal (fun e : Edge G ↦ reducedIncidenceMatrix G v e)) q).ofLp e =
      rescalingTangent G v q.ofLp e
    rw [Matrix.toEuclideanCLM_apply_apply, rescalingTangent_apply_eq_reducedIncidenceMatrix_mul]
    simp [Matrix.diagonal]
  have hTv_symm : ∀ a b : EuclideanSpace ℝ (Edge G), ⟪Tv a, b⟫_ℝ = ⟪a, Tv b⟫_ℝ := fun a b ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [congrArg (·.ofLp e) (hTv_apply a), congrArg (·.ofLp e) (hTv_apply b),
      rescalingTangent_apply_eq_reducedIncidenceMatrix_mul]; ring
  have horth : ∀ q : EuclideanSpace ℝ (Edge G), ⟪Tv q, gradient L q⟫_ℝ = 0 := fun q ↦ by
    have hni := neuronInner_eq_zero_of_hasGradientAt_rescaleNeuron_invariant G v
      (fun α hα ↦ hinv v α hα q) (((hL.differentiable (by simp)).differentiableAt).hasGradientAt)
    rw [← hni, PiLp.inner_apply, neuronInner_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, congrArg (·.ofLp e) (hTv_apply q),
      rescalingTangent_apply_eq_fullIncidenceMatrix_mul]; ring
  have huniq := ((Tv.hasFDerivAt (x := p)).inner ℝ
    (((contDiff_gradient_of_contDiff_two G hL).differentiable one_ne_zero) p).hasFDerivAt).unique
    (by rw [show (fun q ↦ ⟪Tv q, gradient L q⟫_ℝ) = fun _ ↦ (0 : ℝ) from funext horth]
        exact hasFDerivAt_const (0 : ℝ) p)
  have hall : ∀ u : EuclideanSpace ℝ (Edge G),
      ⟪u, hessianOp G L p (Tv p) + Tv (gradient L p)⟫_ℝ = 0 := fun u ↦ by
    have hu := DFunLike.congr_fun huniq u; simp only [zero_apply] at hu
    rw [inner_add_right, show ⟪u, hessianOp G L p (Tv p)⟫_ℝ = ⟪Tv p, hessianOp G L p u⟫_ℝ from
      by rw [← inner_hessianOp_eq G hL, real_inner_comm], ← hTv_symm u (gradient L p)]
    exact hu
  rw [← hTv_apply p, ← hTv_apply (gradient L p)]; exact inner_self_eq_zero.mp (hall _)

/-- **Matrix equation (`eq:hessian_2`, `L1264`)**:
`invariantJacobian G p.ofLp * hessianMatrix G L p + invariantJacobian G (gradient L p).ofLp = 0`. -/
theorem invariantJacobian_mul_hessianMatrix_add [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) {L : EuclideanSpace ℝ (Edge G) → ℝ} (hL : ContDiff ℝ 2 L)
    (hinv : ∀ (v : Hidden G) (α : ℝ), 0 < α → ∀ p : EuclideanSpace ℝ (Edge G),
      L (WithLp.toLp 2 (rescaleNeuron G v α p.ofLp)) = L p)
    (p : EuclideanSpace ℝ (Edge G)) :
    invariantJacobian G p.ofLp * hessianMatrix G L p +
      invariantJacobian G (gradient L p).ofLp = 0 := by
  ext v e
  have hkun := congrArg (fun z : EuclideanSpace ℝ (Edge G) ↦ z.ofLp e)
    (hessianOp_rescalingTangent_add G hL hinv v p)
  have hop : (hessianOp G L p (WithLp.toLp 2 (rescalingTangent G v p.ofLp))).ofLp e =
      (hessianMatrix G L p *ᵥ rescalingTangent G v p.ofLp) e := by
    rw [← (Matrix.toEuclideanCLM (n := Edge G) (𝕜 := ℝ)).apply_symm_apply (hessianOp G L p),
      ← hessianMatrix_def, Matrix.toEuclideanCLM_apply_apply]; simp [Matrix.mulVec, dotProduct]
  have hmul : (invariantJacobian G p.ofLp * hessianMatrix G L p) v e =
      2 * (hessianMatrix G L p *ᵥ rescalingTangent G v p.ofLp) e := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    have hsym := congrFun (congrFun (hessianMatrix_transpose G hL p) e) e'
    rw [Matrix.transpose_apply] at hsym
    rw [invariantJacobian_apply, rescalingTangent_apply_eq_reducedIncidenceMatrix_mul, hsym]; ring
  rw [Matrix.add_apply, Matrix.zero_apply, hmul, ← hop, invariantJacobian_apply,
    ← rescalingTangent_apply_eq_reducedIncidenceMatrix_mul]
  dsimp only [PiLp.add_apply, PiLp.zero_apply] at hkun; linarith

/-- **Jacobian ODE (`eq:jac_dyn`, `L1268`)**: along a smooth gradient flow `θ'(t) = -∇L(θ(t))`,
`d/dt (invariantJacobian G (θ t).ofLp) = invariantJacobian G (θ t).ofLp * hessianMatrix G L (θ t)`.
-/
theorem hasDerivWithinAt_invariantJacobian_gradientFlow [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) {L : EuclideanSpace ℝ (Edge G) → ℝ} (hL : ContDiff ℝ 2 L)
    (hinv : ∀ (v : Hidden G) (α : ℝ), 0 < α → ∀ p : EuclideanSpace ℝ (Edge G),
      L (WithLp.toLp 2 (rescaleNeuron G v α p.ofLp)) = L p)
    (θ : ℝ → EuclideanSpace ℝ (Edge G))
    (hflow : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt θ (-gradient L (θ t)) (Set.Ici 0) t) :
    ∀ t : ℝ, 0 ≤ t → ∀ (v : Hidden G) (e : Edge G),
      HasDerivWithinAt (fun s ↦ invariantJacobian G (θ s).ofLp v e)
        ((invariantJacobian G (θ t).ofLp * hessianMatrix G L (θ t)) v e) (Set.Ici 0) t := by
  intro t ht v e
  let pe : EuclideanSpace ℝ (Edge G) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) e).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Edge G ↦ ℝ)).toContinuousLinearMap
  have hmul := (pe.hasFDerivAt.comp_hasDerivWithinAt t (hflow t ht)).const_mul
    (2 * reducedIncidenceMatrix G v e)
  have hdeq : (2 * reducedIncidenceMatrix G v e) * pe (-gradient L (θ t)) =
      (invariantJacobian G (θ t).ofLp * hessianMatrix G L (θ t)) v e := by
    have hmat := congrFun (congrFun (invariantJacobian_mul_hessianMatrix_add G hL hinv (θ t)) v) e
    rw [Matrix.add_apply, Matrix.zero_apply, invariantJacobian_apply] at hmat
    change (2 * reducedIncidenceMatrix G v e) * -(gradient L (θ t)).ofLp e = _; linarith
  rwa [show (fun s ↦ (2 * reducedIncidenceMatrix G v e) * (pe ∘ θ) s) =
    fun s ↦ invariantJacobian G (θ s).ofLp v e from funext fun s ↦ by
      simp [pe, invariantJacobian_apply, mul_assoc], hdeq] at hmul

/-- **Dyson-series representation (`L1274`)**: along a smooth gradient flow of a `C²`
positive-rescaling-invariant objective `L`, `J_G(θ t) = J_G(θ 0) * T exp(∫₀ᵗ H(s) ds)`. -/
theorem invariantJacobian_gradientFlow_eq_mul_dysonSeries [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) {L : EuclideanSpace ℝ (Edge G) → ℝ} (hL : ContDiff ℝ 2 L)
    (hinv : ∀ (v : Hidden G) (α : ℝ), 0 < α → ∀ p : EuclideanSpace ℝ (Edge G),
      L (WithLp.toLp 2 (rescaleNeuron G v α p.ofLp)) = L p)
    (θ : ℝ → EuclideanSpace ℝ (Edge G))
    (hflow : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt θ (-gradient L (θ t)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    invariantJacobian G (θ t).ofLp =
      invariantJacobian G (θ 0).ofLp *
        (Matrix.toEuclideanCLM (n := Edge G) (𝕜 := ℝ)).symm
          (TauCeti.dysonSeries (fun s ↦ hessianOp G L (θ (max s 0))) t) := by
  let M : ℝ → EuclideanSpace ℝ (Edge G) →L[ℝ] EuclideanSpace ℝ (Edge G) :=
    fun s ↦ hessianOp G L (θ (max s 0))
  have hM : Continuous M := continuous_hessianOp_flow G hL hflow
  let U : ℝ → Matrix (Edge G) (Edge G) ℝ :=
    fun s ↦ (Matrix.toEuclideanCLM (n := Edge G) (𝕜 := ℝ)).symm (TauCeti.dysonSeriesLeft (-M) s)
  let H : ℝ → Matrix (Edge G) (Edge G) ℝ :=
    fun s ↦ (Matrix.toEuclideanCLM (n := Edge G) (𝕜 := ℝ)).symm (M s)
  have hU_deriv : ∀ s (i j : Edge G), HasDerivAt (fun r ↦ U r i j) ((-H s * U s) i j) s := by
    intro s i j
    let entryij : (EuclideanSpace ℝ (Edge G) →L[ℝ] EuclideanSpace ℝ (Edge G)) →L[ℝ] ℝ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Edge G))
        (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ)))).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Edge G))
          (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ))))
    have hentry : ∀ T, entryij T = (Matrix.toEuclideanCLM (n := Edge G) (𝕜 := ℝ)).symm T i j :=
      fun T ↦ by
        simp only [entryij, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          InnerProductSpace.toDual_apply_apply, toEuclideanCLM_symm_apply, real_inner_comm]
    have hcomp := entryij.hasFDerivAt.comp_hasDerivAt s
      (TauCeti.hasDerivAt_dysonSeriesLeft hM.neg s)
    rwa [show (⇑entryij ∘ TauCeti.dysonSeriesLeft (-M)) = fun r ↦ U r i j from
      funext fun r ↦ hentry _, show entryij ((-M) s * TauCeti.dysonSeriesLeft (-M) s) =
      (-H s * U s) i j from by rw [hentry, show (-M) s = -M s from rfl, map_mul, map_neg]]
      at hcomp
  have hJU_const : invariantJacobian G (θ t).ofLp * U t = invariantJacobian G (θ 0).ofLp := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [U, TauCeti.dysonSeriesLeft_zero]
    · have hJU_deriv : ∀ s : ℝ, 0 ≤ s → ∀ (v : Hidden G) (e : Edge G),
          HasDerivWithinAt (fun r ↦ (invariantJacobian G (θ r).ofLp * U r) v e) 0
            (Set.Ici 0) s := fun s hs v e ↦ by
        have hsum := HasDerivWithinAt.sum (u := (Finset.univ : Finset (Edge G))) fun e' _ ↦
          (hasDerivWithinAt_invariantJacobian_gradientFlow G hL hinv θ hflow s hs v e').mul
            (hU_deriv s e' e).hasDerivWithinAt
        have hHs : H s = hessianMatrix G L (θ s) := by
          simp [H, M, max_eq_left hs, hessianMatrix_def]
        have hzero : (∑ e' : Edge G,
            ((invariantJacobian G (θ s).ofLp * hessianMatrix G L (θ s)) v e' * U s e' e +
              invariantJacobian G (θ s).ofLp v e' * (-H s * U s) e' e)) = 0 := by
          rw [hHs, Finset.sum_add_distrib]
          change ((invariantJacobian G (θ s).ofLp * hessianMatrix G L (θ s)) * U s) v e +
            (invariantJacobian G (θ s).ofLp * (-(hessianMatrix G L (θ s)) * U s)) v e = 0
          rw [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_apply, add_neg_cancel]
        rwa [show (∑ e' : Edge G, (fun r ↦ invariantJacobian G (θ r).ofLp v e') *
          fun r ↦ U r e' e) = fun r ↦ (invariantJacobian G (θ r).ofLp * U r) v e from by
            ext r; simp [Matrix.mul_apply], hzero] at hsum
      ext v e
      simpa [U, TauCeti.dysonSeriesLeft_zero] using constant_of_has_deriv_right_zero
        (fun r hr ↦ ((hJU_deriv r hr.1 v e).continuousWithinAt).mono Set.Icc_subset_Ici_self)
        (fun r hr ↦ (hJU_deriv r hr.1 v e).mono (Set.Ici_subset_Ici.mpr hr.1))
        t ⟨ht_pos.le, le_rfl⟩
  let V : Matrix (Edge G) (Edge G) ℝ :=
    (Matrix.toEuclideanCLM (n := Edge G) (𝕜 := ℝ)).symm (TauCeti.dysonSeries M t)
  have hUV : U t * V = 1 := by
    dsimp only [U, V]
    rw [← map_mul, show TauCeti.dysonSeriesLeft (-M) t * TauCeti.dysonSeries M t = 1 from by
      simpa using TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hM.neg t, map_one]
  rw [← Matrix.mul_one (invariantJacobian G (θ t).ofLp), ← hUV, ← Matrix.mul_assoc, hJU_const]

/-- **Proposition 7 (`prop:no_reach`, smooth `C²` case)**: along any gradient flow trajectory of a
`C²`, positive-rescaling-invariant objective `L`, `rank (invariantJacobian G (θ t).ofLp)` is
constant for all `0 ≤ t < ∞`. -/
theorem rank_invariantJacobian_eq_of_smoothGradientFlow [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) {L : EuclideanSpace ℝ (Edge G) → ℝ} (hL : ContDiff ℝ 2 L)
    (hinv : ∀ (v : Hidden G) (α : ℝ), 0 < α → ∀ p : EuclideanSpace ℝ (Edge G),
      L (WithLp.toLp 2 (rescaleNeuron G v α p.ofLp)) = L p)
    (θ : ℝ → EuclideanSpace ℝ (Edge G))
    (hflow : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt θ (-gradient L (θ t)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    (invariantJacobian G (θ t).ofLp).rank = (invariantJacobian G (θ 0).ofLp).rank := by
  let M : ℝ → EuclideanSpace ℝ (Edge G) →L[ℝ] EuclideanSpace ℝ (Edge G) :=
    fun s ↦ hessianOp G L (θ (max s 0))
  have hM : Continuous M := continuous_hessianOp_flow G hL hflow
  let U := (Matrix.toEuclideanCLM (n := Edge G) (𝕜 := ℝ)).symm (TauCeti.dysonSeriesLeft (-M) t)
  let V := (Matrix.toEuclideanCLM (n := Edge G) (𝕜 := ℝ)).symm (TauCeti.dysonSeries M t)
  have hVU : V * U = 1 := by
    dsimp only [V, U]
    rw [← map_mul, show TauCeti.dysonSeries M t * TauCeti.dysonSeriesLeft (-M) t = 1 from by
      simpa using TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hM.neg t, map_one]
  have hJ := invariantJacobian_gradientFlow_eq_mul_dysonSeries G hL hinv θ hflow ht
  have hJ0 : invariantJacobian G (θ 0).ofLp = invariantJacobian G (θ t).ofLp * U := by
    rw [← Matrix.mul_one (invariantJacobian G (θ 0).ofLp), ← hVU, ← Matrix.mul_assoc, ← hJ]
  exact le_antisymm (hJ ▸ Matrix.rank_mul_le_left (invariantJacobian G (θ 0).ofLp) V)
    (hJ0 ▸ Matrix.rank_mul_le_left (invariantJacobian G (θ t).ofLp) U)

/-- Singularity unreachability along smooth `C²` positive-rescaling-invariant gradient flow:
`θ t` is a singularity of `invariantSet G c` if and only if `θ 0` is. -/
theorem isSingularity_iff_of_smoothGradientFlow [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) {L : EuclideanSpace ℝ (Edge G) → ℝ}
    (hL : ContDiff ℝ 2 L)
    (hinv : ∀ (v : Hidden G) (α : ℝ), 0 < α → ∀ p : EuclideanSpace ℝ (Edge G),
      L (WithLp.toLp 2 (rescaleNeuron G v α p.ofLp)) = L p)
    (θ : ℝ → EuclideanSpace ℝ (Edge G))
    (hflow : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt θ (-gradient L (θ t)) (Set.Ici 0) t)
    (h0 : (θ 0).ofLp ∈ invariantSet G c) {t : ℝ} (ht : 0 ≤ t) :
    IsSingularity G c (θ t).ofLp ↔ IsSingularity G c (θ 0).ofLp := by
  have hmem_t : (θ t).ofLp ∈ invariantSet G c := by
    refine mem_invariantSet_of_gradientFlow G c (fun s ↦ (θ s).ofLp)
      (fun s ↦ (gradient L (θ s)).ofLp) (fun s hs e ↦ ?_) (fun s _ v ↦ ?_) h0 t ht
    · let pe : EuclideanSpace ℝ (Edge G) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) e).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Edge G ↦ ℝ)).toContinuousLinearMap
      exact pe.hasFDerivAt.comp_hasDerivWithinAt s (hflow s hs)
    · exact neuronInner_eq_zero_of_hasGradientAt_rescaleNeuron_invariant G v
        (fun α hα ↦ hinv v α hα (θ s))
        (((hL.differentiable (by simp)).differentiableAt).hasGradientAt)
  rw [isSingularity_def, isSingularity_def,
    rank_invariantJacobian_eq_of_smoothGradientFlow G hL hinv θ hflow ht]
  simp [h0, hmem_t]

end Proposition7Smooth

/-! ### 4. Proposition 7 (`prop:no_reach`, Nonsmooth ReLU/LeakyReLU Clarke Case) -/

section Proposition7Nonsmooth

universe u
variable {V : Type u}

private lemma reach_mem_of_closed {α : Type*} {R : α → α → Prop} {S : Set α}
    (hclosed : ∀ x y : α, R x y → (x ∈ S ↔ y ∈ S)) {a b : α}
    (hr : ReflTransGen R a b) (ha : a ∈ S) : b ∈ S := by
  induction hr with
  | refl => exact ha
  | tail _ hadj ih => exact (hclosed _ _ hadj).mp ih

private lemma iff_of_not_iff_not {P Q : Prop} (h : ¬ (P ↔ ¬ Q)) : P ↔ Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all

private lemma card_connectedComponent_le_of_forall_isDisconnectedHiddenSet [Fintype V]
    [Nonempty V] (G : FeedForwardDAG V) {θ₀ θ₁ : Edge G → ℝ}
    (hpres : ∀ W : Set (Hidden G),
      IsDisconnectedHiddenSet G θ₀ W → IsDisconnectedHiddenSet G θ₁ W) :
    Fintype.card (gluedDeletedGraph G (zeroEdges G θ₀)).ConnectedComponent ≤
      Fintype.card (gluedDeletedGraph G (zeroEdges G θ₁)).ConnectedComponent := by
  classical
  let G₀ := gluedDeletedGraph G (zeroEdges G θ₀)
  let G₁ := gluedDeletedGraph G (zeroEdges G θ₁)
  let b₀ := boundaryGluedVertex G
  let c₀ := G₀.connectedComponentMk b₀
  let W : G₀.ConnectedComponent → Set (Hidden G) := fun c ↦
    {u : Hidden G | G₀.connectedComponentMk (Quotient.mk (boundarySetoid G) u.val) = c}
  have hex_rep : ∀ c : G₀.ConnectedComponent, c ≠ c₀ → ∃ u : Hidden G, u ∈ W c := fun c hc ↦ by
    obtain ⟨x, rfl⟩ := Quot.exists_rep c; obtain ⟨w, rfl⟩ := Quotient.exists_rep x
    by_cases hw : w ∈ boundarySet G
    · exact False.elim (hc (congrArg _ (mk_eq_boundaryGluedVertex_of_mem G hw)))
    · obtain ⟨hwi, hwo⟩ := not_mem_boundarySet_iff.mp hw; exact ⟨⟨w, hwi, hwo⟩, rfl⟩
  let rep : ∀ c : G₀.ConnectedComponent, c ≠ c₀ → Hidden G := fun c hc ↦ (hex_rep c hc).choose
  have hrep_mem : ∀ c (hc : c ≠ c₀), rep c hc ∈ W c := fun c hc ↦ (hex_rep c hc).choose_spec
  have hW_disc₁ : ∀ c (hc : c ≠ c₀), IsDisconnectedHiddenSet G θ₁ (W c) := fun c hc ↦ by
    refine hpres (W c) ((isDisconnectedHiddenSet_def G θ₀ (W c)).mpr
      ⟨⟨rep c hc, hrep_mem c hc⟩, fun e hcross ↦ ?_⟩)
    by_contra hne0
    have hmem_iff : ∀ z : V, (∃ u ∈ W c, u.val = z) ↔
        G₀.connectedComponentMk (Quotient.mk (boundarySetoid G) z) = c := fun z ↦
      ⟨fun ⟨_, hu, huz⟩ ↦ huz ▸ hu, fun hz ↦ by
        by_cases hzb : z ∈ boundarySet G
        · rw [mk_eq_boundaryGluedVertex_of_mem G hzb] at hz; exact False.elim (hc hz.symm)
        · obtain ⟨hzi, hzo⟩ := not_mem_boundarySet_iff.mp hzb; exact ⟨⟨z, hzi, hzo⟩, hz, rfl⟩⟩
    have hcomp_eq : G₀.connectedComponentMk (Quotient.mk (boundarySetoid G) e.src) =
        G₀.connectedComponentMk (Quotient.mk (boundarySetoid G) e.dst) := by
      by_cases hq : Quotient.mk (boundarySetoid G) e.src = Quotient.mk (boundarySetoid G) e.dst
      · rw [hq]
      · exact ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable
          ((gluedDeletedGraph_adj G (zeroEdges G θ₀) _ _).mpr
            ⟨hq, e, by rwa [mem_zeroEdges_iff], Or.inl ⟨rfl, rfl⟩⟩))
    rw [hmem_iff e.src, hmem_iff e.dst, hcomp_eq] at hcross; exact iff_not_self hcross
  let S : G₀.ConnectedComponent → Set (gluedVertex G) := fun c ↦
    (fun u : Hidden G ↦ Quotient.mk (boundarySetoid G) u.val) '' W c
  have hclosed₁ : ∀ c (hc : c ≠ c₀) (x y : gluedVertex G),
      G₁.Adj x y → (x ∈ S c ↔ y ∈ S c) := fun c hc x y hadj ↦ by
    obtain ⟨_, e, he, hdir⟩ := (gluedDeletedGraph_adj G _ _ _).mp hadj
    have hiff_end : ∀ z : V, Quotient.mk (boundarySetoid G) z ∈ S c ↔ ∃ u ∈ W c, u.val = z :=
      fun z ↦ ⟨fun ⟨u, huW, huq⟩ ↦ (mk_boundarySetoid_eq_iff.mp huq).elim
        (fun hval ↦ ⟨u, huW, hval⟩) fun ⟨hub, _⟩ ↦ False.elim (u.notMem_boundarySet hub),
        fun ⟨u, huW, hval⟩ ↦ ⟨u, huW, congrArg _ hval⟩⟩
    have hsame : (∃ u ∈ W c, u.val = e.src) ↔ (∃ v ∈ W c, v.val = e.dst) :=
      iff_of_not_iff_not fun hcross ↦ he (mem_zeroEdges_iff.mpr
        (((isDisconnectedHiddenSet_def G θ₁ (W c)).mp (hW_disc₁ c hc)).2 e hcross))
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hiff_end e.src, hiff_end e.dst]; exact hsame
    · rw [hiff_end e.dst, hiff_end e.src]; exact hsame.symm
  have hnot_b₀ : ∀ c (hc : c ≠ c₀), G₁.connectedComponentMk b₀ ≠
      G₁.connectedComponentMk (Quotient.mk (boundarySetoid G) (rep c hc).val) := fun c hc h ↦ by
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (ConnectedComponent.eq.mp h).symm
    obtain ⟨u, _, huq⟩ := reach_mem_of_closed (hclosed₁ c hc) hr ⟨rep c hc, hrep_mem c hc, rfl⟩
    exact mk_hidden_ne_boundaryGluedVertex G u huq
  let mapComp : G₀.ConnectedComponent → G₁.ConnectedComponent := fun c ↦
    if hc : c = c₀ then G₁.connectedComponentMk b₀
    else G₁.connectedComponentMk (Quotient.mk (boundarySetoid G) (rep c hc).val)
  refine Fintype.card_le_of_injective mapComp fun c₁ c₂ hmap ↦ ?_
  by_cases h₁ : c₁ = c₀ <;> by_cases h₂ : c₂ = c₀
  · exact h₁.trans h₂.symm
  · simp only [mapComp, h₁, h₂, ↓reduceDIte] at hmap; exact False.elim (hnot_b₀ c₂ h₂ hmap)
  · simp only [mapComp, h₁, h₂, ↓reduceDIte] at hmap; exact False.elim (hnot_b₀ c₁ h₁ hmap.symm)
  · simp only [mapComp, h₁, h₂, ↓reduceDIte] at hmap
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (ConnectedComponent.eq.mp hmap)
    obtain ⟨u, huW, huq⟩ :=
      reach_mem_of_closed (hclosed₁ c₁ h₁) hr ⟨rep c₁ h₁, hrep_mem c₁ h₁, rfl⟩
    exact (mk_boundarySetoid_eq_iff.mp huq).elim
      (fun hval ↦ huW.symm.trans (Hidden.ext hval ▸ hrep_mem c₂ h₂))
      fun ⟨hub, _⟩ ↦ False.elim (u.notMem_boundarySet hub)

/-- **Proposition 7 (`prop:no_reach`, nonsmooth Clarke subgradient flow)**: for any positively
homogeneous activation `σ` (such as `relu` or `leakyRelu γ`) and locally Lipschitz loss `ℓ`, the
rank `rank (invariantJacobian G (θ t))` is constant for all `0 ≤ t < ∞`. -/
theorem rank_invariantJacobian_eq_of_clarkeGradientFlow [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ)
    (x : ι → {v : V // v ∈ G.inputs} → ℝ) (y : ι → {v : V // v ∈ G.outputs} → ℝ)
    (ℓ : ({v : V // v ∈ G.outputs} → ℝ) → ({v : V // v ∈ G.outputs} → ℝ) → ℝ)
    (hℓ : ∀ i : ι, ∀ z, IsLocallyLipschitzAt (fun z' ↦ ℓ z' (y i)) z)
    (θ θ' : ℝ → Edge G → ℝ)
    (hderiv : ∀ t : ℝ, 0 ≤ t → ∀ e : Edge G,
      HasDerivWithinAt (fun s ↦ θ s e) (θ' t e) (Set.Ici 0) t)
    (hflow : ∀ t : ℝ, 0 ≤ t →
      -WithLp.toLp 2 (θ' t) ∈ clarkeGradSubdiff
        (fun p : EuclideanSpace ℝ (Edge G) ↦ empiricalLoss G σ x y ℓ p.ofLp)
        (WithLp.toLp 2 (θ t))) :
    ∀ t : ℝ, 0 ≤ t → (invariantJacobian G (θ t)).rank = (invariantJacobian G (θ 0)).rank := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos; · rfl
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · have : IsEmpty (Hidden G) := ⟨fun v ↦ isEmptyElim v.val⟩
    have h1 := (invariantJacobian G (θ t)).rank_le_card_height
    have h2 := (invariantJacobian G (θ 0)).rank_le_card_height
    rw [Fintype.card_eq_zero] at h1 h2
    exact (Nat.eq_zero_of_le_zero h1).trans (Nat.eq_zero_of_le_zero h2).symm
  · have hforw : ∀ W, IsDisconnectedHiddenSet G (θ 0) W → IsDisconnectedHiddenSet G (θ t) W :=
      fun W hW₀ ↦ isDisconnectedHiddenSet_of_clarkeGradientFlow G hσ x y ℓ hℓ θ θ' 0
        hderiv hflow hW₀ t ht
    have hback : ∀ W, IsDisconnectedHiddenSet G (θ t) W → IsDisconnectedHiddenSet G (θ 0) W :=
      fun W hWt ↦ by
      have hcont_Icc : ∀ e : Edge G, ContinuousOn (fun r ↦ θ r e) (Set.Icc 0 t) := fun e r hr ↦
        ((hderiv r hr.1 e).continuousWithinAt).mono Set.Icc_subset_Ici_self
      obtain ⟨K, hK0, hK⟩ := exists_crossEdge_clarkeGradSubdiff_bound_on_Icc G hσ x y ℓ W
        ((PiLp.continuous_toLp 2 (fun _ : Edge G ↦ ℝ)).comp_continuousOn
          (continuousOn_pi.mpr hcont_Icc)) fun _ _ i ↦ hℓ i _
      have hderiv_φ : ∀ s ∈ Set.Ico 0 t, ∀ e : Edge G,
          HasDerivWithinAt (fun r ↦ θ (t - r) e) (-θ' (t - s) e) (Set.Ici s) s :=
        fun s hs e ↦ by
          simpa [Function.comp_def, mul_neg_one] using (((hderiv (t - s) (sub_nonneg.mpr hs.2.le)
            e).hasDerivAt (Ici_mem_nhds (sub_pos.mpr hs.2))).comp s
            ((hasDerivAt_id s).const_sub t)).hasDerivWithinAt (s := Set.Ici s)
      have hzero := crossEdges_eq_zero_on_Icc_of_bound G W (fun s ↦ θ (t - s))
        (fun s ↦ -θ' (t - s)) hK0 (fun e ↦ (hcont_Icc e).comp
          (continuousOn_const.sub continuousOn_id)
          fun s hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩)
        hderiv_φ (by simpa using ((isDisconnectedHiddenSet_iff_crossEdges G (θ t) W).mp hWt).2)
        fun s hs e he ↦ by
          simpa using hK (t - s) ⟨sub_nonneg.mpr hs.2.le, sub_le_self t hs.1⟩
            (-WithLp.toLp 2 (θ' (t - s))) (hflow (t - s) (sub_nonneg.mpr hs.2.le)) e he
      exact (isDisconnectedHiddenSet_iff_crossEdges G (θ 0) W).mpr
        ⟨((isDisconnectedHiddenSet_iff_crossEdges G (θ t) W).mp hWt).1, by
          simpa using hzero t ⟨ht_pos.le, le_rfl⟩⟩
    rw [rank_invariantJacobian_eq G (θ t), rank_invariantJacobian_eq G (θ 0),
      le_antisymm (card_connectedComponent_le_of_forall_isDisconnectedHiddenSet G hforw)
        (card_connectedComponent_le_of_forall_isDisconnectedHiddenSet G hback)]

/-- **Proposition 7 (`prop:no_reach`, gradient flow corollary)**: rank invariance along Euclidean
gradient flow trajectories for positively homogeneous activations `σ`. -/
theorem rank_invariantJacobian_eq_of_gradientFlow [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ)
    (x : ι → {v : V // v ∈ G.inputs} → ℝ) (y : ι → {v : V // v ∈ G.outputs} → ℝ)
    (ℓ : ({v : V // v ∈ G.outputs} → ℝ) → ({v : V // v ∈ G.outputs} → ℝ) → ℝ)
    (hℓ : ∀ i : ι, ∀ z, IsLocallyLipschitzAt (fun z' ↦ ℓ z' (y i)) z)
    (θ : ℝ → Edge G → ℝ) (g : ℝ → EuclideanSpace ℝ (Edge G))
    (hderiv : ∀ t : ℝ, 0 ≤ t → ∀ e : Edge G,
      HasDerivWithinAt (fun s ↦ θ s e) (-(g t).ofLp e) (Set.Ici 0) t)
    (hgrad : ∀ t : ℝ, 0 ≤ t → HasGradientAt
      (fun p : EuclideanSpace ℝ (Edge G) ↦ empiricalLoss G σ x y ℓ p.ofLp)
      (g t) (WithLp.toLp 2 (θ t))) :
    ∀ t : ℝ, 0 ≤ t → (invariantJacobian G (θ t)).rank = (invariantJacobian G (θ 0)).rank :=
  rank_invariantJacobian_eq_of_clarkeGradientFlow G hσ x y ℓ hℓ θ (fun t e ↦ -(g t).ofLp e)
    hderiv fun t ht ↦ by
      rw [show -WithLp.toLp 2 (fun e ↦ -(g t).ofLp e) = g t from by ext e; simp]
      exact hasGradientAt_mem_clarkeGradSubdiff (hgrad t ht)

/-- Singularity unreachability under Clarke subgradient flow: `θ t` is a singularity of
`invariantSet G c` if and only if `θ 0` is. -/
theorem isSingularity_iff_of_clarkeGradientFlow [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ)
    (x : ι → {v : V // v ∈ G.inputs} → ℝ) (y : ι → {v : V // v ∈ G.outputs} → ℝ)
    (ℓ : ({v : V // v ∈ G.outputs} → ℝ) → ({v : V // v ∈ G.outputs} → ℝ) → ℝ)
    (hℓ : ∀ i : ι, ∀ z, IsLocallyLipschitzAt (fun z' ↦ ℓ z' (y i)) z)
    (c : Hidden G → ℝ) (θ θ' : ℝ → Edge G → ℝ)
    (hderiv : ∀ t : ℝ, 0 ≤ t → ∀ e : Edge G,
      HasDerivWithinAt (fun s ↦ θ s e) (θ' t e) (Set.Ici 0) t)
    (hflow : ∀ t : ℝ, 0 ≤ t →
      -WithLp.toLp 2 (θ' t) ∈ clarkeGradSubdiff
        (fun p : EuclideanSpace ℝ (Edge G) ↦ empiricalLoss G σ x y ℓ p.ofLp)
        (WithLp.toLp 2 (θ t)))
    (h0 : θ 0 ∈ invariantSet G c) :
    ∀ t : ℝ, 0 ≤ t → (IsSingularity G c (θ t) ↔ IsSingularity G c (θ 0)) := by
  intro t ht
  rw [isSingularity_def, isSingularity_def,
    rank_invariantJacobian_eq_of_clarkeGradientFlow G hσ x y ℓ hℓ θ θ' hderiv hflow t ht]
  simp [h0, mem_invariantSet_of_clarkeGradientFlow G c
    (fun v _ hα p ↦ empiricalLoss_rescaleNeuron G hσ v hα x y ℓ p.ofLp)
    (isLocallyLipschitzAt_empiricalLoss G hσ x y ℓ hℓ) θ θ' hderiv hflow h0 t ht]

end Proposition7Nonsmooth

end Papers.arxiv_2602_00693
