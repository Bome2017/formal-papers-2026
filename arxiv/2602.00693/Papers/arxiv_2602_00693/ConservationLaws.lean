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
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rescaling Symmetry, Conservation Laws, and Identifiability on `FeedForwardDAG`

Formalization of the rescaling symmetry, gradient/Clarke subgradient orthogonality, conservation
laws, observational distinctness on invariant sets, permutation non-identifiability, and pruning
score invariance from `arXiv:2602.00693v1` (Section 2, Appendix B, Appendix G.1), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Rescaling action & forward-pass invariance** (`rescaleNeuron_mul`, `rescaleNeuron_inv`,
   `evalNode_rescaleNeuron`, `forwardMap_rescaleNeuron`, `empiricalLoss_rescaleNeuron`).
2. **Orbit freeness & tangent vector** (`rescaleNeuron_eq_self_iff`, `rescalingTangent`,
   `hasDerivAt_rescaleNeuron_one`).
3. **Smooth & Clarke subgradient orthogonality** (`hasFDerivAt_rescalingTangent_eval_eq_zero`,
   `neuronInner_eq_zero_of_hasGradientAt_rescaleNeuron_invariant`,
   `neuronInner_eq_zero_of_mem_clarkeGradSubdiff`).
4. **Conservation laws (Propositions 1 & 2)**
   (`forall_neuronInner_eq_zero_iff_reducedIncidenceMatrix_mulVec`,
   `mem_invariantSet_of_hasDerivWithinAt_mulVec_eq_zero`,
   `mem_invariantSet_of_hasDerivAt_mulVec_eq_zero`, `mem_invariantSet_of_gradientFlow`,
   `mem_invariantSet_of_clarkeGradientFlow`).
5. **Observational distinctness on `invariantSet` & permutation non-identifiability**
   (`rescaleNeuron_eq_self_of_mem_invariantSet`, `rescaleAll`, `forwardMap_rescaleAll`,
   `rescaleAll_eq_self_of_mem_invariantSet`, `permEdge`, `permHidden`,
   `comp_permEdge_mem_invariantSet`, `forwardMap_comp_permEdge`,
   `exists_diamond_permutation_nonIdentifiable`).
6. **Pruning score symmetry & asymmetry** (`pruningScore_rescaleNeuron_self`,
   `exists_maxPruningScore_not_invariant`).

## Source correspondence

- `main.tex` (`arXiv:2602.00693v1`):
  - Section 2 (`sec:setup`, L200–288): homogeneity symmetry, Clarke gradient orthogonality,
    Proposition 1 (`eq:conserved_all`), Proposition 2 (`prop:conservation_laws`), observational
    distinctness on `invariantSet` wrt rescaling, and permutation non-identifiability.
  - Appendix B (`appendix:orthogonality`, L575–600): orbit freeness, tangent vector of
    `T^v_α(θ)`, and inner-product orthogonality `⟨θ, g(θ)⟩_v = 0`.
  - Appendix G.1 (L1317–1327): `pruningScore` invariance vs `maxPruningScore` non-invariance.
-/

public section

open Finset Matrix Relation Set

namespace Papers.arxiv_2602_00693

open VariationalAnalysis Filter
open scoped Topology

section RescalingSymmetry

universe u
variable {V : Type u}

private lemma wf_transGen_adj [Finite V] (G : FeedForwardDAG V) :
    WellFounded (fun u v : V ↦ TransGen G.graph.Adj u v) :=
  have : IsTrans V (TransGen G.graph.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  have : Std.Irrefl (TransGen G.graph.Adj) := ⟨G.acyclic⟩
  Finite.wellFounded_of_trans_of_irrefl _

/-- Composition law `T^v_α (T^v_β θ) = T^v_{α * β} θ` for neuron rescaling. -/
@[simp]
theorem rescaleNeuron_mul [DecidableEq V] (G : FeedForwardDAG V) (v : Hidden G)
    (α β : ℝ) (θ : Edge G → ℝ) :
    rescaleNeuron G v α (rescaleNeuron G v β θ) = rescaleNeuron G v (α * β) θ := by
  ext e
  by_cases hdst : e.dst = v.val
  · simp [hdst, mul_assoc]
  · by_cases hsrc : e.src = v.val
    · rw [rescaleNeuron_apply_out G v α _ hsrc, rescaleNeuron_apply_out G v β θ hsrc,
        rescaleNeuron_apply_out G v (α * β) θ hsrc, mul_inv]
      ring
    · simp [hsrc, hdst]

/-- Left inversion law `T^v_{α⁻¹} (T^v_α θ) = θ` for nonzero `α`. -/
theorem rescaleNeuron_inv [DecidableEq V] (G : FeedForwardDAG V) (v : Hidden G)
    {α : ℝ} (hα : α ≠ 0) (θ : Edge G → ℝ) :
    rescaleNeuron G v α⁻¹ (rescaleNeuron G v α θ) = θ := by
  simp [hα]

/-- Right inversion law `T^v_α (T^v_{α⁻¹} θ) = θ` for nonzero `α`. -/
theorem rescaleNeuron_mul_inv [DecidableEq V] (G : FeedForwardDAG V) (v : Hidden G)
    {α : ℝ} (hα : α ≠ 0) (θ : Edge G → ℝ) :
    rescaleNeuron G v α (rescaleNeuron G v α⁻¹ θ) = θ := by
  simp [hα]

/-- Rescaling actions at distinct hidden neurons commute. -/
theorem rescaleNeuron_comm [DecidableEq V] (G : FeedForwardDAG V) {u v : Hidden G} (huv : u ≠ v)
    (α β : ℝ) (θ : Edge G → ℝ) :
    rescaleNeuron G u α (rescaleNeuron G v β θ) =
      rescaleNeuron G v β (rescaleNeuron G u α θ) := by
  have hne : u.val ≠ v.val := fun h ↦ huv (Hidden.ext h)
  ext e
  by_cases h1 : e.dst = u.val <;> by_cases h2 : e.src = u.val <;>
    by_cases h3 : e.dst = v.val <;> by_cases h4 : e.src = v.val
  all_goals simp_all [rescaleNeuron_def]
  all_goals ring

/-- Under positive homogeneity of `σ`, neuron rescaling at `v` with `α > 0` scales the activation
of `v` by `α` and preserves all other neuron activations. -/
theorem evalNode_rescaleNeuron [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ) (v : Hidden G) {α : ℝ} (hα : 0 < α)
    (θ : Edge G → ℝ) (x : {u : V // u ∈ G.inputs} → ℝ) (u : V) :
    evalNode G σ (rescaleNeuron G v α θ) x u =
      if u = v.val then α * evalNode G σ θ x u else evalNode G σ θ x u := by
  have hσ' := (isPosHomogeneous_def σ).mp hσ
  refine (wf_transGen_adj G).induction (C := fun u ↦
    evalNode G σ (rescaleNeuron G v α θ) x u =
      if u = v.val then α * evalNode G σ θ x u else evalNode G σ θ x u) u ?_
  intro y ih
  by_cases hy_in : y ∈ G.inputs
  · have hne : y ≠ v.val := fun h ↦ v.notMem_inputs (h ▸ hy_in)
    simp [hy_in, hne]
  · have hpre_ne : y ≠ v.val →
        preact G σ (rescaleNeuron G v α θ) x y = preact G σ θ x y := by
      intro hne
      rw [preact_def, preact_def]
      dsimp only
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs with hw
      · have ihw := ih w (.single hw)
        let e : Edge G := ⟨w, y, hw⟩
        by_cases hwv : w = v.val
        · rw [ihw, ite_eq_left_iff.mpr fun h ↦ absurd hwv h,
            rescaleNeuron_apply_out G v α θ (hwv : e.src = v.val)]
          calc (α⁻¹ * θ e) * (α * evalNode G σ θ x w)
              = (α⁻¹ * α) * (θ e * evalNode G σ θ x w) := by ring
            _ = θ e * evalNode G σ θ x w := by rw [inv_mul_cancel₀ hα.ne', one_mul]
        · rw [ihw, ite_eq_right_iff.mpr fun h ↦ absurd h hwv,
            rescaleNeuron_apply_other G v α θ hwv hne]
      · rfl
    by_cases hy_out : y ∈ G.outputs
    · have hne : y ≠ v.val := fun h ↦ v.notMem_outputs (h ▸ hy_out)
      rw [evalNode_of_mem_outputs _ _ _ _ hy_out, evalNode_of_mem_outputs _ _ _ _ hy_out,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, hpre_ne hne]
    · rw [evalNode_of_mem_hidden _ _ _ _ hy_in hy_out,
        evalNode_of_mem_hidden _ _ _ _ hy_in hy_out]
      by_cases hyv : y = v.val
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyv h]
        have hpre_eq : preact G σ (rescaleNeuron G v α θ) x y = α * preact G σ θ x y := by
          rw [preact_def, preact_def]
          dsimp only
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs with hw
          · let e : Edge G := ⟨w, y, hw⟩
            have hwv : w ≠ v.val := hyv ▸ G.edge_ne e
            rw [ih w (.single hw), ite_eq_right_iff.mpr fun h ↦ absurd h hwv,
              rescaleNeuron_apply_in G v α θ (hyv : e.dst = v.val)]
            ring
          · simp
        rw [hpre_eq, hσ' α hα.le]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyv, hpre_ne hyv]

/-- The network forward map `forwardMap G σ θ` is invariant under positive hidden-neuron rescaling
when `σ` is positively homogeneous. -/
theorem forwardMap_rescaleNeuron [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ) (v : Hidden G) {α : ℝ} (hα : 0 < α)
    (θ : Edge G → ℝ) (x : {u : V // u ∈ G.inputs} → ℝ) :
    forwardMap G σ (rescaleNeuron G v α θ) x = forwardMap G σ θ x := by
  ext u
  rw [forwardMap_def, forwardMap_def]
  dsimp only
  have hne : u.1 ≠ v.val := fun h ↦ v.notMem_outputs (h ▸ u.2)
  rw [evalNode_rescaleNeuron G hσ v hα θ x u.1, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Empirical loss `empiricalLoss` is invariant under positive hidden-neuron rescaling when `σ` is
positively homogeneous. -/
theorem empiricalLoss_rescaleNeuron [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι]
    (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ) (v : Hidden G)
    {α : ℝ} (hα : 0 < α) (x : ι → {u : V // u ∈ G.inputs} → ℝ)
    (y : ι → {u : V // u ∈ G.outputs} → ℝ)
    (ℓ : ({u : V // u ∈ G.outputs} → ℝ) → ({u : V // u ∈ G.outputs} → ℝ) → ℝ)
    (θ : Edge G → ℝ) :
    empiricalLoss G σ x y ℓ (rescaleNeuron G v α θ) = empiricalLoss G σ x y ℓ θ := by
  simp only [empiricalLoss_def, forwardMap_rescaleNeuron G hσ v hα θ]

end RescalingSymmetry

section RescalingOrbitAndOrthogonality

universe u
variable {V : Type u}

/-- Orbit freeness (Appendix B): if `θ` is non-zero on at least one edge incident to `v`, then
`T^v_α(θ) = θ ↔ α = 1` for any `α : ℝ` (and in particular on the `α > 0` rescaling orbit). -/
theorem rescaleNeuron_eq_self_iff [DecidableEq V] (G : FeedForwardDAG V) (v : Hidden G)
    {α : ℝ} {θ : Edge G → ℝ}
    (hθ : ∃ e : Edge G, (e.dst = v.val ∨ e.src = v.val) ∧ θ e ≠ 0) :
    rescaleNeuron G v α θ = θ ↔ α = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rescaleNeuron_one G v θ⟩
  obtain ⟨e, he, hne⟩ := hθ
  have hfe := congrFun h e
  rcases he with hdst | hsrc
  · rw [rescaleNeuron_apply_in G v α θ hdst] at hfe
    exact mul_right_cancel₀ hne (hfe.trans (one_mul (θ e)).symm)
  · rw [rescaleNeuron_apply_out G v α θ hsrc] at hfe
    have hinv : α⁻¹ = 1 := mul_right_cancel₀ hne (hfe.trans (one_mul (θ e)).symm)
    simpa using congrArg Inv.inv hinv

/-- Tangent vector `\frac{d}{dα}|_{α=1} T^v_α(θ)` to the rescaling orbit of hidden neuron `v` at
`θ`: `+θ_e` on edges entering `v`, `-θ_e` on edges leaving `v`, and `0` elsewhere. -/
noncomputable def rescalingTangent [DecidableEq V] (G : FeedForwardDAG V) (v : Hidden G)
    (θ : Edge G → ℝ) : Edge G → ℝ :=
  fun e ↦ if e.dst = v.val then θ e else if e.src = v.val then -θ e else 0

theorem rescalingTangent_def [DecidableEq V] (G : FeedForwardDAG V) (v : Hidden G)
    (θ : Edge G → ℝ) :
    rescalingTangent G v θ =
      fun e ↦ if e.dst = v.val then θ e else if e.src = v.val then -θ e else 0 := by
  rfl

@[simp]
theorem rescalingTangent_apply_in [DecidableEq V] (G : FeedForwardDAG V) (v : Hidden G)
    (θ : Edge G → ℝ) {e : Edge G} (he : e.dst = v.val) :
    rescalingTangent G v θ e = θ e := by
  simp [rescalingTangent_def, he]

@[simp]
theorem rescalingTangent_apply_out [DecidableEq V] (G : FeedForwardDAG V) (v : Hidden G)
    (θ : Edge G → ℝ) {e : Edge G} (he : e.src = v.val) :
    rescalingTangent G v θ e = -θ e := by
  have hne : e.dst ≠ v.val := fun h ↦ G.edge_ne e (he.trans h.symm)
  simp [rescalingTangent_def, he, hne]

@[simp]
theorem rescalingTangent_apply_other [DecidableEq V] (G : FeedForwardDAG V) (v : Hidden G)
    (θ : Edge G → ℝ) {e : Edge G} (he1 : e.src ≠ v.val) (he2 : e.dst ≠ v.val) :
    rescalingTangent G v θ e = 0 := by
  simp [rescalingTangent_def, he1, he2]

/-- Entrywise formula expressing `rescalingTangent G v θ e` via `reducedIncidenceMatrix G v e`. -/
theorem rescalingTangent_apply_eq_reducedIncidenceMatrix_mul [DecidableEq V]
    (G : FeedForwardDAG V) (v : Hidden G) (θ : Edge G → ℝ) (e : Edge G) :
    rescalingTangent G v θ e = reducedIncidenceMatrix G v e * θ e := by
  rw [reducedIncidenceMatrix_apply]
  by_cases hdst : e.dst = v.val
  · have hsrc : v.val ≠ e.src := fun h ↦ G.edge_ne e (h.symm.trans hdst.symm)
    rw [rescalingTangent_apply_in G v θ hdst,
      ite_eq_left_iff.mpr fun h ↦ absurd hdst.symm h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hsrc]
    ring
  · by_cases hsrc : e.src = v.val
    · rw [rescalingTangent_apply_out G v θ hsrc,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hdst,
        ite_eq_left_iff.mpr fun h ↦ absurd hsrc.symm h]
      ring
    · rw [rescalingTangent_apply_other G v θ hsrc hdst,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hdst,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hsrc]
      ring

/-- Entrywise formula expressing `rescalingTangent G v θ e` via `fullIncidenceMatrix G v.val e`.
-/
theorem rescalingTangent_apply_eq_fullIncidenceMatrix_mul [DecidableEq V]
    (G : FeedForwardDAG V) (v : Hidden G) (θ : Edge G → ℝ) (e : Edge G) :
    rescalingTangent G v θ e = fullIncidenceMatrix G v.val e * θ e := by
  rw [rescalingTangent_apply_eq_reducedIncidenceMatrix_mul, reducedIncidenceMatrix_apply,
    fullIncidenceMatrix_apply]

/-- Derivative at `α = 1` of the rescaling curve `α ↦ T^v_α(θ)` (Appendix B, eqs. 590–592). -/
theorem hasDerivAt_rescaleNeuron_one [DecidableEq V] (G : FeedForwardDAG V)
    (v : Hidden G) (θ : Edge G → ℝ) :
    HasDerivAt (fun α : ℝ ↦ rescaleNeuron G v α θ) (rescalingTangent G v θ) 1 := by
  rw [hasDerivAt_pi]
  intro e
  by_cases hdst : e.dst = v.val
  · simp_rw [rescaleNeuron_apply_in G v _ θ hdst, rescalingTangent_apply_in G v θ hdst]
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (θ e)
  · by_cases hsrc : e.src = v.val
    · simp_rw [rescaleNeuron_apply_out G v _ θ hsrc, rescalingTangent_apply_out G v θ hsrc]
      simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).mul_const (θ e)
    · simp_rw [rescaleNeuron_apply_other G v _ θ hsrc hdst,
        rescalingTangent_apply_other G v θ hsrc hdst]
      exact hasDerivAt_const (1 : ℝ) (θ e)

/-- Differentiable rescaling invariance forces the directional derivative along
`rescalingTangent G v θ` to vanish (Appendix B). -/
theorem hasFDerivAt_rescalingTangent_eval_eq_zero [Finite V] [DecidableEq V]
    (G : FeedForwardDAG V) (v : Hidden G) {f : (Edge G → ℝ) → ℝ}
    {df : (Edge G → ℝ) →L[ℝ] ℝ} {θ : Edge G → ℝ}
    (hinv : ∀ α : ℝ, 0 < α → f (rescaleNeuron G v α θ) = f θ) (hdf : HasFDerivAt f df θ) :
    df (rescalingTangent G v θ) = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  have hcomp : HasDerivAt (fun α : ℝ ↦ f (rescaleNeuron G v α θ))
      (df (rescalingTangent G v θ)) 1 := by
    have hdf' : HasFDerivAt f df (rescaleNeuron G v 1 θ) := by
      simpa [rescaleNeuron_one] using hdf
    exact hdf'.comp_hasDerivAt (1 : ℝ) (hasDerivAt_rescaleNeuron_one G v θ)
  have hev : (fun α : ℝ ↦ f (rescaleNeuron G v α θ)) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ f θ := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with α hα
    exact hinv α hα
  have hconst : HasDerivAt (fun α : ℝ ↦ f (rescaleNeuron G v α θ)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (f θ)).congr_of_eventuallyEq hev
  exact hcomp.unique hconst

/-- Coordinate-gradient form of smooth orthogonality: `neuronInner G θ g v.val = 0`. -/
theorem neuronInner_eq_zero_of_hasFDerivAt_rescaleNeuron_invariant [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (v : Hidden G) {f : (Edge G → ℝ) → ℝ}
    {df : (Edge G → ℝ) →L[ℝ] ℝ} {θ g : Edge G → ℝ}
    (hinv : ∀ α : ℝ, 0 < α → f (rescaleNeuron G v α θ) = f θ) (hdf : HasFDerivAt f df θ)
    (hg : ∀ w : Edge G → ℝ, df w = ∑ e : Edge G, g e * w e) :
    neuronInner G θ g v.val = 0 := by
  have hzero := hasFDerivAt_rescalingTangent_eval_eq_zero G v hinv hdf
  rw [← hzero, hg (rescalingTangent G v θ), neuronInner_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [rescalingTangent_apply_eq_fullIncidenceMatrix_mul]
  ring

/-- Euclidean gradient form of smooth orthogonality: if `HasGradientAt f g θ` and `f` is invariant
under positive rescaling at `v`, then `neuronInner G θ.ofLp g.ofLp v.val = 0`. -/
theorem neuronInner_eq_zero_of_hasGradientAt_rescaleNeuron_invariant [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (v : Hidden G) {f : EuclideanSpace ℝ (Edge G) → ℝ}
    {θ g : EuclideanSpace ℝ (Edge G)}
    (hinv : ∀ α : ℝ, 0 < α → f (WithLp.toLp 2 (rescaleNeuron G v α θ.ofLp)) = f θ)
    (hgrad : HasGradientAt f g θ) :
    neuronInner G θ.ofLp g.ofLp v.val = 0 := by
  have hdf : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Edge G)) g) θ :=
    hasGradientAt_iff_hasFDerivAt.mp hgrad
  have hcurve : HasDerivAt (fun α : ℝ ↦ WithLp.toLp 2 (rescaleNeuron G v α θ.ofLp))
      (WithLp.toLp 2 (rescalingTangent G v θ.ofLp)) 1 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Edge G ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt 1
      (hasDerivAt_rescaleNeuron_one G v θ.ofLp)
  have hcomp : HasDerivAt (fun α : ℝ ↦ f (WithLp.toLp 2 (rescaleNeuron G v α θ.ofLp)))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Edge G)) g)
        (WithLp.toLp 2 (rescalingTangent G v θ.ofLp))) 1 := by
    have hdf' : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Edge G)) g)
        (WithLp.toLp 2 (rescaleNeuron G v 1 θ.ofLp)) := by
      simpa [rescaleNeuron_one] using hdf
    exact hdf'.comp_hasDerivAt 1 hcurve
  have hev : (fun α : ℝ ↦ f (WithLp.toLp 2 (rescaleNeuron G v α θ.ofLp))) =ᶠ[𝓝 (1 : ℝ)]
      fun _ ↦ f θ := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with α hα
    exact hinv α hα
  have hzero : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Edge G)) g)
      (WithLp.toLp 2 (rescalingTangent G v θ.ofLp)) = 0 :=
    hcomp.unique ((hasDerivAt_const (1 : ℝ) (f θ)).congr_of_eventuallyEq hev)
  rw [← hzero, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, neuronInner_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  change fullIncidenceMatrix G v.val e * (θ.ofLp e * g.ofLp e) =
    rescalingTangent G v θ.ofLp e * g.ofLp e
  rw [rescalingTangent_apply_eq_fullIncidenceMatrix_mul]
  ring

/-- Differentiable `empiricalLoss` satisfies `neuronInner G θ g v.val = 0` at every hidden neuron
`v` whenever `σ` is positively homogeneous. -/
theorem neuronInner_eq_zero_of_empiricalLoss_hasFDerivAt [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ)
    (v : Hidden G) (x : ι → {u : V // u ∈ G.inputs} → ℝ)
    (y : ι → {u : V // u ∈ G.outputs} → ℝ)
    (ℓ : ({u : V // u ∈ G.outputs} → ℝ) → ({u : V // u ∈ G.outputs} → ℝ) → ℝ)
    {df : (Edge G → ℝ) →L[ℝ] ℝ} {θ g : Edge G → ℝ}
    (hdf : HasFDerivAt (empiricalLoss G σ x y ℓ) df θ)
    (hg : ∀ w : Edge G → ℝ, df w = ∑ e : Edge G, g e * w e) :
    neuronInner G θ g v.val = 0 :=
  neuronInner_eq_zero_of_hasFDerivAt_rescaleNeuron_invariant G v
    (fun _ hα ↦ empiricalLoss_rescaleNeuron G hσ v hα x y ℓ θ) hdf hg

private lemma clarkeDirDeriv_rescaleTangent_dir_le_zero [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (v : Hidden G) {f : EuclideanSpace ℝ (Edge G) → ℝ}
    {θ : EuclideanSpace ℝ (Edge G)}
    (hinv : ∀ α : ℝ, 0 < α → ∀ p : EuclideanSpace ℝ (Edge G),
      f (WithLp.toLp 2 (rescaleNeuron G v α p.ofLp)) = f p)
    (hf_lip : IsLocallyLipschitzAt f θ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    clarkeDirDeriv f θ (s • WithLp.toLp 2 (rescalingTangent G v θ.ofLp)) ≤ 0 := by
  let w : EuclideanSpace ℝ (Edge G) := WithLp.toLp 2 (rescalingTangent G v θ.ofLp)
  let T : ℝ → EuclideanSpace ℝ (Edge G) → EuclideanSpace ℝ (Edge G) :=
    fun α p ↦ WithLp.toLp 2 (rescaleNeuron G v α p.ofLp)
  let err : EuclideanSpace ℝ (Edge G) × ℝ → EuclideanSpace ℝ (Edge G) :=
    fun q ↦ WithLp.toLp 2 fun e : Edge G ↦
      if e.dst = v.val then s * (θ.ofLp e - q.1.ofLp e)
      else if e.src = v.val then s * ((1 + s * q.2)⁻¹ * q.1.ofLp e - θ.ofLp e)
      else 0
  have hT_tend : Tendsto (fun q : EuclideanSpace ℝ (Edge G) × ℝ ↦ T (1 + s * q.2) q.1)
      (𝓝 θ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 θ) := by
    have hcont : ContinuousAt (fun q : EuclideanSpace ℝ (Edge G) × ℝ ↦ T (1 + s * q.2) q.1)
        (θ, (0 : ℝ)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Edge G ↦ ℝ)).continuousAt.comp ?_
      rw [continuousAt_pi]
      intro e
      by_cases hdst : e.dst = v.val
      · simp_rw [rescaleNeuron_apply_in G v _ _ hdst]
        exact (continuous_const.add (continuous_const.mul continuous_snd)).continuousAt.mul
          ((PiLp.continuous_apply 2 (fun _ : Edge G ↦ ℝ) e).continuousAt.comp
            continuous_fst.continuousAt)
      · by_cases hsrc : e.src = v.val
        · simp_rw [rescaleNeuron_apply_out G v _ _ hsrc]
          have h1 : (1 + s * (0 : ℝ)) ≠ 0 := by norm_num
          exact ((continuous_const.add (continuous_const.mul continuous_snd)).continuousAt.inv₀
            h1).mul ((PiLp.continuous_apply 2 (fun _ : Edge G ↦ ℝ) e).continuousAt.comp
              continuous_fst.continuousAt)
        · simp_rw [rescaleNeuron_apply_other G v _ _ hsrc hdst]
          exact (PiLp.continuous_apply 2 (fun _ : Edge G ↦ ℝ) e).continuousAt.comp
            continuous_fst.continuousAt
    have hT0 : T (1 + s * 0) θ = θ := by ext e; simp [T, rescaleNeuron_one]
    have hlim : Tendsto (fun q : EuclideanSpace ℝ (Edge G) × ℝ ↦ T (1 + s * q.2) q.1)
        (𝓝 (θ, (0 : ℝ))) (𝓝 θ) := by simpa only [hT0] using hcont.tendsto
    exact hlim.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
  have herr_tend : Tendsto err (𝓝 θ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (0 : EuclideanSpace ℝ (Edge G))) := by
    have hcont : ContinuousAt err (θ, (0 : ℝ)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Edge G ↦ ℝ)).continuousAt.comp ?_
      rw [continuousAt_pi]
      intro e
      by_cases hdst : e.dst = v.val
      · simp only [hdst, ↓reduceIte]
        exact continuousAt_const.mul (continuousAt_const.sub
          ((PiLp.continuous_apply 2 (fun _ : Edge G ↦ ℝ) e).continuousAt.comp
            continuous_fst.continuousAt))
      · by_cases hsrc : e.src = v.val
        · simp only [hdst, hsrc, ↓reduceIte]
          have h1 : (1 + s * (0 : ℝ)) ≠ 0 := by norm_num
          exact continuousAt_const.mul ((((continuous_const.add
            (continuous_const.mul continuous_snd)).continuousAt.inv₀ h1).mul
              ((PiLp.continuous_apply 2 (fun _ : Edge G ↦ ℝ) e).continuousAt.comp
                continuous_fst.continuousAt)).sub continuousAt_const)
        · simp only [hdst, hsrc, ↓reduceIte]
          exact continuousAt_const
    have herr0 : err (θ, (0 : ℝ)) = 0 := by
      ext e
      by_cases hdst : e.dst = v.val <;> by_cases hsrc : e.src = v.val <;>
        simp [err, hdst, hsrc]
    have hlim : Tendsto err (𝓝 (θ, (0 : ℝ))) (𝓝 0) := by
      simpa only [herr0] using hcont.tendsto
    exact hlim.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
  have hw_tend : Tendsto (fun q : EuclideanSpace ℝ (Edge G) × ℝ ↦ q.1 + q.2 • (s • w))
      (𝓝 θ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 θ) := by
    have hcont : Continuous (fun q : EuclideanSpace ℝ (Edge G) × ℝ ↦ q.1 + q.2 • (s • w)) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    have hlim : Tendsto (fun q : EuclideanSpace ℝ (Edge G) × ℝ ↦ q.1 + q.2 • (s • w))
        (𝓝 (θ, (0 : ℝ))) (𝓝 θ) := by simpa using hcont.tendsto (θ, (0 : ℝ))
    exact hlim.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
  obtain ⟨K, hK⟩ := isLocallyLipschitzAt_iff.mp hf_lip
  rcases isLocallyLipschitzWithAt_iff.mp hK with ⟨hK_nonneg, U, hU, hlip⟩
  have hle_eps : ∀ ε : ℝ, 0 < ε → clarkeDirDeriv f θ (s • w) ≤ (ε : EReal) := by
    intro ε hε
    rw [clarkeDirDeriv_def]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    have hnorm_tend : Tendsto (fun q : EuclideanSpace ℝ (Edge G) × ℝ ↦ K * ‖err q‖)
        (𝓝 θ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul herr_tend.norm
    have hbound : ∀ᶠ q : EuclideanSpace ℝ (Edge G) × ℝ in 𝓝 θ ×ˢ 𝓝[>] (0 : ℝ),
        K * ‖err q‖ ≤ ε := hnorm_tend.eventually (Iic_mem_nhds hε)
    have ht_half : (Set.univ : Set (EuclideanSpace ℝ (Edge G))) ×ˢ Ioo (0 : ℝ) (1 / 2) ∈
        𝓝 θ ×ˢ 𝓝[>] (0 : ℝ) :=
      prod_mem_prod univ_mem (Ioo_mem_nhdsGT (by positivity))
    filter_upwards [hw_tend.eventually hU, hT_tend.eventually hU, ht_half, hbound] with
      q hq1 hq2 ⟨_, ht_pos, ht_lt⟩ hKerr
    have hα_pos : 0 < 1 + s * q.2 := by
      rcases hs with rfl | rfl <;> linarith
    have hfT : f (T (1 + s * q.2) q.1) = f q.1 := hinv (1 + s * q.2) hα_pos q.1
    have hdiff_vec : q.1 + q.2 • (s • w) - T (1 + s * q.2) q.1 = q.2 • err q := by
      ext e
      change (q.1.ofLp e + q.2 * (s * w.ofLp e)) - rescaleNeuron G v (1 + s * q.2) q.1.ofLp e =
        q.2 * (err q).ofLp e
      by_cases hdst : e.dst = v.val
      · simp only [w, err, hdst, ↓reduceIte, rescalingTangent_apply_in G v θ.ofLp hdst,
          rescaleNeuron_apply_in G v (1 + s * q.2) q.1.ofLp hdst]
        ring
      · by_cases hsrc : e.src = v.val
        · simp only [w, err, hdst, hsrc, ↓reduceIte, rescalingTangent_apply_out G v θ.ofLp hsrc,
            rescaleNeuron_apply_out G v (1 + s * q.2) q.1.ofLp hsrc]
          have h1 : (1 - (1 + s * q.2)⁻¹) = (s * q.2) * (1 + s * q.2)⁻¹ := by
            field_simp [hα_pos.ne']
            ring
          calc q.1.ofLp e + q.2 * (s * -θ.ofLp e) - (1 + s * q.2)⁻¹ * q.1.ofLp e
              = (1 - (1 + s * q.2)⁻¹) * q.1.ofLp e - q.2 * (s * θ.ofLp e) := by ring
            _ = (s * q.2) * (1 + s * q.2)⁻¹ * q.1.ofLp e - q.2 * (s * θ.ofLp e) := by rw [h1]
            _ = q.2 * (s * ((1 + s * q.2)⁻¹ * q.1.ofLp e - θ.ofLp e)) := by ring
        · simp [w, err, hdst, hsrc]
    have hquot_le : (f (q.1 + q.2 • (s • w)) - f q.1) / q.2 ≤ ε := by
      calc (f (q.1 + q.2 • (s • w)) - f q.1) / q.2
          ≤ |f (q.1 + q.2 • (s • w)) - f q.1| / q.2 := by gcongr; exact le_abs_self _
        _ = |f (q.1 + q.2 • (s • w)) - f (T (1 + s * q.2) q.1)| / q.2 := by rw [hfT]
        _ ≤ (K * ‖q.1 + q.2 • (s • w) - T (1 + s * q.2) q.1‖) / q.2 := by
            gcongr; exact hlip _ hq1 _ hq2
        _ = (K * (q.2 * ‖err q‖)) / q.2 := by
            rw [hdiff_vec, norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ = K * ‖err q‖ := by rw [mul_left_comm, mul_div_cancel_left₀ _ ht_pos.ne']
        _ ≤ ε := hKerr
    exact EReal.coe_le_coe_iff.mpr hquot_le
  have hreal_le : (clarkeDirDeriv f θ (s • w)).toReal ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set r : ℝ := (clarkeDirDeriv f θ (s • w)).toReal
    have hr : (r : EReal) = clarkeDirDeriv f θ (s • w) := hK.coe_toReal_clarkeDirDeriv (s • w)
    have hle := hle_eps (r / 2) (half_pos hpos)
    rw [← hr, EReal.coe_le_coe_iff] at hle
    linarith
  rw [← hK.coe_toReal_clarkeDirDeriv (s • w)]
  exact EReal.coe_le_coe_iff.mpr hreal_le

/-- Nonsmooth Clarke subgradient orthogonality (Section 2, L220–240): for any locally Lipschitz
function `f : EuclideanSpace ℝ (Edge G) → ℝ` invariant under positive neuron rescaling at `v`,
every Clarke generalized gradient `g ∈ clarkeGradSubdiff f θ` satisfies
`neuronInner G θ.ofLp g.ofLp v.val = 0`. -/
theorem neuronInner_eq_zero_of_mem_clarkeGradSubdiff [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (v : Hidden G) {f : EuclideanSpace ℝ (Edge G) → ℝ}
    {θ g : EuclideanSpace ℝ (Edge G)}
    (hinv : ∀ α : ℝ, 0 < α → ∀ p : EuclideanSpace ℝ (Edge G),
      f (WithLp.toLp 2 (rescaleNeuron G v α p.ofLp)) = f p)
    (hf_lip : IsLocallyLipschitzAt f θ) (hg : g ∈ clarkeGradSubdiff f θ) :
    neuronInner G θ.ofLp g.ofLp v.val = 0 := by
  let w : EuclideanSpace ℝ (Edge G) := WithLp.toLp 2 (rescalingTangent G v θ.ofLp)
  have hpos : ((inner ℝ g w : ℝ) : EReal) ≤ 0 := by
    have h1 := mem_clarkeGradSubdiff_iff_forall_inner_le.mp hg w
    have h2 := clarkeDirDeriv_rescaleTangent_dir_le_zero G v hinv hf_lip (Or.inl rfl)
    rw [one_smul] at h2
    exact h1.trans h2
  have hneg : ((inner ℝ g (-w) : ℝ) : EReal) ≤ 0 := by
    have h1 := mem_clarkeGradSubdiff_iff_forall_inner_le.mp hg (-w)
    have h2 := clarkeDirDeriv_rescaleTangent_dir_le_zero G v hinv hf_lip (Or.inr rfl)
    rw [neg_one_smul] at h2
    exact h1.trans h2
  have hinner_le : inner ℝ g w ≤ 0 := EReal.coe_le_coe_iff.mp hpos
  have hinner_ge : 0 ≤ inner ℝ g w := by
    have hle : -(inner ℝ g w : ℝ) ≤ 0 := by
      rw [← inner_neg_right]
      exact EReal.coe_le_coe_iff.mp hneg
    linarith
  have hinner_zero : (inner ℝ g w : ℝ) = 0 := le_antisymm hinner_le hinner_ge
  rw [← hinner_zero, PiLp.inner_apply, neuronInner_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  change fullIncidenceMatrix G v.val e * (θ.ofLp e * g.ofLp e) =
    rescalingTangent G v θ.ofLp e * g.ofLp e
  rw [rescalingTangent_apply_eq_fullIncidenceMatrix_mul]
  ring

/-- Clarke generalized gradient orthogonality applied directly to `empiricalLoss`. -/
theorem neuronInner_eq_zero_of_empiricalLoss_mem_clarkeGradSubdiff [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (G : FeedForwardDAG V) {σ : ℝ → ℝ} (hσ : IsPosHomogeneous σ)
    (v : Hidden G) (x : ι → {u : V // u ∈ G.inputs} → ℝ)
    (y : ι → {u : V // u ∈ G.outputs} → ℝ)
    (ℓ : ({u : V // u ∈ G.outputs} → ℝ) → ({u : V // u ∈ G.outputs} → ℝ) → ℝ)
    {θ g : EuclideanSpace ℝ (Edge G)}
    (hf_lip : IsLocallyLipschitzAt
      (fun p : EuclideanSpace ℝ (Edge G) ↦ empiricalLoss G σ x y ℓ p.ofLp) θ)
    (hg : g ∈ clarkeGradSubdiff
      (fun p : EuclideanSpace ℝ (Edge G) ↦ empiricalLoss G σ x y ℓ p.ofLp) θ) :
    neuronInner G θ.ofLp g.ofLp v.val = 0 :=
  neuronInner_eq_zero_of_mem_clarkeGradSubdiff G v
    (fun _ hα p ↦ empiricalLoss_rescaleNeuron G hσ v hα x y ℓ p.ofLp) hf_lip hg

end RescalingOrbitAndOrthogonality

section ConservationLawsAndInvariantSet

universe u
variable {V : Type u}

/-- Proposition 1 (`eq:conserved_all`): neuronwise orthogonality `⟨θ, g⟩_v = 0` for all hidden
neurons `v` is equivalent to `reducedIncidenceMatrix G *ᵥ (θ ⊙ g) = 0`. -/
theorem forall_neuronInner_eq_zero_iff_reducedIncidenceMatrix_mulVec
    [Fintype V] [DecidableEq V] (G : FeedForwardDAG V) (θ g : Edge G → ℝ) :
    (∀ v : Hidden G, neuronInner G θ g v.val = 0) ↔
      reducedIncidenceMatrix G *ᵥ (fun e ↦ θ e * g e) = 0 := by
  simp only [funext_iff, Pi.zero_apply, reducedIncidenceMatrix_mulVec_mul]

/-- Proposition 2 (`prop:conservation_laws`, half-line `HasDerivWithinAt` version): along any
trajectory `θ : ℝ → Edge G → ℝ` differentiable on `Set.Ici 0` satisfying
`reducedIncidenceMatrix G *ᵥ (θ t ⊙ θ' t) = 0` for all `t ≥ 0`, if `θ 0 ∈ invariantSet G c` then
`θ t ∈ invariantSet G c` for every `t ≥ 0`. -/
theorem mem_invariantSet_of_hasDerivWithinAt_mulVec_eq_zero [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) (θ θ' : ℝ → Edge G → ℝ)
    (hderiv : ∀ t : ℝ, 0 ≤ t → ∀ e : Edge G,
      HasDerivWithinAt (fun s ↦ θ s e) (θ' t e) (Set.Ici 0) t)
    (hflow : ∀ t : ℝ, 0 ≤ t →
      reducedIncidenceMatrix G *ᵥ (fun e ↦ θ t e * θ' t e) = 0)
    (h0 : θ 0 ∈ invariantSet G c) :
    ∀ t : ℝ, 0 ≤ t → θ t ∈ invariantSet G c := by
  intro t ht
  rw [mem_invariantSet_iff, funext_iff]
  intro v
  have h0v : (reducedIncidenceMatrix G *ᵥ (fun e ↦ θ 0 e ^ 2)) v = c v :=
    congrFun (mem_invariantSet_iff.mp h0) v
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact h0v
  let φ : ℝ → ℝ := fun s ↦ ∑ e : Edge G, reducedIncidenceMatrix G v e * θ s e ^ 2
  have hφ_eq : ∀ s : ℝ, φ s = (reducedIncidenceMatrix G *ᵥ (fun e ↦ θ s e ^ 2)) v := by
    intro s
    simp [φ, Matrix.mulVec, dotProduct]
  have hφ_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt φ 0 (Set.Ici 0) s := by
    intro s hs
    have hsum : HasDerivWithinAt φ
        (∑ e : Edge G, reducedIncidenceMatrix G v e * (2 * θ s e ^ (2 - 1) * θ' s e))
        (Set.Ici 0) s := by
      have hsum' := HasDerivWithinAt.sum (u := (Finset.univ : Finset (Edge G)))
        (A := fun e s' ↦ reducedIncidenceMatrix G v e * θ s' e ^ 2)
        (A' := fun e ↦ reducedIncidenceMatrix G v e * (2 * θ s e ^ (2 - 1) * θ' s e))
        (s := Set.Ici (0 : ℝ)) (x := s) fun e _ ↦
          ((hderiv s hs e).pow 2).const_mul (reducedIncidenceMatrix G v e)
      have hfun : (∑ i : Edge G, fun s' ↦ reducedIncidenceMatrix G v i * θ s' i ^ 2) = φ := by
        ext s'; simp [φ]
      rwa [hfun] at hsum'
    have hzero : (∑ e : Edge G, reducedIncidenceMatrix G v e * (2 * θ s e ^ (2 - 1) * θ' s e)) =
        0 := by
      have hmul := congrFun (hflow s hs) v
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hmul
      calc (∑ e : Edge G, reducedIncidenceMatrix G v e * (2 * θ s e ^ (2 - 1) * θ' s e))
          = 2 * ∑ e : Edge G, reducedIncidenceMatrix G v e * (θ s e * θ' s e) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            norm_num; ring
        _ = 2 * 0 := by rw [hmul]
        _ = 0 := mul_zero 2
    exact hzero ▸ hsum
  have hφ_cont : ContinuousOn φ (Icc 0 t) := by
    intro s hs
    exact ((hφ_deriv s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hφ_right : ∀ s ∈ Ico 0 t, HasDerivWithinAt φ 0 (Set.Ici s) s := by
    intro s hs
    exact (hφ_deriv s hs.1).mono (Ici_subset_Ici.mpr hs.1)
  have hconst : φ t = φ 0 :=
    constant_of_has_deriv_right_zero hφ_cont hφ_right t ⟨ht_pos.le, le_rfl⟩
  rw [← hφ_eq t, hconst, hφ_eq 0, h0v]

/-- Proposition 2 (`prop:conservation_laws`, global `HasDerivAt` version). -/
theorem mem_invariantSet_of_hasDerivAt_mulVec_eq_zero [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) (θ θ' : ℝ → Edge G → ℝ)
    (hderiv : ∀ t : ℝ, 0 ≤ t → ∀ e : Edge G, HasDerivAt (fun s ↦ θ s e) (θ' t e) t)
    (hflow : ∀ t : ℝ, 0 ≤ t →
      reducedIncidenceMatrix G *ᵥ (fun e ↦ θ t e * θ' t e) = 0)
    (h0 : θ 0 ∈ invariantSet G c) :
    ∀ t : ℝ, 0 ≤ t → θ t ∈ invariantSet G c :=
  mem_invariantSet_of_hasDerivWithinAt_mulVec_eq_zero G c θ θ'
    (fun t ht e ↦ (hderiv t ht e).hasDerivWithinAt) hflow h0

/-- Proposition 2 for negative-gradient flows `θ'(t) = -g(t)` satisfying `⟨θ(t), g(t)⟩_v = 0` at
every hidden neuron `v`. -/
theorem mem_invariantSet_of_gradientFlow [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) (θ g : ℝ → Edge G → ℝ)
    (hderiv : ∀ t : ℝ, 0 ≤ t → ∀ e : Edge G,
      HasDerivWithinAt (fun s ↦ θ s e) (-g t e) (Set.Ici 0) t)
    (hflow : ∀ t : ℝ, 0 ≤ t → ∀ v : Hidden G, neuronInner G (θ t) (g t) v.val = 0)
    (h0 : θ 0 ∈ invariantSet G c) :
    ∀ t : ℝ, 0 ≤ t → θ t ∈ invariantSet G c := by
  refine mem_invariantSet_of_hasDerivWithinAt_mulVec_eq_zero G c θ (fun t e ↦ -g t e) hderiv
    (fun t ht ↦ ?_) h0
  have hmv : reducedIncidenceMatrix G *ᵥ (fun e ↦ θ t e * g t e) = 0 :=
    (forall_neuronInner_eq_zero_iff_reducedIncidenceMatrix_mulVec G (θ t) (g t)).mp (hflow t ht)
  ext v
  have hv := congrFun hmv v
  simp only [Pi.zero_apply, reducedIncidenceMatrix_mulVec_mul] at hv ⊢
  simp only [neuronInner_def, mul_neg] at hv ⊢
  simpa [Finset.sum_neg_distrib] using congrArg Neg.neg hv

/-- Conservation law along a Clarke gradient flow `θ'(t) ∈ -clarkeGradSubdiff f (θ(t))` of any
locally Lipschitz, positive-rescaling-invariant objective `f : EuclideanSpace ℝ (Edge G) → ℝ`. -/
theorem mem_invariantSet_of_clarkeGradientFlow [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    {f : EuclideanSpace ℝ (Edge G) → ℝ}
    (hinv : ∀ (v : Hidden G) (α : ℝ), 0 < α → ∀ p : EuclideanSpace ℝ (Edge G),
      f (WithLp.toLp 2 (rescaleNeuron G v α p.ofLp)) = f p)
    (hf_lip : ∀ p : EuclideanSpace ℝ (Edge G), IsLocallyLipschitzAt f p)
    (θ θ' : ℝ → Edge G → ℝ)
    (hderiv : ∀ t : ℝ, 0 ≤ t → ∀ e : Edge G,
      HasDerivWithinAt (fun s ↦ θ s e) (θ' t e) (Set.Ici 0) t)
    (hflow : ∀ t : ℝ, 0 ≤ t →
      -WithLp.toLp 2 (θ' t) ∈ clarkeGradSubdiff f (WithLp.toLp 2 (θ t)))
    (h0 : θ 0 ∈ invariantSet G c) :
    ∀ t : ℝ, 0 ≤ t → θ t ∈ invariantSet G c := by
  refine mem_invariantSet_of_gradientFlow G c θ (fun t e ↦ -θ' t e) ?_ ?_ h0
  · intro t ht e; simpa using hderiv t ht e
  · intro t ht v
    exact neuronInner_eq_zero_of_mem_clarkeGradSubdiff G v (hinv v) (hf_lip _) (hflow t ht)

end ConservationLawsAndInvariantSet

section DistinctnessAndNonIdentifiability

universe u
variable {V : Type u}

/-- Observational distinctness wrt single-neuron rescaling (Section 2, L285–286): if both `θ` and
`rescaleNeuron G v α θ` (`α > 0`) lie in the same `invariantSet G c`, then they are equal. -/
theorem rescaleNeuron_eq_self_of_mem_invariantSet [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) {c : Hidden G → ℝ} (v : Hidden G) {α : ℝ} (hα : 0 < α)
    {θ : Edge G → ℝ} (hθ : θ ∈ invariantSet G c)
    (hres : rescaleNeuron G v α θ ∈ invariantSet G c) :
    rescaleNeuron G v α θ = θ := by
  by_cases hα1 : α = 1
  · simp [hα1]
  let A : ℝ := ∑ e ∈ Finset.univ.filter (fun e : Edge G ↦ e.dst = v.val), θ e ^ 2
  let B : ℝ := ∑ e ∈ Finset.univ.filter (fun e : Edge G ↦ e.src = v.val), θ e ^ 2
  have h1 : neuronInner G θ θ v.val = c v := mem_invariantSet_iff_neuronInner.mp hθ v
  have h2 : neuronInner G (rescaleNeuron G v α θ) (rescaleNeuron G v α θ) v.val = c v :=
    mem_invariantSet_iff_neuronInner.mp hres v
  have h1' : A - B = c v := by
    rw [neuronInner_eq_sum_in_sub_sum_out] at h1
    simpa [A, B, sq] using h1
  have h2' : α ^ 2 * A - (α⁻¹) ^ 2 * B = c v := by
    rw [neuronInner_eq_sum_in_sub_sum_out] at h2
    have hA : (∑ e ∈ Finset.univ.filter (fun e : Edge G ↦ e.dst = v.val),
        rescaleNeuron G v α θ e * rescaleNeuron G v α θ e) = α ^ 2 * A := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [rescaleNeuron_apply_in G v α θ (Finset.mem_filter.mp he).2]; ring
    have hB : (∑ e ∈ Finset.univ.filter (fun e : Edge G ↦ e.src = v.val),
        rescaleNeuron G v α θ e * rescaleNeuron G v α θ e) = (α⁻¹) ^ 2 * B := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [rescaleNeuron_apply_out G v α θ (Finset.mem_filter.mp he).2]; ring
    rwa [hA, hB] at h2
  have hfac : (α ^ 2 - 1) * (A + (α⁻¹) ^ 2 * B) = 0 := by
    have hmul : α ^ 2 * (α⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hα.ne', one_pow]
    calc (α ^ 2 - 1) * (A + (α⁻¹) ^ 2 * B)
        = (α ^ 2 - 1) * A + (α ^ 2 * (α⁻¹) ^ 2 - (α⁻¹) ^ 2) * B := by ring
      _ = (α ^ 2 * A - (α⁻¹) ^ 2 * B) - (A - B) := by rw [hmul]; ring
      _ = 0 := by linarith
  have hne0 : α ^ 2 - 1 ≠ 0 := by
    rw [show α ^ 2 - 1 = (α - 1) * (α + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hα1) (by linarith)
  have hsum0 : A + (α⁻¹) ^ 2 * B = 0 := (mul_eq_zero.mp hfac).resolve_left hne0
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun e _ ↦ sq_nonneg (θ e)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun e _ ↦ sq_nonneg (θ e)
  have hA0 : A = 0 := by nlinarith [sq_nonneg α⁻¹]
  have hB0 : B = 0 := by
    have hBmul : (α⁻¹) ^ 2 * B = 0 := by linarith
    exact (mul_eq_zero.mp hBmul).resolve_left (pow_ne_zero 2 (inv_ne_zero hα.ne'))
  ext e
  by_cases hdst : e.dst = v.val
  · have hθ0 : θ e = 0 := sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hA0 e
        (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hdst⟩)
    simp [rescaleNeuron_apply_in G v α θ hdst, hθ0]
  · by_cases hsrc : e.src = v.val
    · have hθ0 : θ e = 0 := sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hB0 e
          (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hsrc⟩)
      simp [rescaleNeuron_apply_out G v α θ hsrc, hθ0]
    · exact rescaleNeuron_apply_other G v α θ hsrc hdst

/-- Simultaneous positive rescaling across all hidden neurons: edge `(i, j)` gets multiplied by
`α_j` if `j` is hidden (else `1`) and `(α_i)⁻¹` if `i` is hidden (else `1`). -/
noncomputable def rescaleAll (G : FeedForwardDAG V) (α : Hidden G → ℝ)
    (θ : Edge G → ℝ) : Edge G → ℝ :=
  fun e ↦
    let _ := Classical.propDecidable
    (if h : e.dst ∉ G.inputs ∧ e.dst ∉ G.outputs then α ⟨e.dst, h.1, h.2⟩ else 1) *
      (if h : e.src ∉ G.inputs ∧ e.src ∉ G.outputs then (α ⟨e.src, h.1, h.2⟩)⁻¹ else 1) *
        θ e

theorem rescaleAll_def (G : FeedForwardDAG V) (α : Hidden G → ℝ) (θ : Edge G → ℝ) :
    rescaleAll G α θ =
      fun e ↦
        let _ := Classical.propDecidable
        (if h : e.dst ∉ G.inputs ∧ e.dst ∉ G.outputs then α ⟨e.dst, h.1, h.2⟩ else 1) *
          (if h : e.src ∉ G.inputs ∧ e.src ∉ G.outputs then (α ⟨e.src, h.1, h.2⟩)⁻¹ else 1) *
            θ e := by
  rfl

@[simp]
theorem rescaleAll_apply (G : FeedForwardDAG V) (α : Hidden G → ℝ) (θ : Edge G → ℝ)
    (e : Edge G) :
    rescaleAll G α θ e =
      let _ := Classical.propDecidable
      (if h : e.dst ∉ G.inputs ∧ e.dst ∉ G.outputs then α ⟨e.dst, h.1, h.2⟩ else 1) *
        (if h : e.src ∉ G.inputs ∧ e.src ∉ G.outputs then (α ⟨e.src, h.1, h.2⟩)⁻¹ else 1) *
          θ e := by
  rfl

@[simp]
theorem rescaleAll_one (G : FeedForwardDAG V) (θ : Edge G → ℝ) :
    rescaleAll G (fun _ ↦ 1) θ = θ := by
  ext e; simp [rescaleAll_apply]

private lemma rescaleAll_eq_mul_scaleFactor (G : FeedForwardDAG V) (α : Hidden G → ℝ)
    (θ : Edge G → ℝ) (e : Edge G) :
    rescaleAll G α θ e =
      (let _ := Classical.propDecidable
       if h : e.dst ∉ G.inputs ∧ e.dst ∉ G.outputs then α ⟨e.dst, h.1, h.2⟩ else 1) *
        (let _ := Classical.propDecidable
         if h : e.src ∉ G.inputs ∧ e.src ∉ G.outputs then α ⟨e.src, h.1, h.2⟩ else 1)⁻¹ *
          θ e := by
  rw [rescaleAll_apply]
  dsimp only
  split_ifs <;> simp

theorem rescaleAll_inv (G : FeedForwardDAG V) {α : Hidden G → ℝ} (hα : ∀ v, α v ≠ 0)
    (θ : Edge G → ℝ) :
    rescaleAll G (fun v ↦ (α v)⁻¹) (rescaleAll G α θ) = θ := by
  ext e
  rw [rescaleAll_eq_mul_scaleFactor, rescaleAll_eq_mul_scaleFactor]
  let sd : ℝ :=
    let _ := Classical.propDecidable
    if h : e.dst ∉ G.inputs ∧ e.dst ∉ G.outputs then α ⟨e.dst, h.1, h.2⟩ else 1
  let ss : ℝ :=
    let _ := Classical.propDecidable
    if h : e.src ∉ G.inputs ∧ e.src ∉ G.outputs then α ⟨e.src, h.1, h.2⟩ else 1
  have hsd_ne : sd ≠ 0 := by
    dsimp only [sd]; split_ifs with h
    · exact hα _
    · exact one_ne_zero
  have hss_ne : ss ≠ 0 := by
    dsimp only [ss]; split_ifs with h
    · exact hα _
    · exact one_ne_zero
  have hsd_inv :
      (let _ := Classical.propDecidable
       if h : e.dst ∉ G.inputs ∧ e.dst ∉ G.outputs then (α ⟨e.dst, h.1, h.2⟩)⁻¹
       else 1) = sd⁻¹ := by
    dsimp only [sd]; split_ifs <;> simp
  have hss_inv :
      (let _ := Classical.propDecidable
       if h : e.src ∉ G.inputs ∧ e.src ∉ G.outputs then (α ⟨e.src, h.1, h.2⟩)⁻¹
       else 1) = ss⁻¹ := by
    dsimp only [ss]; split_ifs <;> simp
  rw [hsd_inv, hss_inv, inv_inv]
  change sd⁻¹ * ss * (sd * ss⁻¹ * θ e) = θ e
  calc sd⁻¹ * ss * (sd * ss⁻¹ * θ e)
      = (sd⁻¹ * sd) * (ss * ss⁻¹) * θ e := by ring
    _ = θ e := by rw [inv_mul_cancel₀ hsd_ne, mul_inv_cancel₀ hss_ne]; ring

/-- Under positive homogeneity of `σ`, simultaneous hidden-neuron rescaling `rescaleAll G α θ`
scales each hidden neuron's activation by `α v` and leaves boundary activations unchanged. -/
theorem evalNode_rescaleAll [Fintype V] (G : FeedForwardDAG V) {σ : ℝ → ℝ}
    (hσ : IsPosHomogeneous σ) (α : Hidden G → ℝ) (hα : ∀ v, 0 < α v)
    (θ : Edge G → ℝ) (x : {u : V // u ∈ G.inputs} → ℝ) (u : V) :
    evalNode G σ (rescaleAll G α θ) x u =
      (let _ := Classical.propDecidable
       if h : u ∉ G.inputs ∧ u ∉ G.outputs then α ⟨u, h.1, h.2⟩ else 1) *
        evalNode G σ θ x u := by
  have hσ' := (isPosHomogeneous_def σ).mp hσ
  let s : V → ℝ := fun y ↦
    let _ := Classical.propDecidable
    if h : y ∉ G.inputs ∧ y ∉ G.outputs then α ⟨y, h.1, h.2⟩ else 1
  have hs_pos : ∀ y, 0 < s y := fun y ↦ by
    dsimp only [s]; split_ifs with h
    · exact hα _
    · exact one_pos
  refine (wf_transGen_adj G).induction (C := fun y ↦
    evalNode G σ (rescaleAll G α θ) x y = s y * evalNode G σ θ x y) u ?_
  intro y ih
  by_cases hy_in : y ∈ G.inputs
  · have hsy : s y = 1 := by simp [s, hy_in]
    simp [hy_in, hsy]
  · have hpre : preact G σ (rescaleAll G α θ) x y = s y * preact G σ θ x y := by
      rw [preact_def, preact_def]
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs with hw
      · let e : Edge G := ⟨w, y, hw⟩
        have hrescale : rescaleAll G α θ e = s y * (s w)⁻¹ * θ e :=
          rescaleAll_eq_mul_scaleFactor G α θ e
        rw [ih w (.single hw), hrescale]
        have hsw : s w ≠ 0 := (hs_pos w).ne'
        calc (s y * (s w)⁻¹ * θ e) * (s w * evalNode G σ θ x w)
            = s y * ((s w)⁻¹ * s w) * (θ e * evalNode G σ θ x w) := by ring
          _ = s y * (θ e * evalNode G σ θ x w) := by rw [inv_mul_cancel₀ hsw, mul_one]
      · simp
    by_cases hy_out : y ∈ G.outputs
    · have hsy : s y = 1 := by simp [s, hy_out]
      rw [evalNode_of_mem_outputs _ _ _ _ hy_out, evalNode_of_mem_outputs _ _ _ _ hy_out,
        hpre, hsy]
    · rw [evalNode_of_mem_hidden _ _ _ _ hy_in hy_out,
        evalNode_of_mem_hidden _ _ _ _ hy_in hy_out, hpre, hσ' (s y) (hs_pos y).le]

/-- Simultaneous positive rescaling across all hidden neurons preserves `forwardMap`. -/
theorem forwardMap_rescaleAll [Fintype V] (G : FeedForwardDAG V) {σ : ℝ → ℝ}
    (hσ : IsPosHomogeneous σ) (α : Hidden G → ℝ) (hα : ∀ v, 0 < α v)
    (θ : Edge G → ℝ) (x : {u : V // u ∈ G.inputs} → ℝ) :
    forwardMap G σ (rescaleAll G α θ) x = forwardMap G σ θ x := by
  ext u
  rw [forwardMap_def, forwardMap_def]
  dsimp only
  rw [evalNode_rescaleAll G hσ α hα θ x u.1]
  simp [u.2]

private lemma exists_reduced_rescaleAll_of_exists_one_lt [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) {c : Hidden G → ℝ} {α : Hidden G → ℝ} (hα : ∀ v, 0 < α v)
    (h_lt : ∃ v : Hidden G, 1 < α v) {θ : Edge G → ℝ}
    (hθ : θ ∈ invariantSet G c) (hres : rescaleAll G α θ ∈ invariantSet G c) :
    ∃ α' : Hidden G → ℝ, (∀ v, 0 < α' v) ∧ rescaleAll G α' θ = rescaleAll G α θ ∧
      (Finset.univ.filter fun v : Hidden G ↦ α' v ≠ 1).card <
        (Finset.univ.filter fun v : Hidden G ↦ α v ≠ 1).card := by
  classical
  obtain ⟨v₀, hv₀⟩ := h_lt
  have hne : (Finset.univ : Finset (Hidden G)).Nonempty := ⟨v₀, Finset.mem_univ v₀⟩
  let M : ℝ := Finset.univ.sup' hne α
  have hle_M : ∀ v : Hidden G, α v ≤ M := fun v ↦ Finset.le_sup' α (Finset.mem_univ v)
  have h1_lt_M : 1 < M := lt_of_lt_of_le hv₀ (hle_M v₀)
  let S : Finset (Hidden G) := Finset.univ.filter fun v : Hidden G ↦ α v = M
  have hS_ne : S.Nonempty := by
    obtain ⟨v₁, _, hv₁⟩ := Finset.exists_mem_eq_sup' hne α
    exact ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, hv₁.symm⟩⟩
  let s : V → ℝ := fun u ↦
    let _ := Classical.propDecidable
    if h : u ∉ G.inputs ∧ u ∉ G.outputs then α ⟨u, h.1, h.2⟩ else 1
  have hs_pos : ∀ u : V, 0 < s u := fun u ↦ by
    dsimp only [s]; split_ifs with h
    · exact hα _
    · exact one_pos
  have hs_le : ∀ u : V, s u ≤ M := fun u ↦ by
    dsimp only [s]; split_ifs with h
    · exact hle_M _
    · exact h1_lt_M.le
  have hs_eq_M : ∀ u : V, s u = M ↔ ∃ v ∈ S, v.val = u := by
    intro u
    refine ⟨fun h ↦ ?_, fun ⟨v, hv, hvu⟩ ↦ ?_⟩
    · by_cases hu : u ∉ G.inputs ∧ u ∉ G.outputs
      · refine ⟨⟨u, hu.1, hu.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simpa [s, hu] using h
      · simp [s, hu] at h; linarith
    · subst hvu
      have hαv : α v = M := (Finset.mem_filter.mp hv).2
      simpa [s, v.notMem_inputs, v.notMem_outputs] using hαv
  let θ' := rescaleAll G α θ
  have hθ'_eq : ∀ e : Edge G, θ' e = s e.dst * (s e.src)⁻¹ * θ e := fun e ↦
    rescaleAll_eq_mul_scaleFactor G α θ e
  have hsum_zero : ∑ v ∈ S, (neuronInner G θ' θ' v.val - neuronInner G θ θ v.val) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [mem_invariantSet_iff_neuronInner.mp hres v, mem_invariantSet_iff_neuronInner.mp hθ v,
      sub_self]
  have hswap : ∑ v ∈ S, (neuronInner G θ' θ' v.val - neuronInner G θ θ v.val) =
      ∑ e : Edge G, (∑ v ∈ S, fullIncidenceMatrix G v.val e) * (θ' e ^ 2 - θ e ^ 2) := by
    have hrhs : ∀ v ∈ S, neuronInner G θ' θ' v.val - neuronInner G θ θ v.val =
        ∑ e : Edge G, fullIncidenceMatrix G v.val e * (θ' e ^ 2 - θ e ^ 2) := by
      intro v _
      simp only [neuronInner_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_; ring
    rw [Finset.sum_congr rfl hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [Finset.sum_mul]
  rw [hswap] at hsum_zero
  have hcoef : ∀ e : Edge G, (∑ v ∈ S, fullIncidenceMatrix G v.val e) =
      (if s e.dst = M then (1 : ℝ) else 0) - (if s e.src = M then 1 else 0) := by
    intro e
    simp only [fullIncidenceMatrix_apply, Finset.sum_sub_distrib, Finset.sum_boole]
    have hcnt : ∀ w : V,
        ((S.filter fun v : Hidden G ↦ v.val = w).card : ℝ) = if s w = M then 1 else 0 := by
      intro w
      by_cases hw : s w = M
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
        obtain ⟨v, hv, hvw⟩ := (hs_eq_M w).mp hw
        have hsingleton : (S.filter fun x : Hidden G ↦ x.val = w) = {v} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, hxw⟩ ↦ Hidden.ext (hxw.trans hvw.symm), fun hxv ↦ hxv ▸ ⟨hv, hvw⟩⟩
        rw [hsingleton, Finset.card_singleton, Nat.cast_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
        have hempty : (S.filter fun x : Hidden G ↦ x.val = w) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          exact fun x hx hxw ↦ hw ((hs_eq_M w).mpr ⟨x, hx, hxw⟩)
        rw [hempty, Finset.card_empty, Nat.cast_zero]
    rw [hcnt e.dst, hcnt e.src]
  have hterm_nonneg : ∀ e : Edge G,
      0 ≤ (∑ v ∈ S, fullIncidenceMatrix G v.val e) * (θ' e ^ 2 - θ e ^ 2) := by
    intro e
    rw [hcoef e]
    have hθ' := hθ'_eq e
    by_cases hdst : s e.dst = M <;> by_cases hsrc : s e.src = M
    · simp [hdst, hsrc]
    · have hsrc_lt : s e.src < M := lt_of_le_of_ne (hs_le e.src) hsrc
      have hrat : 1 < s e.dst * (s e.src)⁻¹ := by
        rw [hdst, lt_mul_inv_iff₀ (hs_pos e.src), one_mul]; exact hsrc_lt
      simp only [hdst, hsrc, ↓reduceIte, sub_zero, one_mul]
      rw [hθ', mul_pow]
      nlinarith [sq_nonneg (θ e), (by nlinarith : 0 ≤ (s e.dst * (s e.src)⁻¹) ^ 2 - 1)]
    · have hdst_lt : s e.dst < M := lt_of_le_of_ne (hs_le e.dst) hdst
      have hdst_pos : 0 < s e.dst := hs_pos e.dst
      have hrat : s e.dst * (s e.src)⁻¹ < 1 := by
        rw [hsrc, mul_inv_lt_iff₀ (lt_trans hdst_pos hdst_lt), one_mul]; exact hdst_lt
      have hrat_pos : 0 ≤ s e.dst * (s e.src)⁻¹ :=
        mul_nonneg hdst_pos.le (inv_nonneg.mpr (hs_pos e.src).le)
      simp only [hdst, hsrc, ↓reduceIte, zero_sub, neg_mul]
      rw [hθ', mul_pow]
      nlinarith [sq_nonneg (θ e), (by nlinarith : 0 ≤ 1 - (s e.dst * (s e.src)⁻¹) ^ 2)]
    · simp [hdst, hsrc]
  have hterm_zero : ∀ e : Edge G,
      (∑ v ∈ S, fullIncidenceMatrix G v.val e) * (θ' e ^ 2 - θ e ^ 2) = 0 :=
    fun e ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ ↦ hterm_nonneg e')).mp hsum_zero e
      (Finset.mem_univ e)
  have hcross : ∀ e : Edge G, ¬ (s e.dst = M ↔ s e.src = M) → θ e = 0 := by
    intro e hne_M
    have h0 := hterm_zero e
    rw [hcoef e] at h0
    have hθ' := hθ'_eq e
    by_cases hdst : s e.dst = M
    · have hsrc : s e.src ≠ M := fun h ↦ hne_M (iff_of_true hdst h)
      have hsrc_lt : s e.src < M := lt_of_le_of_ne (hs_le e.src) hsrc
      have hrat : 1 < s e.dst * (s e.src)⁻¹ := by
        rw [hdst, lt_mul_inv_iff₀ (hs_pos e.src), one_mul]; exact hsrc_lt
      have hfac : 0 < (s e.dst * (s e.src)⁻¹) ^ 2 - 1 := by nlinarith
      simp only [hdst, hsrc, ↓reduceIte, sub_zero, one_mul] at h0
      rw [hθ', mul_pow, show (s e.dst * (s e.src)⁻¹) ^ 2 * θ e ^ 2 - θ e ^ 2 =
        ((s e.dst * (s e.src)⁻¹) ^ 2 - 1) * θ e ^ 2 by ring] at h0
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hfac.ne')
    · have hsrc : s e.src = M := by by_contra hns; exact hne_M (iff_of_false hdst hns)
      have hdst_lt : s e.dst < M := lt_of_le_of_ne (hs_le e.dst) hdst
      have hdst_pos : 0 < s e.dst := hs_pos e.dst
      have hrat : s e.dst * (s e.src)⁻¹ < 1 := by
        rw [hsrc, mul_inv_lt_iff₀ (lt_trans hdst_pos hdst_lt), one_mul]; exact hdst_lt
      have hrat_pos : 0 ≤ s e.dst * (s e.src)⁻¹ :=
        mul_nonneg hdst_pos.le (inv_nonneg.mpr (hs_pos e.src).le)
      have hfac : 0 < 1 - (s e.dst * (s e.src)⁻¹) ^ 2 := by nlinarith
      simp only [hdst, hsrc, ↓reduceIte, zero_sub, neg_mul, one_mul] at h0
      rw [hθ', mul_pow, show -((s e.dst * (s e.src)⁻¹) ^ 2 * θ e ^ 2 - θ e ^ 2) =
        (1 - (s e.dst * (s e.src)⁻¹) ^ 2) * θ e ^ 2 by ring] at h0
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hfac.ne')
  let α' : Hidden G → ℝ := fun v ↦ if v ∈ S then 1 else α v
  refine ⟨α', fun v ↦ ?_, ?_, ?_⟩
  · dsimp only [α']; split_ifs
    · exact one_pos
    · exact hα v
  · ext e
    rw [rescaleAll_apply, rescaleAll_apply]
    dsimp only
    by_cases hcross_e : ¬ (s e.dst = M ↔ s e.src = M)
    · simp [hcross e hcross_e]
    · push Not at hcross_e
      by_cases hboth : s e.dst = M
      · have hsrc_M : s e.src = M := hcross_e.mp hboth
        obtain ⟨vd, hvdS, hvd_eq⟩ := (hs_eq_M e.dst).mp hboth
        obtain ⟨vs, hvsS, hvs_eq⟩ := (hs_eq_M e.src).mp hsrc_M
        have hd_hid : e.dst ∉ G.inputs ∧ e.dst ∉ G.outputs :=
          ⟨hvd_eq ▸ vd.notMem_inputs, hvd_eq ▸ vd.notMem_outputs⟩
        have hs_hid : e.src ∉ G.inputs ∧ e.src ∉ G.outputs :=
          ⟨hvs_eq ▸ vs.notMem_inputs, hvs_eq ▸ vs.notMem_outputs⟩
        have hvd_mem : (⟨e.dst, hd_hid.1, hd_hid.2⟩ : Hidden G) ∈ S := by
          convert hvdS using 1; exact Hidden.ext hvd_eq.symm
        have hvs_mem : (⟨e.src, hs_hid.1, hs_hid.2⟩ : Hidden G) ∈ S := by
          convert hvsS using 1; exact Hidden.ext hvs_eq.symm
        have hαd : α ⟨e.dst, hd_hid.1, hd_hid.2⟩ = M := (Finset.mem_filter.mp hvd_mem).2
        have hαs : α ⟨e.src, hs_hid.1, hs_hid.2⟩ = M := (Finset.mem_filter.mp hvs_mem).2
        simp [hd_hid, hs_hid, α', hvd_mem, hvs_mem, hαd, hαs,
          mul_inv_cancel₀ (lt_trans zero_lt_one h1_lt_M).ne']
      · have hsrc_nM : s e.src ≠ M := fun h ↦ hboth (hcross_e.mpr h)
        have hnotS : ∀ (u : V) (hu : u ∉ G.inputs ∧ u ∉ G.outputs), s u ≠ M →
            (⟨u, hu.1, hu.2⟩ : Hidden G) ∉ S := fun u hu hsu hmem ↦
          hsu ((hs_eq_M u).mpr ⟨⟨u, hu.1, hu.2⟩, hmem, rfl⟩)
        by_cases hd : e.dst ∉ G.inputs ∧ e.dst ∉ G.outputs <;>
          by_cases hs : e.src ∉ G.inputs ∧ e.src ∉ G.outputs
        · simp [hd, hs, α', hnotS e.dst hd hboth, hnotS e.src hs hsrc_nM]
        · simp [hd, hs, α', hnotS e.dst hd hboth]
        · simp [hd, hs, α', hnotS e.src hs hsrc_nM]
        · simp [hd, hs]
  · have hsub : (Finset.univ.filter fun v : Hidden G ↦ α' v ≠ 1) ⊆
        (Finset.univ.filter fun v : Hidden G ↦ α v ≠ 1) := by
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ v, fun h1 ↦ hv.2 ?_⟩
      dsimp only [α']; split_ifs
      · rfl
      · exact h1
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ?_)
    obtain ⟨v, hvS⟩ := hS_ne
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩, ?_⟩
    · rw [(Finset.mem_filter.mp hvS).2]; exact h1_lt_M.ne'
    · simp [α', hvS]

/-- Observational distinctness wrt simultaneous hidden-neuron rescaling (Section 2, L285–286):
if `θ ∈ invariantSet G c` and `rescaleAll G α θ ∈ invariantSet G c` with `∀ v, 0 < α v`, then
`rescaleAll G α θ = θ`. -/
theorem rescaleAll_eq_self_of_mem_invariantSet [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) {c : Hidden G → ℝ} {α : Hidden G → ℝ} (hα : ∀ v, 0 < α v)
    {θ : Edge G → ℝ} (hθ : θ ∈ invariantSet G c)
    (hres : rescaleAll G α θ ∈ invariantSet G c) :
    rescaleAll G α θ = θ := by
  classical
  have hmain : ∀ n : ℕ, ∀ (α : Hidden G → ℝ) (θ : Edge G → ℝ),
      (∀ v, 0 < α v) → (Finset.univ.filter fun v : Hidden G ↦ α v ≠ 1).card ≤ n →
      θ ∈ invariantSet G c → rescaleAll G α θ ∈ invariantSet G c → rescaleAll G α θ = θ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro α θ hα hcard hθ hres
      by_cases hall : ∀ v : Hidden G, α v = 1
      · rw [funext hall, rescaleAll_one]
      · push Not at hall
        by_cases hgt : ∃ v : Hidden G, 1 < α v
        · obtain ⟨α', hα', heq', hlt'⟩ :=
            exists_reduced_rescaleAll_of_exists_one_lt G hα hgt hθ hres
          rw [← heq']
          have hres' : rescaleAll G α' θ ∈ invariantSet G c := heq'.symm ▸ hres
          exact ih _ (lt_of_lt_of_le hlt' hcard) α' θ hα' le_rfl hθ hres'
        · push Not at hgt
          obtain ⟨v₀, hv₀_ne⟩ := hall
          let θ' := rescaleAll G α θ
          let β : Hidden G → ℝ := fun v ↦ (α v)⁻¹
          have hβ_pos : ∀ v, 0 < β v := fun v ↦ inv_pos.mpr (hα v)
          have hβ_gt : ∃ v : Hidden G, 1 < β v :=
            ⟨v₀, (one_lt_inv₀ (hα v₀)).mpr (lt_of_le_of_ne (hgt v₀) hv₀_ne)⟩
          have hβ_inv : rescaleAll G β θ' = θ := rescaleAll_inv G (fun v ↦ (hα v).ne') θ
          have hβ_card : (Finset.univ.filter fun v : Hidden G ↦ β v ≠ 1).card =
              (Finset.univ.filter fun v : Hidden G ↦ α v ≠ 1).card := by
            congr 1; ext v; simp [β, inv_eq_one]
          have hres' : rescaleAll G β θ' ∈ invariantSet G c := hβ_inv.symm ▸ hθ
          obtain ⟨β', hβ', heq', hlt'⟩ :=
            exists_reduced_rescaleAll_of_exists_one_lt G hβ_pos hβ_gt hres hres'
          have hcard' : (Finset.univ.filter fun v : Hidden G ↦ β' v ≠ 1).card < n :=
            lt_of_lt_of_le (hβ_card ▸ hlt') hcard
          have hres'' : rescaleAll G β' θ' ∈ invariantSet G c := heq'.symm ▸ hres'
          have hfix : rescaleAll G β' θ' = θ' := ih _ hcard' β' θ' hβ' le_rfl hres hres''
          have hθ_eq : θ = θ' := by rw [← hβ_inv, ← heq', hfix]
          exact hθ_eq.symm
  exact hmain _ α θ hα le_rfl hθ hres

/-- Automorphism-induced bijection on `Edge G` from a vertex bijection `π` preserving directed
edges. -/
def permEdge (G : FeedForwardDAG V) (π : V ≃ V)
    (hπ : ∀ u v : V, G.graph.Adj (π u) (π v) ↔ G.graph.Adj u v) : Edge G ≃ Edge G where
  toFun e := ⟨π e.src, π e.dst, (hπ e.src e.dst).mpr e.adj⟩
  invFun e := ⟨π.symm e.src, π.symm e.dst, (hπ _ _).mp (by simpa using e.adj)⟩
  left_inv e := by ext <;> simp
  right_inv e := by ext <;> simp

@[simp]
theorem permEdge_apply_src (G : FeedForwardDAG V) (π : V ≃ V)
    (hπ : ∀ u v : V, G.graph.Adj (π u) (π v) ↔ G.graph.Adj u v) (e : Edge G) :
    (permEdge G π hπ e).src = π e.src := by rfl

@[simp]
theorem permEdge_apply_dst (G : FeedForwardDAG V) (π : V ≃ V)
    (hπ : ∀ u v : V, G.graph.Adj (π u) (π v) ↔ G.graph.Adj u v) (e : Edge G) :
    (permEdge G π hπ e).dst = π e.dst := by rfl

private lemma mem_iff_of_equiv_fixes {S : Set V} {π : V ≃ V} (hfix : ∀ v ∈ S, π v = v) (v : V) :
    π v ∈ S ↔ v ∈ S := by
  refine ⟨fun h ↦ ?_, fun h ↦ (hfix v h).symm ▸ h⟩
  exact π.injective (hfix (π v) h) ▸ h

/-- Automorphism-induced bijection on `Hidden G` from a vertex bijection `π` fixing inputs and
outputs pointwise. -/
def permHidden (G : FeedForwardDAG V) (π : V ≃ V)
    (hin : ∀ v ∈ G.inputs, π v = v) (hout : ∀ v ∈ G.outputs, π v = v) :
    Hidden G ≃ Hidden G where
  toFun v := ⟨π v.val,
    mt (mem_iff_of_equiv_fixes hin v.val).mp v.notMem_inputs,
    mt (mem_iff_of_equiv_fixes hout v.val).mp v.notMem_outputs⟩
  invFun v := ⟨π.symm v.val,
    fun h ↦ v.notMem_inputs (by simpa using (mem_iff_of_equiv_fixes hin (π.symm v.val)).mpr h),
    fun h ↦ v.notMem_outputs (by simpa using (mem_iff_of_equiv_fixes hout (π.symm v.val)).mpr h)⟩
  left_inv v := by ext; simp
  right_inv v := by ext; simp

@[simp]
theorem permHidden_apply_val (G : FeedForwardDAG V) (π : V ≃ V)
    (hin : ∀ v ∈ G.inputs, π v = v) (hout : ∀ v ∈ G.outputs, π v = v) (v : Hidden G) :
    (permHidden G π hin hout v).val = π v.val := by rfl

/-- Pulling back edge weights along a DAG automorphism shifts `neuronInner` by `π`. -/
theorem neuronInner_comp_permEdge [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (π : V ≃ V) (hπ : ∀ u v : V, G.graph.Adj (π u) (π v) ↔ G.graph.Adj u v)
    (θ ω : Edge G → ℝ) (v : V) :
    neuronInner G (fun e ↦ θ (permEdge G π hπ e)) (fun e ↦ ω (permEdge G π hπ e)) v =
      neuronInner G θ ω (π v) := by
  rw [neuronInner_def, neuronInner_def]
  refine Fintype.sum_equiv (permEdge G π hπ) _ _ fun e ↦ ?_
  simp only [fullIncidenceMatrix_apply, permEdge_apply_dst, permEdge_apply_src]
  congr 1
  simp [π.injective.eq_iff]

/-- Pulling back parameters along a boundary-fixing graph automorphism preserving `c` preserves
membership in `invariantSet G c` (Section 2, L286–288). -/
theorem comp_permEdge_mem_invariantSet [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    {c : Hidden G → ℝ} (π : V ≃ V)
    (hπ : ∀ u v : V, G.graph.Adj (π u) (π v) ↔ G.graph.Adj u v)
    (hin : ∀ v ∈ G.inputs, π v = v) (hout : ∀ v ∈ G.outputs, π v = v)
    (hc : ∀ v : Hidden G, c (permHidden G π hin hout v) = c v)
    {θ : Edge G → ℝ} (hθ : θ ∈ invariantSet G c) :
    (fun e ↦ θ (permEdge G π hπ e)) ∈ invariantSet G c := by
  rw [mem_invariantSet_iff_neuronInner] at hθ ⊢
  intro v
  rw [neuronInner_comp_permEdge, ← permHidden_apply_val G π hin hout v,
    hθ (permHidden G π hin hout v), hc v]

/-- Pulling back parameters along a boundary-fixing graph automorphism shifts `evalNode` by `π`.
-/
theorem evalNode_comp_permEdge [Fintype V] (G : FeedForwardDAG V) (σ : ℝ → ℝ)
    (π : V ≃ V) (hπ : ∀ u v : V, G.graph.Adj (π u) (π v) ↔ G.graph.Adj u v)
    (hin : ∀ v ∈ G.inputs, π v = v) (hout : ∀ v ∈ G.outputs, π v = v)
    (θ : Edge G → ℝ) (x : {u : V // u ∈ G.inputs} → ℝ) (u : V) :
    evalNode G σ (fun e ↦ θ (permEdge G π hπ e)) x u = evalNode G σ θ x (π u) := by
  classical
  refine (wf_transGen_adj G).induction (C := fun y ↦
    evalNode G σ (fun e ↦ θ (permEdge G π hπ e)) x y = evalNode G σ θ x (π y)) u ?_
  intro y ih
  by_cases hy_in : y ∈ G.inputs
  · have hπy_in : π y ∈ G.inputs := (mem_iff_of_equiv_fixes hin y).mpr hy_in
    rw [evalNode_of_mem_inputs _ _ _ _ hy_in, evalNode_of_mem_inputs _ _ _ _ hπy_in]
    exact congrArg x (Subtype.ext (hin y hy_in).symm)
  · have hπy_ni : π y ∉ G.inputs := mt (mem_iff_of_equiv_fixes hin y).mp hy_in
    have hpre : preact G σ (fun e ↦ θ (permEdge G π hπ e)) x y = preact G σ θ x (π y) := by
      rw [preact_def, preact_def]
      dsimp only
      refine Fintype.sum_equiv π _ _ fun w ↦ ?_
      by_cases hw : G.graph.Adj w y
      · have hπw : G.graph.Adj (π w) (π y) := (hπ w y).mpr hw
        simp only [hw, hπw, ↓reduceDIte]
        rw [ih w (.single hw)]
        rfl
      · have hπw : ¬ G.graph.Adj (π w) (π y) := mt (hπ w y).mp hw
        simp only [hw, hπw, ↓reduceDIte]
    by_cases hy_out : y ∈ G.outputs
    · have hπy_out : π y ∈ G.outputs := (mem_iff_of_equiv_fixes hout y).mpr hy_out
      rw [evalNode_of_mem_outputs _ _ _ _ hy_out, evalNode_of_mem_outputs _ _ _ _ hπy_out, hpre]
    · have hπy_no : π y ∉ G.outputs := mt (mem_iff_of_equiv_fixes hout y).mp hy_out
      rw [evalNode_of_mem_hidden _ _ _ _ hy_in hy_out,
        evalNode_of_mem_hidden _ _ _ _ hπy_ni hπy_no, hpre]

/-- Pulling back parameters along a boundary-fixing graph automorphism preserves `forwardMap` for
any activation `σ` (Section 2, L286–288). -/
theorem forwardMap_comp_permEdge [Fintype V] (G : FeedForwardDAG V) (σ : ℝ → ℝ)
    (π : V ≃ V) (hπ : ∀ u v : V, G.graph.Adj (π u) (π v) ↔ G.graph.Adj u v)
    (hin : ∀ v ∈ G.inputs, π v = v) (hout : ∀ v ∈ G.outputs, π v = v)
    (θ : Edge G → ℝ) (x : {u : V // u ∈ G.inputs} → ℝ) :
    forwardMap G σ (fun e ↦ θ (permEdge G π hπ e)) x = forwardMap G σ θ x := by
  ext v
  rw [forwardMap_def, forwardMap_def]
  dsimp only
  rw [evalNode_comp_permEdge G σ π hπ hin hout θ x v.1, hout v.1 v.2]

private def diamondDigraph : Digraph (Fin 4) where
  Adj a b := (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ ((a = 1 ∨ a = 2) ∧ b = 3)

private lemma diamondDigraph_acyclic : diamondDigraph.IsAcyclic := by
  have hadj_lt : ∀ {x y : Fin 4}, diamondDigraph.Adj x y → x < y := by
    intro x y h; rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> decide
  have hlt : ∀ a b : Fin 4, TransGen diamondDigraph.Adj a b → a < b := by
    intro a b hab
    induction hab with
    | single h => exact hadj_lt h
    | tail _ h ih => exact ih.trans (hadj_lt h)
  exact fun v hv ↦ (hlt v v hv).false

private def diamondDAG : FeedForwardDAG (Fin 4) where
  graph := diamondDigraph
  inputs := {0}
  outputs := {3}
  acyclic := diamondDigraph_acyclic
  disjoint_inputs_outputs := by
    rw [Set.disjoint_iff]
    intro x ⟨hx0, hx3⟩; simp only [Set.mem_singleton_iff] at hx0 hx3; omega
  isSource_of_mem_inputs := fun v hv u huv ↦ by
    simp only [Set.mem_singleton_iff] at hv; subst hv
    rcases huv with ⟨_, h⟩ | ⟨_, h⟩ <;> revert h <;> decide
  isSink_of_mem_outputs := fun v hv w hvw ↦ by
    simp only [Set.mem_singleton_iff] at hv; subst hv
    rcases hvw with ⟨h, _⟩ | ⟨h, _⟩ <;> revert h <;> decide
  exists_in_of_mem_hidden := fun v hv0 hv3 ↦ by
    fin_cases v
    · exact absurd rfl hv0
    · exact ⟨0, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    · exact absurd rfl hv3
  exists_out_of_mem_hidden := fun v hv0 hv3 ↦ by
    fin_cases v
    · exact absurd rfl hv0
    · exact ⟨3, Or.inr ⟨Or.inl rfl, rfl⟩⟩
    · exact ⟨3, Or.inr ⟨Or.inr rfl, rfl⟩⟩
    · exact absurd rfl hv3

/-- Non-identifiability on `invariantSet` by hidden-neuron permutation (Section 2, L286–288):
there exists a 2-hidden-node diamond DAG `G`, balance vector `c`, and distinct parameters
`θ₁ ≠ θ₂` in `invariantSet G c` implementing the same `forwardMap` for every activation `σ`. -/
theorem exists_diamond_permutation_nonIdentifiable :
    ∃ (G : FeedForwardDAG (Fin 4)) (c : Hidden G → ℝ) (θ₁ θ₂ : Edge G → ℝ),
      θ₁ ≠ θ₂ ∧ θ₁ ∈ invariantSet G c ∧ θ₂ ∈ invariantSet G c ∧
        ∀ σ : ℝ → ℝ, forwardMap G σ θ₁ = forwardMap G σ θ₂ := by
  let G := diamondDAG
  let c : Hidden G → ℝ := fun _ ↦ 0
  let π : Fin 4 ≃ Fin 4 := Equiv.swap 1 2
  have hπ : ∀ u v : Fin 4, G.graph.Adj (π u) (π v) ↔ G.graph.Adj u v := by
    intro u v; dsimp only [G, diamondDAG, diamondDigraph, π]
    fin_cases u <;> fin_cases v <;> decide
  have hin : ∀ v ∈ G.inputs, π v = v := by
    intro v hv; simp only [G, diamondDAG, Set.mem_singleton_iff] at hv; subst hv; decide
  have hout : ∀ v ∈ G.outputs, π v = v := by
    intro v hv; simp only [G, diamondDAG, Set.mem_singleton_iff] at hv; subst hv; decide
  let θ₁ : Edge G → ℝ := fun e ↦ if e.src = 1 ∨ e.dst = 1 then 1 else 2
  let θ₂ : Edge G → ℝ := fun e ↦ θ₁ (permEdge G π hπ e)
  have hθ₁_mem : θ₁ ∈ invariantSet G c := by
    rw [mem_invariantSet_iff_neuronInner]
    rintro ⟨vv, hv0, hv3⟩
    rw [neuronInner_eq_sum_in_sub_sum_out]
    have hv0' : vv ≠ 0 := by simpa [G, diamondDAG] using hv0
    have hv3' : vv ≠ 3 := by simpa [G, diamondDAG] using hv3
    have hv12 : vv = 1 ∨ vv = 2 := by fin_cases vv <;> simp_all
    rcases hv12 with rfl | rfl
    · let eIn : Edge G := ⟨0, 1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      let eOut : Edge G := ⟨1, 3, Or.inr ⟨Or.inl rfl, rfl⟩⟩
      have hfin : (Finset.univ.filter fun e : Edge G ↦ e.dst = 1) = {eIn} := by
        ext ⟨a, b, hab⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Edge.ext_iff]
        dsimp only [G, diamondDAG, diamondDigraph] at hab; dsimp only [eIn]
        fin_cases a <;> fin_cases b <;> simp_all
      have hfout : (Finset.univ.filter fun e : Edge G ↦ e.src = 1) = {eOut} := by
        ext ⟨a, b, hab⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Edge.ext_iff]
        dsimp only [G, diamondDAG, diamondDigraph] at hab; dsimp only [eOut]
        fin_cases a <;> fin_cases b <;> simp_all
      dsimp only
      rw [hfin, hfout, Finset.sum_singleton, Finset.sum_singleton]
      norm_num [θ₁, eIn, eOut, c]
    · let eIn : Edge G := ⟨0, 2, Or.inl ⟨rfl, Or.inr rfl⟩⟩
      let eOut : Edge G := ⟨2, 3, Or.inr ⟨Or.inr rfl, rfl⟩⟩
      have hfin : (Finset.univ.filter fun e : Edge G ↦ e.dst = 2) = {eIn} := by
        ext ⟨a, b, hab⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Edge.ext_iff]
        dsimp only [G, diamondDAG, diamondDigraph] at hab; dsimp only [eIn]
        fin_cases a <;> fin_cases b <;> simp_all
      have hfout : (Finset.univ.filter fun e : Edge G ↦ e.src = 2) = {eOut} := by
        ext ⟨a, b, hab⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Edge.ext_iff]
        dsimp only [G, diamondDAG, diamondDigraph] at hab; dsimp only [eOut]
        fin_cases a <;> fin_cases b <;> simp_all
      dsimp only
      rw [hfin, hfout, Finset.sum_singleton, Finset.sum_singleton]
      norm_num [θ₁, eIn, eOut, c]
  have hθ₂_mem : θ₂ ∈ invariantSet G c :=
    comp_permEdge_mem_invariantSet G π hπ hin hout (fun _ ↦ rfl) hθ₁_mem
  have hne : θ₁ ≠ θ₂ := by
    intro heq
    let e₀₁ : Edge G := ⟨0, 1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    have hval := congrFun heq e₀₁
    have h1 : θ₁ e₀₁ = 1 := by simp [θ₁, e₀₁]
    have hπ0 : π 0 = 0 := by decide
    have hπ1 : π 1 = 2 := by decide
    have h2 : θ₂ e₀₁ = 2 := by
      simp [θ₂, θ₁, e₀₁, hπ0, hπ1]
    linarith
  exact ⟨G, c, θ₁, θ₂, hne, hθ₁_mem, hθ₂_mem, fun σ ↦
    funext fun x ↦ (forwardMap_comp_permEdge G σ π hπ hin hout θ₁ x).symm⟩

end DistinctnessAndNonIdentifiability

section PruningScoreSymmetry

universe u
variable {V : Type u}

/-- Multiplicative pruning score `pruningScore` is invariant under nonzero neuron rescaling at `v`
(Appendix G.1, L1317–1322). -/
theorem pruningScore_rescaleNeuron_self [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (v : Hidden G) {α : ℝ} (hα : α ≠ 0) (θ : Edge G → ℝ) :
    pruningScore G (rescaleNeuron G v α θ) v = pruningScore G θ v := by
  have hconv : ∀ (ψ : Edge G → ℝ) (p : Edge G → Prop) [DecidablePred p],
      (@Finset.filter (Edge G) p (fun e ↦ Classical.propDecidable (p e)) Finset.univ).sum
          (fun e ↦ ψ e ^ 2) =
        (Finset.univ.filter p).sum (fun e ↦ ψ e ^ 2) := by
    intro ψ p _; congr 1; ext e; simp
  rw [pruningScore_def, pruningScore_def]
  dsimp only
  rw [hconv _ (fun e ↦ e.dst = v.val), hconv _ (fun e ↦ e.src = v.val),
    hconv _ (fun e ↦ e.dst = v.val), hconv _ (fun e ↦ e.src = v.val)]
  have hIn : (∑ e ∈ Finset.univ.filter (fun e : Edge G ↦ e.dst = v.val),
      rescaleNeuron G v α θ e ^ 2) =
      α ^ 2 * ∑ e ∈ Finset.univ.filter (fun e : Edge G ↦ e.dst = v.val), θ e ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [rescaleNeuron_apply_in G v α θ (Finset.mem_filter.mp he).2, mul_pow]
  have hOut : (∑ e ∈ Finset.univ.filter (fun e : Edge G ↦ e.src = v.val),
      rescaleNeuron G v α θ e ^ 2) =
      (α⁻¹) ^ 2 * ∑ e ∈ Finset.univ.filter (fun e : Edge G ↦ e.src = v.val), θ e ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [rescaleNeuron_apply_out G v α θ (Finset.mem_filter.mp he).2, mul_pow]
  rw [hIn, hOut]
  have hcancel : α ^ 2 * (α⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hα, one_pow]
  set sIn := ∑ e ∈ Finset.univ.filter (fun e : Edge G ↦ e.dst = v.val), θ e ^ 2
  set sOut := ∑ e ∈ Finset.univ.filter (fun e : Edge G ↦ e.src = v.val), θ e ^ 2
  calc (α ^ 2 * sIn) * ((α⁻¹) ^ 2 * sOut)
      = (α ^ 2 * (α⁻¹) ^ 2) * (sIn * sOut) := by ring
    _ = sIn * sOut := by rw [hcancel, one_mul]

private def chain3Digraph : Digraph (Fin 3) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

private lemma chain3Digraph_acyclic : chain3Digraph.IsAcyclic := by
  have hadj_lt : ∀ {x y : Fin 3}, chain3Digraph.Adj x y → x < y := by
    intro x y h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hlt : ∀ a b : Fin 3, TransGen chain3Digraph.Adj a b → a < b := by
    intro a b hab
    induction hab with
    | single h => exact hadj_lt h
    | tail _ h ih => exact ih.trans (hadj_lt h)
  exact fun v hv ↦ (hlt v v hv).false

private def chain3DAG : FeedForwardDAG (Fin 3) where
  graph := chain3Digraph
  inputs := {0}
  outputs := {2}
  acyclic := chain3Digraph_acyclic
  disjoint_inputs_outputs := by
    rw [Set.disjoint_iff]
    intro x ⟨hx0, hx2⟩; simp only [Set.mem_singleton_iff] at hx0 hx2; omega
  isSource_of_mem_inputs := fun v hv u huv ↦ by
    simp only [Set.mem_singleton_iff] at hv; subst hv
    rcases huv with ⟨_, h⟩ | ⟨_, h⟩ <;> revert h <;> decide
  isSink_of_mem_outputs := fun v hv w hvw ↦ by
    simp only [Set.mem_singleton_iff] at hv; subst hv
    rcases hvw with ⟨h, _⟩ | ⟨h, _⟩ <;> revert h <;> decide
  exists_in_of_mem_hidden := fun v hv0 hv2 ↦ by
    fin_cases v
    · exact absurd rfl hv0
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact absurd rfl hv2
  exists_out_of_mem_hidden := fun v hv0 hv2 ↦ by
    fin_cases v
    · exact absurd rfl hv0
    · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl hv2

/-- Counterexample showing that `maxPruningScore` is NOT invariant under positive neuron
rescaling (Appendix G.1, L1323–1327). -/
theorem exists_maxPruningScore_not_invariant :
    ∃ (G : FeedForwardDAG (Fin 3)) (v : Hidden G) (α : ℝ) (θ : Edge G → ℝ),
      0 < α ∧ maxPruningScore G (rescaleNeuron G v α θ) v ≠ maxPruningScore G θ v := by
  let G := chain3DAG
  let v : Hidden G := ⟨1, by simp [G, chain3DAG], by simp [G, chain3DAG]⟩
  let θ : Edge G → ℝ := fun _ ↦ 1
  let eIn : Edge G := ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
  let eOut : Edge G := ⟨1, 2, Or.inr ⟨rfl, rfl⟩⟩
  have hfin : (let _ := Classical.propDecidable;
      Finset.univ.filter fun e : Edge G ↦ e.dst = v.val) = {eIn} := by
    ext ⟨a, b, hab⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Edge.ext_iff]
    dsimp only [G, chain3DAG, chain3Digraph] at hab; dsimp only [eIn, v]
    fin_cases a <;> fin_cases b <;> simp_all
  have hfout : (let _ := Classical.propDecidable;
      Finset.univ.filter fun e : Edge G ↦ e.src = v.val) = {eOut} := by
    ext ⟨a, b, hab⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Edge.ext_iff]
    dsimp only [G, chain3DAG, chain3Digraph] at hab; dsimp only [eOut, v]
    fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨G, v, 2, θ, two_pos, ?_⟩
  rw [maxPruningScore_def, maxPruningScore_def]
  dsimp only
  rw [hfin, hfout, Finset.sum_singleton, Finset.sum_singleton]
  rw [rescaleNeuron_apply_in G v 2 θ (rfl : eIn.dst = v.val),
    rescaleNeuron_apply_out G v 2 θ (rfl : eOut.src = v.val)]
  norm_num [θ]

end PruningScoreSymmetry

end Papers.arxiv_2602_00693
