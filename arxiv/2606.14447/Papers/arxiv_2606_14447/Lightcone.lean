module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Yusuf Tahir, "Dealing with
   locality in QAOA", arXiv:2606.14447, https://arxiv.org/abs/2606.14447. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14447.GraphGrowth
public import Papers.arxiv_2606_14447.QAOA

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.Ring

/-!
# Lightcone Theory, Commutator Bounds, Objective Locality, and Correlation Obstructions

This module proves the finite-depth Heisenberg lightcone theorems and their corollaries from
Sections 2, 5, and Appendix A of Mithilesh Kumar and Yusuf Tahir,
*"Dealing with locality in QAOA"* (`arXiv:2606.14447`,
`main.tex:274-306, 615-708, 770-776, 1139-1228, 1260-1278`).

## Main definitions

* `restrictXXParams`, `restrictXYParams`, `restrictEdgeColoring`: canonical restrictions of mixer
  parameters and proper edge colorings to an induced causal subgraph `H.induce ℒ`.

## Main results

* `standard_qaoa_locality`: Lemma (Locality of standard QAOA, `main.tex:274-306`).
* `xx_operator_growth_lightcone`: Theorem (Operator-growth recursion and lightcone bound,
  `main.tex:615-662`).
* `scheduled_xy_support_bound`, `scheduled_xy_support_bound_one`: Theorem (Support bound for
  scheduled `XX+YY` transport mixers, `main.tex:664-708`).
* `exact_finite_depth_commutator_bound`, `commutator_eq_zero_of_edist_gt`: Corollary (Exact
  finite-depth commutator bound, `main.tex:770-776`).
* `locality_reduction_through_mixer_augmentation`: Corollary (`main.tex:1139-1151`).
* `schrodinger_objective_locality_xx`, `schrodinger_objective_locality_xy`: Corollary
  (Schrödinger-picture objective locality, `main.tex:1153-1164`).
* `lightcone_volume_bound` (`main.tex:1166-1172`) and
  `bounded_degree_lightcone_volume`, `bounded_degree_lightcone_volume_two`,
  `bounded_degree_lightcone_volume_ge_three` (`main.tex:1174-1220`).
* `necessary_depth_for_nontrivial_influence`: Corollary (`main.tex:1222-1228`).
* `connected_correlation_obstruction`: Corollary (`main.tex:1260-1278`).
-/

public section

noncomputable section

open Complex Finset Matrix SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2606_14447

section CommutingGateCancellation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Support of a commuting product of local operators lies in the union of their supports. -/
theorem supportedOn_noncommProd {ι : Type*} (s : Finset ι) (gate : ι → QubitOp V)
    (supp : ι → Finset V) (hcomm : (s : Set ι).Pairwise (Function.onFun Commute gate))
    (hsupp : ∀ i ∈ s, SupportedOn (supp i) (gate i)) :
    SupportedOn (s.biUnion supp) (s.noncommProd gate hcomm) := by
  refine Finset.noncommProd_induction s gate hcomm
    (fun U ↦ SupportedOn (s.biUnion supp) U)
    (fun _ _ hA hB ↦ hA.mul hB)
    (supportedOn_one _) ?_
  intro i hi
  exact (hsupp i hi).mono (Finset.subset_biUnion_of_mem supp hi)

/-- Master gate-cancellation lemma for a commuting product of local unitaries:
if `s' ⊆ s` contains every gate whose support intersects `R`, then conjugating an operator `O`
supported on `R` by `∏_{i ∈ s} gate i` equals conjugating `O` by `∏_{i ∈ s'} gate i`. -/
theorem conj_noncommProd_eq_subset {ι : Type*} [DecidableEq ι]
    (s s' : Finset ι) (hs' : s' ⊆ s) (gate : ι → QubitOp V) (supp : ι → Finset V)
    (hcomm : (s : Set ι).Pairwise (Function.onFun Commute gate))
    (hunit : ∀ i ∈ s, gate i ∈ unitaryGroup (V → Bool) ℂ)
    (hsupp : ∀ i ∈ s, SupportedOn (supp i) (gate i))
    {R : Finset V} {O : QubitOp V} (hO : SupportedOn R O)
    (hdisj : ∀ i ∈ s \ s', Disjoint R (supp i)) :
    (s.noncommProd gate hcomm)ᴴ * O * s.noncommProd gate hcomm =
      (s'.noncommProd gate (hcomm.mono hs'))ᴴ * O * s'.noncommProd gate (hcomm.mono hs') := by
  let U_in := s'.noncommProd gate (hcomm.mono hs')
  let U_out := (s \ s').noncommProd gate (hcomm.mono Finset.sdiff_subset)
  have hsplit : s = (s \ s') ∪ s' := (Finset.sdiff_union_of_subset hs').symm
  have hd_sets : Disjoint (s \ s') s' := Finset.sdiff_disjoint
  have hprod : s.noncommProd gate hcomm = U_out * U_in := by
    have hcomm' : (((s \ s') ∪ s' : Finset ι) : Set ι).Pairwise (Function.onFun Commute gate) := by
      simpa [← hsplit] using hcomm
    have h1 := Finset.noncommProd_union_of_disjoint hd_sets gate hcomm'
    have h2 : s.noncommProd gate hcomm = ((s \ s') ∪ s').noncommProd gate hcomm' :=
      Finset.noncommProd_congr hsplit (fun _ _ ↦ rfl) _
    rw [h2, h1]
  have hUout_unit : U_out ∈ unitaryGroup (V → Bool) ℂ :=
    noncommProd_mem_unitaryGroup _ _ _ fun i hi ↦ hunit i (Finset.sdiff_subset hi)
  have hUout_supp : SupportedOn ((s \ s').biUnion supp) U_out :=
    supportedOn_noncommProd (s \ s') gate supp (hcomm.mono Finset.sdiff_subset)
      fun i hi ↦ hsupp i (Finset.sdiff_subset hi)
  have hdisj_union : Disjoint R ((s \ s').biUnion supp) :=
    (Finset.disjoint_biUnion_right _ _ _).2 hdisj
  calc
    (s.noncommProd gate hcomm)ᴴ * O * s.noncommProd gate hcomm
      = (U_out * U_in)ᴴ * O * (U_out * U_in) := by rw [hprod]
    _ = U_inᴴ * (U_outᴴ * O * U_out) * U_in := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = U_inᴴ * O * U_in := by
        rw [conj_unitary_eq_self_of_disjoint hUout_unit hdisj_union hO hUout_supp]

/-- Support growth under conjugation by a commuting product of local unitaries:
only gates intersecting `R` contribute to the new support. -/
theorem supportedOn_conj_noncommProd {ι : Type*}
    (s : Finset ι) (gate : ι → QubitOp V) (supp : ι → Finset V)
    (hcomm : (s : Set ι).Pairwise (Function.onFun Commute gate))
    (hunit : ∀ i ∈ s, gate i ∈ unitaryGroup (V → Bool) ℂ)
    (hsupp : ∀ i ∈ s, SupportedOn (supp i) (gate i))
    {R T : Finset V} {O : QubitOp V} (hO : SupportedOn R O)
    (hRT : R ⊆ T) (hgrow : ∀ i ∈ s, ¬ Disjoint R (supp i) → supp i ⊆ T) :
    SupportedOn T ((s.noncommProd gate hcomm)ᴴ * O * s.noncommProd gate hcomm) := by
  classical
  let s' := s.filter fun i ↦ ¬ Disjoint R (supp i)
  have hs' : s' ⊆ s := Finset.filter_subset _ s
  have hdisj : ∀ i ∈ s \ s', Disjoint R (supp i) := by
    intro i hi
    have hmem := Finset.mem_sdiff.1 hi
    have hnot : ¬ ¬ Disjoint R (supp i) := fun h ↦ hmem.2 (Finset.mem_filter.2 ⟨hmem.1, h⟩)
    exact not_not.1 hnot
  rw [conj_noncommProd_eq_subset s s' hs' gate supp hcomm hunit hsupp hO hdisj]
  have hU'_supp : SupportedOn (s'.biUnion supp) (s'.noncommProd gate (hcomm.mono hs')) :=
    supportedOn_noncommProd s' gate supp (hcomm.mono hs') fun i hi ↦ hsupp i (hs' hi)
  have hsub : R ∪ s'.biUnion supp ⊆ T := by
    refine Finset.union_subset hRT ?_
    rw [Finset.biUnion_subset]
    intro i hi
    exact hgrow i (hs' hi) (Finset.mem_filter.1 hi).2
  exact (hO.conj_subset_union hU'_supp).mono hsub

/-- If an edge `e` of `H` meets `R`, then both endpoints of `e` lie in `oneStepExpand H R`. -/
theorem sym2Finset_subset_oneStepExpand_of_not_disjoint {H : SimpleGraph V} {R : Finset V}
    {e : Sym2 V} (he : e ∈ H.edgeSet) (hnd : ¬ Disjoint R (sym2Finset e)) :
    sym2Finset e ⊆ oneStepExpand H R := by
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : H.Adj a b := he
    rw [sym2Finset_mk] at hnd ⊢
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨w, hwR, hwab⟩ := hnd
    rw [Finset.mem_insert, Finset.mem_singleton] at hwab
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hwab with rfl | rfl <;> rcases hx with rfl | rfl
    · exact subset_oneStepExpand H R hwR
    · exact mem_oneStepExpand.2 (Or.inr ⟨w, hwR, hadj⟩)
    · exact mem_oneStepExpand.2 (Or.inr ⟨w, hwR, hadj.symm⟩)
    · exact subset_oneStepExpand H R hwR

/-- Single-qubit `X` rotations preserve operator support. -/
theorem supportedOn_conj_singleQubitXLayer (η : V → ℝ) {R : Finset V} {O : QubitOp V}
    (hO : SupportedOn R O) :
    SupportedOn R ((singleQubitXLayer η)ᴴ * O * singleQubitXLayer η) := by
  rw [singleQubitXLayer_eq]
  refine supportedOn_conj_noncommProd Finset.univ (fun u ↦ singleXGate u (η u))
    (fun u ↦ {u}) _ (fun u _ ↦ singleXGate_mem_unitaryGroup u (η u))
    (fun u _ ↦ supportedOn_singleXGate u (η u)) hO (Finset.Subset.refl R) ?_
  intro u _ hnd
  rw [Finset.disjoint_singleton_right, not_not] at hnd
  exact Finset.singleton_subset_iff.2 hnd

/-- The standard mixer unitary preserves operator support. -/
theorem supportedOn_conj_standardMixerUnitary (β : ℝ) {R : Finset V} {O : QubitOp V}
    (hO : SupportedOn R O) :
    SupportedOn R ((standardMixerUnitary β)ᴴ * O * standardMixerUnitary β) := by
  rw [standardMixerUnitary_eq_singleQubitXLayer]
  exact supportedOn_conj_singleQubitXLayer (fun _ ↦ β) hO

/-- Conjugating by the cost layer `U(C, γ)` expands support by at most one hop along `G`. -/
theorem supportedOn_conj_costUnitary (G : SimpleGraph V) (γ : ℝ) {R : Finset V} {O : QubitOp V}
    (hO : SupportedOn R O) :
    SupportedOn (oneStepExpand G R) ((costUnitary G γ)ᴴ * O * costUnitary G γ) := by
  rw [costUnitary_eq_noncommProd]
  refine supportedOn_conj_noncommProd (graphEdgeFinset G) (fun e ↦ costEdgeGate e γ)
    sym2Finset _ (fun e _ ↦ costEdgeGate_mem_unitaryGroup e γ)
    (fun e _ ↦ supportedOn_costEdgeGate e γ) hO (subset_oneStepExpand G R) ?_
  intro e he hnd
  exact sym2Finset_subset_oneStepExpand_of_not_disjoint (mem_graphEdgeFinset.1 he) hnd

/-- Conjugating by the commuting-`XX` mixer layer `U_B(β)` expands support by at most one hop along
`G_M` (`main.tex:651-652`). -/
theorem supportedOn_conj_xxMixerUnitary (G_M : SimpleGraph V) (β : XXMixerParams V)
    {R : Finset V} {O : QubitOp V} (hO : SupportedOn R O) :
    SupportedOn (oneStepExpand G_M R) ((xxMixerUnitary G_M β)ᴴ * O * xxMixerUnitary G_M β) := by
  rw [xxMixerUnitary_eq_prod, Matrix.conjTranspose_mul]
  have h1 : SupportedOn R ((standardMixerUnitary β.singleAngle)ᴴ * O *
      standardMixerUnitary β.singleAngle) :=
    supportedOn_conj_standardMixerUnitary β.singleAngle hO
  have h2 := supportedOn_conj_noncommProd (graphEdgeFinset G_M)
    (fun e ↦ xxEdgeGate e (β.edgeAngle e)) sym2Finset
    (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _)
    (fun e _ ↦ xxEdgeGate_mem_unitaryGroup e _)
    (fun e _ ↦ supportedOn_xxEdgeGate e _)
    h1 (subset_oneStepExpand G_M R)
    (fun e he hnd ↦ sym2Finset_subset_oneStepExpand_of_not_disjoint (mem_graphEdgeFinset.1 he) hnd)
  simpa only [Matrix.mul_assoc] using h2

/-- Conjugating by one scheduled `XX+YY` matching sublayer `V_k(θ)` expands support by at most one
hop along `G_M` (`main.tex:696-697`). -/
theorem supportedOn_conj_xyColorLayer {q : ℕ} (G_M : SimpleGraph V)
    (c : G_M.EdgeColoring (Fin q)) (k : Fin q) (θ : XYMixerParams V)
    {R : Finset V} {O : QubitOp V} (hO : SupportedOn R O) :
    SupportedOn (oneStepExpand G_M R) ((xyColorLayer G_M c k θ)ᴴ * O * xyColorLayer G_M c k θ) := by
  rw [xyColorLayer_eq]
  refine supportedOn_conj_noncommProd (colorClassEdges G_M c k)
    (fun e ↦ xyEdgeGate e (θ.angleX e) (θ.angleY e)) sym2Finset _
    (fun e _ ↦ xyEdgeGate_mem_unitaryGroup e _ _)
    (fun e _ ↦ supportedOn_xyEdgeGate e _ _)
    hO (subset_oneStepExpand G_M R) ?_
  intro e he hnd
  exact sym2Finset_subset_oneStepExpand_of_not_disjoint (mem_colorClassEdges.1 he).1 hnd

/-- Conjugating by the ordered product of `k` matching sublayers expands support into `N_M^k(R)`. -/
private theorem supportedOn_conj_colorList {q : ℕ} (G_M : SimpleGraph V)
    (c : G_M.EdgeColoring (Fin q)) (θ : XYMixerParams V) (ks : List (Fin q))
    {R : Finset V} {O : QubitOp V} (hO : SupportedOn R O) :
    SupportedOn ((oneStepExpand G_M)^[ks.length] R)
      ((ks.map fun k ↦ xyColorLayer G_M c k θ).prodᴴ * O *
        (ks.map fun k ↦ xyColorLayer G_M c k θ).prod) := by
  induction ks generalizing R O with
  | nil =>
    simpa using hO
  | cons k rest ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, List.length_cons]
    have hstep : SupportedOn (oneStepExpand G_M R)
        ((xyColorLayer G_M c k θ)ᴴ * O * xyColorLayer G_M c k θ) :=
      supportedOn_conj_xyColorLayer G_M c k θ hO
    have hrec := ih hstep
    rw [← Function.iterate_succ_apply] at hrec
    simpa only [Matrix.mul_assoc] using hrec

/-- Conjugating by a full scheduled `XX+YY` mixer layer `U_B^{XY}(θ)` expands support into
`N_M^q(R)` (`main.tex:698`). -/
theorem supportedOn_conj_xyMixerUnitary {q : ℕ} (G_M : SimpleGraph V)
    (c : G_M.EdgeColoring (Fin q)) (θ : XYMixerParams V) {R : Finset V} {O : QubitOp V}
    (hO : SupportedOn R O) :
    SupportedOn ((oneStepExpand G_M)^[q] R)
      ((xyMixerUnitary G_M c θ)ᴴ * O * xyMixerUnitary G_M c θ) := by
  rw [xyMixerUnitary_eq, Matrix.conjTranspose_mul]
  have h1 := supportedOn_conj_colorList G_M c θ (List.finRange q) hO
  rw [List.length_finRange] at h1
  have h2 := supportedOn_conj_singleQubitXLayer θ.singleAngle h1
  simpa only [Matrix.mul_assoc] using h2

end CommutingGateCancellation

section MainLightconeTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem (Operator-growth recursion and lightcone bound)** (`main.tex:615-662`):
for any operator `O` supported on `S ⊆ V` and depth-`p` commuting-`XX` QAOA unitary `U_p`,
`supp(U_p† O U_p) ⊆ Φ^p(S) ⊆ N_{2p}^{int}(S)`. -/
theorem xx_operator_growth_lightcone (G G_M : SimpleGraph V) (p : ℕ)
    (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V) {S : Finset V} {O : QubitOp V}
    (hO : SupportedOn S O) :
    opSupport ((xxQAOAUnitary G G_M p γ β)ᴴ * O * xxQAOAUnitary G G_M p γ β) ⊆
        (growthMap G G_M)^[p] S ∧
      (growthMap G G_M)^[p] S ⊆ graphNeighborhood (G ⊔ G_M) (2 * p) S := by
  refine ⟨?_, iterate_growthMap_subset_graphNeighborhood G G_M p S⟩
  rw [opSupport_subset_iff]
  induction p generalizing S O with
  | zero =>
    simpa using hO
  | succ k ih =>
    rw [xxQAOAUnitary_succ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    have hmix : SupportedOn (oneStepExpand G_M S)
        ((xxMixerUnitary G_M (β (Fin.last k)))ᴴ * O * xxMixerUnitary G_M (β (Fin.last k))) :=
      supportedOn_conj_xxMixerUnitary G_M (β (Fin.last k)) hO
    have hcost : SupportedOn (growthMap G G_M S)
        ((costUnitary G (γ (Fin.last k)))ᴴ *
          ((xxMixerUnitary G_M (β (Fin.last k)))ᴴ * O * xxMixerUnitary G_M (β (Fin.last k))) *
          costUnitary G (γ (Fin.last k))) := by
      rw [growthMap_eq]
      exact supportedOn_conj_costUnitary G (γ (Fin.last k)) hmix
    have hrec := ih (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc) hcost
    rw [← Function.iterate_succ_apply] at hrec
    simpa only [Matrix.mul_assoc] using hrec

/-- **Lemma (Locality of standard QAOA [Farhi et al. 2014])** (`main.tex:274-306`):
the Heisenberg-evolved MaxCut edge observable `A_{jk} = U_p† C_{jk} U_p` under depth-`p`
standard QAOA acts nontrivially only on qubits at graph distance at most `p` from `{j, k}`. -/
theorem standard_qaoa_locality (G : SimpleGraph V) (p : ℕ) (γ β : Fin p → ℝ) (j k : V) :
    opSupport ((standardQAOAUnitary G p γ β)ᴴ * edgeCost j k * standardQAOAUnitary G p γ β) ⊆
      graphNeighborhood G p {j, k} := by
  rw [← xxQAOAUnitary_bot_eq_standard]
  have h := (xx_operator_growth_lightcone G ⊥ p γ (fun i ↦ ⟨β i, fun _ ↦ 0⟩)
    (supportedOn_edgeCost j k)).1
  have hbot : growthMap G (⊥ : SimpleGraph V) = oneStepExpand G := by
    funext S
    rw [growthMap_eq, oneStepExpand_bot]
  rw [hbot, iterate_oneStepExpand_eq_graphNeighborhood] at h
  exact h

/-- **Theorem (Support bound for scheduled `XX+YY` transport mixers)** (`main.tex:664-708`):
for any proper `q`-edge coloring `c` of `G_M` and operator `O` supported on `S ⊆ V`,
`supp((U_p^{XY})† O U_p^{XY}) ⊆ Ψ_q^p(S) ⊆ N_{(q+1)p}^{int}(S)`. -/
theorem scheduled_xy_support_bound {q : ℕ} (G G_M : SimpleGraph V)
    (c : G_M.EdgeColoring (Fin q)) (p : ℕ) (γ : Fin p → ℝ) (θ : Fin p → XYMixerParams V)
    {S : Finset V} {O : QubitOp V} (hO : SupportedOn S O) :
    opSupport ((xyQAOAUnitary G G_M c p γ θ)ᴴ * O * xyQAOAUnitary G G_M c p γ θ) ⊆
        (scheduledGrowthMap G G_M q)^[p] S ∧
      (scheduledGrowthMap G G_M q)^[p] S ⊆ graphNeighborhood (G ⊔ G_M) ((q + 1) * p) S := by
  refine ⟨?_, iterate_scheduledGrowthMap_subset_graphNeighborhood G G_M q p S⟩
  rw [opSupport_subset_iff]
  induction p generalizing S O with
  | zero =>
    simpa using hO
  | succ k ih =>
    rw [xyQAOAUnitary_succ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    have hmix : SupportedOn ((oneStepExpand G_M)^[q] S)
        ((xyMixerUnitary G_M c (θ (Fin.last k)))ᴴ * O * xyMixerUnitary G_M c (θ (Fin.last k))) :=
      supportedOn_conj_xyMixerUnitary G_M c (θ (Fin.last k)) hO
    have hcost : SupportedOn (scheduledGrowthMap G G_M q S)
        ((costUnitary G (γ (Fin.last k)))ᴴ *
          ((xyMixerUnitary G_M c (θ (Fin.last k)))ᴴ * O * xyMixerUnitary G_M c (θ (Fin.last k))) *
          costUnitary G (γ (Fin.last k))) := by
      rw [scheduledGrowthMap_eq]
      exact supportedOn_conj_costUnitary G (γ (Fin.last k)) hmix
    have hrec := ih (fun i ↦ γ i.castSucc) (fun i ↦ θ i.castSucc) hcost
    rw [← Function.iterate_succ_apply] at hrec
    simpa only [Matrix.mul_assoc] using hrec

/-- Matching specialization (`q = 1`) of the scheduled `XX+YY` support bound (`main.tex:692`):
when `G_M` is `1`-edge-colorable (a matching), the radius-`2p` bound is recovered. -/
theorem scheduled_xy_support_bound_one (G G_M : SimpleGraph V)
    (c : G_M.EdgeColoring (Fin 1)) (p : ℕ) (γ : Fin p → ℝ) (θ : Fin p → XYMixerParams V)
    {S : Finset V} {O : QubitOp V} (hO : SupportedOn S O) :
    opSupport ((xyQAOAUnitary G G_M c p γ θ)ᴴ * O * xyQAOAUnitary G G_M c p γ θ) ⊆
        (growthMap G G_M)^[p] S ∧
      (growthMap G G_M)^[p] S ⊆ graphNeighborhood (G ⊔ G_M) (2 * p) S := by
  have h := scheduled_xy_support_bound G G_M c p γ θ hO
  have hψ : scheduledGrowthMap G G_M 1 = growthMap G G_M :=
    funext fun R ↦ scheduledGrowthMap_one G G_M R
  simpa [hψ] using h

/-- **Corollary (Exact finite-depth commutator bound, growth-map form)** (`main.tex:770-776`):
if `T` is disjoint from `Φ^p(S)`, then `[U_p† O_S U_p, O_T] = 0`. -/
theorem exact_finite_depth_commutator_bound (G G_M : SimpleGraph V) (p : ℕ)
    (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V)
    {S T : Finset V} {O_S O_T : QubitOp V} (hS : SupportedOn S O_S) (hT : SupportedOn T O_T)
    (hdisj : Disjoint T ((growthMap G G_M)^[p] S)) :
    commutator ((xxQAOAUnitary G G_M p γ β)ᴴ * O_S * xxQAOAUnitary G G_M p γ β) O_T = 0 := by
  rw [commutator_eq_zero_iff]
  have hsupp : SupportedOn ((growthMap G G_M)^[p] S)
      ((xxQAOAUnitary G G_M p γ β)ᴴ * O_S * xxQAOAUnitary G G_M p γ β) :=
    (opSupport_subset_iff _ _).1 (xx_operator_growth_lightcone G G_M p γ β hS).1
  exact hsupp.commute_of_disjoint hdisj.symm hT

/-- **Corollary (Exact finite-depth commutator bound, distance form)** (`main.tex:771-776`):
if `edist_{G_int}(u, v) > 2p` for all `u ∈ S, v ∈ T`, then `[U_p† O_S U_p, O_T] = 0`. -/
theorem commutator_eq_zero_of_edist_gt (G G_M : SimpleGraph V) (p : ℕ)
    (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V)
    {S T : Finset V} {O_S O_T : QubitOp V} (hS : SupportedOn S O_S) (hT : SupportedOn T O_T)
    (hdist : ∀ u ∈ S, ∀ v ∈ T, ((2 * p : ℕ) : ℕ∞) < (G ⊔ G_M).edist u v) :
    commutator ((xxQAOAUnitary G G_M p γ β)ᴴ * O_S * xxQAOAUnitary G G_M p γ β) O_T = 0 := by
  refine exact_finite_depth_commutator_bound G G_M p γ β hS hT ?_
  have hd : Disjoint T (graphNeighborhood (G ⊔ G_M) (2 * p) S) :=
    disjoint_of_forall_edist_gt hdist
  exact Finset.disjoint_of_subset_right (iterate_growthMap_subset_graphNeighborhood G G_M p S) hd

/-- **Corollary (Locality reduction through mixer augmentation)** (`main.tex:1139-1151`):
for any cost edge `(u, v)`, `supp(C_{uv}^{(p)}) ⊆ Φ^p({u, v}) ⊆ N_{2p}^{int}({u, v}) =
B_{G_int}(u, 2p) ∪ B_{G_int}(v, 2p)`. -/
theorem locality_reduction_through_mixer_augmentation (G G_M : SimpleGraph V) (p : ℕ)
    (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V) (u v : V) :
    opSupport ((xxQAOAUnitary G G_M p γ β)ᴴ * edgeCost u v * xxQAOAUnitary G G_M p γ β) ⊆
        (growthMap G G_M)^[p] {u, v} ∧
      (growthMap G G_M)^[p] {u, v} ⊆
        graphBall (G ⊔ G_M) u (2 * p) ∪ graphBall (G ⊔ G_M) v (2 * p) := by
  have h := xx_operator_growth_lightcone G G_M p γ β (supportedOn_edgeCost u v)
  rw [graphNeighborhood_pair_eq_union] at h
  exact h

/-- **Corollary (Lightcone-volume bound)** (`main.tex:1166-1172`):
`|supp(U_p† O_S U_p)| ≤ |Φ^p(S)| ≤ |N_{2p}^{int}(S)|`. -/
theorem lightcone_volume_bound (G G_M : SimpleGraph V) (p : ℕ)
    (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V) {S : Finset V} {O : QubitOp V}
    (hO : SupportedOn S O) :
    (opSupport ((xxQAOAUnitary G G_M p γ β)ᴴ * O * xxQAOAUnitary G G_M p γ β)).card ≤
        ((growthMap G G_M)^[p] S).card ∧
      ((growthMap G G_M)^[p] S).card ≤ (graphNeighborhood (G ⊔ G_M) (2 * p) S).card := by
  have h := xx_operator_growth_lightcone G G_M p γ β hO
  exact ⟨Finset.card_le_card h.1, Finset.card_le_card h.2⟩

/-- **Corollary (Bounded-degree lightcone-volume estimate)** (`main.tex:1174-1220`):
if every vertex of `G_int = G ⊔ G_M` has degree at most `Δ`, then
`|supp(U_p† O_S U_p)| ≤ |S| (1 + Δ ∑_{r=0}^{2p-1} (Δ - 1)^r)`. -/
theorem bounded_degree_lightcone_volume (G G_M : SimpleGraph V) [DecidableRel (G ⊔ G_M).Adj]
    (p : ℕ) (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V) {Δ : ℕ}
    (hΔ : ∀ v, (G ⊔ G_M).degree v ≤ Δ) {S : Finset V} {O : QubitOp V} (hO : SupportedOn S O) :
    (opSupport ((xxQAOAUnitary G G_M p γ β)ᴴ * O * xxQAOAUnitary G G_M p γ β)).card ≤
      S.card * (1 + Δ * ∑ r ∈ Finset.range (2 * p), (Δ - 1) ^ r) := by
  have hv := lightcone_volume_bound G G_M p γ β hO
  exact (hv.1.trans hv.2).trans (card_graphNeighborhood_le_of_maxDegree (G ⊔ G_M) hΔ S (2 * p))

/-- Closed-form bounded-degree lightcone-volume estimate for `Δ = 2` (`main.tex:1186-1190`):
`|supp(U_p† O_S U_p)| ≤ |S| (1 + 4p)`. -/
theorem bounded_degree_lightcone_volume_two (G G_M : SimpleGraph V) [DecidableRel (G ⊔ G_M).Adj]
    (p : ℕ) (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V)
    (hΔ : ∀ v, (G ⊔ G_M).degree v ≤ 2) {S : Finset V} {O : QubitOp V} (hO : SupportedOn S O) :
    (opSupport ((xxQAOAUnitary G G_M p γ β)ᴴ * O * xxQAOAUnitary G G_M p γ β)).card ≤
      S.card * (1 + 4 * p) := by
  have h := bounded_degree_lightcone_volume G G_M p γ β hΔ hO
  rw [boundedDegreeFactor_two] at h
  have h4 : 1 + 2 * (2 * p) = 1 + 4 * p := by ring
  rwa [h4] at h

/-- Closed-form bounded-degree lightcone-volume estimate for `Δ ≥ 3` (`main.tex:1194-1201`):
`|supp(U_p† O_S U_p)| ≤ |S| (1 + Δ ((Δ - 1)^{2p} - 1) / (Δ - 2))`. -/
theorem bounded_degree_lightcone_volume_ge_three (G G_M : SimpleGraph V)
    [DecidableRel (G ⊔ G_M).Adj] (p : ℕ) (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V)
    {Δ : ℕ} (hΔ3 : 3 ≤ Δ) (hΔ : ∀ v, (G ⊔ G_M).degree v ≤ Δ)
    {S : Finset V} {O : QubitOp V} (hO : SupportedOn S O) :
    (opSupport ((xxQAOAUnitary G G_M p γ β)ᴴ * O * xxQAOAUnitary G G_M p γ β)).card ≤
      S.card * (1 + Δ * (((Δ - 1) ^ (2 * p) - 1) / (Δ - 2))) := by
  have h := bounded_degree_lightcone_volume G G_M p γ β hΔ hO
  rwa [boundedDegreeFactor_ge_three hΔ3] at h

/-- **Corollary (Necessary depth for nontrivial operator influence)** (`main.tex:1222-1228`):
if `ediam(G_int) > 2p`, then there exist vertices `u, v ∈ V` such that every depth-`p` circuit
obeys `[U_p† O_u U_p, O_v] = 0` for all single-site operators `O_u, O_v`. -/
theorem necessary_depth_for_nontrivial_influence (G G_M : SimpleGraph V) (p : ℕ)
    (hdiam : ((2 * p : ℕ) : ℕ∞) < (G ⊔ G_M).ediam) :
    ∃ u v : V, ∀ (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V) (O_u O_v : QubitOp V),
      SupportedOn {u} O_u → SupportedOn {v} O_v →
      commutator ((xxQAOAUnitary G G_M p γ β)ᴴ * O_u * xxQAOAUnitary G G_M p γ β) O_v = 0 := by
  have hne_zero : (G ⊔ G_M).ediam ≠ 0 := by
    intro h0
    rw [h0] at hdiam
    exact not_lt_zero hdiam
  have : Nontrivial V := SimpleGraph.nontrivial_of_ediam_ne_zero hne_zero
  obtain ⟨u, v, huv⟩ := SimpleGraph.exists_edist_eq_ediam_of_finite (G := G ⊔ G_M)
  refine ⟨u, v, fun γ β O_u O_v hOu hOv ↦ ?_⟩
  refine commutator_eq_zero_of_edist_gt G G_M p γ β hOu hOv ?_
  intro x hx y hy
  rw [Finset.mem_singleton] at hx hy
  subst hx; subst hy
  rwa [huv]

/-- **Corollary (Connected-correlation obstruction)** (`main.tex:1260-1278`):
for any product state `ρ = ⨂_{v ∈ V} ρ_v` with unit-trace factors `Tr(ρ_v) = 1` and any
observables `O_S, O_T` supported on subsets `S, T` with `edist_{G_int}(S, T) > 4p`, the connected
correlator of the Heisenberg-evolved observables vanishes:
`Tr(ρ O_S^{(p)} O_T^{(p)}) - Tr(ρ O_S^{(p)}) Tr(ρ O_T^{(p)}) = 0`. -/
theorem connected_correlation_obstruction (G G_M : SimpleGraph V) (p : ℕ)
    (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V)
    (ρ : V → Matrix Bool Bool ℂ) (hρ : ∀ v, (ρ v).trace = 1)
    {S T : Finset V} {O_S O_T : QubitOp V} (hS : SupportedOn S O_S) (hT : SupportedOn T O_T)
    (hdist : ∀ u ∈ S, ∀ v ∈ T, ((4 * p : ℕ) : ℕ∞) < (G ⊔ G_M).edist u v) :
    let U := xxQAOAUnitary G G_M p γ β
    (productDensityMatrix ρ * ((Uᴴ * O_S * U) * (Uᴴ * O_T * U))).trace -
      (productDensityMatrix ρ * (Uᴴ * O_S * U)).trace *
        (productDensityMatrix ρ * (Uᴴ * O_T * U)).trace = 0 := by
  intro U
  have hsuppS : SupportedOn (graphNeighborhood (G ⊔ G_M) (2 * p) S) (Uᴴ * O_S * U) := by
    have h := xx_operator_growth_lightcone G G_M p γ β hS
    exact (opSupport_subset_iff _ _).1 (h.1.trans h.2)
  have hsuppT : SupportedOn (graphNeighborhood (G ⊔ G_M) (2 * p) T) (Uᴴ * O_T * U) := by
    have h := xx_operator_growth_lightcone G G_M p γ β hT
    exact (opSupport_subset_iff _ _).1 (h.1.trans h.2)
  have hdisj : Disjoint (graphNeighborhood (G ⊔ G_M) (2 * p) S)
      (graphNeighborhood (G ⊔ G_M) (2 * p) T) := by
    apply disjoint_graphNeighborhood_of_forall_edist_gt
    have h4 : 2 * p + 2 * p = 4 * p := by ring
    simpa only [h4] using hdist
  rw [trace_productDensityMatrix_mul_of_disjoint hdisj ρ hρ hsuppS hsuppT, sub_self]

end MainLightconeTheorems

section SchrodingerObjectiveLocality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Restriction of commuting-`XX` mixer parameters to an induced subset `ℒ : Finset V`. -/
def restrictXXParams (ℒ : Finset V) (β : XXMixerParams V) : XXMixerParams ↥ℒ where
  singleAngle := β.singleAngle
  edgeAngle e := β.edgeAngle (e.map Subtype.val)

/-- Restriction of scheduled `XX+YY` mixer parameters to an induced subset `ℒ : Finset V`. -/
def restrictXYParams (ℒ : Finset V) (θ : XYMixerParams V) : XYMixerParams ↥ℒ where
  singleAngle v := θ.singleAngle v.1
  angleX e := θ.angleX (e.map Subtype.val)
  angleY e := θ.angleY (e.map Subtype.val)

/-- Restriction of a proper edge coloring of `G_M` to the induced subgraph `G_M.induce ℒ`. -/
def restrictEdgeColoring {q : ℕ} (ℒ : Finset V) {G_M : SimpleGraph V}
    (c : G_M.EdgeColoring (Fin q)) : (G_M.induce (ℒ : Set V)).EdgeColoring (Fin q) :=
  SimpleGraph.EdgeColoring.mk
    (fun e ↦ c ⟨e.1.map Subtype.val, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b => exact he⟩)
    (by
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ x hne hx₁ hx₂
      have hsub_ne :
          (⟨e₁.map Subtype.val, by induction e₁ using Sym2.ind with | _ a b => exact he₁⟩ :
            G_M.edgeSet) ≠
          ⟨e₂.map Subtype.val, by induction e₂ using Sym2.ind with | _ a b => exact he₂⟩ := by
        intro h
        apply hne
        exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
      exact c.ne_of_mem hsub_ne (Sym2.mem_map.2 ⟨x, hx₁, rfl⟩)
        (Sym2.mem_map.2 ⟨x, hx₂, rfl⟩))

omit [Fintype V] [DecidableEq V] in
private theorem restrictEdgeColoring_apply {q : ℕ} (ℒ : Finset V) {G_M : SimpleGraph V}
    (c : G_M.EdgeColoring (Fin q)) (e : (G_M.induce (ℒ : Set V)).edgeSet) :
    restrictEdgeColoring ℒ c e =
      c ⟨e.1.map Subtype.val, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b => exact he⟩ := by
  simp only [restrictEdgeColoring, SimpleGraph.EdgeColoring.coe_mk]

private theorem embed_edgeCost (ℒ : Finset V) (u v : ↥ℒ) :
    embed ℒ (edgeCost u v) = edgeCost u.1 v.1 := by
  rw [edgeCost_eq, edgeCost_eq, pauliZZ_eq, pauliZZ_eq, map_smul, map_sub, map_one, map_mul,
    embed_pauliZAt, embed_pauliZAt]

private theorem embed_sym2EdgeCost (ℒ : Finset V) (e : Sym2 ↥ℒ) :
    embed ℒ (sym2EdgeCost e) = sym2EdgeCost (e.map Subtype.val) := by
  induction e using Sym2.ind with
  | _ u v =>
    change embed ℒ (sym2EdgeCost s(u, v)) = sym2EdgeCost s(u.1, v.1)
    rw [sym2EdgeCost_mk, sym2EdgeCost_mk]
    exact embed_edgeCost ℒ u v

private theorem embed_sym2PauliXX (ℒ : Finset V) (e : Sym2 ↥ℒ) :
    embed ℒ (sym2PauliXX e) = sym2PauliXX (e.map Subtype.val) := by
  induction e using Sym2.ind with
  | _ u v =>
    change embed ℒ (sym2PauliXX s(u, v)) = sym2PauliXX s(u.1, v.1)
    rw [sym2PauliXX_mk, sym2PauliXX_mk, pauliXX_eq, pauliXX_eq, map_mul,
      embed_pauliXAt, embed_pauliXAt]

private theorem embed_sym2PauliYY (ℒ : Finset V) (e : Sym2 ↥ℒ) :
    embed ℒ (sym2PauliYY e) = sym2PauliYY (e.map Subtype.val) := by
  induction e using Sym2.ind with
  | _ u v =>
    change embed ℒ (sym2PauliYY s(u, v)) = sym2PauliYY s(u.1, v.1)
    rw [sym2PauliYY_mk, sym2PauliYY_mk, pauliYY_eq, pauliYY_eq, map_mul,
      embed_pauliYAt, embed_pauliYAt]

private theorem embed_costEdgeGate (ℒ : Finset V) (e : Sym2 ↥ℒ) (γ : ℝ) :
    embed ℒ (costEdgeGate e γ) = costEdgeGate (e.map Subtype.val) γ := by
  rw [costEdgeGate_eq, costEdgeGate_eq, ← exp_embed, map_smul, embed_sym2EdgeCost]

private theorem embed_singleXGate (ℒ : Finset V) (v : ↥ℒ) (β : ℝ) :
    embed ℒ (singleXGate v β) = singleXGate v.1 β := by
  rw [singleXGate_eq, singleXGate_eq, ← exp_embed, map_smul, embed_pauliXAt]

private theorem embed_xxEdgeGate (ℒ : Finset V) (e : Sym2 ↥ℒ) (θ : ℝ) :
    embed ℒ (xxEdgeGate e θ) = xxEdgeGate (e.map Subtype.val) θ := by
  rw [xxEdgeGate_eq, xxEdgeGate_eq, ← exp_embed, map_smul, embed_sym2PauliXX]

private theorem embed_xyEdgeGate (ℒ : Finset V) (e : Sym2 ↥ℒ) (θx θy : ℝ) :
    embed ℒ (xyEdgeGate e θx θy) = xyEdgeGate (e.map Subtype.val) θx θy := by
  rw [xyEdgeGate_eq, xyEdgeGate_eq, ← exp_embed, map_smul, map_add, map_smul, map_smul,
    embed_sym2PauliXX, embed_sym2PauliYY]

/-- Image of `graphEdgeFinset (H.induce ℒ)` under `Sym2.map Subtype.val` equals the edges of `H`
whose endpoints lie in `ℒ`. -/
private theorem image_induce_graphEdgeFinset (H : SimpleGraph V) (ℒ : Finset V) :
    (graphEdgeFinset (H.induce (ℒ : Set V))).image (Sym2.map Subtype.val) =
      (graphEdgeFinset H).filter fun e ↦ sym2Finset e ⊆ ℒ := by
  ext e
  simp only [Finset.mem_image, Finset.mem_filter, mem_graphEdgeFinset]
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ a b =>
      refine ⟨he', ?_⟩
      change sym2Finset s(a.1, b.1) ⊆ ℒ
      rw [sym2Finset_mk]
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact a.2
      · exact b.2
  · rintro ⟨he, hsub⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [sym2Finset_mk] at hsub
      have ha : a ∈ ℒ := hsub (by simp)
      have hb : b ∈ ℒ := hsub (by simp)
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), he, rfl⟩

/-- Image of `colorClassEdges (G_M.induce ℒ) (restrictEdgeColoring ℒ c) k` equals the edges of
color `k` in `G_M` whose endpoints lie in `ℒ`. -/
private theorem image_induce_colorClassEdges {q : ℕ} (G_M : SimpleGraph V)
    (c : G_M.EdgeColoring (Fin q)) (ℒ : Finset V) (k : Fin q) :
    (colorClassEdges (G_M.induce (ℒ : Set V)) (restrictEdgeColoring ℒ c) k).image
        (Sym2.map Subtype.val) =
      (colorClassEdges G_M c k).filter fun e ↦ sym2Finset e ⊆ ℒ := by
  ext e
  simp only [Finset.mem_image, Finset.mem_filter, mem_colorClassEdges]
  constructor
  · rintro ⟨e', ⟨he', hc'⟩, rfl⟩
    induction e' using Sym2.ind with
    | _ a b =>
      rw [restrictEdgeColoring_apply] at hc'
      refine ⟨⟨he', hc'⟩, ?_⟩
      change sym2Finset s(a.1, b.1) ⊆ ℒ
      rw [sym2Finset_mk]
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact a.2
      · exact b.2
  · rintro ⟨⟨he, hc⟩, hsub⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [sym2Finset_mk] at hsub
      have ha : a ∈ ℒ := hsub (by simp)
      have hb : b ∈ ℒ := hsub (by simp)
      refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨he, ?_⟩, rfl⟩
      rw [restrictEdgeColoring_apply]
      exact hc

private theorem embed_noncommProd {ι : Type*} (ℒ : Finset V)
    (s : Finset ι) (f : ι → Matrix (↥ℒ → Bool) (↥ℒ → Bool) ℂ)
    (hcomm : (s : Set ι).Pairwise (Function.onFun Commute f)) :
    embed ℒ (s.noncommProd f hcomm) =
      s.noncommProd (fun i ↦ embed ℒ (f i))
        (fun _ hi _ hj hne ↦ (hcomm hi hj hne).map (embed ℒ)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.noncommProd_empty, map_one]
    exact (Finset.noncommProd_empty _ _).symm
  | @insert a t ha ih =>
    have h1 := Finset.noncommProd_insert_of_notMem t a f hcomm ha
    have h2 := Finset.noncommProd_insert_of_notMem t a (fun i ↦ embed ℒ (f i))
      (fun i hi j hj hne ↦ (hcomm hi hj hne).map (embed ℒ)) ha
    calc
      embed ℒ ((insert a t).noncommProd f hcomm)
        = embed ℒ (f a * t.noncommProd f (hcomm.mono (Finset.subset_insert a t))) := by rw [h1]
      _ = embed ℒ (f a) * embed ℒ (t.noncommProd f (hcomm.mono (Finset.subset_insert a t))) :=
            map_mul (embed ℒ) _ _
      _ = embed ℒ (f a) * t.noncommProd (fun i ↦ embed ℒ (f i))
            (fun i hi j hj hne ↦ (hcomm (Finset.mem_insert_of_mem hi)
              (Finset.mem_insert_of_mem hj) hne).map (embed ℒ)) := by rw [ih]
      _ = (insert a t).noncommProd (fun i ↦ embed ℒ (f i))
            (fun i hi j hj hne ↦ (hcomm hi hj hne).map (embed ℒ)) := h2.symm

private theorem noncommProd_image_of_injOn {ι κ M : Type*} [DecidableEq κ] [Monoid M]
    (s : Finset ι) (g : ι → κ) (f : κ → M)
    (hcomm : ((s.image g : Finset κ) : Set κ).Pairwise (Function.onFun Commute f))
    (hinj : Set.InjOn g s) :
    (s.image g).noncommProd f hcomm =
      s.noncommProd (fun i ↦ f (g i)) (fun _ hi _ hj hne ↦
        hcomm (Finset.mem_image_of_mem g hi) (Finset.mem_image_of_mem g hj)
          (fun heq ↦ hne (hinj hi hj heq))) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hempty : (∅ : Finset ι).image g = ∅ := Finset.image_empty g
    have hcongr : ((∅ : Finset ι).image g).noncommProd f hcomm =
        (∅ : Finset κ).noncommProd f (by simp) :=
      Finset.noncommProd_congr hempty (fun _ _ ↦ rfl) _
    rw [hcongr, Finset.noncommProd_empty]
    exact (Finset.noncommProd_empty _ _).symm
  | @insert a t ha ih =>
    have hga : g a ∉ t.image g := by
      intro hmem
      obtain ⟨b, hb, hgab⟩ := Finset.mem_image.1 hmem
      have hab : b = a := hinj (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self a t) hgab
      exact ha (hab ▸ hb)
    have hcomm_t : ((t.image g : Finset κ) : Set κ).Pairwise (Function.onFun Commute f) :=
      hcomm.mono (by simp [Finset.image_insert])
    have hcomm_ins : ((insert (g a) (t.image g) : Finset κ) : Set κ).Pairwise
        (Function.onFun Commute f) := by
      simpa [Finset.image_insert] using hcomm
    have hcongr : (Finset.image g (insert a t)).noncommProd f hcomm =
        (insert (g a) (t.image g)).noncommProd f hcomm_ins :=
      Finset.noncommProd_congr (Finset.image_insert g a t) (fun _ _ ↦ rfl) _
    have h1 := Finset.noncommProd_insert_of_notMem (t.image g) (g a) f hcomm_ins hga
    have h2 := Finset.noncommProd_insert_of_notMem t a (fun i ↦ f (g i))
      (fun i hi j hj hne ↦
        hcomm (Finset.mem_image_of_mem g hi) (Finset.mem_image_of_mem g hj)
          (fun heq ↦ hne (hinj hi hj heq))) ha
    calc
      (Finset.image g (insert a t)).noncommProd f hcomm
        = f (g a) * (t.image g).noncommProd f hcomm_t := by rw [hcongr, h1]
      _ = f (g a) * t.noncommProd (fun i ↦ f (g i)) _ := by
            rw [ih hcomm_t (hinj.mono (Finset.subset_insert a t))]
      _ = (insert a t).noncommProd (fun i ↦ f (g i)) _ := h2.symm

private theorem embed_singleQubitXLayer (ℒ : Finset V) (η : V → ℝ) :
    embed ℒ (singleQubitXLayer (fun v : ↥ℒ ↦ η v.1)) =
      ℒ.noncommProd (fun v ↦ singleXGate v (η v))
        (fun u _ v _ _ ↦ commute_singleXGate u v _ _) := by
  rw [singleQubitXLayer_eq]
  have hemp := embed_noncommProd ℒ (Finset.univ : Finset ↥ℒ)
    (fun u ↦ singleXGate u (η u.1)) (fun u _ v _ _ ↦ commute_singleXGate u v _ _)
  have himg : (Finset.univ : Finset ↥ℒ).image Subtype.val = ℒ := by
    ext v; simp
  have h1 := noncommProd_image_of_injOn (Finset.univ : Finset ↥ℒ)
    Subtype.val (fun v ↦ singleXGate v (η v))
    (fun u _ v _ _ ↦ commute_singleXGate u v _ _) Subtype.val_injective.injOn
  have h2 : ℒ.noncommProd (fun v ↦ singleXGate v (η v))
      (fun u _ v _ _ ↦ commute_singleXGate u v _ _) =
      ((Finset.univ : Finset ↥ℒ).image Subtype.val).noncommProd (fun v ↦ singleXGate v (η v))
        (fun u _ v _ _ ↦ commute_singleXGate u v _ _) :=
    Finset.noncommProd_congr himg.symm (fun _ _ ↦ rfl) _
  exact hemp.trans ((Finset.noncommProd_congr rfl (fun v _ ↦ embed_singleXGate ℒ v (η v.1)) _).trans
    (h1.symm.trans h2.symm))

private theorem embed_costUnitary (G : SimpleGraph V) (ℒ : Finset V) (γ : ℝ) :
    embed ℒ (costUnitary (G.induce (ℒ : Set V)) γ) =
      ((graphEdgeFinset G).filter fun e ↦ sym2Finset e ⊆ ℒ).noncommProd
        (fun e ↦ costEdgeGate e γ)
        (fun e₁ _ e₂ _ _ ↦ commute_costEdgeGate e₁ e₂ γ γ) := by
  rw [costUnitary_eq_noncommProd]
  have hemp := embed_noncommProd ℒ (graphEdgeFinset (G.induce (ℒ : Set V)))
    (fun e ↦ costEdgeGate e γ) (fun e₁ _ e₂ _ _ ↦ commute_costEdgeGate e₁ e₂ γ γ)
  have himg := image_induce_graphEdgeFinset G ℒ
  have h1 := noncommProd_image_of_injOn
    (graphEdgeFinset (G.induce (ℒ : Set V)))
    (Sym2.map Subtype.val) (fun e ↦ costEdgeGate e γ)
    (fun e₁ _ e₂ _ _ ↦ commute_costEdgeGate e₁ e₂ γ γ)
    (Sym2.map.injective Subtype.val_injective).injOn
  have h2 :
      ((graphEdgeFinset G).filter fun e ↦ sym2Finset e ⊆ ℒ).noncommProd
        (fun e ↦ costEdgeGate e γ) (fun e₁ _ e₂ _ _ ↦ commute_costEdgeGate e₁ e₂ γ γ) =
      ((graphEdgeFinset (G.induce (ℒ : Set V))).image (Sym2.map Subtype.val)).noncommProd
        (fun e ↦ costEdgeGate e γ) (fun e₁ _ e₂ _ _ ↦ commute_costEdgeGate e₁ e₂ γ γ) :=
    Finset.noncommProd_congr himg.symm (fun _ _ ↦ rfl) _
  exact hemp.trans ((Finset.noncommProd_congr rfl (fun e _ ↦ embed_costEdgeGate ℒ e γ) _).trans
    (h1.symm.trans h2.symm))

private theorem embed_xxMixerUnitary (G_M : SimpleGraph V) (ℒ : Finset V) (β : XXMixerParams V) :
    embed ℒ (xxMixerUnitary (G_M.induce (ℒ : Set V)) (restrictXXParams ℒ β)) =
      ℒ.noncommProd (fun v ↦ singleXGate v β.singleAngle)
        (fun u _ v _ _ ↦ commute_singleXGate u v _ _) *
      ((graphEdgeFinset G_M).filter fun e ↦ sym2Finset e ⊆ ℒ).noncommProd
        (fun e ↦ xxEdgeGate e (β.edgeAngle e))
        (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _) := by
  rw [xxMixerUnitary_eq_prod, map_mul, standardMixerUnitary_eq_singleQubitXLayer]
  congr 1
  · exact embed_singleQubitXLayer ℒ (fun _ ↦ β.singleAngle)
  · have hemp := embed_noncommProd ℒ (graphEdgeFinset (G_M.induce (ℒ : Set V)))
      (fun e ↦ xxEdgeGate e ((restrictXXParams ℒ β).edgeAngle e))
      (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _)
    have himg := image_induce_graphEdgeFinset G_M ℒ
    have h1 := noncommProd_image_of_injOn
      (graphEdgeFinset (G_M.induce (ℒ : Set V)))
      (Sym2.map Subtype.val) (fun e ↦ xxEdgeGate e (β.edgeAngle e))
      (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _)
      (Sym2.map.injective Subtype.val_injective).injOn
    have h2 :
        ((graphEdgeFinset G_M).filter fun e ↦ sym2Finset e ⊆ ℒ).noncommProd
          (fun e ↦ xxEdgeGate e (β.edgeAngle e))
          (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _) =
        ((graphEdgeFinset (G_M.induce (ℒ : Set V))).image (Sym2.map Subtype.val)).noncommProd
          (fun e ↦ xxEdgeGate e (β.edgeAngle e))
          (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _) :=
      Finset.noncommProd_congr himg.symm (fun _ _ ↦ rfl) _
    exact hemp.trans ((Finset.noncommProd_congr rfl
      (fun e _ ↦ embed_xxEdgeGate ℒ e (β.edgeAngle _)) _).trans (h1.symm.trans h2.symm))

private theorem embed_xyColorLayer {q : ℕ} (G_M : SimpleGraph V) (c : G_M.EdgeColoring (Fin q))
    (ℒ : Finset V) (k : Fin q) (θ : XYMixerParams V) :
    embed ℒ (xyColorLayer (G_M.induce (ℒ : Set V)) (restrictEdgeColoring ℒ c) k
      (restrictXYParams ℒ θ)) =
      ((colorClassEdges G_M c k).filter fun e ↦ sym2Finset e ⊆ ℒ).noncommProd
        (fun e ↦ xyEdgeGate e (θ.angleX e) (θ.angleY e))
        (fun _ h₁ _ h₂ _ ↦ commute_xyEdgeGate_of_mem_colorClass θ
          (Finset.filter_subset _ _ h₁) (Finset.filter_subset _ _ h₂)) := by
  rw [xyColorLayer_eq]
  have hemp := embed_noncommProd ℒ
    (colorClassEdges (G_M.induce (ℒ : Set V)) (restrictEdgeColoring ℒ c) k)
    (fun e ↦ xyEdgeGate e ((restrictXYParams ℒ θ).angleX e) ((restrictXYParams ℒ θ).angleY e))
    (fun _ h₁ _ h₂ _ ↦ commute_xyEdgeGate_of_mem_colorClass (restrictXYParams ℒ θ) h₁ h₂)
  have himg := image_induce_colorClassEdges G_M c ℒ k
  have hcomm_img :
      (((colorClassEdges (G_M.induce (ℒ : Set V)) (restrictEdgeColoring ℒ c) k).image
        (Sym2.map Subtype.val) : Finset (Sym2 V)) : Set (Sym2 V)).Pairwise
        (Function.onFun Commute fun e ↦ xyEdgeGate e (θ.angleX e) (θ.angleY e)) := by
    intro e₁ he₁ e₂ he₂ _
    rw [himg] at he₁ he₂
    exact commute_xyEdgeGate_of_mem_colorClass θ
      (Finset.filter_subset _ _ he₁) (Finset.filter_subset _ _ he₂)
  have h1 := noncommProd_image_of_injOn
    (colorClassEdges (G_M.induce (ℒ : Set V)) (restrictEdgeColoring ℒ c) k)
    (Sym2.map Subtype.val) (fun e ↦ xyEdgeGate e (θ.angleX e) (θ.angleY e))
    hcomm_img (Sym2.map.injective Subtype.val_injective).injOn
  have h2 :
      ((colorClassEdges G_M c k).filter fun e ↦ sym2Finset e ⊆ ℒ).noncommProd
        (fun e ↦ xyEdgeGate e (θ.angleX e) (θ.angleY e))
        (fun _ h₁ _ h₂ _ ↦ commute_xyEdgeGate_of_mem_colorClass θ
          (Finset.filter_subset _ _ h₁) (Finset.filter_subset _ _ h₂)) =
      ((colorClassEdges (G_M.induce (ℒ : Set V)) (restrictEdgeColoring ℒ c) k).image
        (Sym2.map Subtype.val)).noncommProd
        (fun e ↦ xyEdgeGate e (θ.angleX e) (θ.angleY e)) hcomm_img :=
    Finset.noncommProd_congr himg.symm (fun _ _ ↦ rfl) _
  exact hemp.trans ((Finset.noncommProd_congr rfl (fun e _ ↦ embed_xyEdgeGate ℒ e _ _) _).trans
    (h1.symm.trans h2.symm))

/-- Heisenberg-picture restricted-subcircuit identity for commuting-`XX` QAOA:
whenever `Φ^p(R) ⊆ ℒ`, conjugating `O` (supported on `R`) by the full circuit `U_p` equals
conjugating by the restricted circuit `U_{p, ℒ}` on `G.induce ℒ` and `G_M.induce ℒ`
(`main.tex:1162`). -/
theorem xxQAOA_conj_eq_restricted (G G_M : SimpleGraph V) (ℒ : Finset V) (p : ℕ)
    (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V) {R : Finset V} {O : QubitOp V}
    (hO : SupportedOn R O) (hRℒ : (growthMap G G_M)^[p] R ⊆ ℒ) :
    (xxQAOAUnitary G G_M p γ β)ᴴ * O * xxQAOAUnitary G G_M p γ β =
      (embed ℒ (xxQAOAUnitary (G.induce (ℒ : Set V)) (G_M.induce (ℒ : Set V)) p γ
        (fun l ↦ restrictXXParams ℒ (β l))))ᴴ * O *
      embed ℒ (xxQAOAUnitary (G.induce (ℒ : Set V)) (G_M.induce (ℒ : Set V)) p γ
        (fun l ↦ restrictXXParams ℒ (β l))) := by
  induction p generalizing R O with
  | zero =>
    simp
  | succ k ih =>
    have hR_sub_ℒ : R ⊆ ℒ :=
      (iterate_growthMap_mono_step G G_M R (Nat.zero_le (k + 1))).trans hRℒ
    have hPhi_sub_ℒ : growthMap G G_M R ⊆ ℒ :=
      (iterate_growthMap_mono_step G G_M R (Nat.succ_le_succ (Nat.zero_le k))).trans hRℒ
    have hNM_sub_ℒ : oneStepExpand G_M R ⊆ ℒ := by
      have hsub := subset_oneStepExpand G (oneStepExpand G_M R)
      rw [← growthMap_eq] at hsub
      exact hsub.trans hPhi_sub_ℒ
    -- Step 1: Restrict single-qubit X layer and XX edge layer to `ℒ`.
    have hsingle :
        (standardMixerUnitary (β (Fin.last k)).singleAngle)ᴴ * O *
          standardMixerUnitary (β (Fin.last k)).singleAngle =
        (ℒ.noncommProd (fun v ↦ singleXGate v (β (Fin.last k)).singleAngle)
          (fun u _ v _ _ ↦ commute_singleXGate u v _ _))ᴴ * O *
        ℒ.noncommProd (fun v ↦ singleXGate v (β (Fin.last k)).singleAngle)
          (fun u _ v _ _ ↦ commute_singleXGate u v _ _) := by
      rw [standardMixerUnitary_eq_noncommProd]
      refine conj_noncommProd_eq_subset Finset.univ ℒ (Finset.subset_univ ℒ)
        (fun v ↦ singleXGate v (β (Fin.last k)).singleAngle) (fun v ↦ {v}) _
        (fun v _ ↦ singleXGate_mem_unitaryGroup v _)
        (fun v _ ↦ supportedOn_singleXGate v _) hO ?_
      intro v hv
      have hv_not : v ∉ ℒ := (Finset.mem_sdiff.1 hv).2
      exact Finset.disjoint_singleton_right.2 fun hvR ↦ hv_not (hR_sub_ℒ hvR)
    have hmix_eq :
        (xxMixerUnitary G_M (β (Fin.last k)))ᴴ * O * xxMixerUnitary G_M (β (Fin.last k)) =
        (embed ℒ (xxMixerUnitary (G_M.induce (ℒ : Set V))
          (restrictXXParams ℒ (β (Fin.last k)))))ᴴ * O *
        embed ℒ (xxMixerUnitary (G_M.induce (ℒ : Set V))
          (restrictXXParams ℒ (β (Fin.last k)))) := by
      rw [xxMixerUnitary_eq_prod, embed_xxMixerUnitary, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul]
      have hO1_supp : SupportedOn R
          ((standardMixerUnitary (β (Fin.last k)).singleAngle)ᴴ * O *
            standardMixerUnitary (β (Fin.last k)).singleAngle) :=
        supportedOn_conj_standardMixerUnitary _ hO
      have hedges :
          ((graphEdgeFinset G_M).noncommProd (fun e ↦ xxEdgeGate e ((β (Fin.last k)).edgeAngle e))
            (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _))ᴴ *
            ((standardMixerUnitary (β (Fin.last k)).singleAngle)ᴴ * O *
              standardMixerUnitary (β (Fin.last k)).singleAngle) *
          (graphEdgeFinset G_M).noncommProd (fun e ↦ xxEdgeGate e ((β (Fin.last k)).edgeAngle e))
            (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _) =
          (((graphEdgeFinset G_M).filter fun e ↦ sym2Finset e ⊆ ℒ).noncommProd
            (fun e ↦ xxEdgeGate e ((β (Fin.last k)).edgeAngle e))
            (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _))ᴴ *
            ((standardMixerUnitary (β (Fin.last k)).singleAngle)ᴴ * O *
              standardMixerUnitary (β (Fin.last k)).singleAngle) *
          ((graphEdgeFinset G_M).filter fun e ↦ sym2Finset e ⊆ ℒ).noncommProd
            (fun e ↦ xxEdgeGate e ((β (Fin.last k)).edgeAngle e))
            (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _) := by
        refine conj_noncommProd_eq_subset (graphEdgeFinset G_M)
          ((graphEdgeFinset G_M).filter fun e ↦ sym2Finset e ⊆ ℒ)
          (Finset.filter_subset _ _)
          (fun e ↦ xxEdgeGate e ((β (Fin.last k)).edgeAngle e)) sym2Finset _
          (fun e _ ↦ xxEdgeGate_mem_unitaryGroup e _)
          (fun e _ ↦ supportedOn_xxEdgeGate e _) hO1_supp ?_
        intro e he
        have hmem := Finset.mem_sdiff.1 he
        by_contra hnd
        have hsub := sym2Finset_subset_oneStepExpand_of_not_disjoint
          (mem_graphEdgeFinset.1 hmem.1) hnd
        exact hmem.2 (Finset.mem_filter.2 ⟨hmem.1, hsub.trans hNM_sub_ℒ⟩)
      have hlhs :
          ((graphEdgeFinset G_M).noncommProd (fun e ↦ xxEdgeGate e ((β (Fin.last k)).edgeAngle e))
            (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _))ᴴ *
            (standardMixerUnitary (β (Fin.last k)).singleAngle)ᴴ * O *
            standardMixerUnitary (β (Fin.last k)).singleAngle *
          (graphEdgeFinset G_M).noncommProd (fun e ↦ xxEdgeGate e ((β (Fin.last k)).edgeAngle e))
            (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _) =
          (((graphEdgeFinset G_M).filter fun e ↦ sym2Finset e ⊆ ℒ).noncommProd
            (fun e ↦ xxEdgeGate e ((β (Fin.last k)).edgeAngle e))
            (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _))ᴴ *
            ((ℒ.noncommProd (fun v ↦ singleXGate v (β (Fin.last k)).singleAngle)
              (fun u _ v _ _ ↦ commute_singleXGate u v _ _))ᴴ * O *
              ℒ.noncommProd (fun v ↦ singleXGate v (β (Fin.last k)).singleAngle)
                (fun u _ v _ _ ↦ commute_singleXGate u v _ _)) *
          ((graphEdgeFinset G_M).filter fun e ↦ sym2Finset e ⊆ ℒ).noncommProd
            (fun e ↦ xxEdgeGate e ((β (Fin.last k)).edgeAngle e))
            (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _) := by
        calc
          _ = ((graphEdgeFinset G_M).noncommProd _ _)ᴴ *
                ((standardMixerUnitary (β (Fin.last k)).singleAngle)ᴴ * O *
                  standardMixerUnitary (β (Fin.last k)).singleAngle) *
                (graphEdgeFinset G_M).noncommProd _ _ := by simp only [Matrix.mul_assoc]
          _ = (((graphEdgeFinset G_M).filter fun e ↦ sym2Finset e ⊆ ℒ).noncommProd _ _)ᴴ *
                ((standardMixerUnitary (β (Fin.last k)).singleAngle)ᴴ * O *
                  standardMixerUnitary (β (Fin.last k)).singleAngle) *
                ((graphEdgeFinset G_M).filter fun e ↦ sym2Finset e ⊆ ℒ).noncommProd _ _ := hedges
          _ = _ := by rw [hsingle]
      simpa only [Matrix.mul_assoc] using hlhs
    -- Step 2: Restrict cost layer to `ℒ`.
    let O_mid := (xxMixerUnitary G_M (β (Fin.last k)))ᴴ * O * xxMixerUnitary G_M (β (Fin.last k))
    have hO_mid_supp : SupportedOn (oneStepExpand G_M R) O_mid :=
      supportedOn_conj_xxMixerUnitary G_M (β (Fin.last k)) hO
    have hcost_eq :
        (costUnitary G (γ (Fin.last k)))ᴴ * O_mid * costUnitary G (γ (Fin.last k)) =
        (embed ℒ (costUnitary (G.induce (ℒ : Set V)) (γ (Fin.last k))))ᴴ * O_mid *
          embed ℒ (costUnitary (G.induce (ℒ : Set V)) (γ (Fin.last k))) := by
      rw [costUnitary_eq_noncommProd, embed_costUnitary]
      refine conj_noncommProd_eq_subset (graphEdgeFinset G)
        ((graphEdgeFinset G).filter fun e ↦ sym2Finset e ⊆ ℒ)
        (Finset.filter_subset _ _)
        (fun e ↦ costEdgeGate e (γ (Fin.last k))) sym2Finset _
        (fun e _ ↦ costEdgeGate_mem_unitaryGroup e _)
        (fun e _ ↦ supportedOn_costEdgeGate e _) hO_mid_supp ?_
      intro e he
      have hmem := Finset.mem_sdiff.1 he
      by_contra hnd
      have hsub := sym2Finset_subset_oneStepExpand_of_not_disjoint
        (mem_graphEdgeFinset.1 hmem.1) hnd
      rw [← growthMap_eq] at hsub
      exact hmem.2 (Finset.mem_filter.2 ⟨hmem.1, hsub.trans hPhi_sub_ℒ⟩)
    -- Step 3: Apply IH to the remaining `k` layers on `O_next`.
    let O_next := (costUnitary G (γ (Fin.last k)))ᴴ * O_mid * costUnitary G (γ (Fin.last k))
    have hO_next_supp : SupportedOn (growthMap G G_M R) O_next := by
      rw [growthMap_eq]
      exact supportedOn_conj_costUnitary G (γ (Fin.last k)) hO_mid_supp
    have hRℒ' : (growthMap G G_M)^[k] (growthMap G G_M R) ⊆ ℒ := by
      rwa [← Function.iterate_succ_apply]
    have hih := ih (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc) hO_next_supp hRℒ'
    have hO_next_eq :
        O_next =
          (embed ℒ (xxMixerUnitary (G_M.induce (ℒ : Set V))
              (restrictXXParams ℒ (β (Fin.last k))) *
            costUnitary (G.induce (ℒ : Set V)) (γ (Fin.last k))))ᴴ * O *
          embed ℒ (xxMixerUnitary (G_M.induce (ℒ : Set V))
              (restrictXXParams ℒ (β (Fin.last k))) *
            costUnitary (G.induce (ℒ : Set V)) (γ (Fin.last k))) := by
      rw [map_mul, Matrix.conjTranspose_mul]
      calc
        O_next = (embed ℒ (costUnitary (G.induce (ℒ : Set V)) (γ (Fin.last k))))ᴴ * O_mid *
            embed ℒ (costUnitary (G.induce (ℒ : Set V)) (γ (Fin.last k))) := hcost_eq
        _ = (embed ℒ (costUnitary (G.induce (ℒ : Set V)) (γ (Fin.last k))))ᴴ *
              ((embed ℒ (xxMixerUnitary (G_M.induce (ℒ : Set V))
                (restrictXXParams ℒ (β (Fin.last k)))))ᴴ * O *
              embed ℒ (xxMixerUnitary (G_M.induce (ℒ : Set V))
                (restrictXXParams ℒ (β (Fin.last k))))) *
            embed ℒ (costUnitary (G.induce (ℒ : Set V)) (γ (Fin.last k))) := by
              dsimp [O_mid]; rw [hmix_eq]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [xxQAOAUnitary_succ, xxQAOAUnitary_succ, map_mul, map_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc
      (xxQAOAUnitary G G_M k (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc))ᴴ *
          ((costUnitary G (γ (Fin.last k)))ᴴ * (xxMixerUnitary G_M (β (Fin.last k)))ᴴ) * O *
          (xxMixerUnitary G_M (β (Fin.last k)) * costUnitary G (γ (Fin.last k)) *
            xxQAOAUnitary G G_M k (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc))
        = (xxQAOAUnitary G G_M k (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc))ᴴ * O_next *
            xxQAOAUnitary G G_M k (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc) := by
            simp only [O_next, O_mid, Matrix.mul_assoc]
      _ = (embed ℒ (xxQAOAUnitary (G.induce (ℒ : Set V)) (G_M.induce (ℒ : Set V)) k
            (fun i ↦ γ i.castSucc) (fun i ↦ restrictXXParams ℒ (β i.castSucc))))ᴴ * O_next *
          embed ℒ (xxQAOAUnitary (G.induce (ℒ : Set V)) (G_M.induce (ℒ : Set V)) k
            (fun i ↦ γ i.castSucc) (fun i ↦ restrictXXParams ℒ (β i.castSucc))) := hih
      _ = _ := by
            rw [hO_next_eq, map_mul, Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]

/-- **Corollary (Schrödinger-picture objective locality, commuting-`XX` mixer)**
(`main.tex:1153-1164`): for `ℒ = Φ^p({u, v})`, the full-circuit local expectation
`⟨s | U_p† C_{uv} U_p | s⟩` equals the expectation of `C_{uv}` in the restricted causal subcircuit
on `ℒ` initialized at `|s_ℒ⟩ = |+⟩^{⊗ ℒ}`. -/
theorem schrodinger_objective_locality_xx (G G_M : SimpleGraph V) (p : ℕ)
    (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V) (u v : V) :
    let ℒ : Finset V := (growthMap G G_M)^[p] {u, v}
    let hu : u ∈ ℒ := iterate_growthMap_mono_step G G_M {u, v} (Nat.zero_le p) (by simp)
    let hv : v ∈ ℒ := iterate_growthMap_mono_step G G_M {u, v} (Nat.zero_le p) (by simp)
    let U_loc := xxQAOAUnitary (G.induce (ℒ : Set V)) (G_M.induce (ℒ : Set V)) p γ
      (fun l ↦ restrictXXParams ℒ (β l))
    stateExpectation (uniformState V)
        ((xxQAOAUnitary G G_M p γ β)ᴴ * edgeCost u v * xxQAOAUnitary G G_M p γ β) =
      restrictedExpectation ℒ (restrictedUniformState ℒ)
        (U_locᴴ * edgeCost ⟨u, hu⟩ ⟨v, hv⟩ * U_loc) := by
  intro ℒ hu hv U_loc
  rw [xxQAOA_conj_eq_restricted G G_M ℒ p γ β (supportedOn_edgeCost u v) (Finset.Subset.refl ℒ)]
  rw [← embed_edgeCost ℒ ⟨u, hu⟩ ⟨v, hv⟩]
  have hstar : (embed ℒ U_loc)ᴴ = embed ℒ U_locᴴ := (map_star (embed ℒ) U_loc).symm
  rw [hstar, ← map_mul, ← map_mul, uniformState_eq_productState,
    restrictedUniformState_eq_restrictedProductState]
  exact stateExpectation_embed_productState ℒ (fun _ ↦ plusKet) (fun _ ↦ norm_plusKet) _

/-- Helper: restricting an ordered list of matching sublayers to `ℒ`. -/
private theorem conj_colorList_eq_restricted {q : ℕ} (G_M : SimpleGraph V)
    (c : G_M.EdgeColoring (Fin q)) (ℒ : Finset V) (θ : XYMixerParams V) (ks : List (Fin q))
    {R : Finset V} {O : QubitOp V} (hO : SupportedOn R O)
    (hRℒ : (oneStepExpand G_M)^[ks.length] R ⊆ ℒ) :
    (ks.map fun k ↦ xyColorLayer G_M c k θ).prodᴴ * O *
        (ks.map fun k ↦ xyColorLayer G_M c k θ).prod =
      (embed ℒ (ks.map fun k ↦ xyColorLayer (G_M.induce (ℒ : Set V))
        (restrictEdgeColoring ℒ c) k (restrictXYParams ℒ θ)).prod)ᴴ * O *
      embed ℒ (ks.map fun k ↦ xyColorLayer (G_M.induce (ℒ : Set V))
        (restrictEdgeColoring ℒ c) k (restrictXYParams ℒ θ)).prod := by
  induction ks generalizing R O with
  | nil =>
    simp
  | cons k rest ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Matrix.conjTranspose_mul]
    have hNM_sub_ℒ : oneStepExpand G_M R ⊆ ℒ := by
      have h1 : (oneStepExpand G_M)^[1] R ⊆ (oneStepExpand G_M)^[rest.length + 1] R := by
        rw [iterate_oneStepExpand_eq_graphNeighborhood, iterate_oneStepExpand_eq_graphNeighborhood]
        exact graphNeighborhood_mono_radius G_M (Nat.succ_le_succ (Nat.zero_le rest.length)) R
      exact (by simpa using h1 : oneStepExpand G_M R ⊆ _).trans hRℒ
    have hstep_eq :
        (xyColorLayer G_M c k θ)ᴴ * O * xyColorLayer G_M c k θ =
        (embed ℒ (xyColorLayer (G_M.induce (ℒ : Set V)) (restrictEdgeColoring ℒ c) k
          (restrictXYParams ℒ θ)))ᴴ * O *
        embed ℒ (xyColorLayer (G_M.induce (ℒ : Set V)) (restrictEdgeColoring ℒ c) k
          (restrictXYParams ℒ θ)) := by
      rw [embed_xyColorLayer, xyColorLayer_eq]
      refine conj_noncommProd_eq_subset (colorClassEdges G_M c k)
        ((colorClassEdges G_M c k).filter fun e ↦ sym2Finset e ⊆ ℒ)
        (Finset.filter_subset _ _)
        (fun e ↦ xyEdgeGate e (θ.angleX e) (θ.angleY e)) sym2Finset _
        (fun e _ ↦ xyEdgeGate_mem_unitaryGroup e _ _)
        (fun e _ ↦ supportedOn_xyEdgeGate e _ _) hO ?_
      intro e he
      have hmem := Finset.mem_sdiff.1 he
      by_contra hnd
      have hsub := sym2Finset_subset_oneStepExpand_of_not_disjoint
        (mem_colorClassEdges.1 hmem.1).1 hnd
      exact hmem.2 (Finset.mem_filter.2 ⟨hmem.1, hsub.trans hNM_sub_ℒ⟩)
    let O' := (xyColorLayer G_M c k θ)ᴴ * O * xyColorLayer G_M c k θ
    have hO'_supp : SupportedOn (oneStepExpand G_M R) O' :=
      supportedOn_conj_xyColorLayer G_M c k θ hO
    have hRℒ' : (oneStepExpand G_M)^[rest.length] (oneStepExpand G_M R) ⊆ ℒ := by
      rwa [← Function.iterate_succ_apply]
    have hih := ih hO'_supp hRℒ'
    calc
      (rest.map fun k ↦ xyColorLayer G_M c k θ).prodᴴ * (xyColorLayer G_M c k θ)ᴴ * O *
          (xyColorLayer G_M c k θ * (rest.map fun k ↦ xyColorLayer G_M c k θ).prod)
        = (rest.map fun k ↦ xyColorLayer G_M c k θ).prodᴴ * O' *
            (rest.map fun k ↦ xyColorLayer G_M c k θ).prod := by simp only [O', Matrix.mul_assoc]
      _ = (embed ℒ (rest.map fun k ↦ xyColorLayer (G_M.induce (ℒ : Set V))
              (restrictEdgeColoring ℒ c) k (restrictXYParams ℒ θ)).prod)ᴴ * O' *
            embed ℒ (rest.map fun k ↦ xyColorLayer (G_M.induce (ℒ : Set V))
              (restrictEdgeColoring ℒ c) k (restrictXYParams ℒ θ)).prod := hih
      _ = _ := by
            dsimp [O']
            rw [hstep_eq]
            simp only [Matrix.mul_assoc]

/-- Heisenberg-picture restricted-subcircuit identity for scheduled `XX+YY` QAOA:
whenever `Ψ_q^p(R) ⊆ ℒ`, conjugating `O` (supported on `R`) by the full circuit `U_p^{XY}` equals
conjugating by the restricted circuit `U_{p, ℒ}^{XY}` (`main.tex:1158, 1162`). -/
theorem xyQAOA_conj_eq_restricted {q : ℕ} (G G_M : SimpleGraph V) (c : G_M.EdgeColoring (Fin q))
    (ℒ : Finset V) (p : ℕ) (γ : Fin p → ℝ) (θ : Fin p → XYMixerParams V)
    {R : Finset V} {O : QubitOp V} (hO : SupportedOn R O)
    (hRℒ : (scheduledGrowthMap G G_M q)^[p] R ⊆ ℒ) :
    (xyQAOAUnitary G G_M c p γ θ)ᴴ * O * xyQAOAUnitary G G_M c p γ θ =
      (embed ℒ (xyQAOAUnitary (G.induce (ℒ : Set V)) (G_M.induce (ℒ : Set V))
        (restrictEdgeColoring ℒ c) p γ (fun l ↦ restrictXYParams ℒ (θ l))))ᴴ * O *
      embed ℒ (xyQAOAUnitary (G.induce (ℒ : Set V)) (G_M.induce (ℒ : Set V))
        (restrictEdgeColoring ℒ c) p γ (fun l ↦ restrictXYParams ℒ (θ l))) := by
  induction p generalizing R O with
  | zero =>
    simp
  | succ k ih =>
    have hPsi_sub_ℒ : scheduledGrowthMap G G_M q R ⊆ ℒ :=
      (iterate_scheduledGrowthMap_mono_step G G_M q R
        (Nat.succ_le_succ (Nat.zero_le k))).trans hRℒ
    have hNMq_sub_ℒ : (oneStepExpand G_M)^[q] R ⊆ ℒ := by
      have hsub := subset_oneStepExpand G ((oneStepExpand G_M)^[q] R)
      rw [← scheduledGrowthMap_eq] at hsub
      exact hsub.trans hPsi_sub_ℒ
    have hcolors_eq := conj_colorList_eq_restricted G_M c ℒ (θ (Fin.last k)) (List.finRange q)
      hO (by rwa [List.length_finRange])
    let O_c := ((List.finRange q).map fun j ↦ xyColorLayer G_M c j (θ (Fin.last k))).prodᴴ * O *
      ((List.finRange q).map fun j ↦ xyColorLayer G_M c j (θ (Fin.last k))).prod
    have hOc_supp : SupportedOn ((oneStepExpand G_M)^[q] R) O_c := by
      have h := supportedOn_conj_colorList G_M c (θ (Fin.last k)) (List.finRange q) hO
      rwa [List.length_finRange] at h
    have hsingle_eq :
        (singleQubitXLayer (θ (Fin.last k)).singleAngle)ᴴ * O_c *
          singleQubitXLayer (θ (Fin.last k)).singleAngle =
        (embed ℒ (singleQubitXLayer (restrictXYParams ℒ (θ (Fin.last k))).singleAngle))ᴴ * O_c *
          embed ℒ (singleQubitXLayer (restrictXYParams ℒ (θ (Fin.last k))).singleAngle) := by
      have hres : (restrictXYParams ℒ (θ (Fin.last k))).singleAngle =
          fun v : ↥ℒ ↦ (θ (Fin.last k)).singleAngle v.1 := rfl
      rw [hres, embed_singleQubitXLayer, singleQubitXLayer_eq]
      refine conj_noncommProd_eq_subset Finset.univ ℒ (Finset.subset_univ ℒ)
        (fun v ↦ singleXGate v ((θ (Fin.last k)).singleAngle v)) (fun v ↦ {v}) _
        (fun v _ ↦ singleXGate_mem_unitaryGroup v _)
        (fun v _ ↦ supportedOn_singleXGate v _) hOc_supp ?_
      intro v hv
      have hv_not : v ∉ ℒ := (Finset.mem_sdiff.1 hv).2
      exact Finset.disjoint_singleton_right.2 fun hvR ↦ hv_not (hNMq_sub_ℒ hvR)
    have hmix_eq :
        (xyMixerUnitary G_M c (θ (Fin.last k)))ᴴ * O * xyMixerUnitary G_M c (θ (Fin.last k)) =
        (embed ℒ (xyMixerUnitary (G_M.induce (ℒ : Set V)) (restrictEdgeColoring ℒ c)
          (restrictXYParams ℒ (θ (Fin.last k)))))ᴴ * O *
        embed ℒ (xyMixerUnitary (G_M.induce (ℒ : Set V)) (restrictEdgeColoring ℒ c)
          (restrictXYParams ℒ (θ (Fin.last k)))) := by
      rw [xyMixerUnitary_eq, xyMixerUnitary_eq, map_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul]
      calc
        (singleQubitXLayer (θ (Fin.last k)).singleAngle)ᴴ *
            ((List.finRange q).map fun j ↦ xyColorLayer G_M c j (θ (Fin.last k))).prodᴴ * O *
            (((List.finRange q).map fun j ↦ xyColorLayer G_M c j (θ (Fin.last k))).prod *
              singleQubitXLayer (θ (Fin.last k)).singleAngle)
          = (singleQubitXLayer (θ (Fin.last k)).singleAngle)ᴴ * O_c *
              singleQubitXLayer (θ (Fin.last k)).singleAngle := by simp only [O_c, Matrix.mul_assoc]
        _ = (embed ℒ (singleQubitXLayer (restrictXYParams ℒ (θ (Fin.last k))).singleAngle))ᴴ * O_c *
              embed ℒ (singleQubitXLayer (restrictXYParams ℒ (θ (Fin.last k))).singleAngle) :=
              hsingle_eq
        _ = _ := by
              dsimp [O_c]
              rw [hcolors_eq]
              simp only [Matrix.mul_assoc]
    let O_mid := (xyMixerUnitary G_M c (θ (Fin.last k)))ᴴ * O *
      xyMixerUnitary G_M c (θ (Fin.last k))
    have hO_mid_supp : SupportedOn ((oneStepExpand G_M)^[q] R) O_mid :=
      supportedOn_conj_xyMixerUnitary G_M c (θ (Fin.last k)) hO
    have hcost_eq :
        (costUnitary G (γ (Fin.last k)))ᴴ * O_mid * costUnitary G (γ (Fin.last k)) =
        (embed ℒ (costUnitary (G.induce (ℒ : Set V)) (γ (Fin.last k))))ᴴ * O_mid *
          embed ℒ (costUnitary (G.induce (ℒ : Set V)) (γ (Fin.last k))) := by
      rw [costUnitary_eq_noncommProd, embed_costUnitary]
      refine conj_noncommProd_eq_subset (graphEdgeFinset G)
        ((graphEdgeFinset G).filter fun e ↦ sym2Finset e ⊆ ℒ)
        (Finset.filter_subset _ _)
        (fun e ↦ costEdgeGate e (γ (Fin.last k))) sym2Finset _
        (fun e _ ↦ costEdgeGate_mem_unitaryGroup e _)
        (fun e _ ↦ supportedOn_costEdgeGate e _) hO_mid_supp ?_
      intro e he
      have hmem := Finset.mem_sdiff.1 he
      by_contra hnd
      have hsub := sym2Finset_subset_oneStepExpand_of_not_disjoint
        (mem_graphEdgeFinset.1 hmem.1) hnd
      rw [← scheduledGrowthMap_eq] at hsub
      exact hmem.2 (Finset.mem_filter.2 ⟨hmem.1, hsub.trans hPsi_sub_ℒ⟩)
    let O_next := (costUnitary G (γ (Fin.last k)))ᴴ * O_mid * costUnitary G (γ (Fin.last k))
    have hO_next_supp : SupportedOn (scheduledGrowthMap G G_M q R) O_next := by
      rw [scheduledGrowthMap_eq]
      exact supportedOn_conj_costUnitary G (γ (Fin.last k)) hO_mid_supp
    have hRℒ' : (scheduledGrowthMap G G_M q)^[k] (scheduledGrowthMap G G_M q R) ⊆ ℒ := by
      rwa [← Function.iterate_succ_apply]
    have hih := ih (fun i ↦ γ i.castSucc) (fun i ↦ θ i.castSucc) hO_next_supp hRℒ'
    have hO_next_eq :
        O_next =
          (embed ℒ (xyMixerUnitary (G_M.induce (ℒ : Set V)) (restrictEdgeColoring ℒ c)
              (restrictXYParams ℒ (θ (Fin.last k))) *
            costUnitary (G.induce (ℒ : Set V)) (γ (Fin.last k))))ᴴ * O *
          embed ℒ (xyMixerUnitary (G_M.induce (ℒ : Set V)) (restrictEdgeColoring ℒ c)
              (restrictXYParams ℒ (θ (Fin.last k))) *
            costUnitary (G.induce (ℒ : Set V)) (γ (Fin.last k))) := by
      rw [map_mul, Matrix.conjTranspose_mul]
      calc
        O_next = (embed ℒ (costUnitary (G.induce (ℒ : Set V)) (γ (Fin.last k))))ᴴ * O_mid *
            embed ℒ (costUnitary (G.induce (ℒ : Set V)) (γ (Fin.last k))) := hcost_eq
        _ = (embed ℒ (costUnitary (G.induce (ℒ : Set V)) (γ (Fin.last k))))ᴴ *
              ((embed ℒ (xyMixerUnitary (G_M.induce (ℒ : Set V)) (restrictEdgeColoring ℒ c)
                (restrictXYParams ℒ (θ (Fin.last k)))))ᴴ * O *
              embed ℒ (xyMixerUnitary (G_M.induce (ℒ : Set V)) (restrictEdgeColoring ℒ c)
                (restrictXYParams ℒ (θ (Fin.last k))))) *
            embed ℒ (costUnitary (G.induce (ℒ : Set V)) (γ (Fin.last k))) := by
              dsimp [O_mid]; rw [hmix_eq]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [xyQAOAUnitary_succ, xyQAOAUnitary_succ, map_mul, map_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc
      (xyQAOAUnitary G G_M c k (fun i ↦ γ i.castSucc) (fun i ↦ θ i.castSucc))ᴴ *
          ((costUnitary G (γ (Fin.last k)))ᴴ * (xyMixerUnitary G_M c (θ (Fin.last k)))ᴴ) * O *
          (xyMixerUnitary G_M c (θ (Fin.last k)) * costUnitary G (γ (Fin.last k)) *
            xyQAOAUnitary G G_M c k (fun i ↦ γ i.castSucc) (fun i ↦ θ i.castSucc))
        = (xyQAOAUnitary G G_M c k (fun i ↦ γ i.castSucc) (fun i ↦ θ i.castSucc))ᴴ * O_next *
            xyQAOAUnitary G G_M c k (fun i ↦ γ i.castSucc) (fun i ↦ θ i.castSucc) := by
            simp only [O_next, O_mid, Matrix.mul_assoc]
      _ = (embed ℒ (xyQAOAUnitary (G.induce (ℒ : Set V)) (G_M.induce (ℒ : Set V))
            (restrictEdgeColoring ℒ c) k
            (fun i ↦ γ i.castSucc) (fun i ↦ restrictXYParams ℒ (θ i.castSucc))))ᴴ * O_next *
          embed ℒ (xyQAOAUnitary (G.induce (ℒ : Set V)) (G_M.induce (ℒ : Set V))
            (restrictEdgeColoring ℒ c) k
            (fun i ↦ γ i.castSucc) (fun i ↦ restrictXYParams ℒ (θ i.castSucc))) := hih
      _ = _ := by
            rw [hO_next_eq, map_mul, Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]

/-- **Corollary (Schrödinger-picture objective locality, scheduled `XX+YY` mixer)**
(`main.tex:1158-1164`): for `ℒ = Ψ_q^p({u, v})`, the full-circuit local expectation
`⟨s | (U_p^{XY})† C_{uv} U_p^{XY} | s⟩` equals the expectation of `C_{uv}` in the restricted
causal subcircuit on `ℒ` initialized at `|s_ℒ⟩ = |+⟩^{⊗ ℒ}`. -/
theorem schrodinger_objective_locality_xy {q : ℕ} (G G_M : SimpleGraph V)
    (c : G_M.EdgeColoring (Fin q)) (p : ℕ) (γ : Fin p → ℝ) (θ : Fin p → XYMixerParams V)
    (u v : V) :
    let ℒ : Finset V := (scheduledGrowthMap G G_M q)^[p] {u, v}
    let hu : u ∈ ℒ :=
      iterate_scheduledGrowthMap_mono_step G G_M q {u, v} (Nat.zero_le p) (by simp)
    let hv : v ∈ ℒ :=
      iterate_scheduledGrowthMap_mono_step G G_M q {u, v} (Nat.zero_le p) (by simp)
    let U_loc := xyQAOAUnitary (G.induce (ℒ : Set V)) (G_M.induce (ℒ : Set V))
      (restrictEdgeColoring ℒ c) p γ (fun l ↦ restrictXYParams ℒ (θ l))
    stateExpectation (uniformState V)
        ((xyQAOAUnitary G G_M c p γ θ)ᴴ * edgeCost u v * xyQAOAUnitary G G_M c p γ θ) =
      restrictedExpectation ℒ (restrictedUniformState ℒ)
        (U_locᴴ * edgeCost ⟨u, hu⟩ ⟨v, hv⟩ * U_loc) := by
  intro ℒ hu hv U_loc
  rw [xyQAOA_conj_eq_restricted G G_M c ℒ p γ θ (supportedOn_edgeCost u v) (Finset.Subset.refl ℒ)]
  rw [← embed_edgeCost ℒ ⟨u, hu⟩ ⟨v, hv⟩]
  have hstar : (embed ℒ U_loc)ᴴ = embed ℒ U_locᴴ := (map_star (embed ℒ) U_loc).symm
  rw [hstar, ← map_mul, ← map_mul, uniformState_eq_productState,
    restrictedUniformState_eq_restrictedProductState]
  exact stateExpectation_embed_productState ℒ (fun _ ↦ plusKet) (fun _ ↦ norm_plusKet) _

end SchrodingerObjectiveLocality

end Papers.arxiv_2606_14447
