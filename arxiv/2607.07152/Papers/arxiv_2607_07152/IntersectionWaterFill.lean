module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Xie, Lei Wei, Nikola Bešinović, and
   Meng Wang, "Link-Based Multimodal Traffic Dynamics Model in Continuous-Time Framework",
   arXiv:2607.07152 (v1), https://arxiv.org/abs/2607.07152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   Papers/arxiv_2607_07152/README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_07152.IntersectionModel

/-!
# Signalized Intersection Road Water-Filling Solver, Tram Priority, and IHF Proofs

Simultaneous and two-stage tram-priority Tampère–Jabari iterative water-filling solvers,
holding-free optimality, demand and supply invariance theorems, and cumulative flow integrals for
`arXiv:2607.07152v1` (Section 3.2, Algorithm 1, and Appendix B), formalized under standard Lean
axioms.

All public declarations in this module live in `namespace Papers.arxiv_2607_07152`.

## Main declarations

* `activeTurnSum`, `stepLinkCap`, `stepMinLevel`, `waterFillAux`, `waterFill`, `waterFillFlow`:
  simultaneous Tampère–Jabari water-filling solver, with `waterFill_eq_linkDemandCap_of_sum_le`,
  `waterFill_eq_const_of_stepLinkCap_eq`, and `waterFill_eq_of_two_rounds`.
* `waterFill_nonneg`, `waterFill_le_demandCap`, `waterFill_le_qSend`, `waterFillFlow_le_sat`,
  `waterFill_supply_feasible`, `waterFill_holding_free`, `waterFill_demand_invariant`,
  `waterFill_supply_invariant`.
* `restrictIncoming`, `residualIntersection`, `priorityWaterFill`, `priorityWaterFillFlow`,
  `incomingToOutgoing`, `tramPriorityWaterFill`, `tramPriorityWaterFillFlow`: two-stage priority
  and tram-priority water-filling solvers, together with `priorityWaterFill_supply_feasible`,
  `priorityWaterFill_holding_free`, `priorityWaterFill_demand_invariant`,
  `priorityWaterFill_supply_invariant`, and their `tramPriorityWaterFill` corollaries.
* `cumulativeRoadOutflow`, `cumulativeRoadInflow`, `cumulativeRoad_conservation`,
  `cumulativeRoadOutflow_eq_integral_waterFill`, `cumulativeRoadInflow_le_integral_qRecv`,
  `tramPriorityCumulativeOutflow`, `tramPriorityCumulativeInflow`,
  `tramPriorityCumulative_conservation`.

## Source correspondence

*  (Alg. 1, Steps 1–8): `waterFill`, `waterFillFlow`,
  `restrictIncoming`, `residualIntersection`, `priorityWaterFill`, `incomingToOutgoing`,
  `tramPriorityWaterFill`, `cumulativeRoadOutflow`, `cumulativeRoadInflow`,
  `cumulativeRoad_conservation`, `tramPriorityCumulativeOutflow`, `tramPriorityCumulativeInflow`,
  `tramPriorityCumulative_conservation`.
*  (App. B): `waterFill_holding_free`, `waterFill_demand_invariant`,
  `waterFill_supply_invariant`, `priorityWaterFill_holding_free`,
  `priorityWaterFill_demand_invariant`, `priorityWaterFill_supply_invariant`.

## Formalization Notes

Algorithm 1's literal Step 3 capacity division, single-`j*` freezing (`argmin a_j`), and gated
`O^{[t]}` threshold branch (`a_{j*} ≥ 1`) are repaired by simultaneous `waterFill` and
unconditional two-stage `tramPriorityWaterFill`; non-degenerate counterexamples to literal
Algorithms 1–2 and Appendix B Eq. (29) live in `IntersectionSpillback.lean`.
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2607_07152

/-! ### Repaired Tampère–Jabari iterative water-filling solver -/

section WaterFill

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Active turning-fraction sum $\sum_{i \in A} e_{ij}^{[r]}$ toward outgoing link `j`. -/
noncomputable def activeTurnSum (N : RoadIntersection ι κ) (A : Finset ι) (j : κ) : ℝ :=
  ∑ i ∈ A, N.turn i j

lemma activeTurnSum_def (N : RoadIntersection ι κ) (A : Finset ι) (j : κ) :
    activeTurnSum N A j = ∑ i ∈ A, N.turn i j := rfl
private lemma activeTurnSum_nonneg (N : RoadIntersection ι κ) (A : Finset ι) (j : κ) :
    0 ≤ activeTurnSum N A j := Finset.sum_nonneg fun i _ ↦ N.turn_nonneg i j
private lemma turn_le_activeTurnSum {N : RoadIntersection ι κ} {A : Finset ι} {i : ι}
    (hi : i ∈ A) (j : κ) : N.turn i j ≤ activeTurnSum N A j :=
  Finset.single_le_sum (fun i' _ ↦ N.turn_nonneg i' j) hi
private lemma activeTurnSum_pos_of_turn_pos {N : RoadIntersection ι κ} {A : Finset ι} {i : ι}
    (hi : i ∈ A) {j : κ} (hpos : 0 < N.turn i j) : 0 < activeTurnSum N A j :=
  hpos.trans_le (turn_le_activeTurnSum hi j)

private noncomputable def stepCapSet (N : RoadIntersection ι κ) (d : ι → ℝ) (A : Finset ι)
    (r : κ → ℝ) (i : ι) : Set ℝ :=
  insert (d i) ((fun j ↦ r j / activeTurnSum N A j) '' {j : κ | 0 < N.turn i j})

/-- Per-link candidate outflow cap in one Tampère–Jabari step: the infimum `sInf` of `d i` and
$r_j / \sum_{i' \in A} e_{i'j}^{[r]}$ over `j` with `0 < N.turn i j`. -/
noncomputable def stepLinkCap (N : RoadIntersection ι κ) (d : ι → ℝ) (A : Finset ι)
    (r : κ → ℝ) (i : ι) : ℝ :=
  sInf (insert (d i) ((fun j ↦ r j / activeTurnSum N A j) '' {j : κ | 0 < N.turn i j}))

lemma stepLinkCap_def (N : RoadIntersection ι κ) (d : ι → ℝ) (A : Finset ι) (r : κ → ℝ) (i : ι) :
    stepLinkCap N d A r i =
      sInf (insert (d i) ((fun j ↦ r j / activeTurnSum N A j) '' {j : κ | 0 < N.turn i j})) := rfl
private lemma stepCapSet_nonempty (N : RoadIntersection ι κ) (d : ι → ℝ) (A : Finset ι)
    (r : κ → ℝ) (i : ι) : (stepCapSet N d A r i).Nonempty := Set.insert_nonempty _ _
private lemma stepCapSet_finite (N : RoadIntersection ι κ) (d : ι → ℝ) (A : Finset ι)
    (r : κ → ℝ) (i : ι) : (stepCapSet N d A r i).Finite :=
  ((Set.toFinite {j : κ | 0 < N.turn i j}).image _).insert (d i)
private lemma stepCapSet_bddBelow (N : RoadIntersection ι κ) {d : ι → ℝ} (hd : ∀ i', 0 ≤ d i')
    (A : Finset ι) {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) {i : ι} (hi : i ∈ A) :
    BddBelow (stepCapSet N d A r i) :=
  ⟨0, fun _ hx ↦ hx.elim (fun h ↦ h ▸ hd i)
    fun ⟨j, hj, h⟩ ↦ h ▸ div_nonneg (hr j) (activeTurnSum_pos_of_turn_pos hi hj).le⟩
private lemma stepLinkCap_mem (N : RoadIntersection ι κ) {d : ι → ℝ} (hd : ∀ i', 0 ≤ d i')
    (A : Finset ι) {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) {i : ι} (hi : i ∈ A) :
    stepLinkCap N d A r i ∈ stepCapSet N d A r i := by
  obtain ⟨x, hxmem, hxmin⟩ := Set.exists_min_image (stepCapSet N d A r i) id
    (stepCapSet_finite N d A r i) (stepCapSet_nonempty N d A r i)
  have heq : stepLinkCap N d A r i = x := le_antisymm
    (csInf_le (stepCapSet_bddBelow N hd A hr hi) hxmem)
    (le_csInf (stepCapSet_nonempty N d A r i) fun y hy ↦ hxmin y hy)
  exact heq ▸ hxmem
private lemma stepLinkCap_nonneg (N : RoadIntersection ι κ) {d : ι → ℝ} (hd : ∀ i', 0 ≤ d i')
    (A : Finset ι) {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) {i : ι} (hi : i ∈ A) :
    0 ≤ stepLinkCap N d A r i :=
  le_csInf (stepCapSet_nonempty N d A r i) fun _ hx ↦ hx.elim (fun h ↦ h ▸ hd i)
    fun ⟨j, hj, h⟩ ↦ h ▸ div_nonneg (hr j) (activeTurnSum_pos_of_turn_pos hi hj).le
private lemma stepLinkCap_le_d (N : RoadIntersection ι κ) {d : ι → ℝ} (hd : ∀ i', 0 ≤ d i')
    (A : Finset ι) {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) {i : ι} (hi : i ∈ A) :
    stepLinkCap N d A r i ≤ d i := csInf_le (stepCapSet_bddBelow N hd A hr hi) (Set.mem_insert _ _)
private lemma stepLinkCap_le_div (N : RoadIntersection ι κ) {d : ι → ℝ} (hd : ∀ i', 0 ≤ d i')
    (A : Finset ι) {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) {i : ι} (hi : i ∈ A) {j : κ}
    (hj : 0 < N.turn i j) : stepLinkCap N d A r i ≤ r j / activeTurnSum N A j :=
  csInf_le (stepCapSet_bddBelow N hd A hr hi) (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩)
private lemma exists_tight_turn_of_stepLinkCap_lt_d {N : RoadIntersection ι κ} {d : ι → ℝ}
    (hd : ∀ i', 0 ≤ d i') {A : Finset ι} {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) {i : ι} (hi : i ∈ A)
    (hlt : stepLinkCap N d A r i < d i) :
    ∃ j : κ, 0 < N.turn i j ∧ stepLinkCap N d A r i = r j / activeTurnSum N A j := by
  rcases stepLinkCap_mem N hd A hr hi with heq | ⟨j, hj, hjeq⟩
  · exact (hlt.ne heq).elim
  · exact ⟨j, hj, hjeq.symm⟩

/-- Minimum water-filling level across active incoming links `A`: `0` if empty, else
`sInf (stepLinkCap N d A r '' (A : Set ι))`. -/
noncomputable def stepMinLevel (N : RoadIntersection ι κ) (d : ι → ℝ) (A : Finset ι)
    (r : κ → ℝ) : ℝ :=
  if A.Nonempty then sInf (stepLinkCap N d A r '' (A : Set ι)) else 0

lemma stepMinLevel_def (N : RoadIntersection ι κ) (d : ι → ℝ) (A : Finset ι) (r : κ → ℝ) :
    stepMinLevel N d A r =
      if A.Nonempty then sInf (stepLinkCap N d A r '' (A : Set ι)) else 0 := rfl
private lemma stepMinLevel_of_nonempty (N : RoadIntersection ι κ) (d : ι → ℝ) {A : Finset ι}
    (hA : A.Nonempty) (r : κ → ℝ) :
    stepMinLevel N d A r = sInf (stepLinkCap N d A r '' (A : Set ι)) := by
  rw [stepMinLevel_def]; split_ifs; exact rfl
private lemma stepMinLevelSet_bddBelow (N : RoadIntersection ι κ) {d : ι → ℝ}
    (hd : ∀ i', 0 ≤ d i') (A : Finset ι) {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) :
    BddBelow (stepLinkCap N d A r '' (A : Set ι)) :=
  ⟨0, fun _ ⟨_, hiA, h⟩ ↦ h ▸ stepLinkCap_nonneg N hd A hr hiA⟩
private lemma stepMinLevel_le_stepLinkCap (N : RoadIntersection ι κ) {d : ι → ℝ}
    (hd : ∀ i', 0 ≤ d i') {A : Finset ι} {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) {i : ι} (hi : i ∈ A) :
    stepMinLevel N d A r ≤ stepLinkCap N d A r i := by
  rw [stepMinLevel_of_nonempty N d ⟨i, hi⟩ r]
  exact csInf_le (stepMinLevelSet_bddBelow N hd A hr) ⟨i, hi, rfl⟩
private lemma stepMinLevel_nonneg (N : RoadIntersection ι κ) {d : ι → ℝ}
    (hd : ∀ i', 0 ≤ d i') (A : Finset ι) {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) :
    0 ≤ stepMinLevel N d A r := by
  rw [stepMinLevel_def]; split_ifs with hA
  · exact le_csInf (hA.to_set.image _) fun _ ⟨_, hiA, h⟩ ↦ h ▸ stepLinkCap_nonneg N hd A hr hiA
  · exact le_rfl
private lemma exists_mem_stepLinkCap_eq_stepMinLevel (N : RoadIntersection ι κ) {d : ι → ℝ}
    (hd : ∀ i', 0 ≤ d i') {A : Finset ι} (hA : A.Nonempty) {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) :
    ∃ i ∈ A, stepLinkCap N d A r i = stepMinLevel N d A r := by
  have hne : (stepLinkCap N d A r '' (A : Set ι)).Nonempty := hA.to_set.image _
  obtain ⟨_, ⟨i, hiA, rfl⟩, hxmin⟩ := Set.exists_min_image _ id (A.finite_toSet.image _) hne
  exact ⟨i, hiA, le_antisymm (by rw [stepMinLevel_of_nonempty N d hA r]; exact le_csInf hne hxmin)
    (stepMinLevel_le_stepLinkCap N hd hr hiA)⟩

/-- Auxiliary iterative Tampère–Jabari water-filling loop with fuel `k`: freezes
`M := {i ∈ A | stepLinkCap N d A r i ≤ stepMinLevel N d A r}` at `stepMinLevel`, subtracts their
inflows from `r`, and recurses on `A \ M`. -/
noncomputable def waterFillAux (N : RoadIntersection ι κ) (d : ι → ℝ) :
    ℕ → Finset ι → (κ → ℝ) → (ι → ℝ) → (ι → ℝ)
  | 0, _, _, qAcc => qAcc
  | k + 1, A, r, qAcc => by
    classical
    exact if A.Nonempty then
      let c := stepMinLevel N d A r
      let M := A.filter fun i ↦ stepLinkCap N d A r i ≤ c
      waterFillAux N d k (A \ M) (fun j ↦ r j - ∑ i ∈ M, N.turn i j * c)
        (fun i ↦ if i ∈ M then c else qAcc i)
    else qAcc

lemma waterFillAux_zero (N : RoadIntersection ι κ) (d : ι → ℝ) (A : Finset ι) (r : κ → ℝ)
    (qAcc : ι → ℝ) : waterFillAux N d 0 A r qAcc = qAcc := rfl
private lemma waterFillAux_succ [DecidableEq ι]
    (N : RoadIntersection ι κ) (d : ι → ℝ) (k : ℕ) (A : Finset ι) (r : κ → ℝ) (qAcc : ι → ℝ) :
    waterFillAux N d (k + 1) A r qAcc =
      if A.Nonempty then
        let c := stepMinLevel N d A r
        let M := A.filter fun i ↦ stepLinkCap N d A r i ≤ c
        waterFillAux N d k (A \ M) (fun j ↦ r j - ∑ i ∈ M, N.turn i j * c)
          (fun i ↦ if i ∈ M then c else qAcc i)
      else qAcc := by simp only [waterFillAux]; convert rfl

/-- Repaired Tampère–Jabari iterative water-filling allocation for road intersection `N`, returning
the total outflow rate $q_i^{[r]}$ of each incoming link `i`. -/
noncomputable def waterFill (N : RoadIntersection ι κ) : ι → ℝ :=
  waterFillAux N (linkDemandCap N) (Fintype.card ι) Finset.univ N.qRecv 0

lemma waterFill_def (N : RoadIntersection ι κ) :
    waterFill N = waterFillAux N (linkDemandCap N) (Fintype.card ι) Finset.univ N.qRecv 0 := rfl

/-- Movement-level road-traffic flow rate $q_{ij}^{[r]} = e_{ij}^{[r]} q_i^{[r]}$ under `waterFill`.
-/
noncomputable def waterFillFlow (N : RoadIntersection ι κ) (i : ι) (j : κ) : ℝ :=
  N.turn i j * waterFill N i

lemma waterFillFlow_def (N : RoadIntersection ι κ) (i : ι) (j : κ) :
    waterFillFlow N i j = N.turn i j * waterFill N i := rfl
@[simp, grind =] theorem waterFillFlow_apply (N : RoadIntersection ι κ) (i : ι) (j : κ) :
    waterFillFlow N i j = N.turn i j * waterFill N i := rfl

private lemma waterFillAux_eq_qAcc_of_notMem (N : RoadIntersection ι κ) (d : ι → ℝ) :
    ∀ (k : ℕ) (A : Finset ι) (r : κ → ℝ) (qAcc : ι → ℝ) {i : ι},
      i ∉ A → waterFillAux N d k A r qAcc i = qAcc i
  | 0, _, _, _, _, _ => rfl
  | k + 1, A, r, qAcc, i, hi => by
    classical
    rw [waterFillAux_succ]; split_ifs with hA
    · dsimp only
      set c := stepMinLevel N d A r
      set M := A.filter fun i' ↦ stepLinkCap N d A r i' ≤ c
      have hiM : i ∉ M := fun h ↦ hi (Finset.mem_of_mem_filter i h)
      rw [waterFillAux_eq_qAcc_of_notMem N d k (A \ M) _ _ fun h ↦ hi (Finset.sdiff_subset h)]
      simp [hiM]
    · rfl

private lemma minSet_nonempty {N : RoadIntersection ι κ} {d : ι → ℝ} (hd : ∀ i', 0 ≤ d i')
    {A : Finset ι} (hA : A.Nonempty) {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) :
    (A.filter fun i ↦ stepLinkCap N d A r i ≤ stepMinLevel N d A r).Nonempty := by
  obtain ⟨i, hiA, heq⟩ := exists_mem_stepLinkCap_eq_stepMinLevel N hd hA hr
  exact ⟨i, Finset.mem_filter.mpr ⟨hiA, heq.le⟩⟩

private lemma sum_turn_mul_stepMinLevel_le_r (N : RoadIntersection ι κ) {d : ι → ℝ}
    (hd : ∀ i', 0 ≤ d i') (A : Finset ι) {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j)
    (M : Finset ι) (hMA : M ⊆ A) (j : κ) :
    ∑ i ∈ M, N.turn i j * stepMinLevel N d A r ≤ r j := by
  have hc_nn : 0 ≤ stepMinLevel N d A r := stepMinLevel_nonneg N hd A hr
  rcases (activeTurnSum_nonneg N A j).eq_or_lt with hsum0 | hsum_pos
  · have hall0 : ∀ i ∈ M, N.turn i j = 0 := fun i hiM ↦
      le_antisymm ((turn_le_activeTurnSum (hMA hiM) j).trans hsum0.symm.le) (N.turn_nonneg i j)
    exact (Finset.sum_eq_zero fun i hiM ↦ by simp [hall0 i hiM]).trans_le (hr j)
  · obtain ⟨i₁, hi₁A, hi₁turn⟩ : ∃ i₁ ∈ A, 0 < N.turn i₁ j := by
      by_contra hnone; push Not at hnone
      exact hsum_pos.not_ge (Finset.sum_nonpos fun i hiA ↦ hnone i hiA)
    have hc_le : stepMinLevel N d A r ≤ r j / activeTurnSum N A j :=
      (stepMinLevel_le_stepLinkCap N hd hr hi₁A).trans (stepLinkCap_le_div N hd A hr hi₁A hi₁turn)
    calc ∑ i ∈ M, N.turn i j * stepMinLevel N d A r
        = (∑ i ∈ M, N.turn i j) * stepMinLevel N d A r := (Finset.sum_mul _ _ _).symm
      _ ≤ activeTurnSum N A j * stepMinLevel N d A r := mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg hMA fun i _ _ ↦ N.turn_nonneg i j) hc_nn
      _ ≤ activeTurnSum N A j * (r j / activeTurnSum N A j) :=
            mul_le_mul_of_nonneg_left hc_le hsum_pos.le
      _ = r j := mul_div_cancel₀ (r j) hsum_pos.ne'

private lemma minSet_exhausts_tight_supply {N : RoadIntersection ι κ} {d : ι → ℝ}
    (hd : ∀ i', 0 ≤ d i') {A : Finset ι} {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j)
    {i₀ : ι} (hi₀ : i₀ ∈ A) {j : κ} (hjturn : 0 < N.turn i₀ j)
    (hjc : stepMinLevel N d A r = r j / activeTurnSum N A j) :
    let M := A.filter fun i ↦ stepLinkCap N d A r i ≤ stepMinLevel N d A r
    ∑ i ∈ M, N.turn i j * stepMinLevel N d A r = r j := by
  intro M
  have hsum_pos : 0 < activeTurnSum N A j := activeTurnSum_pos_of_turn_pos hi₀ hjturn
  have hsumM : ∑ i ∈ M, N.turn i j = activeTurnSum N A j := by
    refine Finset.sum_subset (Finset.filter_subset _ A) fun i hiA hiM ↦ ?_
    rcases (N.turn_nonneg i j).eq_or_lt with ht0 | htpos
    · exact ht0.symm
    · exact (hiM (Finset.mem_filter.mpr ⟨hiA, hjc ▸ stepLinkCap_le_div N hd A hr hiA htpos⟩)).elim
  calc ∑ i ∈ M, N.turn i j * stepMinLevel N d A r
      = (∑ i ∈ M, N.turn i j) * stepMinLevel N d A r := (Finset.sum_mul _ _ _).symm
    _ = activeTurnSum N A j * (r j / activeTurnSum N A j) := by rw [hsumM, hjc]
    _ = r j := mul_div_cancel₀ (r j) hsum_pos.ne'

private lemma waterFillAux_succ_of_nonempty [DecidableEq ι] (N : RoadIntersection ι κ)
    (d : ι → ℝ) (k : ℕ) {A : Finset ι} (hA : A.Nonempty) (r : κ → ℝ) (qAcc : ι → ℝ) :
    waterFillAux N d (k + 1) A r qAcc =
      let c := stepMinLevel N d A r
      let M := A.filter fun i ↦ stepLinkCap N d A r i ≤ c
      waterFillAux N d k (A \ M) (fun j ↦ r j - ∑ i ∈ M, N.turn i j * c)
        (fun i ↦ if i ∈ M then c else qAcc i) := by rw [waterFillAux_succ]; split_ifs; exact rfl

private lemma waterFillAux_succ_of_not_nonempty (N : RoadIntersection ι κ) (d : ι → ℝ) (k : ℕ)
    {A : Finset ι} (hA : ¬ A.Nonempty) (r : κ → ℝ) (qAcc : ι → ℝ) :
    waterFillAux N d (k + 1) A r qAcc = qAcc := by
  classical
  rw [waterFillAux_succ]; split_ifs; exact rfl

private lemma waterFillAux_step_sum_split [DecidableEq ι] (N : RoadIntersection ι κ) (d : ι → ℝ)
    (k : ℕ) {A : Finset ι} (hA : A.Nonempty) (r : κ → ℝ) (qAcc : ι → ℝ) (j : κ) :
    let c := stepMinLevel N d A r
    let M := A.filter fun i ↦ stepLinkCap N d A r i ≤ c
    let qAcc' := fun i ↦ if i ∈ M then c else qAcc i
    let r' := fun j' ↦ r j' - ∑ i ∈ M, N.turn i j' * c
    ∑ i ∈ A, N.turn i j * waterFillAux N d (k + 1) A r qAcc i = (∑ i ∈ M, N.turn i j * c) +
      ∑ i ∈ A \ M, N.turn i j * waterFillAux N d k (A \ M) r' qAcc' i := by
  intro c M qAcc' r'; have hMA : M ⊆ A := Finset.filter_subset _ A
  rw [waterFillAux_succ_of_nonempty N d k hA r qAcc, ← Finset.sum_sdiff hMA, add_comm]
  congr 1; refine Finset.sum_congr rfl fun i hiM ↦ ?_
  rw [waterFillAux_eq_qAcc_of_notMem N d k (A \ M) r' qAcc' fun h ↦ (Finset.mem_sdiff.mp h).2 hiM]
  simp [qAcc', hiM]

private lemma waterFillAux_step_invariants [DecidableEq ι] (N : RoadIntersection ι κ) {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) (k : ℕ) {A : Finset ι} (hcard : A.card ≤ k + 1) (hA : A.Nonempty)
    {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) {qAcc : ι → ℝ} (hAcc : ∀ i ∉ A, 0 ≤ qAcc i ∧ qAcc i ≤ d i)
    (hTight : ∀ i ∉ A, qAcc i < d i → ∃ j, 0 < N.turn i j ∧ r j = 0) :
    let c := stepMinLevel N d A r
    let M := A.filter fun i ↦ stepLinkCap N d A r i ≤ c
    let qAcc' := fun i ↦ if i ∈ M then c else qAcc i
    let r' := fun j ↦ r j - ∑ i ∈ M, N.turn i j * c
    (A \ M).card ≤ k ∧ (∀ j, 0 ≤ r' j) ∧ (∀ i ∉ A \ M, 0 ≤ qAcc' i ∧ qAcc' i ≤ d i) ∧
      (∀ i ∉ A \ M, qAcc' i < d i → ∃ j, 0 < N.turn i j ∧ r' j = 0) := by
  intro c M qAcc' r'; have hMA : M ⊆ A := Finset.filter_subset _ A
  obtain ⟨i₀, hi₀M⟩ := minSet_nonempty hd hA hr
  have hcard' : (A \ M).card ≤ k := by
    have hlt_card : (A \ M).card < A.card := Finset.card_lt_card ⟨Finset.sdiff_subset,
      fun hsub ↦ (Finset.mem_sdiff.mp (hsub (hMA hi₀M))).2 hi₀M⟩
    omega
  have hc_nn : 0 ≤ c := stepMinLevel_nonneg N hd A hr
  have hr' : ∀ j, 0 ≤ r' j := fun j ↦
    sub_nonneg.mpr (sum_turn_mul_stepMinLevel_le_r N hd A hr M hMA j)
  refine ⟨hcard', hr', fun i hiAM ↦ ?_, fun i hiAM hlt ↦ ?_⟩
  · by_cases hiM : i ∈ M
    · have hiA := hMA hiM; simp only [qAcc', hiM, ↓reduceIte]
      exact ⟨hc_nn, (stepMinLevel_le_stepLinkCap N hd hr hiA).trans
        (stepLinkCap_le_d N hd A hr hiA)⟩
    · simp only [qAcc', hiM, ↓reduceIte]
      exact hAcc i fun hA' ↦ hiAM (Finset.mem_sdiff.mpr ⟨hA', hiM⟩)
  · by_cases hiM : i ∈ M
    · simp only [qAcc', hiM, ↓reduceIte] at hlt
      obtain ⟨hiA, hcap_le⟩ := Finset.mem_filter.mp hiM
      have hcap_eq : stepLinkCap N d A r i = c :=
        le_antisymm hcap_le (stepMinLevel_le_stepLinkCap N hd hr hiA)
      obtain ⟨j, hjturn, hjdiv⟩ :=
        exists_tight_turn_of_stepLinkCap_lt_d hd hr hiA (hcap_eq.trans_lt hlt)
      have hexh := minSet_exhausts_tight_supply hd hr hiA hjturn (hcap_eq.symm.trans hjdiv)
      exact ⟨j, hjturn, by dsimp [r'] at hexh ⊢; linarith⟩
    · simp only [qAcc', hiM, ↓reduceIte] at hlt
      obtain ⟨j, hturn, hr0⟩ := hTight i (fun hA' ↦ hiAM (Finset.mem_sdiff.mpr ⟨hA', hiM⟩)) hlt
      have hsum_nn : 0 ≤ ∑ i' ∈ M, N.turn i' j * c :=
        Finset.sum_nonneg fun i' _ ↦ mul_nonneg (N.turn_nonneg i' j) hc_nn
      exact ⟨j, hturn, le_antisymm (by dsimp [r']; linarith) (hr' j)⟩

private lemma waterFillAux_invariant (N : RoadIntersection ι κ) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∀ (k : ℕ) (A : Finset ι), A.card ≤ k → ∀ (r : κ → ℝ) (qAcc : ι → ℝ), (∀ j, 0 ≤ r j) →
      (∀ i ∉ A, 0 ≤ qAcc i ∧ qAcc i ≤ d i) →
      (∀ i ∉ A, qAcc i < d i → ∃ j, 0 < N.turn i j ∧ r j = 0) →
      let q := waterFillAux N d k A r qAcc
      (∀ i, 0 ≤ q i ∧ q i ≤ d i) ∧ (∀ j, ∑ i ∈ A, N.turn i j * q i ≤ r j) ∧
        (∀ i, q i < d i → ∃ j, 0 < N.turn i j ∧ ∑ i' ∈ A, N.turn i' j * q i' = r j)
  | 0, A, hcard, r, qAcc, hr, hAcc, hTight => by
    obtain rfl := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    dsimp only [waterFillAux_zero]
    refine ⟨fun i ↦ hAcc i (Finset.notMem_empty i), fun j ↦ by simp [hr j], fun i hlt ↦ ?_⟩
    obtain ⟨j, hturn, hr0⟩ := hTight i (Finset.notMem_empty i) hlt; exact ⟨j, hturn, by simp [hr0]⟩
  | k + 1, A, hcard, r, qAcc, hr, hAcc, hTight => by
    classical
    dsimp only; by_cases hA : A.Nonempty
    · obtain ⟨hcard', hr', hAcc', hTight'⟩ :=
        waterFillAux_step_invariants N hd k hcard hA hr hAcc hTight
      obtain ⟨hBounds, hSup, hHF⟩ := waterFillAux_invariant N hd k _ hcard' _ _ hr' hAcc' hTight'
      have hstep := waterFillAux_succ_of_nonempty N d k hA r qAcc
      refine ⟨by simpa [hstep] using hBounds,
        fun j ↦ by rw [waterFillAux_step_sum_split N d k hA r qAcc j]; linarith [hSup j],
        fun i hlt ↦ ?_⟩
      rw [hstep] at hlt; obtain ⟨j, hturn, hsum'⟩ := hHF i hlt
      exact ⟨j, hturn, by rw [waterFillAux_step_sum_split N d k hA r qAcc j, hsum']; ring⟩
    · rw [waterFillAux_succ_of_not_nonempty N d k hA r qAcc]
      obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hA
      refine ⟨fun i ↦ hAcc i (Finset.notMem_empty i), fun j ↦ by simp [hr j], fun i hlt ↦ ?_⟩
      obtain ⟨j, hturn, hr0⟩ := hTight i (Finset.notMem_empty i) hlt
      exact ⟨j, hturn, by simp [hr0]⟩

private lemma waterFill_core (N : RoadIntersection ι κ) :
    (∀ i, 0 ≤ waterFill N i ∧ waterFill N i ≤ linkDemandCap N i) ∧
    (∀ j, ∑ i, N.turn i j * waterFill N i ≤ N.qRecv j) ∧
    (∀ i, waterFill N i < linkDemandCap N i →
      ∃ j, 0 < N.turn i j ∧ ∑ i', N.turn i' j * waterFill N i' = N.qRecv j) := by
  simpa [waterFill_def] using waterFillAux_invariant N (linkDemandCap_nonneg N) (Fintype.card ι)
    Finset.univ le_rfl N.qRecv 0 N.qRecv_nonneg (fun i hi ↦ (hi (Finset.mem_univ i)).elim)
    (fun i hi ↦ (hi (Finset.mem_univ i)).elim)

/-- The total outflow rate assigned by `waterFill` to each incoming link is nonnegative. -/
theorem waterFill_nonneg (N : RoadIntersection ι κ) (i : ι) : 0 ≤ waterFill N i :=
  (waterFill_core N).1 i |>.1
/-- Movement flow rates assigned by `waterFillFlow` are nonnegative. -/
theorem waterFillFlow_nonneg (N : RoadIntersection ι κ) (i : ι) (j : κ) :
    0 ≤ waterFillFlow N i j := mul_nonneg (N.turn_nonneg i j) (waterFill_nonneg N i)
/-- `waterFill N i` never exceeds the effective demand-and-saturation cap `linkDemandCap N i`. -/
theorem waterFill_le_demandCap (N : RoadIntersection ι κ) (i : ι) :
    waterFill N i ≤ linkDemandCap N i := (waterFill_core N).1 i |>.2
/-- `waterFill N i` never exceeds the incoming sending demand `N.qSend i`. -/
theorem waterFill_le_qSend (N : RoadIntersection ι κ) (i : ι) : waterFill N i ≤ N.qSend i :=
  (waterFill_le_demandCap N i).trans (linkDemandCap_le_qSend N i)
/-- Every movement flow rate `waterFillFlow N i j` respects `N.sat i j`. -/
theorem waterFillFlow_le_sat (N : RoadIntersection ι κ) (i : ι) (j : κ) :
    waterFillFlow N i j ≤ N.sat i j :=
  ((le_linkDemandCap_iff N i (waterFill N i)).mp (waterFill_le_demandCap N i)).2 j
/-- Aggregate inflow into every outgoing link `j` under `waterFill` respects `N.qRecv j`. -/
theorem waterFill_supply_feasible (N : RoadIntersection ι κ) (j : κ) :
    ∑ i, waterFillFlow N i j ≤ N.qRecv j := (waterFill_core N).2.1 j

/-- Holding-free principle (Jabari 2016; Tampère et al. 2011): whenever an incoming link `i`
discharges strictly less than its demand-and-saturation cap `linkDemandCap N i`, there exists an
outgoing link `j` with positive turning fraction `0 < N.turn i j` whose receiving supply
`N.qRecv j` is completely exhausted. -/
theorem waterFill_holding_free (N : RoadIntersection ι κ) {i : ι}
    (hlt : waterFill N i < linkDemandCap N i) :
    ∃ j : κ, 0 < N.turn i j ∧ ∑ i', waterFillFlow N i' j = N.qRecv j :=
  (waterFill_core N).2.2 i hlt

private lemma waterFillAux_congr_turn {N₁ N₂ : RoadIntersection ι κ} (hturn : N₁.turn = N₂.turn)
    (d : ι → ℝ) : ∀ (k : ℕ) (A : Finset ι) (r : κ → ℝ) (qAcc : ι → ℝ),
      waterFillAux N₁ d k A r qAcc = waterFillAux N₂ d k A r qAcc
  | 0, _, _, _ => rfl
  | k + 1, A, r, qAcc => by
    classical
    have hact : activeTurnSum N₁ A = activeTurnSum N₂ A := by ext j; simp [activeTurnSum_def, hturn]
    have hcap : stepLinkCap N₁ d A r = stepLinkCap N₂ d A r := by
      ext i; simp [stepLinkCap_def, hturn, hact]
    have hmin : stepMinLevel N₁ d A r = stepMinLevel N₂ d A r := by simp [stepMinLevel_def, hcap]
    rw [waterFillAux_succ, waterFillAux_succ]; simp only [hcap, hmin, hturn]
    split_ifs with hA <;> [exact waterFillAux_congr_turn hturn d k _ _ _; rfl]

private lemma stepLinkCap_eq_of_lt_d {N : RoadIntersection ι κ} {d d' : ι → ℝ}
    (hd : ∀ i', 0 ≤ d i') (hd' : ∀ i', 0 ≤ d' i') {A : Finset ι} {r : κ → ℝ}
    (hr : ∀ j, 0 ≤ r j) {i : ι} (hi : i ∈ A) (hdd' : d i ≤ d' i)
    (hlt : stepLinkCap N d A r i < d i) : stepLinkCap N d' A r i = stepLinkCap N d A r i := by
  obtain ⟨j₀, hj₀, hcap_eq⟩ := exists_tight_turn_of_stepLinkCap_lt_d hd hr hi hlt
  refine le_antisymm (hcap_eq ▸ stepLinkCap_le_div N hd' A hr hi hj₀)
    (le_csInf (stepCapSet_nonempty N d' A r i) ?_)
  rintro x (rfl | ⟨j, hj, rfl⟩)
  · exact hlt.le.trans hdd'
  · exact stepLinkCap_le_div N hd A hr hi hj

private lemma stepLinkCap_mono_d {N : RoadIntersection ι κ} {d d' : ι → ℝ}
    (hd : ∀ i', 0 ≤ d i') {A : Finset ι} {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) {i : ι} (hi : i ∈ A)
    (hdd' : d i ≤ d' i) : stepLinkCap N d A r i ≤ stepLinkCap N d' A r i := by
  refine le_csInf (stepCapSet_nonempty N d' A r i) ?_
  rintro x (rfl | ⟨j, hj, rfl⟩)
  · exact (stepLinkCap_le_d N hd A hr hi).trans hdd'
  · exact stepLinkCap_le_div N hd A hr hi hj

private lemma waterFillAux_demand_invariant (N : RoadIntersection ι κ) {d d' : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hd' : ∀ i, 0 ≤ d' i) (hle : ∀ i, d i ≤ d' i) :
    ∀ (k : ℕ) (A : Finset ι), A.card ≤ k → ∀ (r : κ → ℝ) (qAcc : ι → ℝ), (∀ j, 0 ≤ r j) →
      (∀ i ∈ A, d i = d' i ∨ waterFillAux N d k A r qAcc i < d i) →
      waterFillAux N d' k A r qAcc = waterFillAux N d k A r qAcc
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, A, hcard, r, qAcc, hr, hHyp => by
    classical
    rw [waterFillAux_succ, waterFillAux_succ]; split_ifs with hA
    · dsimp only
      set c := stepMinLevel N d A r; set c' := stepMinLevel N d' A r with hc'_def
      set M := A.filter fun i ↦ stepLinkCap N d A r i ≤ c
      set M' := A.filter fun i ↦ stepLinkCap N d' A r i ≤ c'
      set qAcc₁ := fun i ↦ if i ∈ M then c else qAcc i
      set r₁ := fun j ↦ r j - ∑ i ∈ M, N.turn i j * c
      have hMA : M ⊆ A := Finset.filter_subset _ A
      obtain ⟨i₀, hi₀M⟩ := minSet_nonempty hd hA hr
      have hcard' : (A \ M).card ≤ k := by
        have hlt_card : (A \ M).card < A.card := Finset.card_lt_card ⟨Finset.sdiff_subset,
          fun hsub ↦ (Finset.mem_sdiff.mp (hsub (hMA hi₀M))).2 hi₀M⟩
        omega
      have hr₁ : ∀ j, 0 ≤ r₁ j := fun j ↦
        sub_nonneg.mpr (sum_turn_mul_stepMinLevel_le_r N hd A hr M hMA j)
      have hcap_M_eq : ∀ i ∈ M, stepLinkCap N d' A r i = c := fun i hiM ↦ by
        obtain ⟨hiA, hcap_le⟩ := Finset.mem_filter.mp hiM
        have hcap_eq : stepLinkCap N d A r i = c :=
          le_antisymm hcap_le (stepMinLevel_le_stepLinkCap N hd hr hiA)
        rcases hHyp i hiA with heq_d | hlt_d
        · exact (congrArg sInf (by simp [heq_d])).trans hcap_eq
        · rw [waterFillAux_succ_of_nonempty N d k hA r qAcc,
            waterFillAux_eq_qAcc_of_notMem N d k (A \ M) r₁ qAcc₁
              (fun h ↦ (Finset.mem_sdiff.mp h).2 hiM)] at hlt_d
          simp only [qAcc₁, hiM, ↓reduceIte] at hlt_d
          rw [stepLinkCap_eq_of_lt_d hd hd' hr hiA (hle i) (hcap_eq.trans_lt hlt_d), hcap_eq]
      have hc'_eq : c' = c := by
        refine le_antisymm
          ((stepMinLevel_le_stepLinkCap N hd' hr (hMA hi₀M)).trans (hcap_M_eq i₀ hi₀M).le) ?_
        rw [hc'_def, stepMinLevel_of_nonempty N d' hA r]
        exact le_csInf (hA.to_set.image _) fun _ ⟨i, hiA, h⟩ ↦
          h ▸ (stepMinLevel_le_stepLinkCap N hd hr hiA).trans (stepLinkCap_mono_d hd hr hiA (hle i))
      have hM'_eq : M' = M := by
        ext i; simp only [M', M, Finset.mem_filter, hc'_eq]
        exact ⟨fun ⟨hiA, hle'⟩ ↦ ⟨hiA, (stepLinkCap_mono_d hd hr hiA (hle i)).trans hle'⟩,
          fun ⟨hiA, hle_c⟩ ↦ ⟨hiA, (hcap_M_eq i (Finset.mem_filter.mpr ⟨hiA, hle_c⟩)).le⟩⟩
      simp only [hc'_eq, hM'_eq]
      refine waterFillAux_demand_invariant N hd hd' hle k (A \ M) hcard' r₁ qAcc₁ hr₁ fun i hiAM ↦
        (hHyp i (Finset.mem_sdiff.mp hiAM).1).imp_right fun hlt_d ↦ ?_
      rwa [waterFillAux_succ_of_nonempty N d k hA r qAcc] at hlt_d
    · rfl

/-- Demand invariance principle (Jabari 2016; Tampère et al. 2011): increasing incoming sending
demands on supply-constrained links (keeping turning fractions, movement saturations, outgoing
supplies, and unconstrained links' sending demands unchanged) leaves the water-filling outflow
allocation unchanged. -/
theorem waterFill_demand_invariant {N N' : RoadIntersection ι κ}
    (hturn : N'.turn = N.turn) (hsat : N'.sat = N.sat) (hqRecv : N'.qRecv = N.qRecv)
    (hle : ∀ i, N.qSend i ≤ N'.qSend i)
    (hTight : ∀ i, N'.qSend i = N.qSend i ∨ waterFill N i < linkDemandCap N i) :
    waterFill N' = waterFill N := by
  have hd_le : ∀ i, linkDemandCap N i ≤ linkDemandCap N' i := fun i ↦ by
    rw [le_linkDemandCap_iff, hturn, hsat]
    exact ⟨(linkDemandCap_le_qSend N i).trans (hle i), fun j ↦ mul_linkDemandCap_le_sat N i j⟩
  have hHyp : ∀ i ∈ (Finset.univ : Finset ι), linkDemandCap N i = linkDemandCap N' i ∨
      waterFillAux N (linkDemandCap N) (Fintype.card ι) Finset.univ N.qRecv 0 i <
        linkDemandCap N i := fun i _ ↦
    (hTight i).imp (fun heq ↦ by simp [linkDemandCap_def, hturn, hsat, heq])
      (fun hlt ↦ by simpa [waterFill_def] using hlt)
  calc waterFill N'
      = waterFillAux N' (linkDemandCap N') (Fintype.card ι) Finset.univ N.qRecv 0 := by
          rw [waterFill_def, hqRecv]
    _ = waterFillAux N (linkDemandCap N') (Fintype.card ι) Finset.univ N.qRecv 0 :=
          waterFillAux_congr_turn hturn (linkDemandCap N') _ _ _ _
    _ = waterFillAux N (linkDemandCap N) (Fintype.card ι) Finset.univ N.qRecv 0 :=
          waterFillAux_demand_invariant N (linkDemandCap_nonneg N) (linkDemandCap_nonneg N') hd_le
            (Fintype.card ι) Finset.univ le_rfl N.qRecv 0 N.qRecv_nonneg hHyp
    _ = waterFill N := (waterFill_def N).symm

private lemma stepLinkCap_mono_r {N : RoadIntersection ι κ} {d : ι → ℝ} (hd : ∀ i', 0 ≤ d i')
    {A : Finset ι} {r r' : κ → ℝ} (hr : ∀ j, 0 ≤ r j) {i : ι} (hi : i ∈ A)
    (hrr' : ∀ j, r j ≤ r' j) : stepLinkCap N d A r i ≤ stepLinkCap N d A r' i := by
  refine le_csInf (stepCapSet_nonempty N d A r' i) ?_
  rintro x (rfl | ⟨j, hj, rfl⟩)
  · exact stepLinkCap_le_d N hd A hr hi
  · exact (stepLinkCap_le_div N hd A hr hi hj).trans
      (div_le_div_of_nonneg_right (hrr' j) (activeTurnSum_pos_of_turn_pos hi hj).le)

private lemma waterFillAux_supply_invariant (N : RoadIntersection ι κ) {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    ∀ (k : ℕ) (A : Finset ι), A.card ≤ k →
      ∀ (r r' : κ → ℝ) (qAcc : ι → ℝ), (∀ j, 0 ≤ r j) → (∀ j, r j ≤ r' j) →
        (∀ i ∉ A, 0 ≤ qAcc i ∧ qAcc i ≤ d i) →
        (∀ i ∉ A, qAcc i < d i → ∃ j, 0 < N.turn i j ∧ r j = 0) →
        (∀ j, r j = r' j ∨ ∑ i ∈ A, N.turn i j * waterFillAux N d k A r qAcc i < r j) →
        waterFillAux N d k A r' qAcc = waterFillAux N d k A r qAcc
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, A, hcard, r, r', qAcc, hr, hrr', hAcc, hTight, hSlack => by
    classical
    have hr' : ∀ j, 0 ≤ r' j := fun j ↦ (hr j).trans (hrr' j)
    by_cases hA : A.Nonempty
    · obtain ⟨hcard', hr₁, hAcc₁, hTight₁⟩ :=
        waterFillAux_step_invariants N hd k hcard hA hr hAcc hTight
      set c := stepMinLevel N d A r; set c' := stepMinLevel N d A r' with hc'_def
      set M := A.filter fun i ↦ stepLinkCap N d A r i ≤ c
      set M' := A.filter fun i ↦ stepLinkCap N d A r' i ≤ c'
      set qAcc₁ := fun i ↦ if i ∈ M then c else qAcc i
      set r₁ := fun j ↦ r j - ∑ i ∈ M, N.turn i j * c
      set r₁' := fun j ↦ r' j - ∑ i ∈ M, N.turn i j * c
      have hMA : M ⊆ A := Finset.filter_subset _ A
      obtain ⟨i₀, hi₀M⟩ := minSet_nonempty hd hA hr
      obtain ⟨hBounds_sub, _, _⟩ :=
        waterFillAux_invariant N hd k (A \ M) hcard' r₁ qAcc₁ hr₁ hAcc₁ hTight₁
      have hcap_M_eq : ∀ i ∈ M, stepLinkCap N d A r' i = c := fun i hiM ↦ by
        obtain ⟨hiA, hcap_le⟩ := Finset.mem_filter.mp hiM
        have hcap_eq : stepLinkCap N d A r i = c :=
          le_antisymm hcap_le (stepMinLevel_le_stepLinkCap N hd hr hiA)
        rcases (stepLinkCap_le_d N hd A hr hiA).eq_or_lt with hcap_d | hcap_lt
        · exact le_antisymm ((stepLinkCap_le_d N hd A hr' hiA).trans (hcap_d.symm.trans hcap_eq).le)
            (hcap_eq ▸ stepLinkCap_mono_r hd hr hiA hrr')
        · obtain ⟨j, hjturn, hjdiv⟩ := exists_tight_turn_of_stepLinkCap_lt_d hd hr hiA hcap_lt
          have hjc : c = r j / activeTurnSum N A j := hcap_eq.symm.trans hjdiv
          have hexh_M := minSet_exhausts_tight_supply hd hr hiA hjturn hjc
          have hexh_A : r j ≤ ∑ i' ∈ A, N.turn i' j * waterFillAux N d (k + 1) A r qAcc i' := by
            rw [waterFillAux_step_sum_split N d k hA r qAcc j]; dsimp [c, M] at hexh_M ⊢
            rw [hexh_M]
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun i' _ ↦
              mul_nonneg (N.turn_nonneg i' j) (hBounds_sub i').1)
          have hr_eq : r j = r' j := (hSlack j).resolve_right fun hlt_r ↦ hlt_r.not_ge hexh_A
          exact le_antisymm ((stepLinkCap_le_div N hd A hr' hiA hjturn).trans_eq
            (by rw [← hr_eq, ← hjc])) (hcap_eq ▸ stepLinkCap_mono_r hd hr hiA hrr')
      have hc'_eq : c' = c := by
        refine le_antisymm
          ((stepMinLevel_le_stepLinkCap N hd hr' (hMA hi₀M)).trans (hcap_M_eq i₀ hi₀M).le) ?_
        rw [hc'_def, stepMinLevel_of_nonempty N d hA r']
        exact le_csInf (hA.to_set.image _) fun _ ⟨i, hiA, h⟩ ↦
          h ▸ (stepMinLevel_le_stepLinkCap N hd hr hiA).trans (stepLinkCap_mono_r hd hr hiA hrr')
      have hM'_eq : M' = M := by
        ext i; simp only [M', M, Finset.mem_filter, hc'_eq]
        exact ⟨fun ⟨hiA, hle'⟩ ↦ ⟨hiA, (stepLinkCap_mono_r hd hr hiA hrr').trans hle'⟩,
          fun ⟨hiA, hle_c⟩ ↦ ⟨hiA, (hcap_M_eq i (Finset.mem_filter.mpr ⟨hiA, hle_c⟩)).le⟩⟩
      rw [waterFillAux_succ_of_nonempty N d k hA r' qAcc,
        waterFillAux_succ_of_nonempty N d k hA r qAcc]
      change waterFillAux N d k (A \ M') (fun j ↦ r' j - ∑ i ∈ M', N.turn i j * c')
          (fun i ↦ if i ∈ M' then c' else qAcc i) = waterFillAux N d k (A \ M) r₁ qAcc₁
      rw [hc'_eq, hM'_eq]
      refine waterFillAux_supply_invariant N hd k (A \ M) hcard' r₁ r₁' qAcc₁ hr₁
        (fun j ↦ sub_le_sub_right (hrr' j) _) hAcc₁ hTight₁ fun j ↦ (hSlack j).imp
          (fun heq_r ↦ by dsimp [r₁, r₁']; rw [heq_r]) fun hlt_r ↦ ?_
      have hsplit := waterFillAux_step_sum_split N d k hA r qAcc j
      dsimp only at hsplit; rw [hsplit] at hlt_r; dsimp [r₁]; linarith
    · rw [waterFillAux_succ_of_not_nonempty N d k hA r' qAcc,
        waterFillAux_succ_of_not_nonempty N d k hA r qAcc]

/-- Supply invariance principle (Jabari 2016; Tampère et al. 2011): increasing outgoing receiving
supplies on outgoing links with strictly positive residual supply (keeping turning fractions,
movement saturations, incoming demands, and exhausted outgoing links' supplies unchanged) leaves the
water-filling outflow allocation unchanged. -/
theorem waterFill_supply_invariant {N N' : RoadIntersection ι κ}
    (hturn : N'.turn = N.turn) (hsat : N'.sat = N.sat) (hqSend : N'.qSend = N.qSend)
    (hle : ∀ j, N.qRecv j ≤ N'.qRecv j)
    (hSlack : ∀ j, N'.qRecv j = N.qRecv j ∨ ∑ i, waterFillFlow N i j < N.qRecv j) :
    waterFill N' = waterFill N := by
  have hd_eq : linkDemandCap N' = linkDemandCap N := by
    ext i; simp [linkDemandCap_def, hturn, hsat, hqSend]
  have hSlackAux : ∀ j, N.qRecv j = N'.qRecv j ∨ ∑ i ∈ (Finset.univ : Finset ι),
      N.turn i j * waterFillAux N (linkDemandCap N) (Fintype.card ι) Finset.univ N.qRecv 0 i <
        N.qRecv j := fun j ↦
    (hSlack j).imp Eq.symm (fun hlt ↦ by simpa [waterFillFlow_def, waterFill_def] using hlt)
  calc waterFill N'
      = waterFillAux N' (linkDemandCap N) (Fintype.card ι) Finset.univ N'.qRecv 0 := by
          rw [waterFill_def, hd_eq]
    _ = waterFillAux N (linkDemandCap N) (Fintype.card ι) Finset.univ N'.qRecv 0 :=
          waterFillAux_congr_turn hturn (linkDemandCap N) _ _ _ _
    _ = waterFillAux N (linkDemandCap N) (Fintype.card ι) Finset.univ N.qRecv 0 :=
          waterFillAux_supply_invariant N (linkDemandCap_nonneg N) (Fintype.card ι) Finset.univ
            le_rfl N.qRecv N'.qRecv 0 N.qRecv_nonneg hle
            (fun i hi ↦ (hi (Finset.mem_univ i)).elim)
            (fun i hi ↦ (hi (Finset.mem_univ i)).elim) hSlackAux
    _ = waterFill N := (waterFill_def N).symm

/-- Unconstrained-supply evaluation of `waterFill`: if aggregate movement demand at full
`linkDemandCap` never exceeds `N.qRecv j` on any outgoing link `j`, every incoming link attains
`linkDemandCap N i`. -/
theorem waterFill_eq_linkDemandCap_of_sum_le (N : RoadIntersection ι κ)
    (hsup : ∀ j, ∑ i, N.turn i j * linkDemandCap N i ≤ N.qRecv j) (i : ι) :
    waterFill N i = linkDemandCap N i := by
  refine le_antisymm (waterFill_le_demandCap N i) (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨j, hjpos, hexh⟩ := waterFill_holding_free N hlt
  have hlt_sum : ∑ i', waterFillFlow N i' j < ∑ i', N.turn i' j * linkDemandCap N i' :=
    Finset.sum_lt_sum
      (fun i' _ ↦ mul_le_mul_of_nonneg_left (waterFill_le_demandCap N i') (N.turn_nonneg i' j))
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt hjpos⟩
  linarith [hsup j]

/-- Single-round uniform evaluation of `waterFill`: if every incoming link has the same initial
candidate cap `c`, then `waterFill N` assigns `c` to every incoming link. -/
theorem waterFill_eq_const_of_stepLinkCap_eq (N : RoadIntersection ι κ) {c : ℝ}
    (hcap : ∀ i', stepLinkCap N (linkDemandCap N) Finset.univ N.qRecv i' = c) (i : ι) :
    waterFill N i = c := by
  classical
  have hk : Fintype.card ι = (Fintype.card ι - 1) + 1 :=
    (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)).symm
  have hmin : stepMinLevel N (linkDemandCap N) Finset.univ N.qRecv = c := by
    rw [stepMinLevel_of_nonempty N _ ⟨i, Finset.mem_univ i⟩]
    have himg : stepLinkCap N (linkDemandCap N) Finset.univ N.qRecv ''
        ((Finset.univ : Finset ι) : Set ι) = {c} := by
      ext x; simp only [Finset.coe_univ, Set.image_univ, Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨i', hi'⟩ ↦ hi'.symm.trans (hcap i'), fun hx ↦ ⟨i, (hcap i).trans hx.symm⟩⟩
    rw [himg, csInf_singleton]
  have hM : (Finset.univ : Finset ι).filter
      (fun i' ↦ stepLinkCap N (linkDemandCap N) Finset.univ N.qRecv i' ≤ c) = Finset.univ := by
    ext i'; simp [hcap i']
  rw [waterFill_def, hk,
    waterFillAux_succ_of_nonempty N (linkDemandCap N) _ ⟨i, Finset.mem_univ i⟩]
  dsimp only; rw [hmin, hM, Finset.sdiff_self,
    waterFillAux_eq_qAcc_of_notMem N _ _ ∅ _ _ (Finset.notMem_empty i)]; simp

/-- Two-round evaluation of `waterFill`: if a nonempty subset `S₁` freezes at `c₁` in the first
iteration and its nonempty complement `S₂` freezes uniformly at `c₂` under the residual supply in
the second iteration, then `waterFill N` equals `c₁` on `S₁` and `c₂` on `S₂`. -/
theorem waterFill_eq_of_two_rounds (N : RoadIntersection ι κ) (S₁ S₂ : Finset ι)
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hpart : ∀ i, i ∈ S₂ ↔ i ∉ S₁) {c₁ c₂ : ℝ}
    (hcap₁ : ∀ i ∈ S₁, stepLinkCap N (linkDemandCap N) Finset.univ N.qRecv i = c₁)
    (hgt₁ : ∀ i ∈ S₂, c₁ < stepLinkCap N (linkDemandCap N) Finset.univ N.qRecv i)
    (hcap₂ : ∀ i ∈ S₂, stepLinkCap N (linkDemandCap N) S₂
      (fun j ↦ N.qRecv j - ∑ i' ∈ S₁, N.turn i' j * c₁) i = c₂) :
    (∀ i ∈ S₁, waterFill N i = c₁) ∧ (∀ i ∈ S₂, waterFill N i = c₂) := by
  classical
  have ⟨x₁, hx₁⟩ := hS₁; have ⟨x₂, hx₂⟩ := hS₂
  have hcard2 : 2 ≤ Fintype.card ι :=
    Fintype.one_lt_card_iff.mpr ⟨x₁, x₂, fun h ↦ (hpart x₂).mp hx₂ (h ▸ hx₁)⟩
  have hk : Fintype.card ι = (Fintype.card ι - 2) + 1 + 1 := by omega
  have huniv_ne : (Finset.univ : Finset ι).Nonempty := ⟨x₁, Finset.mem_univ x₁⟩
  have hmin₁ : stepMinLevel N (linkDemandCap N) Finset.univ N.qRecv = c₁ := by
    refine le_antisymm ((stepMinLevel_le_stepLinkCap N (linkDemandCap_nonneg N) N.qRecv_nonneg
      (Finset.mem_univ x₁)).trans_eq (hcap₁ x₁ hx₁)) ?_
    rw [stepMinLevel_of_nonempty N _ huniv_ne]
    refine le_csInf (huniv_ne.to_set.image _) fun _ ⟨i, _, h⟩ ↦ h ▸ ?_
    by_cases hi : i ∈ S₁ <;> [exact (hcap₁ i hi).ge; exact (hgt₁ i ((hpart i).mpr hi)).le]
  have hM₁ : (Finset.univ : Finset ι).filter
      (fun i ↦ stepLinkCap N (linkDemandCap N) Finset.univ N.qRecv i ≤ c₁) = S₁ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hle ↦ by_contra fun hi ↦ (hgt₁ i ((hpart i).mpr hi)).not_ge hle,
      fun hi ↦ (hcap₁ i hi).le⟩
  have hA₂ : (Finset.univ : Finset ι) \ S₁ = S₂ := by ext i; simp [Finset.mem_sdiff, hpart]
  set r₁ : κ → ℝ := fun j ↦ N.qRecv j - ∑ i' ∈ S₁, N.turn i' j * c₁
  have hr₁ : ∀ j, 0 ≤ r₁ j := fun j ↦ sub_nonneg.mpr (hmin₁ ▸ sum_turn_mul_stepMinLevel_le_r N
    (linkDemandCap_nonneg N) Finset.univ N.qRecv_nonneg S₁ (Finset.subset_univ S₁) j)
  have hmin₂ : stepMinLevel N (linkDemandCap N) S₂ r₁ = c₂ := by
    refine le_antisymm ((stepMinLevel_le_stepLinkCap N (linkDemandCap_nonneg N) hr₁ hx₂).trans_eq
      (hcap₂ x₂ hx₂)) ?_
    rw [stepMinLevel_of_nonempty N _ hS₂]
    exact le_csInf (hS₂.to_set.image _) fun _ ⟨i, hi₂, h⟩ ↦ h ▸ (hcap₂ i hi₂).ge
  have hM₂ : S₂.filter (fun i ↦ stepLinkCap N (linkDemandCap N) S₂ r₁ i ≤ c₂) = S₂ := by
    ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact fun hi₂ ↦ (hcap₂ i hi₂).le
  have heval : ∀ i, waterFill N i = if i ∈ S₂ then c₂ else if i ∈ S₁ then c₁ else 0 := fun i ↦ by
    rw [waterFill_def, hk, waterFillAux_succ_of_nonempty N (linkDemandCap N) _ huniv_ne]
    dsimp only; rw [hmin₁, hM₁, hA₂]
    change waterFillAux N (linkDemandCap N) ((Fintype.card ι - 2) + 1) S₂ r₁
      (fun i' ↦ if i' ∈ S₁ then c₁ else 0) i = _
    rw [waterFillAux_succ_of_nonempty N (linkDemandCap N) _ hS₂]; dsimp only
    rw [hmin₂, hM₂, Finset.sdiff_self,
      waterFillAux_eq_qAcc_of_notMem N _ _ ∅ _ _ (Finset.notMem_empty i)]
  exact ⟨fun i hi₁ ↦ by
      rw [heval i, ite_eq_right (fun hi₂ ↦ (hpart i).mp hi₂ hi₁), ite_eq_left hi₁],
    fun i hi₂ ↦ by rw [heval i, ite_eq_left hi₂]⟩
end WaterFill

/-! ### Two-stage priority and tram-priority water-filling -/

section PriorityWaterFill
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Restriction of a road intersection `N` to a subset `S` of incoming links, zeroing sending
demands outside `S` while keeping turning fractions, movement saturations, and outgoing supplies
unchanged. -/
noncomputable def restrictIncoming (N : RoadIntersection ι κ) (S : Set ι) :
    RoadIntersection ι κ := by
  classical
  exact { turn := N.turn, sat := N.sat, qSend := fun i ↦ if i ∈ S then N.qSend i else 0
          qRecv := N.qRecv, turn_nonneg := N.turn_nonneg, sat_nonneg := N.sat_nonneg
          qSend_nonneg := fun i ↦ by split_ifs <;> [exact N.qSend_nonneg i; exact le_rfl]
          qRecv_nonneg := N.qRecv_nonneg, sum_turn_le_one := N.sum_turn_le_one }
@[simp, grind =] theorem restrictIncoming_turn (N : RoadIntersection ι κ) (S : Set ι) :
    (restrictIncoming N S).turn = N.turn := rfl
@[simp, grind =] theorem restrictIncoming_sat (N : RoadIntersection ι κ) (S : Set ι) :
    (restrictIncoming N S).sat = N.sat := rfl
@[simp, grind =] theorem restrictIncoming_qRecv (N : RoadIntersection ι κ) (S : Set ι) :
    (restrictIncoming N S).qRecv = N.qRecv := rfl
@[simp, grind =] theorem restrictIncoming_qSend_of_mem (N : RoadIntersection ι κ) (S : Set ι)
    {i : ι} (hi : i ∈ S) : (restrictIncoming N S).qSend i = N.qSend i := by
  dsimp [restrictIncoming]; exact ite_eq_left hi
@[simp, grind =] theorem restrictIncoming_qSend_of_notMem (N : RoadIntersection ι κ) (S : Set ι)
    {i : ι} (hi : i ∉ S) : (restrictIncoming N S).qSend i = 0 := by
  dsimp [restrictIncoming]; exact ite_eq_right hi
@[simp, grind =] theorem linkDemandCap_restrictIncoming_of_mem (N : RoadIntersection ι κ)
    (S : Set ι) {i : ι} (hi : i ∈ S) :
    linkDemandCap (restrictIncoming N S) i = linkDemandCap N i := by simp [linkDemandCap_def, hi]
@[simp, grind =] theorem linkDemandCap_restrictIncoming_of_notMem (N : RoadIntersection ι κ)
    (S : Set ι) {i : ι} (hi : i ∉ S) : linkDemandCap (restrictIncoming N S) i = 0 :=
  le_antisymm ((linkDemandCap_le_qSend _ i).trans_eq (restrictIncoming_qSend_of_notMem N S hi))
    (linkDemandCap_nonneg _ i)
@[simp, grind =] theorem waterFill_restrictIncoming_of_notMem (N : RoadIntersection ι κ)
    (S : Set ι) {i : ι} (hi : i ∉ S) : waterFill (restrictIncoming N S) i = 0 :=
  le_antisymm
    ((waterFill_le_demandCap _ i).trans_eq (linkDemandCap_restrictIncoming_of_notMem N S hi))
    (waterFill_nonneg _ i)

/-- Residual road intersection for non-prioritized incoming links outside `P`, zeroing sending
demands on `P` and reducing each outgoing link supply `N.qRecv j` by the aggregate movement inflow
allocated to `P` in the first stage `waterFill (restrictIncoming N P)`. -/
noncomputable def residualIntersection (N : RoadIntersection ι κ) (P : Set ι) :
    RoadIntersection ι κ := by
  classical
  exact { turn := N.turn, sat := N.sat, qSend := fun i ↦ if i ∈ P then 0 else N.qSend i
          qRecv := fun j ↦ N.qRecv j - ∑ i, waterFillFlow (restrictIncoming N P) i j
          turn_nonneg := N.turn_nonneg, sat_nonneg := N.sat_nonneg
          qSend_nonneg := fun i ↦ by split_ifs <;> [exact le_rfl; exact N.qSend_nonneg i]
          qRecv_nonneg := fun j ↦
            sub_nonneg.mpr (waterFill_supply_feasible (restrictIncoming N P) j)
          sum_turn_le_one := N.sum_turn_le_one }
@[simp, grind =] theorem residualIntersection_turn (N : RoadIntersection ι κ) (P : Set ι) :
    (residualIntersection N P).turn = N.turn := rfl
@[simp, grind =] theorem residualIntersection_sat (N : RoadIntersection ι κ) (P : Set ι) :
    (residualIntersection N P).sat = N.sat := rfl
@[simp, grind =] theorem residualIntersection_qRecv (N : RoadIntersection ι κ) (P : Set ι)
    (j : κ) : (residualIntersection N P).qRecv j =
      N.qRecv j - ∑ i, waterFillFlow (restrictIncoming N P) i j := rfl
@[simp, grind =] theorem residualIntersection_qSend_of_mem (N : RoadIntersection ι κ) (P : Set ι)
    {i : ι} (hi : i ∈ P) : (residualIntersection N P).qSend i = 0 := by
  dsimp [residualIntersection]; exact ite_eq_left hi
@[simp, grind =] theorem residualIntersection_qSend_of_notMem (N : RoadIntersection ι κ)
    (P : Set ι) {i : ι} (hi : i ∉ P) : (residualIntersection N P).qSend i = N.qSend i := by
  dsimp [residualIntersection]; exact ite_eq_right hi
@[simp, grind =] theorem linkDemandCap_residualIntersection_of_mem (N : RoadIntersection ι κ)
    (P : Set ι) {i : ι} (hi : i ∈ P) : linkDemandCap (residualIntersection N P) i = 0 :=
  le_antisymm ((linkDemandCap_le_qSend _ i).trans_eq (residualIntersection_qSend_of_mem N P hi))
    (linkDemandCap_nonneg _ i)
@[simp, grind =] theorem linkDemandCap_residualIntersection_of_notMem (N : RoadIntersection ι κ)
    (P : Set ι) {i : ι} (hi : i ∉ P) :
    linkDemandCap (residualIntersection N P) i = linkDemandCap N i := by
  simp [linkDemandCap_def, hi]
@[simp, grind =] theorem waterFill_residualIntersection_of_mem (N : RoadIntersection ι κ)
    (P : Set ι) {i : ι} (hi : i ∈ P) : waterFill (residualIntersection N P) i = 0 :=
  le_antisymm
    ((waterFill_le_demandCap _ i).trans_eq (linkDemandCap_residualIntersection_of_mem N P hi))
    (waterFill_nonneg _ i)

/-- Two-stage priority Tampère–Jabari water-filling outflow rate: allocates outgoing supplies first
among prioritized incoming links `P` via `waterFill (restrictIncoming N P)`, and then allocates
residual supplies among the remaining incoming links via `waterFill (residualIntersection N P)`. -/
noncomputable def priorityWaterFill (N : RoadIntersection ι κ) (P : Set ι) (i : ι) : ℝ :=
  waterFill (restrictIncoming N P) i + waterFill (residualIntersection N P) i
lemma priorityWaterFill_def (N : RoadIntersection ι κ) (P : Set ι) (i : ι) :
    priorityWaterFill N P i =
      waterFill (restrictIncoming N P) i + waterFill (residualIntersection N P) i := rfl

/-- Movement-level road-traffic flow rate $q_{ij}^{[r]} = e_{ij}^{[r]} q_i^{[r]}$ under
`priorityWaterFill`. -/
noncomputable def priorityWaterFillFlow (N : RoadIntersection ι κ) (P : Set ι)
    (i : ι) (j : κ) : ℝ := N.turn i j * priorityWaterFill N P i
@[simp, grind =] theorem priorityWaterFillFlow_apply (N : RoadIntersection ι κ) (P : Set ι)
    (i : ι) (j : κ) : priorityWaterFillFlow N P i j = N.turn i j * priorityWaterFill N P i := rfl
private lemma priorityWaterFillFlow_eq_add (N : RoadIntersection ι κ) (P : Set ι)
    (i : ι) (j : κ) : priorityWaterFillFlow N P i j =
      waterFillFlow (restrictIncoming N P) i j + waterFillFlow (residualIntersection N P) i j := by
  simp [priorityWaterFill_def, mul_add]
private lemma sum_priorityWaterFillFlow_eq_add (N : RoadIntersection ι κ) (P : Set ι) (j : κ) :
    ∑ i, priorityWaterFillFlow N P i j = (∑ i, waterFillFlow (restrictIncoming N P) i j) +
      ∑ i, waterFillFlow (residualIntersection N P) i j := by
  simp_rw [priorityWaterFillFlow_eq_add, Finset.sum_add_distrib]

/-- Set of incoming links with strictly positive turning fraction toward at least one outgoing link
in `Otram`. -/
def incomingToOutgoing (N : RoadIntersection ι κ) (Otram : Set κ) : Set ι :=
  {i : ι | ∃ j ∈ Otram, 0 < N.turn i j}
@[simp, grind =] theorem mem_incomingToOutgoing_iff (N : RoadIntersection ι κ) (Otram : Set κ)
    (i : ι) : i ∈ incomingToOutgoing N Otram ↔ ∃ j ∈ Otram, 0 < N.turn i j := Iff.rfl
@[simp, grind =] theorem incomingToOutgoing_empty (N : RoadIntersection ι κ) :
    incomingToOutgoing N ∅ = ∅ := by ext i; simp

/-- Two-stage tram-priority road water-filling allocation: prioritizes all incoming links turning
into tram-bearing outgoing links `Otram` (`incomingToOutgoing N Otram`) in the first stage and
distributes residual supplies to the remaining incoming links in the second stage. -/
noncomputable def tramPriorityWaterFill (N : RoadIntersection ι κ) (Otram : Set κ) : ι → ℝ :=
  priorityWaterFill N (incomingToOutgoing N Otram)
lemma tramPriorityWaterFill_def (N : RoadIntersection ι κ) (Otram : Set κ) :
    tramPriorityWaterFill N Otram = priorityWaterFill N (incomingToOutgoing N Otram) := rfl

/-- Movement-level road-traffic flow rate $q_{ij}^{[r]} = e_{ij}^{[r]} q_i^{[r]}$ under
`tramPriorityWaterFill`. -/
noncomputable def tramPriorityWaterFillFlow (N : RoadIntersection ι κ) (Otram : Set κ)
    (i : ι) (j : κ) : ℝ := N.turn i j * tramPriorityWaterFill N Otram i
@[simp, grind =] theorem tramPriorityWaterFillFlow_apply (N : RoadIntersection ι κ) (Otram : Set κ)
    (i : ι) (j : κ) :
    tramPriorityWaterFillFlow N Otram i j = N.turn i j * tramPriorityWaterFill N Otram i := rfl

/-- On prioritized incoming links `i ∈ P`, `priorityWaterFill N P i` equals the first-stage
allocation `waterFill (restrictIncoming N P) i`. -/
theorem priorityWaterFill_of_mem (N : RoadIntersection ι κ) (P : Set ι) {i : ι} (hi : i ∈ P) :
    priorityWaterFill N P i = waterFill (restrictIncoming N P) i := by
  rw [priorityWaterFill_def, waterFill_residualIntersection_of_mem N P hi, add_zero]
/-- On non-prioritized incoming links `i ∉ P`, `priorityWaterFill N P i` equals the second-stage
residual allocation `waterFill (residualIntersection N P) i`. -/
theorem priorityWaterFill_of_notMem (N : RoadIntersection ι κ) (P : Set ι) {i : ι} (hi : i ∉ P) :
    priorityWaterFill N P i = waterFill (residualIntersection N P) i := by
  rw [priorityWaterFill_def, waterFill_restrictIncoming_of_notMem N P hi, zero_add]
/-- With an empty priority set `∅`, two-stage `priorityWaterFill` reduces to `waterFill`. -/
@[simp] theorem priorityWaterFill_empty (N : RoadIntersection ι κ) :
    priorityWaterFill N ∅ = waterFill N := by
  have hres : residualIntersection N ∅ = N := by ext i j <;> simp
  ext i; rw [priorityWaterFill_of_notMem N ∅ (Set.notMem_empty i), hres]
/-- With the full priority set `Set.univ`, two-stage `priorityWaterFill` reduces to `waterFill`. -/
@[simp] theorem priorityWaterFill_univ (N : RoadIntersection ι κ) :
    priorityWaterFill N Set.univ = waterFill N := by
  have hrest : restrictIncoming N Set.univ = N := by ext i j <;> simp
  ext i; rw [priorityWaterFill_of_mem N Set.univ (Set.mem_univ i), hrest]
/-- With no tram-bearing outgoing links (`Otram = ∅`), `tramPriorityWaterFill` equals `waterFill`.
-/
@[simp] theorem tramPriorityWaterFill_empty (N : RoadIntersection ι κ) :
    tramPriorityWaterFill N ∅ = waterFill N := by simp [tramPriorityWaterFill_def]

/-- Total outflow rates under `priorityWaterFill` are nonnegative. -/
theorem priorityWaterFill_nonneg (N : RoadIntersection ι κ) (P : Set ι) (i : ι) :
    0 ≤ priorityWaterFill N P i := add_nonneg (waterFill_nonneg _ i) (waterFill_nonneg _ i)
/-- Movement flow rates under `priorityWaterFillFlow` are nonnegative. -/
theorem priorityWaterFillFlow_nonneg (N : RoadIntersection ι κ) (P : Set ι) (i : ι) (j : κ) :
    0 ≤ priorityWaterFillFlow N P i j :=
  mul_nonneg (N.turn_nonneg i j) (priorityWaterFill_nonneg N P i)
/-- `priorityWaterFill N P i` never exceeds `linkDemandCap N i`. -/
theorem priorityWaterFill_le_demandCap (N : RoadIntersection ι κ) (P : Set ι) (i : ι) :
    priorityWaterFill N P i ≤ linkDemandCap N i := by
  by_cases hi : i ∈ P
  · rw [priorityWaterFill_of_mem N P hi, ← linkDemandCap_restrictIncoming_of_mem N P hi]
    exact waterFill_le_demandCap _ i
  · rw [priorityWaterFill_of_notMem N P hi, ← linkDemandCap_residualIntersection_of_notMem N P hi]
    exact waterFill_le_demandCap _ i
/-- `priorityWaterFill N P i` never exceeds the incoming sending demand `N.qSend i`. -/
theorem priorityWaterFill_le_qSend (N : RoadIntersection ι κ) (P : Set ι) (i : ι) :
    priorityWaterFill N P i ≤ N.qSend i :=
  (priorityWaterFill_le_demandCap N P i).trans (linkDemandCap_le_qSend N i)
/-- Every movement flow rate `priorityWaterFillFlow N P i j` respects `N.sat i j`. -/
theorem priorityWaterFillFlow_le_sat (N : RoadIntersection ι κ) (P : Set ι) (i : ι) (j : κ) :
    priorityWaterFillFlow N P i j ≤ N.sat i j :=
  ((le_linkDemandCap_iff N i (priorityWaterFill N P i)).mp
    (priorityWaterFill_le_demandCap N P i)).2 j

/-- Aggregate inflow into every outgoing link `j` under `priorityWaterFill` respects `N.qRecv j`. -/
theorem priorityWaterFill_supply_feasible (N : RoadIntersection ι κ) (P : Set ι) (j : κ) :
    ∑ i, priorityWaterFillFlow N P i j ≤ N.qRecv j := by
  rw [sum_priorityWaterFillFlow_eq_add]
  have h₂ := waterFill_supply_feasible (residualIntersection N P) j
  rw [residualIntersection_qRecv] at h₂; linarith

/-- Holding-free principle for two-stage `priorityWaterFill`: whenever an incoming link `i`
discharges strictly less than `linkDemandCap N i`, at least one outgoing link `j` with
`0 < N.turn i j` has its receiving supply `N.qRecv j` completely exhausted. -/
theorem priorityWaterFill_holding_free (N : RoadIntersection ι κ) (P : Set ι) {i : ι}
    (hlt : priorityWaterFill N P i < linkDemandCap N i) :
    ∃ j : κ, 0 < N.turn i j ∧ ∑ i', priorityWaterFillFlow N P i' j = N.qRecv j := by
  by_cases hi : i ∈ P
  · rw [priorityWaterFill_of_mem N P hi, ← linkDemandCap_restrictIncoming_of_mem N P hi] at hlt
    obtain ⟨j, hturn, hexh₁⟩ := waterFill_holding_free (restrictIncoming N P) hlt
    refine ⟨j, hturn, le_antisymm (priorityWaterFill_supply_feasible N P j) ?_⟩
    rw [sum_priorityWaterFillFlow_eq_add]; rw [restrictIncoming_qRecv] at hexh₁
    linarith [Finset.sum_nonneg fun i' (_ : i' ∈ Finset.univ) ↦
      waterFillFlow_nonneg (residualIntersection N P) i' j]
  · rw [priorityWaterFill_of_notMem N P hi,
      ← linkDemandCap_residualIntersection_of_notMem N P hi] at hlt
    obtain ⟨j, hturn, hexh₂⟩ := waterFill_holding_free (residualIntersection N P) hlt
    rw [residualIntersection_turn] at hturn; rw [residualIntersection_qRecv] at hexh₂
    exact ⟨j, hturn, by rw [sum_priorityWaterFillFlow_eq_add]; linarith⟩

/-- Demand invariance principle for two-stage `priorityWaterFill`: increasing sending demands on
supply-constrained incoming links leaves the two-stage allocation unchanged. -/
theorem priorityWaterFill_demand_invariant {N N' : RoadIntersection ι κ} {P : Set ι}
    (hturn : N'.turn = N.turn) (hsat : N'.sat = N.sat) (hqRecv : N'.qRecv = N.qRecv)
    (hle : ∀ i, N.qSend i ≤ N'.qSend i)
    (hTight : ∀ i, N'.qSend i = N.qSend i ∨ priorityWaterFill N P i < linkDemandCap N i) :
    priorityWaterFill N' P = priorityWaterFill N P := by
  have hStage₁ : waterFill (restrictIncoming N' P) = waterFill (restrictIncoming N P) := by
    refine waterFill_demand_invariant hturn hsat hqRecv
      (fun i ↦ by by_cases hi : i ∈ P <;> simp [hi, hle i]) fun i ↦ ?_
    by_cases hi : i ∈ P
    · refine (hTight i).imp (fun heq ↦ by simp [hi, heq]) fun hlt ↦ ?_
      rwa [priorityWaterFill_of_mem N P hi, ← linkDemandCap_restrictIncoming_of_mem N P hi] at hlt
    · exact Or.inl (by simp [hi])
  have hqRecv_res : (residualIntersection N' P).qRecv = (residualIntersection N P).qRecv := by
    ext j; simp [residualIntersection_qRecv, hqRecv, hturn, hStage₁]
  have hStage₂ : waterFill (residualIntersection N' P) = waterFill (residualIntersection N P) := by
    refine waterFill_demand_invariant hturn hsat hqRecv_res
      (fun i ↦ by by_cases hi : i ∈ P <;> simp [hi, hle i]) fun i ↦ ?_
    by_cases hi : i ∈ P
    · exact Or.inl (by simp [hi])
    · refine (hTight i).imp (fun heq ↦ by simp [hi, heq]) fun hlt ↦ ?_
      rwa [priorityWaterFill_of_notMem N P hi,
        ← linkDemandCap_residualIntersection_of_notMem N P hi] at hlt
  ext i; simp [priorityWaterFill_def, hStage₁, hStage₂]

/-- Supply invariance principle for two-stage `priorityWaterFill`: increasing outgoing supplies on
links with strictly positive residual supply after both stages leaves the two-stage allocation
unchanged. -/
theorem priorityWaterFill_supply_invariant {N N' : RoadIntersection ι κ} {P : Set ι}
    (hturn : N'.turn = N.turn) (hsat : N'.sat = N.sat) (hqSend : N'.qSend = N.qSend)
    (hle : ∀ j, N.qRecv j ≤ N'.qRecv j)
    (hSlack : ∀ j, N'.qRecv j = N.qRecv j ∨ ∑ i, priorityWaterFillFlow N P i j < N.qRecv j) :
    priorityWaterFill N' P = priorityWaterFill N P := by
  have hqSend₁ : (restrictIncoming N' P).qSend = (restrictIncoming N P).qSend := by
    ext i; by_cases hi : i ∈ P <;> simp [hi, hqSend]
  have hStage₁ : waterFill (restrictIncoming N' P) = waterFill (restrictIncoming N P) := by
    refine waterFill_supply_invariant hturn hsat hqSend₁ hle fun j ↦ (hSlack j).imp id fun hlt ↦ ?_
    rw [sum_priorityWaterFillFlow_eq_add] at hlt
    exact lt_of_le_of_lt (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ ↦ waterFillFlow_nonneg _ i j)) hlt
  have hqSend₂ : (residualIntersection N' P).qSend = (residualIntersection N P).qSend := by
    ext i; by_cases hi : i ∈ P <;> simp [hi, hqSend]
  have hStage₂ : waterFill (residualIntersection N' P) = waterFill (residualIntersection N P) := by
    refine waterFill_supply_invariant hturn hsat hqSend₂
      (fun j ↦ by simp [residualIntersection_qRecv, hturn, hStage₁, hle j]) fun j ↦ ?_
    refine (hSlack j).imp (fun heq ↦ by simp [residualIntersection_qRecv, heq, hturn, hStage₁])
      fun hlt ↦ ?_
    rw [sum_priorityWaterFillFlow_eq_add] at hlt; rw [residualIntersection_qRecv]; linarith
  ext i; simp [priorityWaterFill_def, hStage₁, hStage₂]

/-- Total outflow rates under `tramPriorityWaterFill` are nonnegative. -/
theorem tramPriorityWaterFill_nonneg (N : RoadIntersection ι κ) (Otram : Set κ) (i : ι) :
    0 ≤ tramPriorityWaterFill N Otram i :=
  priorityWaterFill_nonneg N (incomingToOutgoing N Otram) i
/-- Movement flow rates under `tramPriorityWaterFillFlow` are nonnegative. -/
theorem tramPriorityWaterFillFlow_nonneg (N : RoadIntersection ι κ) (Otram : Set κ)
    (i : ι) (j : κ) : 0 ≤ tramPriorityWaterFillFlow N Otram i j :=
  priorityWaterFillFlow_nonneg N (incomingToOutgoing N Otram) i j
/-- `tramPriorityWaterFill N Otram i` never exceeds `linkDemandCap N i`. -/
theorem tramPriorityWaterFill_le_demandCap (N : RoadIntersection ι κ) (Otram : Set κ) (i : ι) :
    tramPriorityWaterFill N Otram i ≤ linkDemandCap N i :=
  priorityWaterFill_le_demandCap N (incomingToOutgoing N Otram) i
/-- `tramPriorityWaterFill N Otram i` never exceeds `N.qSend i`. -/
theorem tramPriorityWaterFill_le_qSend (N : RoadIntersection ι κ) (Otram : Set κ) (i : ι) :
    tramPriorityWaterFill N Otram i ≤ N.qSend i :=
  priorityWaterFill_le_qSend N (incomingToOutgoing N Otram) i
/-- Every movement flow rate `tramPriorityWaterFillFlow N Otram i j` respects `N.sat i j`. -/
theorem tramPriorityWaterFillFlow_le_sat (N : RoadIntersection ι κ) (Otram : Set κ)
    (i : ι) (j : κ) : tramPriorityWaterFillFlow N Otram i j ≤ N.sat i j :=
  priorityWaterFillFlow_le_sat N (incomingToOutgoing N Otram) i j
/-- Aggregate inflow into every outgoing link `j` under `tramPriorityWaterFill` respects
`N.qRecv j`. -/
theorem tramPriorityWaterFill_supply_feasible (N : RoadIntersection ι κ) (Otram : Set κ) (j : κ) :
    ∑ i, tramPriorityWaterFillFlow N Otram i j ≤ N.qRecv j :=
  priorityWaterFill_supply_feasible N (incomingToOutgoing N Otram) j
/-- Holding-free principle for `tramPriorityWaterFill`: any incoming link strictly below
`linkDemandCap N i` turns into at least one outgoing link whose receiving supply `N.qRecv j` is
completely exhausted. -/
theorem tramPriorityWaterFill_holding_free (N : RoadIntersection ι κ) (Otram : Set κ) {i : ι}
    (hlt : tramPriorityWaterFill N Otram i < linkDemandCap N i) :
    ∃ j : κ, 0 < N.turn i j ∧ ∑ i', tramPriorityWaterFillFlow N Otram i' j = N.qRecv j :=
  priorityWaterFill_holding_free N (incomingToOutgoing N Otram) hlt

/-- Demand invariance principle for `tramPriorityWaterFill`: increasing sending demands on
supply-constrained incoming links leaves the tram-priority allocation unchanged. -/
theorem tramPriorityWaterFill_demand_invariant {N N' : RoadIntersection ι κ} {Otram : Set κ}
    (hturn : N'.turn = N.turn) (hsat : N'.sat = N.sat) (hqRecv : N'.qRecv = N.qRecv)
    (hle : ∀ i, N.qSend i ≤ N'.qSend i)
    (hTight : ∀ i, N'.qSend i = N.qSend i ∨ tramPriorityWaterFill N Otram i < linkDemandCap N i) :
    tramPriorityWaterFill N' Otram = tramPriorityWaterFill N Otram := by
  have hP : incomingToOutgoing N' Otram = incomingToOutgoing N Otram := by ext i; simp [hturn]
  rw [tramPriorityWaterFill_def, tramPriorityWaterFill_def, hP]
  exact priorityWaterFill_demand_invariant hturn hsat hqRecv hle hTight

/-- Supply invariance principle for `tramPriorityWaterFill`: increasing outgoing supplies on links
with strictly positive residual supply leaves the tram-priority allocation unchanged. -/
theorem tramPriorityWaterFill_supply_invariant {N N' : RoadIntersection ι κ} {Otram : Set κ}
    (hturn : N'.turn = N.turn) (hsat : N'.sat = N.sat) (hqSend : N'.qSend = N.qSend)
    (hle : ∀ j, N.qRecv j ≤ N'.qRecv j)
    (hSlack : ∀ j,
      N'.qRecv j = N.qRecv j ∨ ∑ i, tramPriorityWaterFillFlow N Otram i j < N.qRecv j) :
    tramPriorityWaterFill N' Otram = tramPriorityWaterFill N Otram := by
  have hP : incomingToOutgoing N' Otram = incomingToOutgoing N Otram := by ext i; simp [hturn]
  rw [tramPriorityWaterFill_def, tramPriorityWaterFill_def, hP]
  exact priorityWaterFill_supply_invariant hturn hsat hqSend hle hSlack

end PriorityWaterFill

/-! ### Cumulative outflow and inflow integrals (Algorithm 1 Step 8) -/

section CumulativeFlows

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Cumulative road-traffic outflow `N_i^{[r]}(L_i, t) = ∑ j, ∫ τ in 0..t, q_{ij}^{[r]}(τ) dτ`
leaving incoming link `i` up to time `t` under a time-indexed family of intersections `N`. -/
noncomputable def cumulativeRoadOutflow (N : ℝ → RoadIntersection ι κ) (i : ι) (t : ℝ) : ℝ :=
  ∑ j, ∫ τ in (0 : ℝ)..t, waterFillFlow (N τ) i j
/-- Unfolding equation for `cumulativeRoadOutflow`. -/
theorem cumulativeRoadOutflow_def (N : ℝ → RoadIntersection ι κ) (i : ι) (t : ℝ) :
    cumulativeRoadOutflow N i t = ∑ j, ∫ τ in (0 : ℝ)..t, waterFillFlow (N τ) i j := rfl

/-- Cumulative road-traffic inflow `N_j^{[r]}(0, t) = ∑ i, ∫ τ in 0..t, q_{ij}^{[r]}(τ) dτ`
entering outgoing link `j` up to time `t` under a time-indexed family of intersections `N`. -/
noncomputable def cumulativeRoadInflow (N : ℝ → RoadIntersection ι κ) (j : κ) (t : ℝ) : ℝ :=
  ∑ i, ∫ τ in (0 : ℝ)..t, waterFillFlow (N τ) i j
/-- Unfolding equation for `cumulativeRoadInflow`. -/
theorem cumulativeRoadInflow_def (N : ℝ → RoadIntersection ι κ) (j : κ) (t : ℝ) :
    cumulativeRoadInflow N j t = ∑ i, ∫ τ in (0 : ℝ)..t, waterFillFlow (N τ) i j := rfl

/-- Exact cumulative intersection flow conservation: total cumulative inflow across all outgoing
links equals total cumulative outflow across all incoming links. -/
theorem cumulativeRoad_conservation (N : ℝ → RoadIntersection ι κ) (t : ℝ) :
    ∑ j, cumulativeRoadInflow N j t = ∑ i, cumulativeRoadOutflow N i t := by
  simp only [cumulativeRoadInflow_def, cumulativeRoadOutflow_def]; exact Finset.sum_comm

/-- Nonnegativity of `cumulativeRoadOutflow` at nonnegative times `0 ≤ t`. -/
theorem cumulativeRoadOutflow_nonneg (N : ℝ → RoadIntersection ι κ) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cumulativeRoadOutflow N i t := by
  rw [cumulativeRoadOutflow_def]
  exact Finset.sum_nonneg fun j _ ↦
    intervalIntegral.integral_nonneg ht fun τ _ ↦ waterFillFlow_nonneg (N τ) i j

/-- Nonnegativity of `cumulativeRoadInflow` at nonnegative times `0 ≤ t`. -/
theorem cumulativeRoadInflow_nonneg (N : ℝ → RoadIntersection ι κ) (j : κ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cumulativeRoadInflow N j t := by
  rw [cumulativeRoadInflow_def]
  exact Finset.sum_nonneg fun i _ ↦
    intervalIntegral.integral_nonneg ht fun τ _ ↦ waterFillFlow_nonneg (N τ) i j

/-- Under integrable movement flows and unit turning sums `∑ j, (N τ).turn i j = 1`, the
cumulative outflow of incoming link `i` equals `∫ τ in 0..t, waterFill (N τ) i`. -/
theorem cumulativeRoadOutflow_eq_integral_waterFill (N : ℝ → RoadIntersection ι κ) (i : ι) (t : ℝ)
    (hint : ∀ j, IntervalIntegrable (fun τ ↦ waterFillFlow (N τ) i j) volume 0 t)
    (hturn : ∀ τ ∈ Set.uIcc 0 t, ∑ j, (N τ).turn i j = 1) :
    cumulativeRoadOutflow N i t = ∫ τ in (0 : ℝ)..t, waterFill (N τ) i := by
  rw [cumulativeRoadOutflow_def, ← intervalIntegral.integral_finsetSum fun j _ ↦ hint j]
  exact intervalIntegral.integral_congr fun τ hτ ↦ by
    simp_rw [waterFillFlow_apply, ← Finset.sum_mul, hturn τ hτ, one_mul]

/-- Under integrable movement flows and `0 ≤ t`, cumulative inflow into outgoing link `j` never
exceeds the integrated supply rate `∫ τ in 0..t, (N τ).qRecv j`. -/
theorem cumulativeRoadInflow_le_integral_qRecv (N : ℝ → RoadIntersection ι κ) (j : κ) {t : ℝ}
    (ht : 0 ≤ t) (hint : ∀ i, IntervalIntegrable (fun τ ↦ waterFillFlow (N τ) i j) volume 0 t)
    (hrecv : IntervalIntegrable (fun τ ↦ (N τ).qRecv j) volume 0 t) :
    cumulativeRoadInflow N j t ≤ ∫ τ in (0 : ℝ)..t, (N τ).qRecv j := by
  have hsum : IntervalIntegrable (fun τ ↦ ∑ i, waterFillFlow (N τ) i j) volume 0 t := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ ↦ hint i
  rw [cumulativeRoadInflow_def, ← intervalIntegral.integral_finsetSum fun i _ ↦ hint i]
  exact intervalIntegral.integral_mono_on ht hsum hrecv fun τ _ ↦ waterFill_supply_feasible (N τ) j

/-- Cumulative road-traffic outflow leaving incoming link `i` up to time `t` under two-stage
tram-priority water-filling with time-varying tram-priority outgoing sets `Otram τ`. -/
noncomputable def tramPriorityCumulativeOutflow (N : ℝ → RoadIntersection ι κ)
    (Otram : ℝ → Set κ) (i : ι) (t : ℝ) : ℝ :=
  ∑ j, ∫ τ in (0 : ℝ)..t, tramPriorityWaterFillFlow (N τ) (Otram τ) i j

/-- Unfolding equation for `tramPriorityCumulativeOutflow`. -/
theorem tramPriorityCumulativeOutflow_def (N : ℝ → RoadIntersection ι κ)
    (Otram : ℝ → Set κ) (i : ι) (t : ℝ) :
    tramPriorityCumulativeOutflow N Otram i t =
      ∑ j, ∫ τ in (0 : ℝ)..t, tramPriorityWaterFillFlow (N τ) (Otram τ) i j := rfl

/-- Cumulative road-traffic inflow entering outgoing link `j` up to time `t` under two-stage
tram-priority water-filling with time-varying tram-priority outgoing sets `Otram τ`. -/
noncomputable def tramPriorityCumulativeInflow (N : ℝ → RoadIntersection ι κ)
    (Otram : ℝ → Set κ) (j : κ) (t : ℝ) : ℝ :=
  ∑ i, ∫ τ in (0 : ℝ)..t, tramPriorityWaterFillFlow (N τ) (Otram τ) i j

/-- Unfolding equation for `tramPriorityCumulativeInflow`. -/
theorem tramPriorityCumulativeInflow_def (N : ℝ → RoadIntersection ι κ)
    (Otram : ℝ → Set κ) (j : κ) (t : ℝ) :
    tramPriorityCumulativeInflow N Otram j t =
      ∑ i, ∫ τ in (0 : ℝ)..t, tramPriorityWaterFillFlow (N τ) (Otram τ) i j := rfl

/-- With no tram-priority outgoing links (`Otram ≡ ∅`), `tramPriorityCumulativeOutflow` reduces to
`cumulativeRoadOutflow`. -/
@[simp] theorem tramPriorityCumulativeOutflow_empty (N : ℝ → RoadIntersection ι κ) (i : ι)
    (t : ℝ) : tramPriorityCumulativeOutflow N (fun _ ↦ ∅) i t = cumulativeRoadOutflow N i t := by
  simp [tramPriorityCumulativeOutflow_def, cumulativeRoadOutflow_def]

/-- With no tram-priority outgoing links (`Otram ≡ ∅`), `tramPriorityCumulativeInflow` reduces to
`cumulativeRoadInflow`. -/
@[simp] theorem tramPriorityCumulativeInflow_empty (N : ℝ → RoadIntersection ι κ) (j : κ)
    (t : ℝ) : tramPriorityCumulativeInflow N (fun _ ↦ ∅) j t = cumulativeRoadInflow N j t := by
  simp [tramPriorityCumulativeInflow_def, cumulativeRoadInflow_def]

/-- Exact cumulative intersection flow conservation under `tramPriorityWaterFillFlow`: total
cumulative inflow across outgoing links equals total cumulative outflow across incoming links. -/
theorem tramPriorityCumulative_conservation (N : ℝ → RoadIntersection ι κ) (Otram : ℝ → Set κ)
    (t : ℝ) :
    ∑ j, tramPriorityCumulativeInflow N Otram j t =
      ∑ i, tramPriorityCumulativeOutflow N Otram i t := by
  simp only [tramPriorityCumulativeInflow_def, tramPriorityCumulativeOutflow_def]
  exact Finset.sum_comm

/-- Nonnegativity of `tramPriorityCumulativeOutflow` at nonnegative times `0 ≤ t`. -/
theorem tramPriorityCumulativeOutflow_nonneg (N : ℝ → RoadIntersection ι κ) (Otram : ℝ → Set κ)
    (i : ι) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ tramPriorityCumulativeOutflow N Otram i t := by
  rw [tramPriorityCumulativeOutflow_def]
  exact Finset.sum_nonneg fun j _ ↦
    intervalIntegral.integral_nonneg ht fun τ _ ↦
      tramPriorityWaterFillFlow_nonneg (N τ) (Otram τ) i j

/-- Nonnegativity of `tramPriorityCumulativeInflow` at nonnegative times `0 ≤ t`. -/
theorem tramPriorityCumulativeInflow_nonneg (N : ℝ → RoadIntersection ι κ) (Otram : ℝ → Set κ)
    (j : κ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ tramPriorityCumulativeInflow N Otram j t := by
  rw [tramPriorityCumulativeInflow_def]
  exact Finset.sum_nonneg fun i _ ↦
    intervalIntegral.integral_nonneg ht fun τ _ ↦
      tramPriorityWaterFillFlow_nonneg (N τ) (Otram τ) i j

/-- Under integrable movement flows and unit turning sums `∑ j, (N τ).turn i j = 1`,
`tramPriorityCumulativeOutflow` equals `∫ τ in 0..t, tramPriorityWaterFill (N τ) (Otram τ) i`. -/
theorem tramPriorityCumulativeOutflow_eq_integral (N : ℝ → RoadIntersection ι κ)
    (Otram : ℝ → Set κ) (i : ι) (t : ℝ)
    (hint : ∀ j,
      IntervalIntegrable (fun τ ↦ tramPriorityWaterFillFlow (N τ) (Otram τ) i j) volume 0 t)
    (hturn : ∀ τ ∈ Set.uIcc 0 t, ∑ j, (N τ).turn i j = 1) :
    tramPriorityCumulativeOutflow N Otram i t =
      ∫ τ in (0 : ℝ)..t, tramPriorityWaterFill (N τ) (Otram τ) i := by
  rw [tramPriorityCumulativeOutflow_def, ← intervalIntegral.integral_finsetSum fun j _ ↦ hint j]
  exact intervalIntegral.integral_congr fun τ hτ ↦ by
    simp_rw [tramPriorityWaterFillFlow_apply, ← Finset.sum_mul, hturn τ hτ, one_mul]

/-- Under integrable movement flows and `0 ≤ t`, `tramPriorityCumulativeInflow` into outgoing link
`j` never exceeds `∫ τ in 0..t, (N τ).qRecv j`. -/
theorem tramPriorityCumulativeInflow_le_integral_qRecv (N : ℝ → RoadIntersection ι κ)
    (Otram : ℝ → Set κ) (j : κ) {t : ℝ} (ht : 0 ≤ t)
    (hint : ∀ i,
      IntervalIntegrable (fun τ ↦ tramPriorityWaterFillFlow (N τ) (Otram τ) i j) volume 0 t)
    (hrecv : IntervalIntegrable (fun τ ↦ (N τ).qRecv j) volume 0 t) :
    tramPriorityCumulativeInflow N Otram j t ≤ ∫ τ in (0 : ℝ)..t, (N τ).qRecv j := by
  have hsum : IntervalIntegrable
      (fun τ ↦ ∑ i, tramPriorityWaterFillFlow (N τ) (Otram τ) i j) volume 0 t := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ ↦ hint i
  rw [tramPriorityCumulativeInflow_def, ← intervalIntegral.integral_finsetSum fun i _ ↦ hint i]
  exact intervalIntegral.integral_mono_on ht hsum hrecv fun τ _ ↦
    tramPriorityWaterFill_supply_feasible (N τ) (Otram τ) j

end CumulativeFlows

end Papers.arxiv_2607_07152
