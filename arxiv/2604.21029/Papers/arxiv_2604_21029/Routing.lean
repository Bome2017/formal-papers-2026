module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Emil Korladinov, Antonin Novak,
   Zdeněk Hanzálek, Erik Sonntag, František Štěpánek, "Integrated packing, placement,
   scheduling, and routing of personalized production: a pharmaceutical Industry 4.0 use-case
   with a planar transport system", arXiv:2604.21029 (v1), https://arxiv.org/abs/2604.21029.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21029.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Routing, Resting Sites MIS, Assignment ILP, Conflict Resolution DAG, and Schedule Merging

Formalization of Section 7 of Korladinov, Novák, Hanzálek, Sonntag, and
Štěpánek (`arXiv:2604.21029v1`), covering all four components of the planar transport routing
methodology under standard Lean axioms:

1. **Resting Sites Generation (Section 7.1, Figures 10–11, `figs/mover_rotation.tex`,
   `figs/mis_layout.tex`)**:
   - Geometric clearance inequality for a $180^\circ$ rotating mover (`mover_rotation_clearance`).
   - Candidate resting sites `CandidateRestingSite H` on shared orthogonal tile boundaries, the
     mutual-exclusion conflict graph `restingSiteConflictGraph H I` (forbidding two sites on any
     dispensing tile and forbidding perpendicular pairs on interface tiles), degree bounds
     (`card_incident_dispensing_le_one`, `card_incident_interface_le_two`), double-counting
     independence-number upper bound (`two_mul_card_le_of_isIndepSet`,
     `restingSiteConflictGraph_indepNum_le`), and exact verification of the 9-site maximum
     independent set on the $4 \times 4 \sim 2$ layout in Figure 11 (,
     `figMis_indepNum_eq_nine`).
2. **Resting Sites Assignment ILP (Section 7.2, Figure 12, `figs/rest_site_gen.tex`)**:
   - Idle-transit detection (`hasIdlePeriod`), binary ILP feasibility `RestingSiteILPFeasible` for
     site-dependent resting-window overlaps `overlaps : R → W → W → Prop`, objective
     `restingSiteILPObj`, and exact equivalence with conflict-free transit-to-site assignments
     (`restingSiteILPFeasible_iff_exists_unique_assign`,
     `restingSiteILPFeasible_iff_exists_assign`).
3. **Conflict Resolution DAG and Longest-Path Adjustment (Section 7.3, Figure 13,
   `figs/sched_to_graph.tex`)**:
   - General weighted finite DAG earliest-start longest-path theory on canonical `Digraph V` and
     `Digraph.IsAcyclic` (`wellFounded_adj_of_isAcyclic`, `dagLongestPath`,
     `dagLongestPath_eq_sup`, `dagLongestPath_of_isSource`, `dagLongestPath_feasible`,
     `dagLongestPath_le_of_feasible`, `dagLongestPath_unique`, `dagLongestPath_mono_weight`).
   - Instantiation on the schedule conflict DAG `scheduleConflictDag` over `Option K` with virtual
     source `none`, proving rank-based acyclicity (`scheduleConflictDag_isAcyclic`), feasibility
     and makespan optimality (`scheduleDagStart_feasible`, `scheduleDag_makespan_minimal`),
     monotonicity under interruption updates (`scheduleDag_makespan_mono_interruptions`,
     `scheduleDag_makespan_le_update_interruptions`), fixed-point invariance of start times and
     makespan (`scheduleDagStart_interruptions_fixed_point`,
     `scheduleDag_interruptions_fixed_point`), and finite-step stabilization for bounded monotone
     interruption updates (`exists_scheduleDag_interruptions_stabilizes`).
4. **DAG-based Schedule Merging (Section 7.4)**:
   - Forward cross-batch merging `mergedScheduleDag` on `V₁ ⊕ V₂`, acyclicity preservation on
     arbitrary vertex types (`mergedScheduleDag_isAcyclic`), invariance of batch-1 earliest start
     times (`dagLongestPath_merged_inl`), cross-batch and batch-2 precedence satisfaction, and
     joint optimality (`dagLongestPath_merged_minimal`), together with the concrete terminal-to-
     initial transit and shared-tile cross-edge construction (`batchCrossAdj`).

## Source correspondence

- `main_arxiv.tex` (`arXiv:2604.21029v1`), Section 7
  (lines 1061–1104): Subsections 7.1, 7.2, 7.3, and 7.4.
- Compiled Figures 10–13: `figs/mover_rotation.tex`
  (Figure 10, ), `figs/mis_layout.tex`
  (Figure 11, , ), `figs/rest_site_gen.tex`
  (Figure 12, ), and `figs/sched_to_graph.tex`
  (Figure 13, ).

## Formalization Notes

None in Section 7.
-/

@[expose] public section

namespace Papers.arxiv_2604_21029

/-! ### Part 1: Resting Sites Generation (Maximum Independent Set) -/

/-- Geometric clearance for a square mover of side `a` rotating inside a tile of side `2a`:
the inscribed rotation disk of radius `a / √2` leaves strictly more than `a / 2` of edge clearance,
accommodating half of a resting mover along the tile boundary. -/
theorem mover_rotation_clearance {a : ℝ} (ha : 0 < a) :
    a / 2 < 2 * a - 2 * (a / Real.sqrt 2) := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
    nlinarith [hsqrt_pos, hsq]
  have hquot : 2 * (a / Real.sqrt 2) = a * Real.sqrt 2 := by
    field_simp [hsqrt_pos.ne']
    nlinarith [hsq]
  rw [hquot]
  nlinarith

/-- Strict lexicographic order on 2D lattice tile coordinates `ℕ × ℕ`, used to orient each shared
boundary edge uniquely between its two adjacent tiles. -/
def coordLt (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- Definitional unfolding of `coordLt`. -/
lemma coordLt_def (p q : ℕ × ℕ) :
    coordLt p q = (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) := rfl

/-- Characterization of `coordLt`. -/
@[simp] theorem coordLt_iff {p q : ℕ × ℕ} :
    coordLt p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := Iff.rfl

instance instDecidableRelCoordLt : DecidableRel coordLt := fun p q ↦
  inferInstanceAs (Decidable (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

/-- `coordLt` is irreflexive. -/
theorem coordLt_irrefl (p : ℕ × ℕ) : ¬ coordLt p p := by
  simp only [coordLt_iff]
  omega

/-- `coordLt` is asymmetric. -/
theorem coordLt_asymm {p q : ℕ × ℕ} (h : coordLt p q) : ¬ coordLt q p := by
  simp only [coordLt_iff] at h ⊢
  omega

/-- Coordinates related by `coordLt` are distinct. -/
theorem coordLt_ne {p q : ℕ × ℕ} (h : coordLt p q) : p ≠ q := by
  rintro rfl
  exact coordLt_irrefl p h

/-- Finite set of oriented orthogonally adjacent tile pairs inside layout `H`. -/
def candidateRestingSiteFinset (H : Finset (ℕ × ℕ)) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (H ×ˢ H).filter fun e ↦ manhattanDist e.1 e.2 = 1 ∧ coordLt e.1 e.2

/-- Definitional unfolding of `candidateRestingSiteFinset`. -/
lemma candidateRestingSiteFinset_def (H : Finset (ℕ × ℕ)) :
    candidateRestingSiteFinset H =
      (H ×ˢ H).filter fun e ↦ manhattanDist e.1 e.2 = 1 ∧ coordLt e.1 e.2 := rfl

/-- Membership characterization for `candidateRestingSiteFinset`. -/
@[simp] theorem mem_candidateRestingSiteFinset_iff {H : Finset (ℕ × ℕ)}
    {e : (ℕ × ℕ) × (ℕ × ℕ)} :
    e ∈ candidateRestingSiteFinset H ↔
      e.1 ∈ H ∧ e.2 ∈ H ∧ manhattanDist e.1 e.2 = 1 ∧ coordLt e.1 e.2 := by
  simp only [candidateRestingSiteFinset, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- A candidate resting site on layout `H` is the shared boundary edge between two orthogonally
adjacent tiles `e.1, e.2 ∈ H`, canonically oriented with `coordLt e.1 e.2`. -/
def CandidateRestingSite (H : Finset (ℕ × ℕ)) : Type :=
  {e : (ℕ × ℕ) × (ℕ × ℕ) // e.1 ∈ H ∧ e.2 ∈ H ∧ manhattanDist e.1 e.2 = 1 ∧ coordLt e.1 e.2}

/-- Definitional unfolding of `CandidateRestingSite`. -/
lemma candidateRestingSite_def (H : Finset (ℕ × ℕ)) :
    CandidateRestingSite H =
      {e : (ℕ × ℕ) × (ℕ × ℕ) //
        e.1 ∈ H ∧ e.2 ∈ H ∧ manhattanDist e.1 e.2 = 1 ∧ coordLt e.1 e.2} := rfl

instance instDecidableEqCandidateRestingSite (H : Finset (ℕ × ℕ)) :
    DecidableEq (CandidateRestingSite H) :=
  inferInstanceAs (DecidableEq
    {e : (ℕ × ℕ) × (ℕ × ℕ) // e.1 ∈ H ∧ e.2 ∈ H ∧ manhattanDist e.1 e.2 = 1 ∧ coordLt e.1 e.2})

instance instFintypeCandidateRestingSite (H : Finset (ℕ × ℕ)) :
    Fintype (CandidateRestingSite H) where
  elems := (candidateRestingSiteFinset H).attach.map
    { toFun := fun x : {e // e ∈ candidateRestingSiteFinset H} ↦
        ⟨x.1, mem_candidateRestingSiteFinset_iff.mp x.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun s : CandidateRestingSite H ↦ s.1) h) }
  complete e := by
    rw [Finset.mem_map]
    exact ⟨⟨e.1, mem_candidateRestingSiteFinset_iff.mpr e.2⟩, Finset.mem_attach _ _, rfl⟩

/-- The two tiles incident to any candidate resting site are distinct. -/
theorem candidateRestingSite_fst_ne_snd {H : Finset (ℕ × ℕ)} (e : CandidateRestingSite H) :
    e.1.1 ≠ e.1.2 :=
  coordLt_ne e.2.2.2.2

/-- A candidate resting site `e` is incident to tile `c` if `c` is one of its two adjacent tiles. -/
def siteIncident {H : Finset (ℕ × ℕ)} (e : CandidateRestingSite H) (c : ℕ × ℕ) : Prop :=
  c = e.1.1 ∨ c = e.1.2

/-- Definitional unfolding of `siteIncident`. -/
lemma siteIncident_def {H : Finset (ℕ × ℕ)} (e : CandidateRestingSite H) (c : ℕ × ℕ) :
    siteIncident e c = (c = e.1.1 ∨ c = e.1.2) := rfl

/-- Characterization of `siteIncident`. -/
@[simp] theorem siteIncident_iff {H : Finset (ℕ × ℕ)} {e : CandidateRestingSite H}
    {c : ℕ × ℕ} : siteIncident e c ↔ c = e.1.1 ∨ c = e.1.2 := Iff.rfl

instance instDecidableSiteIncident {H : Finset (ℕ × ℕ)} (e : CandidateRestingSite H)
    (c : ℕ × ℕ) : Decidable (siteIncident e c) :=
  inferInstanceAs (Decidable (c = e.1.1 ∨ c = e.1.2))

/-- The tile across resting site `e` from tile `c`. -/
def siteOther {H : Finset (ℕ × ℕ)} (e : CandidateRestingSite H) (c : ℕ × ℕ) : ℕ × ℕ :=
  if c = e.1.1 then e.1.2 else e.1.1

/-- Definitional unfolding of `siteOther`. -/
lemma siteOther_def {H : Finset (ℕ × ℕ)} (e : CandidateRestingSite H) (c : ℕ × ℕ) :
    siteOther e c = if c = e.1.1 then e.1.2 else e.1.1 := rfl

/-- Two candidate resting sites incident to the same tile `c` with the same opposite neighbor
coincide. -/
theorem eq_of_siteIncident_of_siteOther_eq {H : Finset (ℕ × ℕ)} {c : ℕ × ℕ}
    {e₁ e₂ : CandidateRestingSite H} (h₁ : siteIncident e₁ c) (h₂ : siteIncident e₂ c)
    (ho : siteOther e₁ c = siteOther e₂ c) : e₁ = e₂ := by
  apply Subtype.ext
  have hne₁ : e₁.1.1 ≠ e₁.1.2 := candidateRestingSite_fst_ne_snd e₁
  have hne₂ : e₂.1.1 ≠ e₂.1.2 := candidateRestingSite_fst_ne_snd e₂
  have hlt₁ : coordLt e₁.1.1 e₁.1.2 := e₁.2.2.2.2
  have hlt₂ : coordLt e₂.1.1 e₂.1.2 := e₂.2.2.2.2
  rcases h₁ with hc₁ | hc₁ <;> rcases h₂ with hc₂ | hc₂
  · have h1 : siteOther e₁ c = e₁.1.2 := by simp [siteOther_def, hc₁]
    have h2 : siteOther e₂ c = e₂.1.2 := by simp [siteOther_def, hc₂]
    rw [h1, h2] at ho
    exact Prod.ext (hc₁.symm.trans hc₂) ho
  · have h1 : siteOther e₁ c = e₁.1.2 := by simp [siteOther_def, hc₁]
    have h2 : siteOther e₂ c = e₂.1.1 := by simp [siteOther_def, hc₂, hne₂.symm]
    rw [h1, h2] at ho
    have hlt' : coordLt e₂.1.2 e₂.1.1 := by rw [← hc₂, hc₁, ← ho]; exact hlt₁
    exact (coordLt_asymm hlt₂ hlt').elim
  · have h1 : siteOther e₁ c = e₁.1.1 := by simp [siteOther_def, hc₁, hne₁.symm]
    have h2 : siteOther e₂ c = e₂.1.2 := by simp [siteOther_def, hc₂]
    rw [h1, h2] at ho
    have hlt' : coordLt e₁.1.2 e₁.1.1 := by rw [← hc₁, hc₂, ho]; exact hlt₂
    exact (coordLt_asymm hlt₁ hlt').elim
  · have h1 : siteOther e₁ c = e₁.1.1 := by simp [siteOther_def, hc₁, hne₁.symm]
    have h2 : siteOther e₂ c = e₂.1.1 := by simp [siteOther_def, hc₂, hne₂.symm]
    rw [h1, h2] at ho
    exact Prod.ext ho (hc₁.symm.trans hc₂)

/-- Two candidate resting sites `e₁` and `e₂` sit on opposite boundary edges of tile `c` when
the midpoint of their other endpoints equals `c`. -/
def siteOppositeAt {H : Finset (ℕ × ℕ)} (c : ℕ × ℕ) (e₁ e₂ : CandidateRestingSite H) : Prop :=
  (siteOther e₁ c).1 + (siteOther e₂ c).1 = 2 * c.1 ∧
    (siteOther e₁ c).2 + (siteOther e₂ c).2 = 2 * c.2

/-- Definitional unfolding of `siteOppositeAt`. -/
lemma siteOppositeAt_def {H : Finset (ℕ × ℕ)} (c : ℕ × ℕ) (e₁ e₂ : CandidateRestingSite H) :
    siteOppositeAt c e₁ e₂ =
      ((siteOther e₁ c).1 + (siteOther e₂ c).1 = 2 * c.1 ∧
        (siteOther e₁ c).2 + (siteOther e₂ c).2 = 2 * c.2) := rfl

/-- Characterization of `siteOppositeAt`. -/
@[simp] theorem siteOppositeAt_iff {H : Finset (ℕ × ℕ)} {c : ℕ × ℕ}
    {e₁ e₂ : CandidateRestingSite H} :
    siteOppositeAt c e₁ e₂ ↔
      (siteOther e₁ c).1 + (siteOther e₂ c).1 = 2 * c.1 ∧
        (siteOther e₁ c).2 + (siteOther e₂ c).2 = 2 * c.2 := Iff.rfl

instance instDecidableSiteOppositeAt {H : Finset (ℕ × ℕ)} (c : ℕ × ℕ)
    (e₁ e₂ : CandidateRestingSite H) : Decidable (siteOppositeAt c e₁ e₂) :=
  inferInstanceAs (Decidable
    ((siteOther e₁ c).1 + (siteOther e₂ c).1 = 2 * c.1 ∧
      (siteOther e₁ c).2 + (siteOther e₂ c).2 = 2 * c.2))

/-- Symmetry of `siteOppositeAt`. -/
theorem siteOppositeAt_comm {H : Finset (ℕ × ℕ)} {c : ℕ × ℕ}
    {e₁ e₂ : CandidateRestingSite H} :
    siteOppositeAt c e₁ e₂ ↔ siteOppositeAt c e₂ e₁ := by
  simp only [siteOppositeAt_iff, Nat.add_comm]

/-- Mutual-exclusion conflict graph for resting sites on layout `H` with interface tiles `I`:
two distinct candidate sites conflict whenever they share a dispensing tile `c ∈ H \ I`, or share
an interface tile `c ∈ H ∩ I` on non-opposite (perpendicular) boundary edges. -/
def restingSiteConflictGraph (H I : Finset (ℕ × ℕ)) : SimpleGraph (CandidateRestingSite H) where
  Adj e₁ e₂ :=
    e₁ ≠ e₂ ∧ ∃ c ∈ H, siteIncident e₁ c ∧ siteIncident e₂ c ∧
      (c ∉ I ∨ ¬ siteOppositeAt c e₁ e₂)
  symm := ⟨fun e₁ e₂ h ↦ by
    rcases h with ⟨hne, c, hcH, h₁, h₂, hcond⟩
    refine ⟨hne.symm, c, hcH, h₂, h₁, ?_⟩
    rcases hcond with hnotI | hnotOpp
    · exact Or.inl hnotI
    · exact Or.inr (fun hopp ↦ hnotOpp (siteOppositeAt_comm.mp hopp))⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `restingSiteConflictGraph`. -/
lemma restingSiteConflictGraph_def (H I : Finset (ℕ × ℕ)) :
    (restingSiteConflictGraph H I).Adj = fun e₁ e₂ ↦
      e₁ ≠ e₂ ∧ ∃ c ∈ H, siteIncident e₁ c ∧ siteIncident e₂ c ∧
        (c ∉ I ∨ ¬ siteOppositeAt c e₁ e₂) := rfl

/-- Adjacency characterization for `restingSiteConflictGraph`. -/
@[simp] theorem restingSiteConflictGraph_adj {H I : Finset (ℕ × ℕ)}
    {e₁ e₂ : CandidateRestingSite H} :
    (restingSiteConflictGraph H I).Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ c ∈ H, siteIncident e₁ c ∧ siteIncident e₂ c ∧
        (c ∉ I ∨ ¬ siteOppositeAt c e₁ e₂) := Iff.rfl

instance instDecidableRelRestingSiteConflictGraphAdj (H I : Finset (ℕ × ℕ)) :
    DecidableRel (restingSiteConflictGraph H I).Adj := fun e₁ e₂ ↦
  inferInstanceAs (Decidable
    (e₁ ≠ e₂ ∧ ∃ c ∈ H, siteIncident e₁ c ∧ siteIncident e₂ c ∧
      (c ∉ I ∨ ¬ siteOppositeAt c e₁ e₂)))

/-- In any independent set of `restingSiteConflictGraph H I`, every dispensing tile `c ∈ H \ I`
is incident to at most one selected resting site. -/
theorem card_incident_dispensing_le_one {H I : Finset (ℕ × ℕ)}
    {R : Finset (CandidateRestingSite H)}
    (hR : (restingSiteConflictGraph H I).IsIndepSet (R : Set (CandidateRestingSite H)))
    {c : ℕ × ℕ} (hc : c ∈ H \ I) :
    (R.filter fun e ↦ siteIncident e c).card ≤ 1 := by
  rw [Finset.mem_sdiff] at hc
  refine Finset.card_le_one.mpr ?_
  intro e₁ he₁ e₂ he₂
  rw [Finset.mem_filter] at he₁ he₂
  by_contra hne
  exact hR he₁.1 he₂.1 hne ⟨hne, c, hc.1, he₁.2, he₂.2, Or.inl hc.2⟩

/-- In any independent set of `restingSiteConflictGraph H I`, every interface tile `c ∈ H ∩ I`
is incident to at most two selected resting sites (since any three distinct orthogonal neighbors
contain a non-opposite perpendicular pair). -/
theorem card_incident_interface_le_two {H I : Finset (ℕ × ℕ)}
    {R : Finset (CandidateRestingSite H)}
    (hR : (restingSiteConflictGraph H I).IsIndepSet (R : Set (CandidateRestingSite H)))
    {c : ℕ × ℕ} (hc : c ∈ H ∩ I) :
    (R.filter fun e ↦ siteIncident e c).card ≤ 2 := by
  rw [Finset.mem_inter] at hc
  set s := R.filter fun e ↦ siteIncident e c
  by_contra hgt
  have h3 : 2 < s.card := by omega
  have hpos : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e₁, he₁⟩ := hpos
  have herase : 1 < (s.erase e₁).card := by
    rw [Finset.card_erase_of_mem he₁]
    omega
  obtain ⟨e₂, he₂, e₃, he₃, h23⟩ := Finset.one_lt_card.mp herase
  have h12 : e₁ ≠ e₂ := (Finset.ne_of_mem_erase he₂).symm
  have h13 : e₁ ≠ e₃ := (Finset.ne_of_mem_erase he₃).symm
  have he₂' : e₂ ∈ s := Finset.mem_of_mem_erase he₂
  have he₃' : e₃ ∈ s := Finset.mem_of_mem_erase he₃
  simp only [s, Finset.mem_filter] at he₁ he₂' he₃'
  have hopp₁₂ : siteOppositeAt c e₁ e₂ := by
    by_contra hnot
    exact hR he₁.1 he₂'.1 h12 ⟨h12, c, hc.1, he₁.2, he₂'.2, Or.inr hnot⟩
  have hopp₁₃ : siteOppositeAt c e₁ e₃ := by
    by_contra hnot
    exact hR he₁.1 he₃'.1 h13 ⟨h13, c, hc.1, he₁.2, he₃'.2, Or.inr hnot⟩
  simp only [siteOppositeAt_iff] at hopp₁₂ hopp₁₃
  have ho : siteOther e₂ c = siteOther e₃ c := Prod.ext (by omega) (by omega)
  exact h23 (eq_of_siteIncident_of_siteOther_eq he₂'.2 he₃'.2 ho)

/-- Double-counting bound on any independent set of resting sites: since each site is incident to
two tiles in `H`, twice the site count cannot exceed `|H \ I| + 2 |H ∩ I|`. -/
theorem two_mul_card_le_of_isIndepSet {H I : Finset (ℕ × ℕ)}
    {R : Finset (CandidateRestingSite H)}
    (hR : (restingSiteConflictGraph H I).IsIndepSet (R : Set (CandidateRestingSite H))) :
    2 * R.card ≤ (H \ I).card + 2 * (H ∩ I).card := by
  have hdouble :
      ∑ c ∈ H, (R.filter fun e ↦ siteIncident e c).card = 2 * R.card := by
    calc ∑ c ∈ H, (R.filter fun e ↦ siteIncident e c).card
        = ∑ c ∈ H, ∑ e ∈ R, if siteIncident e c then 1 else 0 := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.card_filter]
      _ = ∑ e ∈ R, ∑ c ∈ H, if siteIncident e c then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ R, (H.filter fun c ↦ siteIncident e c).card := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [← Finset.card_filter]
      _ = ∑ _e ∈ R, 2 := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            have hpair : (H.filter fun c ↦ siteIncident e c) = {e.1.1, e.1.2} := by
              ext c
              simp only [Finset.mem_filter, siteIncident_iff, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · exact fun h ↦ h.2
              · rintro (rfl | rfl)
                · exact ⟨e.2.1, Or.inl rfl⟩
                · exact ⟨e.2.2.1, Or.inr rfl⟩
            rw [hpair, Finset.card_pair (candidateRestingSite_fst_ne_snd e)]
      _ = 2 * R.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hsplit :
      ∑ c ∈ H, (R.filter fun e ↦ siteIncident e c).card =
        (∑ c ∈ H \ I, (R.filter fun e ↦ siteIncident e c).card) +
          ∑ c ∈ H ∩ I, (R.filter fun e ↦ siteIncident e c).card := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter H I), Finset.sdiff_union_inter]
  have hdisp : ∑ c ∈ H \ I, (R.filter fun e ↦ siteIncident e c).card ≤ (H \ I).card := by
    calc ∑ c ∈ H \ I, (R.filter fun e ↦ siteIncident e c).card
        ≤ ∑ _c ∈ H \ I, 1 := Finset.sum_le_sum fun c hc ↦ card_incident_dispensing_le_one hR hc
      _ = (H \ I).card := by simp
  have hiface : ∑ c ∈ H ∩ I, (R.filter fun e ↦ siteIncident e c).card ≤ 2 * (H ∩ I).card := by
    calc ∑ c ∈ H ∩ I, (R.filter fun e ↦ siteIncident e c).card
        ≤ ∑ _c ∈ H ∩ I, 2 := Finset.sum_le_sum fun c hc ↦ card_incident_interface_le_two hR hc
      _ = 2 * (H ∩ I).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  omega

/-- General upper bound on the resting-site independence number of any layout `H` with interface
tiles `I`. -/
theorem restingSiteConflictGraph_indepNum_le (H I : Finset (ℕ × ℕ)) :
    (restingSiteConflictGraph H I).indepNum ≤ ((H \ I).card + 2 * (H ∩ I).card) / 2 := by
  obtain ⟨R, hmax⟩ := (restingSiteConflictGraph H I).maximumIndepSet_exists
  have hcard : R.card = (restingSiteConflictGraph H I).indepNum :=
    (restingSiteConflictGraph H I).maximumIndepSet_card_eq_indepNum R hmax
  have hle := two_mul_card_le_of_isIndepSet hmax.isIndepSet
  omega

/-- The $4 \times 4$ square layout for the worked resting-site MIS instance. -/
def figMisLayout : Finset (ℕ × ℕ) :=
  squareLayout 4

/-- Definitional unfolding of `figMisLayout`. -/
lemma figMisLayout_def : figMisLayout = squareLayout 4 := rfl

/-- The two interface tiles `(2, 1)` and `(3, 3)` in the worked $4 \times 4 \sim 2$ MIS layout. -/
def figMisInterfaces : Finset (ℕ × ℕ) :=
  {(2, 1), (3, 3)}

/-- Definitional unfolding of `figMisInterfaces`. -/
lemma figMisInterfaces_def : figMisInterfaces = {(2, 1), (3, 3)} := rfl

/-- The nine resting sites selected on the $4 \times 4 \sim 2$ layout in the worked MIS example. -/
def figMisSolution : Finset (CandidateRestingSite figMisLayout) :=
  { ⟨((1, 4), (2, 4)), by decide⟩,
    ⟨((4, 3), (4, 4)), by decide⟩,
    ⟨((1, 3), (2, 3)), by decide⟩,
    ⟨((3, 2), (3, 3)), by decide⟩,
    ⟨((3, 3), (3, 4)), by decide⟩,
    ⟨((1, 2), (2, 2)), by decide⟩,
    ⟨((1, 1), (2, 1)), by decide⟩,
    ⟨((2, 1), (3, 1)), by decide⟩,
    ⟨((4, 1), (4, 2)), by decide⟩ }

/-- The worked resting-site solution has exactly 9 sites. -/
theorem figMisSolution_card : figMisSolution.card = 9 := by
  decide

/-- The worked 9-site selection is an independent set in the resting-site conflict graph. -/
theorem figMisSolution_isIndepSet :
    (restingSiteConflictGraph figMisLayout figMisInterfaces).IsIndepSet
      (figMisSolution : Set (CandidateRestingSite figMisLayout)) := by
  decide

/-- Exact independence number of the $4 \times 4 \sim 2$ resting-site conflict graph: the 9-site
selection attains the sharp double-counting upper bound `(14 + 2 * 2) / 2 = 9`. -/
theorem figMis_indepNum_eq_nine :
    (restingSiteConflictGraph figMisLayout figMisInterfaces).indepNum = 9 := by
  have hle : (restingSiteConflictGraph figMisLayout figMisInterfaces).indepNum ≤ 9 := by
    have hbound := restingSiteConflictGraph_indepNum_le figMisLayout figMisInterfaces
    have hval : ((figMisLayout \ figMisInterfaces).card +
        2 * (figMisLayout ∩ figMisInterfaces).card) / 2 = 9 := by
      decide
    omega
  have hge : 9 ≤ (restingSiteConflictGraph figMisLayout figMisInterfaces).indepNum := by
    rw [← figMisSolution_card]
    exact figMisSolution_isIndepSet.card_le_indepNum
  exact le_antisymm hle hge

/-! ### Part 2: Resting Sites Assignment ILP -/

/-- A transit between tiles `h₁` and `h₂` over time window `[tStart, tEnd]` has an idle period
when its duration strictly exceeds the Manhattan travel time between `h₁` and `h₂`. -/
def hasIdlePeriod (tStart tEnd : ℕ) (h₁ h₂ : ℕ × ℕ) : Prop :=
  tStart + manhattanDist h₁ h₂ < tEnd

/-- Definitional unfolding of `hasIdlePeriod`. -/
lemma hasIdlePeriod_def (tStart tEnd : ℕ) (h₁ h₂ : ℕ × ℕ) :
    hasIdlePeriod tStart tEnd h₁ h₂ = (tStart + manhattanDist h₁ h₂ < tEnd) := rfl

/-- Characterization of `hasIdlePeriod`. -/
@[simp] theorem hasIdlePeriod_iff {tStart tEnd : ℕ} {h₁ h₂ : ℕ × ℕ} :
    hasIdlePeriod tStart tEnd h₁ h₂ ↔ tStart + manhattanDist h₁ h₂ < tEnd := Iff.rfl

/-- Feasibility of a binary assignment matrix `x : W → R → Bool` for the resting-site assignment
ILP: every idle transit `i : W` is assigned to exactly one resting site `j : R`, and transits
whose resting windows at site `j` overlap (`overlaps j i i'`) cannot both use site `j`. -/
def RestingSiteILPFeasible {W R : Type*} [Fintype R]
    (overlaps : R → W → W → Prop) (x : W → R → Bool) : Prop :=
  (∀ i : W, ∑ j : R, (if x i j then 1 else 0) = 1) ∧
    ∀ j : R, ∀ i i' : W, overlaps j i i' →
      (if x i j then 1 else 0) + (if x i' j then 1 else 0) ≤ 1

/-- Definitional unfolding of `RestingSiteILPFeasible`. -/
lemma restingSiteILPFeasible_def {W R : Type*} [Fintype R]
    (overlaps : R → W → W → Prop) (x : W → R → Bool) :
    RestingSiteILPFeasible overlaps x =
      ((∀ i : W, ∑ j : R, (if x i j then 1 else 0) = 1) ∧
        ∀ j : R, ∀ i i' : W, overlaps j i i' →
          (if x i j then 1 else 0) + (if x i' j then 1 else 0) ≤ 1) := rfl

/-- Objective value `∑ i, ∑ j, c i j * x i j` of the resting-site assignment ILP. -/
def restingSiteILPObj {W R : Type*} [Fintype W] [Fintype R]
    (c : W → R → ℕ) (x : W → R → Bool) : ℕ :=
  ∑ i : W, ∑ j : R, c i j * (if x i j then 1 else 0)

/-- Definitional unfolding of `restingSiteILPObj`. -/
lemma restingSiteILPObj_def {W R : Type*} [Fintype W] [Fintype R]
    (c : W → R → ℕ) (x : W → R → Bool) :
    restingSiteILPObj c x = ∑ i : W, ∑ j : R, c i j * (if x i j then 1 else 0) := rfl

/-- A binary matrix `x` is feasible for the resting-site ILP if and only if it is the indicator
matrix of a conflict-free assignment function `α : W → R` (forbidding `α i = α i'` whenever
`overlaps (α i) i i'`). -/
theorem restingSiteILPFeasible_iff_exists_unique_assign {W R : Type*} [Fintype R]
    (overlaps : R → W → W → Prop) (x : W → R → Bool) :
    RestingSiteILPFeasible overlaps x ↔
      ∃ α : W → R, (∀ i j, x i j = true ↔ j = α i) ∧
        ∀ i i', overlaps (α i) i i' → α i ≠ α i' := by
  classical
  constructor
  · rintro ⟨hrow, hov⟩
    have hex : ∀ i : W, ∃ j₀ : R, ∀ j : R, x i j = true ↔ j = j₀ := by
      intro i
      have hcard : (Finset.univ.filter fun j : R ↦ x i j = true).card = 1 := by
        rw [Finset.card_filter]
        have heq : (∑ j : R, if x i j = true then 1 else 0) =
            ∑ j : R, if x i j then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h : x i j = true <;> simp [h]
        exact heq.trans (hrow i)
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
      refine ⟨j₀, fun j ↦ ?_⟩
      have hmem : j ∈ Finset.univ.filter (fun j : R ↦ x i j = true) ↔ j ∈ ({j₀} : Finset R) := by
        rw [hj₀]
      simpa using hmem
    choose α hα using hex
    refine ⟨α, hα, fun i i' hrel heq ↦ ?_⟩
    have hle := hov (α i) i i' hrel
    have h1 : x i (α i) = true := (hα i (α i)).mpr rfl
    have h2 : x i' (α i) = true := (hα i' (α i)).mpr heq
    simp [h1, h2] at hle
  · rintro ⟨α, hα, hconf⟩
    refine ⟨fun i ↦ ?_, fun j i i' hrel ↦ ?_⟩
    · have hsum :
          (∑ j : R, if x i j then 1 else 0) = ∑ j : R, if j = α i then 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hxj : x i j = true
        · have hj : j = α i := (hα i j).mp hxj
          rw [hxj, hj]
          simp
        · have hj : j ≠ α i := fun h ↦ hxj ((hα i j).mpr h)
          simp [hxj, hj]
      rw [hsum, Finset.sum_ite_eq' Finset.univ (α i)]
      simp
    · by_cases h1 : x i j = true
      · have hj1 : j = α i := (hα i j).mp h1
        have hne : α i ≠ α i' := hconf i i' (hj1 ▸ hrel)
        have h2 : x i' j ≠ true := fun h ↦ hne (hj1.symm.trans ((hα i' j).mp h))
        simp [h1, h2]
      · by_cases h2 : x i' j = true <;> simp [h1, h2]

/-- When `x` is the indicator matrix of an assignment `α : W → R`, the ILP objective equals the
direct assignment cost `∑ i, c i (α i)`. -/
theorem restingSiteILPObj_eq_sum_assign {W R : Type*} [Fintype W] [Fintype R]
    (c : W → R → ℕ) (x : W → R → Bool) (α : W → R)
    (hα : ∀ i j, x i j = true ↔ j = α i) :
    restingSiteILPObj c x = ∑ i : W, c i (α i) := by
  classical
  rw [restingSiteILPObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner :
      (∑ j : R, c i j * if x i j then 1 else 0) =
        ∑ j : R, if j = α i then c i j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hxj : x i j = true
    · have hj : j = α i := (hα i j).mp hxj
      rw [hxj, hj]
      simp
    · have hj : j ≠ α i := fun h ↦ hxj ((hα i j).mpr h)
      simp [hxj, hj]
  rw [hinner, Finset.sum_ite_eq' Finset.univ (α i)]
  simp

/-- Exact equivalence between feasible binary ILP solutions of objective cost `cost` and
conflict-free transit-to-resting-site assignments of cost `cost`. -/
theorem restingSiteILPFeasible_iff_exists_assign {W R : Type*} [Fintype W] [Fintype R]
    (overlaps : R → W → W → Prop) (c : W → R → ℕ) (cost : ℕ) :
    (∃ x : W → R → Bool, RestingSiteILPFeasible overlaps x ∧ restingSiteILPObj c x = cost) ↔
      ∃ α : W → R, (∀ i i', overlaps (α i) i i' → α i ≠ α i') ∧ ∑ i : W, c i (α i) = cost := by
  classical
  constructor
  · rintro ⟨x, hfeas, hobj⟩
    obtain ⟨α, hα, hconf⟩ := (restingSiteILPFeasible_iff_exists_unique_assign overlaps x).mp hfeas
    exact ⟨α, hconf, (restingSiteILPObj_eq_sum_assign c x α hα).symm.trans hobj⟩
  · rintro ⟨α, hconf, hcost⟩
    let x : W → R → Bool := fun i j ↦ decide (j = α i)
    have hα : ∀ i j, x i j = true ↔ j = α i := fun i j ↦ by
      simp [x]
    refine ⟨x, ?_, ?_⟩
    · exact (restingSiteILPFeasible_iff_exists_unique_assign overlaps x).mpr ⟨α, hα, hconf⟩
    · rw [restingSiteILPObj_eq_sum_assign c x α hα, hcost]

/-! ### Part 3: Conflict Resolution DAG and Longest-Path Schedule Adjustment -/

/-- Any digraph admitting a strictly increasing vertex rank into `ℕ` is acyclic. -/
theorem isAcyclic_of_exists_rank {V : Type*} {D : Digraph V} (rank : V → ℕ)
    (hrank : ∀ ⦃u v : V⦄, D.Adj u v → rank u < rank v) : D.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  have htrans : ∀ ⦃u v : V⦄, Relation.TransGen D.Adj u v → rank u < rank v := by
    intro u v huv
    induction huv with
    | single h => exact hrank h
    | tail _ h ih => exact ih.trans (hrank h)
  exact fun v hvv ↦ lt_irrefl (rank v) (htrans hvv)

/-- On a finite acyclic digraph `D`, the adjacency relation `D.Adj` is well-founded (enabling
topological recursion from predecessors to successors). -/
theorem wellFounded_adj_of_isAcyclic {V : Type*} [Finite V] {D : Digraph V}
    (hAcyc : D.IsAcyclic) : WellFounded D.Adj := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hAcyc
  exact Subrelation.wf (r := InvImage (· < ·) σ) (fun h ↦ hσ h) (InvImage.wf σ wellFounded_lt)

/-- Longest-path earliest start times on a finite weighted DAG `D`: recursively assigns `0` to
sources and `max_{(u, v) ∈ E} (S(u) + w(u, v))` to every vertex `v`. -/
noncomputable def dagLongestPath {V : Type*} [Fintype V] (D : Digraph V)
    (hAcyc : D.IsAcyclic) (w : V → V → ℕ) : V → ℕ := by
  classical
  exact (wellFounded_adj_of_isAcyclic hAcyc).fix fun v ih ↦
    Finset.univ.sup fun u : V ↦ if h : D.Adj u v then ih u h + w u v else 0

/-- Recursive dynamic-programming equation for `dagLongestPath`. -/
theorem dagLongestPath_eq_sup {V : Type*} [Fintype V] (D : Digraph V)
    (hAcyc : D.IsAcyclic) (w : V → V → ℕ) [DecidableRel D.Adj] (v : V) :
    dagLongestPath D hAcyc w v =
      Finset.univ.sup fun u : V ↦
        if D.Adj u v then dagLongestPath D hAcyc w u + w u v else 0 := by
  rw [dagLongestPath, WellFounded.fix_eq]
  refine Finset.sup_congr rfl fun u _ ↦ ?_
  split_ifs <;> rfl

/-- Every source vertex of `D` receives longest-path start time `0`. -/
theorem dagLongestPath_of_isSource {V : Type*} [Fintype V] (D : Digraph V)
    (hAcyc : D.IsAcyclic) (w : V → V → ℕ) {v₀ : V} (hv₀ : D.IsSource v₀) :
    dagLongestPath D hAcyc w v₀ = 0 := by
  classical
  rw [dagLongestPath_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun u _ ↦ ?_)
  have hnot : ¬ D.Adj u v₀ := (Digraph.isSource_iff.mp hv₀) u
  simp [hnot]

/-- `dagLongestPath` satisfies every directed edge precedence constraint `S(u) + w(u, v) ≤ S(v)`. -/
theorem dagLongestPath_feasible {V : Type*} [Fintype V] (D : Digraph V)
    (hAcyc : D.IsAcyclic) (w : V → V → ℕ) {u v : V} (huv : D.Adj u v) :
    dagLongestPath D hAcyc w u + w u v ≤ dagLongestPath D hAcyc w v := by
  classical
  rw [dagLongestPath_eq_sup D hAcyc w v]
  have hle := Finset.le_sup
    (f := fun x : V ↦ if D.Adj x v then dagLongestPath D hAcyc w x + w x v else 0)
    (Finset.mem_univ u)
  simpa [huv] using hle

/-- Pointwise minimality of `dagLongestPath`: every start-time assignment satisfying all edge
precedence constraints pointwise dominates `dagLongestPath`. -/
theorem dagLongestPath_le_of_feasible {V : Type*} [Fintype V] (D : Digraph V)
    (hAcyc : D.IsAcyclic) (w : V → V → ℕ) {S' : V → ℕ}
    (hfeas : ∀ ⦃u v : V⦄, D.Adj u v → S' u + w u v ≤ S' v) (v : V) :
    dagLongestPath D hAcyc w v ≤ S' v := by
  classical
  refine (wellFounded_adj_of_isAcyclic hAcyc).induction
    (C := fun x ↦ dagLongestPath D hAcyc w x ≤ S' x) v fun x ih ↦ ?_
  rw [dagLongestPath_eq_sup]
  refine Finset.sup_le fun u _ ↦ ?_
  split_ifs with hux
  · exact (Nat.add_le_add_right (ih u hux) (w u x)).trans (hfeas hux)
  · exact Nat.zero_le _

/-- Uniqueness of the solution to the longest-path Bellman equation on a finite DAG. -/
theorem dagLongestPath_unique {V : Type*} [Fintype V] (D : Digraph V)
    (hAcyc : D.IsAcyclic) (w : V → V → ℕ) [DecidableRel D.Adj] {S : V → ℕ}
    (heq : ∀ v : V, S v = Finset.univ.sup fun u : V ↦ if D.Adj u v then S u + w u v else 0)
    (v : V) : S v = dagLongestPath D hAcyc w v := by
  refine (wellFounded_adj_of_isAcyclic hAcyc).induction
    (C := fun x ↦ S x = dagLongestPath D hAcyc w x) v fun x ih ↦ ?_
  rw [heq x, dagLongestPath_eq_sup]
  refine Finset.sup_congr rfl fun u _ ↦ ?_
  split_ifs with hux
  · rw [ih u hux]
  · rfl

/-- Monotonicity of `dagLongestPath` with respect to edge weights. -/
theorem dagLongestPath_mono_weight {V : Type*} [Fintype V] (D : Digraph V)
    (hAcyc : D.IsAcyclic) {w₁ w₂ : V → V → ℕ}
    (hw : ∀ ⦃u v : V⦄, D.Adj u v → w₁ u v ≤ w₂ u v) (v : V) :
    dagLongestPath D hAcyc w₁ v ≤ dagLongestPath D hAcyc w₂ v :=
  dagLongestPath_le_of_feasible D hAcyc w₁
    (fun _ _ huv ↦ (Nat.add_le_add_left (hw huv) _).trans (dagLongestPath_feasible D hAcyc w₂ huv))
    v

/-- Every vertex with positive longest-path start time has a tight incoming critical edge. -/
theorem exists_tight_pred_of_dagLongestPath_pos {V : Type*} [Fintype V] (D : Digraph V)
    (hAcyc : D.IsAcyclic) (w : V → V → ℕ) {v : V} (hpos : 0 < dagLongestPath D hAcyc w v) :
    ∃ u : V, D.Adj u v ∧ dagLongestPath D hAcyc w v = dagLongestPath D hAcyc w u + w u v := by
  classical
  have hne : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun x : V ↦ if D.Adj x v then dagLongestPath D hAcyc w x + w x v else 0)
  rw [← dagLongestPath_eq_sup] at hu
  by_cases huv : D.Adj u v
  · exact ⟨u, huv, by simpa [huv] using hu⟩
  · exfalso
    simp [huv] at hu
    omega

/-- Schedule conflict resolution digraph on `Option K` with virtual source `none`, source edges
`(none, some k)` for initial mover operations `isFirst k`, same-mover sequential edges
`sameMoverNext`, and same-dispenser ordering edges `sameDispNext`. -/
def scheduleConflictDag {K : Type*} (isFirst : K → Prop)
    (sameMoverNext sameDispNext : K → K → Prop) : Digraph (Option K) where
  Adj u v :=
    match u, v with
    | none, some k => isFirst k
    | some k, some k' => sameMoverNext k k' ∨ sameDispNext k k'
    | _, none => False

/-- Definitional unfolding of `scheduleConflictDag`. -/
lemma scheduleConflictDag_def {K : Type*} (isFirst : K → Prop)
    (sameMoverNext sameDispNext : K → K → Prop) :
    (scheduleConflictDag isFirst sameMoverNext sameDispNext).Adj = fun u v ↦
      match u, v with
      | none, some k => isFirst k
      | some k, some k' => sameMoverNext k k' ∨ sameDispNext k k'
      | _, none => False := rfl

/-- Adjacency characterization from the virtual source `none` in `scheduleConflictDag`. -/
@[simp] theorem scheduleConflictDag_adj_none_some {K : Type*} (isFirst : K → Prop)
    (sameMoverNext sameDispNext : K → K → Prop) (k : K) :
    (scheduleConflictDag isFirst sameMoverNext sameDispNext).Adj none (some k) ↔ isFirst k :=
  Iff.rfl

/-- Adjacency characterization between two operations in `scheduleConflictDag`. -/
@[simp] theorem scheduleConflictDag_adj_some_some {K : Type*} (isFirst : K → Prop)
    (sameMoverNext sameDispNext : K → K → Prop) (k k' : K) :
    (scheduleConflictDag isFirst sameMoverNext sameDispNext).Adj (some k) (some k') ↔
      sameMoverNext k k' ∨ sameDispNext k k' := Iff.rfl

/-- No edge enters the virtual source `none` in `scheduleConflictDag`. -/
@[simp] theorem scheduleConflictDag_not_adj_none {K : Type*} (isFirst : K → Prop)
    (sameMoverNext sameDispNext : K → K → Prop) (u : Option K) :
    ¬ (scheduleConflictDag isFirst sameMoverNext sameDispNext).Adj u none := by
  cases u <;> simp [scheduleConflictDag]

/-- The virtual source `none` is a source of `scheduleConflictDag`. -/
theorem scheduleConflictDag_isSource_none {K : Type*} (isFirst : K → Prop)
    (sameMoverNext sameDispNext : K → K → Prop) :
    (scheduleConflictDag isFirst sameMoverNext sameDispNext).IsSource none :=
  Digraph.isSource_iff.mpr fun u ↦ scheduleConflictDag_not_adj_none isFirst sameMoverNext
    sameDispNext u

/-- `scheduleConflictDag` is acyclic whenever all operation-to-operation precedence edges strictly
increase an integer rank or original schedule timestamp `rank : K → ℕ`. -/
theorem scheduleConflictDag_isAcyclic {K : Type*} (isFirst : K → Prop)
    (sameMoverNext sameDispNext : K → K → Prop) (rank : K → ℕ)
    (hmover : ∀ ⦃k k' : K⦄, sameMoverNext k k' → rank k < rank k')
    (hdisp : ∀ ⦃k k' : K⦄, sameDispNext k k' → rank k < rank k') :
    (scheduleConflictDag isFirst sameMoverNext sameDispNext).IsAcyclic := by
  refine isAcyclic_of_exists_rank (Option.elim' 0 fun k ↦ rank k + 1) ?_
  intro u v huv
  cases u with
  | none =>
    cases v with
    | none => exact (scheduleConflictDag_not_adj_none _ _ _ none huv).elim
    | some k => exact Nat.succ_pos (rank k)
  | some k =>
    cases v with
    | none => exact (scheduleConflictDag_not_adj_none _ _ _ (some k) huv).elim
    | some k' =>
      rcases huv with hm | hd
      · exact Nat.add_lt_add_right (hmover hm) 1
      · exact Nat.add_lt_add_right (hdisp hd) 1

/-- Edge weight function for `scheduleConflictDag`: assigns `initStart k` on source edges
`(none, some k)`, `l k + Δ k + manhattanDist (tile k) (tile k')` on same-mover edges, and `1` on
same-dispenser edges (taking the maximum if both hold simultaneously). -/
noncomputable def scheduleConflictWeight {K : Type*}
    (sameMoverNext sameDispNext : K → K → Prop)
    (initStart l Δ : K → ℕ) (tile : K → ℕ × ℕ) : Option K → Option K → ℕ
  | none, some k => initStart k
  | some k, some k' => by
      classical
      exact max (if sameMoverNext k k' then l k + Δ k + manhattanDist (tile k) (tile k') else 0)
        (if sameDispNext k k' then 1 else 0)
  | _, none => 0

/-- Definitional unfolding of `scheduleConflictWeight` on a source edge. -/
@[simp] lemma scheduleConflictWeight_none_some {K : Type*}
    (sameMoverNext sameDispNext : K → K → Prop)
    (initStart l Δ : K → ℕ) (tile : K → ℕ × ℕ) (k : K) :
    scheduleConflictWeight sameMoverNext sameDispNext initStart l Δ tile none (some k) =
      initStart k := rfl

/-- Unfolding of `scheduleConflictWeight` on an operation-to-operation edge. -/
lemma scheduleConflictWeight_some_some {K : Type*}
    (sameMoverNext sameDispNext : K → K → Prop)
    (initStart l Δ : K → ℕ) (tile : K → ℕ × ℕ) (k k' : K)
    [Decidable (sameMoverNext k k')] [Decidable (sameDispNext k k')] :
    scheduleConflictWeight sameMoverNext sameDispNext initStart l Δ tile (some k) (some k') =
      max (if sameMoverNext k k' then l k + Δ k + manhattanDist (tile k) (tile k') else 0)
          (if sameDispNext k k' then 1 else 0) := by
  simp only [scheduleConflictWeight]
  congr 1 <;> split_ifs <;> rfl

/-- Adjusted operation start times `S(k)` produced by longest-path propagation on
`scheduleConflictDag`. -/
noncomputable def scheduleDagStart {K : Type*} [Fintype K]
    (isFirst : K → Prop) (sameMoverNext sameDispNext : K → K → Prop)
    (hAcyc : (scheduleConflictDag isFirst sameMoverNext sameDispNext).IsAcyclic)
    (initStart l Δ : K → ℕ) (tile : K → ℕ × ℕ) (k : K) : ℕ :=
  dagLongestPath (scheduleConflictDag isFirst sameMoverNext sameDispNext) hAcyc
    (scheduleConflictWeight sameMoverNext sameDispNext initStart l Δ tile) (some k)

/-- Definitional unfolding of `scheduleDagStart`. -/
lemma scheduleDagStart_def {K : Type*} [Fintype K]
    (isFirst : K → Prop) (sameMoverNext sameDispNext : K → K → Prop)
    (hAcyc : (scheduleConflictDag isFirst sameMoverNext sameDispNext).IsAcyclic)
    (initStart l Δ : K → ℕ) (tile : K → ℕ × ℕ) (k : K) :
    scheduleDagStart isFirst sameMoverNext sameDispNext hAcyc initStart l Δ tile k =
      dagLongestPath (scheduleConflictDag isFirst sameMoverNext sameDispNext) hAcyc
        (scheduleConflictWeight sameMoverNext sameDispNext initStart l Δ tile) (some k) := rfl

/-- Global makespan `max_{k ∈ K} (S(k) + Δ(k))` of the DAG-adjusted schedule. -/
noncomputable def scheduleDagMakespan {K : Type*} [Fintype K]
    (isFirst : K → Prop) (sameMoverNext sameDispNext : K → K → Prop)
    (hAcyc : (scheduleConflictDag isFirst sameMoverNext sameDispNext).IsAcyclic)
    (initStart l Δ : K → ℕ) (tile : K → ℕ × ℕ) : ℕ :=
  Finset.univ.sup fun k : K ↦
    scheduleDagStart isFirst sameMoverNext sameDispNext hAcyc initStart l Δ tile k + Δ k

/-- Definitional unfolding of `scheduleDagMakespan`. -/
lemma scheduleDagMakespan_def {K : Type*} [Fintype K]
    (isFirst : K → Prop) (sameMoverNext sameDispNext : K → K → Prop)
    (hAcyc : (scheduleConflictDag isFirst sameMoverNext sameDispNext).IsAcyclic)
    (initStart l Δ : K → ℕ) (tile : K → ℕ × ℕ) :
    scheduleDagMakespan isFirst sameMoverNext sameDispNext hAcyc initStart l Δ tile =
      Finset.univ.sup fun k : K ↦
        scheduleDagStart isFirst sameMoverNext sameDispNext hAcyc initStart l Δ tile k + Δ k := rfl

/-- Precedence feasibility of a start-time vector `S : K → ℕ` with respect to initial mover
releases, same-mover interruption/dispensing/travel times, and same-dispenser separation. -/
def ScheduleDagFeasible {K : Type*}
    (isFirst : K → Prop) (sameMoverNext sameDispNext : K → K → Prop)
    (initStart l Δ : K → ℕ) (tile : K → ℕ × ℕ) (S : K → ℕ) : Prop :=
  (∀ k, isFirst k → initStart k ≤ S k) ∧
  (∀ k k', sameMoverNext k k' →
    S k + (l k + Δ k + manhattanDist (tile k) (tile k')) ≤ S k') ∧
  (∀ k k', sameDispNext k k' → S k + 1 ≤ S k')

/-- Definitional unfolding of `ScheduleDagFeasible`. -/
lemma scheduleDagFeasible_def {K : Type*}
    (isFirst : K → Prop) (sameMoverNext sameDispNext : K → K → Prop)
    (initStart l Δ : K → ℕ) (tile : K → ℕ × ℕ) (S : K → ℕ) :
    ScheduleDagFeasible isFirst sameMoverNext sameDispNext initStart l Δ tile S =
      ((∀ k, isFirst k → initStart k ≤ S k) ∧
        (∀ k k', sameMoverNext k k' →
          S k + (l k + Δ k + manhattanDist (tile k) (tile k')) ≤ S k') ∧
        (∀ k k', sameDispNext k k' → S k + 1 ≤ S k')) := rfl

/-- The longest-path schedule `scheduleDagStart` satisfies all initial, same-mover, and
same-dispenser precedence constraints. -/
theorem scheduleDagStart_feasible {K : Type*} [Fintype K]
    (isFirst : K → Prop) (sameMoverNext sameDispNext : K → K → Prop)
    (hAcyc : (scheduleConflictDag isFirst sameMoverNext sameDispNext).IsAcyclic)
    (initStart l Δ : K → ℕ) (tile : K → ℕ × ℕ) :
    ScheduleDagFeasible isFirst sameMoverNext sameDispNext initStart l Δ tile
      (scheduleDagStart isFirst sameMoverNext sameDispNext hAcyc initStart l Δ tile) := by
  classical
  let D := scheduleConflictDag isFirst sameMoverNext sameDispNext
  let w := scheduleConflictWeight sameMoverNext sameDispNext initStart l Δ tile
  have hzero : dagLongestPath D hAcyc w none = 0 :=
    dagLongestPath_of_isSource D hAcyc w
      (scheduleConflictDag_isSource_none isFirst sameMoverNext sameDispNext)
  refine ⟨fun k hk ↦ ?_, fun k k' hm ↦ ?_, fun k k' hd ↦ ?_⟩
  · have hle := dagLongestPath_feasible D hAcyc w
      (show D.Adj none (some k) from hk)
    simpa [scheduleDagStart_def, D, w, hzero] using hle
  · have hle := dagLongestPath_feasible D hAcyc w
      (show D.Adj (some k) (some k') from Or.inl hm)
    have hw : l k + Δ k + manhattanDist (tile k) (tile k') ≤ w (some k) (some k') := by
      simp only [w, scheduleConflictWeight_some_some, hm, ↓reduceIte]
      exact le_max_left _ _
    exact (Nat.add_le_add_left hw _).trans hle
  · have hle := dagLongestPath_feasible D hAcyc w
      (show D.Adj (some k) (some k') from Or.inr hd)
    have hw : 1 ≤ w (some k) (some k') := by
      simp only [w, scheduleConflictWeight_some_some, hd, ↓reduceIte]
      exact le_max_right _ _
    exact (Nat.add_le_add_left hw _).trans hle

/-- Every precedence-feasible schedule `S'` pointwise dominates `scheduleDagStart`. -/
theorem scheduleDagStart_le_of_feasible {K : Type*} [Fintype K]
    (isFirst : K → Prop) (sameMoverNext sameDispNext : K → K → Prop)
    (hAcyc : (scheduleConflictDag isFirst sameMoverNext sameDispNext).IsAcyclic)
    (initStart l Δ : K → ℕ) (tile : K → ℕ × ℕ) {S' : K → ℕ}
    (hfeas : ScheduleDagFeasible isFirst sameMoverNext sameDispNext initStart l Δ tile S')
    (k : K) :
    scheduleDagStart isFirst sameMoverNext sameDispNext hAcyc initStart l Δ tile k ≤ S' k := by
  classical
  rcases hfeas with ⟨hinit, hmover, hdisp⟩
  let D := scheduleConflictDag isFirst sameMoverNext sameDispNext
  let w := scheduleConflictWeight sameMoverNext sameDispNext initStart l Δ tile
  have hedge : ∀ ⦃u v : Option K⦄, D.Adj u v →
      Option.elim' 0 S' u + w u v ≤ Option.elim' 0 S' v := by
    intro u v huv
    cases u with
    | none =>
      cases v with
      | none => exact (scheduleConflictDag_not_adj_none _ _ _ none huv).elim
      | some j => simpa [w] using hinit j huv
    | some j =>
      cases v with
      | none => exact (scheduleConflictDag_not_adj_none _ _ _ (some j) huv).elim
      | some j' =>
        change S' j + w (some j) (some j') ≤ S' j'
        rw [show w (some j) (some j') =
            max (if sameMoverNext j j' then l j + Δ j + manhattanDist (tile j) (tile j') else 0)
                (if sameDispNext j j' then 1 else 0) from rfl]
        rcases max_choice
            (if sameMoverNext j j' then l j + Δ j + manhattanDist (tile j) (tile j') else 0)
            (if sameDispNext j j' then 1 else 0) with hmax | hmax <;> rw [hmax]
        · split_ifs with hm
          · exact hmover j j' hm
          · simp only [Nat.add_zero]
            rcases huv with hm' | hd'
            · exact (hm hm').elim
            · have := hdisp j j' hd'; omega
        · split_ifs with hd
          · exact hdisp j j' hd
          · simp only [Nat.add_zero]
            rcases huv with hm' | hd'
            · have := hmover j j' hm'; omega
            · exact (hd hd').elim
  exact dagLongestPath_le_of_feasible D hAcyc w hedge (some k)

/-- Makespan optimality of the conflict-resolution DAG longest-path schedule: no precedence-
feasible schedule achieves a strictly smaller global makespan. -/
theorem scheduleDag_makespan_minimal {K : Type*} [Fintype K]
    (isFirst : K → Prop) (sameMoverNext sameDispNext : K → K → Prop)
    (hAcyc : (scheduleConflictDag isFirst sameMoverNext sameDispNext).IsAcyclic)
    (initStart l Δ : K → ℕ) (tile : K → ℕ × ℕ) {S' : K → ℕ}
    (hfeas : ScheduleDagFeasible isFirst sameMoverNext sameDispNext initStart l Δ tile S') :
    scheduleDagMakespan isFirst sameMoverNext sameDispNext hAcyc initStart l Δ tile ≤
      Finset.univ.sup fun k : K ↦ S' k + Δ k := by
  rw [scheduleDagMakespan_def]
  refine Finset.sup_mono_fun fun k _ ↦ Nat.add_le_add_right ?_ (Δ k)
  exact scheduleDagStart_le_of_feasible isFirst sameMoverNext sameDispNext hAcyc
    initStart l Δ tile hfeas k

/-- Monotonicity of the adjusted makespan with respect to interruption counts `l ≤ l'`. -/
theorem scheduleDag_makespan_mono_interruptions {K : Type*} [Fintype K]
    (isFirst : K → Prop) (sameMoverNext sameDispNext : K → K → Prop)
    (hAcyc : (scheduleConflictDag isFirst sameMoverNext sameDispNext).IsAcyclic)
    (initStart l l' Δ : K → ℕ) (tile : K → ℕ × ℕ) (hl : ∀ k, l k ≤ l' k) :
    scheduleDagMakespan isFirst sameMoverNext sameDispNext hAcyc initStart l Δ tile ≤
      scheduleDagMakespan isFirst sameMoverNext sameDispNext hAcyc initStart l' Δ tile := by
  classical
  rw [scheduleDagMakespan_def, scheduleDagMakespan_def]
  refine Finset.sup_mono_fun fun k _ ↦ Nat.add_le_add_right ?_ (Δ k)
  refine dagLongestPath_mono_weight _ hAcyc (fun u v _ ↦ ?_) (some k)
  cases u with
  | none => cases v <;> simp [scheduleConflictWeight]
  | some j =>
    cases v with
    | none => simp [scheduleConflictWeight]
    | some j' =>
      simp only [scheduleConflictWeight_some_some]
      refine max_le_max_right _ ?_
      split_ifs
      · have := hl j; omega
      · exact le_rfl

/-- Updating interruption counts via `l' k = max (l k) (cur k)` never decreases the DAG makespan. -/
theorem scheduleDag_makespan_le_update_interruptions {K : Type*} [Fintype K]
    (isFirst : K → Prop) (sameMoverNext sameDispNext : K → K → Prop)
    (hAcyc : (scheduleConflictDag isFirst sameMoverNext sameDispNext).IsAcyclic)
    (initStart l cur Δ : K → ℕ) (tile : K → ℕ × ℕ) :
    scheduleDagMakespan isFirst sameMoverNext sameDispNext hAcyc initStart l Δ tile ≤
      scheduleDagMakespan isFirst sameMoverNext sameDispNext hAcyc initStart
        (fun k ↦ max (l k) (cur k)) Δ tile :=
  scheduleDag_makespan_mono_interruptions isFirst sameMoverNext sameDispNext hAcyc
    initStart l (fun k ↦ max (l k) (cur k)) Δ tile (fun k ↦ le_max_left (l k) (cur k))

/-- Fixed-point invariance of earliest start times: once newly detected interruptions satisfy
`cur k ≤ l k` for all operations `k`, the max-update leaves `scheduleDagStart` unchanged. -/
theorem scheduleDagStart_interruptions_fixed_point {K : Type*} [Fintype K]
    (isFirst : K → Prop) (sameMoverNext sameDispNext : K → K → Prop)
    (hAcyc : (scheduleConflictDag isFirst sameMoverNext sameDispNext).IsAcyclic)
    (initStart l cur Δ : K → ℕ) (tile : K → ℕ × ℕ) (hcur : ∀ k, cur k ≤ l k) (k : K) :
    scheduleDagStart isFirst sameMoverNext sameDispNext hAcyc initStart
        (fun j ↦ max (l j) (cur j)) Δ tile k =
      scheduleDagStart isFirst sameMoverNext sameDispNext hAcyc initStart l Δ tile k := by
  have heq : (fun j ↦ max (l j) (cur j)) = l := funext fun j ↦ max_eq_left (hcur j)
  rw [heq]

/-- Fixed-point invariance of the adjusted makespan: once newly detected interruptions satisfy
`cur k ≤ l k` for all operations `k`, the max-update leaves `scheduleDagMakespan` unchanged. -/
theorem scheduleDag_interruptions_fixed_point {K : Type*} [Fintype K]
    (isFirst : K → Prop) (sameMoverNext sameDispNext : K → K → Prop)
    (hAcyc : (scheduleConflictDag isFirst sameMoverNext sameDispNext).IsAcyclic)
    (initStart l cur Δ : K → ℕ) (tile : K → ℕ × ℕ) (hcur : ∀ k, cur k ≤ l k) :
    scheduleDagMakespan isFirst sameMoverNext sameDispNext hAcyc initStart
        (fun k ↦ max (l k) (cur k)) Δ tile =
      scheduleDagMakespan isFirst sameMoverNext sameDispNext hAcyc initStart l Δ tile := by
  have heq : (fun k ↦ max (l k) (cur k)) = l := funext fun k ↦ max_eq_left (hcur k)
  rw [heq]

/-- Finite-step stabilization of iterative conflict resolution: any monotone sequence of
interruption vectors `l : ℕ → K → ℕ` bounded above by `B : K → ℕ` reaches an iteration `N` where
`l (N + 1) = l N`, leaving both `scheduleDagStart` and `scheduleDagMakespan` unchanged. -/
theorem exists_scheduleDag_interruptions_stabilizes {K : Type*} [Fintype K]
    (isFirst : K → Prop) (sameMoverNext sameDispNext : K → K → Prop)
    (hAcyc : (scheduleConflictDag isFirst sameMoverNext sameDispNext).IsAcyclic)
    (initStart Δ : K → ℕ) (tile : K → ℕ × ℕ)
    (l : ℕ → K → ℕ) (B : K → ℕ)
    (hmono : ∀ n k, l n k ≤ l (n + 1) k) (hbound : ∀ n k, l n k ≤ B k) :
    ∃ N : ℕ, l (N + 1) = l N ∧
      (∀ k : K,
        scheduleDagStart isFirst sameMoverNext sameDispNext hAcyc initStart (l (N + 1)) Δ tile k =
          scheduleDagStart isFirst sameMoverNext sameDispNext hAcyc initStart (l N) Δ tile k) ∧
      scheduleDagMakespan isFirst sameMoverNext sameDispNext hAcyc initStart (l (N + 1)) Δ tile =
        scheduleDagMakespan isFirst sameMoverNext sameDispNext hAcyc initStart (l N) Δ tile := by
  let S : ℕ → ℕ := fun n ↦ ∑ k : K, l n k
  have hS_mono : ∀ n, S n ≤ S (n + 1) := fun n ↦
    Finset.sum_le_sum fun k _ ↦ hmono n k
  have hS_bound : ∀ n, S n ≤ ∑ k : K, B k := fun n ↦
    Finset.sum_le_sum fun k _ ↦ hbound n k
  have hex : ∃ N, S (N + 1) = S N := by
    by_contra hne
    push Not at hne
    have hgrow : ∀ n, S 0 + n ≤ S n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hlt : S n < S (n + 1) := lt_of_le_of_ne (hS_mono n) (Ne.symm (hne n))
        omega
    have h1 := hgrow ((∑ k : K, B k) + 1)
    have h2 := hS_bound ((∑ k : K, B k) + 1)
    omega
  obtain ⟨N, hN⟩ := hex
  have hEq : l (N + 1) = l N := by
    funext k
    have hiff := (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset K))
      (f := l N) (g := l (N + 1)) (fun j _ ↦ hmono N j)).mp hN.symm
    exact (hiff k (Finset.mem_univ k)).symm
  refine ⟨N, hEq, fun k ↦ by rw [hEq], by rw [hEq]⟩

/-! ### Part 4: DAG-based Schedule Merging -/

/-- Merged schedule digraph combining batch-1 digraph `D₁` on `V₁`, batch-2 digraph `D₂` on `V₂`,
and forward cross-batch edges `cross v₁ v₂` directed from `Sum.inl v₁` to `Sum.inr v₂`. -/
def mergedScheduleDag {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂)
    (cross : V₁ → V₂ → Prop) : Digraph (V₁ ⊕ V₂) where
  Adj u v :=
    match u, v with
    | .inl x, .inl y => D₁.Adj x y
    | .inr x, .inr y => D₂.Adj x y
    | .inl x, .inr y => cross x y
    | .inr _, .inl _ => False

/-- Definitional unfolding of `mergedScheduleDag`. -/
lemma mergedScheduleDag_def {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂)
    (cross : V₁ → V₂ → Prop) :
    (mergedScheduleDag D₁ D₂ cross).Adj = fun u v ↦
      match u, v with
      | .inl x, .inl y => D₁.Adj x y
      | .inr x, .inr y => D₂.Adj x y
      | .inl x, .inr y => cross x y
      | .inr _, .inl _ => False := rfl

@[simp] theorem mergedScheduleDag_adj_inl_inl {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂)
    (cross : V₁ → V₂ → Prop) (x y : V₁) :
    (mergedScheduleDag D₁ D₂ cross).Adj (.inl x) (.inl y) ↔ D₁.Adj x y := Iff.rfl

@[simp] theorem mergedScheduleDag_adj_inr_inr {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂)
    (cross : V₁ → V₂ → Prop) (x y : V₂) :
    (mergedScheduleDag D₁ D₂ cross).Adj (.inr x) (.inr y) ↔ D₂.Adj x y := Iff.rfl

@[simp] theorem mergedScheduleDag_adj_inl_inr {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂)
    (cross : V₁ → V₂ → Prop) (x : V₁) (y : V₂) :
    (mergedScheduleDag D₁ D₂ cross).Adj (.inl x) (.inr y) ↔ cross x y := Iff.rfl

@[simp] theorem mergedScheduleDag_not_adj_inr_inl {V₁ V₂ : Type*} (D₁ : Digraph V₁)
    (D₂ : Digraph V₂) (cross : V₁ → V₂ → Prop) (x : V₂) (y : V₁) :
    ¬ (mergedScheduleDag D₁ D₂ cross).Adj (.inr x) (.inl y) := id

/-- Merging two acyclic batch digraphs via arbitrary forward cross-batch edges `V₁ → V₂` always
produces an acyclic digraph (on arbitrary universe-polymorphic vertex types). -/
theorem mergedScheduleDag_isAcyclic {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {cross : V₁ → V₂ → Prop} (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic) :
    (mergedScheduleDag D₁ D₂ cross).IsAcyclic := by
  have hinv : ∀ ⦃x y : V₁ ⊕ V₂⦄,
      Relation.TransGen (mergedScheduleDag D₁ D₂ cross).Adj x y →
        match x, y with
        | .inl u, .inl v => Relation.TransGen D₁.Adj u v
        | .inr u, .inr v => Relation.TransGen D₂.Adj u v
        | .inl _, .inr _ => True
        | .inr _, .inl _ => False := by
    intro x y hxy
    induction hxy with
    | @single b hab =>
      cases x <;> cases b
      · exact Relation.TransGen.single hab
      · trivial
      · exact hab
      · exact Relation.TransGen.single hab
    | @tail b c _ hbc ih =>
      cases x <;> cases b <;> cases c
      · exact ih.tail hbc
      · trivial
      · exact False.elim hbc
      · trivial
      · exact ih.elim
      · exact ih.elim
      · exact hbc
      · exact ih.tail hbc
  rw [Digraph.isAcyclic_iff]
  intro v hvv
  cases v with
  | inl u => exact (Digraph.isAcyclic_iff.mp h₁) u (hinv hvv)
  | inr u => exact (Digraph.isAcyclic_iff.mp h₂) u (hinv hvv)

/-- Combined edge weights on the merged schedule DAG `V₁ ⊕ V₂`. -/
def mergedScheduleWeight {V₁ V₂ : Type*}
    (w₁ : V₁ → V₁ → ℕ) (w₂ : V₂ → V₂ → ℕ) (wCross : V₁ → V₂ → ℕ) :
    (V₁ ⊕ V₂) → (V₁ ⊕ V₂) → ℕ
  | .inl x, .inl y => w₁ x y
  | .inr x, .inr y => w₂ x y
  | .inl x, .inr y => wCross x y
  | .inr _, .inl _ => 0

@[simp] lemma mergedScheduleWeight_inl_inl {V₁ V₂ : Type*}
    (w₁ : V₁ → V₁ → ℕ) (w₂ : V₂ → V₂ → ℕ) (wCross : V₁ → V₂ → ℕ) (x y : V₁) :
    mergedScheduleWeight w₁ w₂ wCross (.inl x) (.inl y) = w₁ x y := rfl

@[simp] lemma mergedScheduleWeight_inr_inr {V₁ V₂ : Type*}
    (w₁ : V₁ → V₁ → ℕ) (w₂ : V₂ → V₂ → ℕ) (wCross : V₁ → V₂ → ℕ) (x y : V₂) :
    mergedScheduleWeight w₁ w₂ wCross (.inr x) (.inr y) = w₂ x y := rfl

@[simp] lemma mergedScheduleWeight_inl_inr {V₁ V₂ : Type*}
    (w₁ : V₁ → V₁ → ℕ) (w₂ : V₂ → V₂ → ℕ) (wCross : V₁ → V₂ → ℕ) (x : V₁) (y : V₂) :
    mergedScheduleWeight w₁ w₂ wCross (.inl x) (.inr y) = wCross x y := rfl

/-- Longest-path earliest start times on `mergedScheduleDag` coincide identically with
`dagLongestPath D₁` on every vertex `.inl v₁` of the first batch. -/
theorem dagLongestPath_merged_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (D₁ : Digraph V₁) (D₂ : Digraph V₂) (cross : V₁ → V₂ → Prop)
    (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic)
    (w₁ : V₁ → V₁ → ℕ) (w₂ : V₂ → V₂ → ℕ) (wCross : V₁ → V₂ → ℕ) (v₁ : V₁) :
    dagLongestPath (mergedScheduleDag D₁ D₂ cross) (mergedScheduleDag_isAcyclic h₁ h₂)
      (mergedScheduleWeight w₁ w₂ wCross) (.inl v₁) = dagLongestPath D₁ h₁ w₁ v₁ := by
  classical
  let D := mergedScheduleDag D₁ D₂ cross
  let hM := mergedScheduleDag_isAcyclic (cross := cross) h₁ h₂
  let w := mergedScheduleWeight w₁ w₂ wCross
  refine (wellFounded_adj_of_isAcyclic h₁).induction
    (C := fun x ↦ dagLongestPath D hM w (.inl x) = dagLongestPath D₁ h₁ w₁ x) v₁ fun x ih ↦ ?_
  rw [dagLongestPath_eq_sup D hM w (.inl x), dagLongestPath_eq_sup D₁ h₁ w₁ x]
  apply le_antisymm
  · refine Finset.sup_le fun u _ ↦ ?_
    cases u with
    | inl u₁ =>
      split_ifs with hux
      · have hux₁ : D₁.Adj u₁ x := hux
        rw [ih u₁ hux₁]
        have hle := Finset.le_sup
          (f := fun y : V₁ ↦ if D₁.Adj y x then dagLongestPath D₁ h₁ w₁ y + w₁ y x else 0)
          (Finset.mem_univ u₁)
        simpa [w, hux₁] using hle
      · exact Nat.zero_le _
    | inr u₂ =>
      have hnot : ¬ D.Adj (.inr u₂) (.inl x) :=
        mergedScheduleDag_not_adj_inr_inl D₁ D₂ cross u₂ x
      simp [hnot]
  · refine Finset.sup_le fun u₁ _ ↦ ?_
    split_ifs with hux₁
    · have hux : D.Adj (.inl u₁) (.inl x) := hux₁
      have hle := Finset.le_sup
        (f := fun u : V₁ ⊕ V₂ ↦ if D.Adj u (.inl x) then dagLongestPath D hM w u + w u (.inl x)
          else 0)
        (Finset.mem_univ (.inl u₁))
      simpa [w, hux, ih u₁ hux₁] using hle
    · exact Nat.zero_le _

/-- Earliest start times on the merged DAG dominate the standalone batch-2 earliest start times on
every vertex `.inr v₂`. -/
theorem dagLongestPath_merged_inr_ge {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (D₁ : Digraph V₁) (D₂ : Digraph V₂) (cross : V₁ → V₂ → Prop)
    (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic)
    (w₁ : V₁ → V₁ → ℕ) (w₂ : V₂ → V₂ → ℕ) (wCross : V₁ → V₂ → ℕ) (v₂ : V₂) :
    dagLongestPath D₂ h₂ w₂ v₂ ≤
      dagLongestPath (mergedScheduleDag D₁ D₂ cross) (mergedScheduleDag_isAcyclic h₁ h₂)
        (mergedScheduleWeight w₁ w₂ wCross) (.inr v₂) := by
  refine dagLongestPath_le_of_feasible D₂ h₂ w₂
    (S' := fun x ↦ dagLongestPath (mergedScheduleDag D₁ D₂ cross)
      (mergedScheduleDag_isAcyclic h₁ h₂) (mergedScheduleWeight w₁ w₂ wCross) (.inr x))
    (fun u₂ x₂ hux ↦ ?_) v₂
  exact dagLongestPath_feasible (mergedScheduleDag D₁ D₂ cross)
    (mergedScheduleDag_isAcyclic h₁ h₂) (mergedScheduleWeight w₁ w₂ wCross)
    (show (mergedScheduleDag D₁ D₂ cross).Adj (.inr u₂) (.inr x₂) from hux)

/-- Every cross-batch precedence edge `cross u₁ v₂` is respected by earliest-start propagation on
the merged DAG, relative to the exact batch-1 start time `dagLongestPath D₁ h₁ w₁ u₁`. -/
theorem dagLongestPath_merged_cross_feasible {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (D₁ : Digraph V₁) (D₂ : Digraph V₂) (cross : V₁ → V₂ → Prop)
    (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic)
    (w₁ : V₁ → V₁ → ℕ) (w₂ : V₂ → V₂ → ℕ) (wCross : V₁ → V₂ → ℕ)
    {u₁ : V₁} {v₂ : V₂} (hcross : cross u₁ v₂) :
    dagLongestPath D₁ h₁ w₁ u₁ + wCross u₁ v₂ ≤
      dagLongestPath (mergedScheduleDag D₁ D₂ cross) (mergedScheduleDag_isAcyclic h₁ h₂)
        (mergedScheduleWeight w₁ w₂ wCross) (.inr v₂) := by
  rw [← dagLongestPath_merged_inl D₁ D₂ cross h₁ h₂ w₁ w₂ wCross u₁]
  exact dagLongestPath_feasible (mergedScheduleDag D₁ D₂ cross)
    (mergedScheduleDag_isAcyclic h₁ h₂) (mergedScheduleWeight w₁ w₂ wCross)
    (show (mergedScheduleDag D₁ D₂ cross).Adj (.inl u₁) (.inr v₂) from hcross)

/-- Joint minimality of earliest-start propagation on the merged schedule DAG across all
intra-batch and cross-batch feasible schedules `(S₁, S₂)`. -/
theorem dagLongestPath_merged_minimal {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (D₁ : Digraph V₁) (D₂ : Digraph V₂) (cross : V₁ → V₂ → Prop)
    (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic)
    (w₁ : V₁ → V₁ → ℕ) (w₂ : V₂ → V₂ → ℕ) (wCross : V₁ → V₂ → ℕ)
    {S₁ : V₁ → ℕ} {S₂ : V₂ → ℕ}
    (hS₁ : ∀ ⦃u₁ v₁ : V₁⦄, D₁.Adj u₁ v₁ → S₁ u₁ + w₁ u₁ v₁ ≤ S₁ v₁)
    (hS₂ : ∀ ⦃u₂ v₂ : V₂⦄, D₂.Adj u₂ v₂ → S₂ u₂ + w₂ u₂ v₂ ≤ S₂ v₂)
    (hScross : ∀ ⦃u₁ : V₁⦄ ⦃v₂ : V₂⦄, cross u₁ v₂ → S₁ u₁ + wCross u₁ v₂ ≤ S₂ v₂) :
    (∀ v₁ : V₁, dagLongestPath (mergedScheduleDag D₁ D₂ cross)
        (mergedScheduleDag_isAcyclic h₁ h₂) (mergedScheduleWeight w₁ w₂ wCross) (.inl v₁) ≤
        S₁ v₁) ∧
      (∀ v₂ : V₂, dagLongestPath (mergedScheduleDag D₁ D₂ cross)
        (mergedScheduleDag_isAcyclic h₁ h₂) (mergedScheduleWeight w₁ w₂ wCross) (.inr v₂) ≤
        S₂ v₂) := by
  have hedge : ∀ ⦃u v : V₁ ⊕ V₂⦄, (mergedScheduleDag D₁ D₂ cross).Adj u v →
      Sum.elim S₁ S₂ u + mergedScheduleWeight w₁ w₂ wCross u v ≤ Sum.elim S₁ S₂ v := by
    intro u v huv
    cases u with
    | inl u₁ =>
      cases v with
      | inl v₁ => exact hS₁ huv
      | inr v₂ => exact hScross huv
    | inr u₂ =>
      cases v with
      | inl v₁ => exact (mergedScheduleDag_not_adj_inr_inl D₁ D₂ cross u₂ v₁ huv).elim
      | inr v₂ => exact hS₂ huv
  exact ⟨fun v₁ ↦ dagLongestPath_le_of_feasible _ _ _ hedge (.inl v₁),
    fun v₂ ↦ dagLongestPath_le_of_feasible _ _ _ hedge (.inr v₂)⟩

/-- Cross-batch adjacency relation connecting terminal vertices of batch 1 to initial vertices of
batch 2 (transit handoff) and connecting the last batch-1 task on any tile to the first batch-2
task on the same tile (dispenser conflict handoff). -/
def batchCrossAdj {V₁ V₂ : Type*}
    (isTerminal₁ isLastOnTile₁ : V₁ → Prop) (isInitial₂ isFirstOnTile₂ : V₂ → Prop)
    (tile₁ : V₁ → ℕ × ℕ) (tile₂ : V₂ → ℕ × ℕ) (v₁ : V₁) (v₂ : V₂) : Prop :=
  (isTerminal₁ v₁ ∧ isInitial₂ v₂) ∨
    (isLastOnTile₁ v₁ ∧ isFirstOnTile₂ v₂ ∧ tile₁ v₁ = tile₂ v₂)

/-- Definitional unfolding of `batchCrossAdj`. -/
lemma batchCrossAdj_def {V₁ V₂ : Type*}
    (isTerminal₁ isLastOnTile₁ : V₁ → Prop) (isInitial₂ isFirstOnTile₂ : V₂ → Prop)
    (tile₁ : V₁ → ℕ × ℕ) (tile₂ : V₂ → ℕ × ℕ) (v₁ : V₁) (v₂ : V₂) :
    batchCrossAdj isTerminal₁ isLastOnTile₁ isInitial₂ isFirstOnTile₂ tile₁ tile₂ v₁ v₂ =
      ((isTerminal₁ v₁ ∧ isInitial₂ v₂) ∨
        (isLastOnTile₁ v₁ ∧ isFirstOnTile₂ v₂ ∧ tile₁ v₁ = tile₂ v₂)) := rfl

/-- Merging two acyclic batch schedule DAGs via terminal-to-initial and same-tile handoff edges
always preserves acyclicity. -/
theorem mergedScheduleDag_batchCrossAdj_isAcyclic {V₁ V₂ : Type*}
    {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (isTerminal₁ isLastOnTile₁ : V₁ → Prop) (isInitial₂ isFirstOnTile₂ : V₂ → Prop)
    (tile₁ : V₁ → ℕ × ℕ) (tile₂ : V₂ → ℕ × ℕ)
    (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic) :
    (mergedScheduleDag D₁ D₂
      (batchCrossAdj isTerminal₁ isLastOnTile₁ isInitial₂ isFirstOnTile₂ tile₁ tile₂)).IsAcyclic :=
  mergedScheduleDag_isAcyclic h₁ h₂

end Papers.arxiv_2604_21029
