module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mauro Lucci, Graciela Nasini, Paola Tolomei,
and Luis Miguel Torres, "Double-Partition Coloring problem: a unified approach for conflict-free
coloring of hypergraphs and other coloring problems in graphs", arXiv:2610.09154 (v1),
https://arxiv.org/abs/2610.09154. Original paper copyright (c) 2026 Mauro Lucci, Graciela Nasini,
Paola Tolomei, Luis Miguel Torres, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_09154.Reductions
public import Papers.arxiv_2610_09154.ConflictFree

/-!
# Two-Step and One-Step Greedy Heuristics for the Double-Partition Coloring Problem

This module formalizes the constructive greedy heuristics for the Double-Partition Coloring Problem
(DPCP) from `arXiv:2610.09154v1` under standard Lean axioms:
1. The iterative two-step vertex-selection heuristic (`greedyVertexSelection`), its soundness for
   arbitrary selection rules, its universal termination guarantee whenever every `q ∈ Q` is an
   independent set in `G`, and its specializations to VCP, PCP, and CFCP instances.
2. Concrete degree-based vertex-selection scores (`degScore`, `qDegScore`, `sqDegScore`), canonical
   score-minimizing rules (`minScoreSelectionRule`, `degSelectionRule`, `qDegSelectionRule`,
   `sqDegSelectionRule`), and a feasible LCP-derived DPCP instance on which a valid initial vertex
   choice causes an uncolored part to become empty.
3. The one-step heuristic's saturation degree (`saturationDeg`), admissible color rule
   (`IsAdmissibleOneStepColor`), conflict-removal set (`oneStepConflictSet`), invariant
   preservation, and exact characterization of unextendable vertices in `partOf hQ v`.

## Main declarations

- **Two-step greedy vertex-selection heuristic (`Papers.arxiv_2610_09154`)**:
  `IsSelectionRule`, `twoStepRemovedSet`, `greedyVertexSelectionAux`, `greedyVertexSelection`,
  `isFeasibleRepresentativeSet_of_greedyVertexSelection_eq_some`,
  `exists_doublePartitionColoring_of_greedyVertexSelection_eq_some`,
  `exists_greedyVertexSelection_eq_some_of_forall_isIndepSet`,
  `exists_greedyVertexSelection_vcp`, `exists_greedyVertexSelection_pcp`,
  `exists_greedyVertexSelection_cfcp`, `exists_cfColoring_of_greedyVertexSelection_cfcp`.
- **Selection scores and LCP failure witness (`Papers.arxiv_2610_09154`)**:
  `degScore`, `degScore_univ_eq_degree`, `qDegScore`, `qDegScore_le_degScore`, `sqDegScore`,
  `sqDegScore_empty`, `minScoreSelectionRule`, `isSelectionRule_minScoreSelectionRule`,
  `degSelectionRule`, `qDegSelectionRule`, `sqDegSelectionRule`, `lcpFailureLists`,
  `isDPCPFeasible_lcpFailure`, `lcpFailureSelectionRule`, `isSelectionRule_lcpFailureSelectionRule`,
  `greedyVertexSelection_lcpFailure_eq_none`.
- **One-step conflict removal and invariants (`Papers.arxiv_2610_09154`)**:
  `saturationDeg`, `IsPartConstantColoring`, `IsAdmissibleOneStepColor`,
  `IsOneStepSurvivingConsistent`, `oneStepConflictSet`,
  `isPartialProperColoring_update_of_admissible`, `isPartConstantColoring_update_of_admissible`,
  `isOneStepSurvivingConsistent_diff`, `not_isSome_of_mem_oneStepRemoved`,
  `exists_extension_isSome_partOf_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.09154v1`):
- `\label{sec:heuristics}`, `\label{algo.2-step.I}` (lines
  1001–1049): two-step greedy heuristic, soundness, and universal success under `Q`-stability.
- `\label{remark.2.step.heuristic.success}` (lines 1051–1053): guaranteed success on VCP, PCP, CFCP.
- Lines 1055–1068: LCP failure witness and `Deg`, `QDeg`, `SQDeg` criteria.
- `\label{sec:heuristics:1:step}` (lines 1074–1094): one-step conflict removal and invariants.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09154

open SimpleGraph

/-! ### 1. Two-Step Greedy Vertex Selection, Soundness, and Universal Success -/

section TwoStepGreedy

variable {V : Type*} {G : SimpleGraph V} {P Q : Set (Set V)}

/-- A vertex-selection rule `sel` chooses, whenever `I` is nonempty and every remaining part `p ∈ I`
still intersects the surviving vertex set `U`, a part `(sel W I U).1 ∈ I` and a surviving vertex
`(sel W I U).2 ∈ (sel W I U).1 ∩ U`. -/
def IsSelectionRule (sel : Set V → Set (Set V) → Set V → Set V × V) : Prop :=
  ∀ (W : Set V) (I : Set (Set V)) (U : Set V),
    I.Nonempty → (∀ p ∈ I, (p ∩ U).Nonempty) →
      (sel W I U).1 ∈ I ∧ (sel W I U).2 ∈ (sel W I U).1 ∩ U

theorem isSelectionRule_def (sel : Set V → Set (Set V) → Set V → Set V × V) :
    IsSelectionRule sel =
      (∀ (W : Set V) (I : Set (Set V)) (U : Set V),
        I.Nonempty → (∀ p ∈ I, (p ∩ U).Nonempty) →
          (sel W I U).1 ∈ I ∧ (sel W I U).2 ∈ (sel W I U).1 ∩ U) := rfl

@[grind =]
theorem isSelectionRule_iff {sel : Set V → Set (Set V) → Set V → Set V × V} :
    IsSelectionRule sel ↔
      ∀ (W : Set V) (I : Set (Set V)) (U : Set V),
        I.Nonempty → (∀ p ∈ I, (p ∩ U).Nonempty) →
          (sel W I U).1 ∈ I ∧ (sel W I U).2 ∈ (sel W I U).1 ∩ U := Iff.rfl

/-- Vertices removed from the surviving instance when selecting vertex `v` from part `p`:
all remaining vertices `p \ {v}` of `p` together with all neighbors of `v` in `partOf hQ v`. -/
def twoStepRemovedSet (G : SimpleGraph V) (hQ : Setoid.IsPartition Q)
    (p : Set V) (v : V) : Set V :=
  (p \ {v}) ∪ (G.neighborSet v ∩ partOf hQ v)

theorem twoStepRemovedSet_def (G : SimpleGraph V) (hQ : Setoid.IsPartition Q)
    (p : Set V) (v : V) :
    twoStepRemovedSet G hQ p v = (p \ {v}) ∪ (G.neighborSet v ∩ partOf hQ v) := rfl

@[simp, grind =]
theorem mem_twoStepRemovedSet_iff {hQ : Setoid.IsPartition Q} {p : Set V} {v u : V} :
    u ∈ twoStepRemovedSet G hQ p v ↔ (u ∈ p ∧ u ≠ v) ∨ (G.Adj v u ∧ u ∈ partOf hQ v) := Iff.rfl

/-- Fuel-indexed recursion for the two-step greedy vertex-selection phase over `k` remaining
uncolored parts in `I`. -/
noncomputable def greedyVertexSelectionAux (G : SimpleGraph V) (hQ : Setoid.IsPartition Q)
    (sel : Set V → Set (Set V) → Set V → Set V × V) :
    ℕ → Set V → Set (Set V) → Set V → Option (Set V)
  | 0, W, I, _ => by classical exact if I = ∅ then some W else none
  | k + 1, W, I, U => by
    classical
    exact
      if I = ∅ then some W
      else
        let pv := sel W I U
        if pv.1 ∈ I ∧ pv.2 ∈ pv.1 ∩ U then
          let W' := W ∪ {pv.2}
          let I' := I \ {pv.1}
          let U' := U \ twoStepRemovedSet G hQ pv.1 pv.2
          if ∀ p' ∈ I', (p' ∩ U').Nonempty then
            greedyVertexSelectionAux G hQ sel k W' I' U'
          else none
        else none

private lemma greedyVertexSelectionAux_zero {hQ : Setoid.IsPartition Q}
    {sel : Set V → Set (Set V) → Set V → Set V × V} {W W_out : Set V}
    {I : Set (Set V)} {U : Set V} :
    greedyVertexSelectionAux G hQ sel 0 W I U = some W_out ↔ I = ∅ ∧ W = W_out := by
  classical simp only [greedyVertexSelectionAux]; split_ifs with hI <;> simp [hI]

private lemma greedyVertexSelectionAux_succ_of_ne_empty {hQ : Setoid.IsPartition Q}
    {sel : Set V → Set (Set V) → Set V → Set V × V} {k : ℕ} {W : Set V} {I : Set (Set V)}
    {U : Set V} (hI : I ≠ ∅) (hsel : (sel W I U).1 ∈ I ∧ (sel W I U).2 ∈ (sel W I U).1 ∩ U)
    (hne : ∀ p' ∈ I \ {(sel W I U).1},
      (p' ∩ (U \ twoStepRemovedSet G hQ (sel W I U).1 (sel W I U).2)).Nonempty) :
    greedyVertexSelectionAux G hQ sel (k + 1) W I U =
      greedyVertexSelectionAux G hQ sel k (W ∪ {(sel W I U).2}) (I \ {(sel W I U).1})
        (U \ twoStepRemovedSet G hQ (sel W I U).1 (sel W I U).2) := by
  classical dsimp only [greedyVertexSelectionAux]; split_ifs with h1
  · exact False.elim (hI h1)
  · rfl

private lemma greedyVertexSelectionAux_succ_eq_none {hQ : Setoid.IsPartition Q}
    {sel : Set V → Set (Set V) → Set V → Set V × V} {k : ℕ} {W : Set V} {I : Set (Set V)}
    {U : Set V} (hI : I ≠ ∅) (hsel : (sel W I U).1 ∈ I ∧ (sel W I U).2 ∈ (sel W I U).1 ∩ U)
    (hfail : ¬ ∀ p' ∈ I \ {(sel W I U).1},
      (p' ∩ (U \ twoStepRemovedSet G hQ (sel W I U).1 (sel W I U).2)).Nonempty) :
    greedyVertexSelectionAux G hQ sel (k + 1) W I U = none := by
  classical dsimp only [greedyVertexSelectionAux]; split_ifs with h1
  · exact False.elim (hI h1)
  · rfl

private lemma greedyVertexSelectionAux_succ_eq_some_inv {hQ : Setoid.IsPartition Q}
    {sel : Set V → Set (Set V) → Set V → Set V × V} {k : ℕ} {W W_out : Set V} {I : Set (Set V)}
    {U : Set V} (hI : I ≠ ∅)
    (hrun : greedyVertexSelectionAux G hQ sel (k + 1) W I U = some W_out) :
    (sel W I U).1 ∈ I ∧ (sel W I U).2 ∈ (sel W I U).1 ∩ U ∧
      greedyVertexSelectionAux G hQ sel k (W ∪ {(sel W I U).2}) (I \ {(sel W I U).1})
        (U \ twoStepRemovedSet G hQ (sel W I U).1 (sel W I U).2) = some W_out := by
  classical
  dsimp only [greedyVertexSelectionAux] at hrun
  split_ifs at hrun with h1 h2 h3
  · exact False.elim (hI h1)
  · exact ⟨h2.1, h2.2, hrun⟩

/-- Two-step greedy vertex-selection heuristic: starting from `W = ∅`, `I = P`, and surviving
vertex set `U = Set.univ`, iteratively selects `p ∈ I` and `v ∈ p ∩ U` via `sel`, removes
`twoStepRemovedSet G hQ p v`, fails (`none`) if some remaining `p' ∈ I'` becomes empty in `U'`, and
returns `some W` once `I = ∅`. -/
noncomputable def greedyVertexSelection (G : SimpleGraph V) (P : Set (Set V))
    (hQ : Setoid.IsPartition Q) (sel : Set V → Set (Set V) → Set V → Set V × V) :
    Option (Set V) :=
  greedyVertexSelectionAux G hQ sel P.ncard ∅ P Set.univ

theorem greedyVertexSelection_def (G : SimpleGraph V) (P : Set (Set V))
    (hQ : Setoid.IsPartition Q) (sel : Set V → Set (Set V) → Set V → Set V × V) :
    greedyVertexSelection G P hQ sel =
      greedyVertexSelectionAux G hQ sel P.ncard ∅ P Set.univ := rfl

private lemma greedyAux_sound [Finite V] (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q)
    (sel : Set V → Set (Set V) → Set V → Set V × V) :
    ∀ (k : ℕ) (W : Set V) (I : Set (Set V)) (U : Set V) (W_out : Set V),
      I ⊆ P → I.ncard = k → (∀ p ∈ P \ I, ∃! v : V, v ∈ W ∧ v ∈ p) →
      (∀ p ∈ I, W ∩ p = ∅) → (∀ q ∈ Q, G.IsIndepSet (W ∩ q)) →
      (∀ w ∈ W, ∀ u ∈ U, u ∈ partOf hQ w → ¬ G.Adj w u) →
      greedyVertexSelectionAux G hQ sel k W I U = some W_out →
      IsFeasibleRepresentativeSet G P Q W_out
  | 0, W, I, _, W_out, _, _, hrep_done, _, hind, _, hrun => by
    rcases greedyVertexSelectionAux_zero.mp hrun with ⟨rfl, rfl⟩
    exact ⟨fun p hp ↦ hrep_done p ⟨hp, fun h ↦ h⟩, hind⟩
  | k + 1, W, I, U, W_out, hI_sub, hI_card, hrep_done, hdisj_I, hind, hsafe, hrun => by
    have hI_ne_emp : I ≠ ∅ := by
      intro hemp; rw [hemp, Set.ncard_empty] at hI_card; exact Nat.succ_ne_zero k hI_card.symm
    obtain ⟨hpI, ⟨hvp, hvU⟩, hrun'⟩ := greedyVertexSelectionAux_succ_eq_some_inv hI_ne_emp hrun
    set pv := sel W I U
    have hcard' : (I \ {pv.1}).ncard = k := by
      rw [Set.ncard_sdiff_singleton_of_mem hpI, hI_card, Nat.add_sub_cancel]
    refine greedyAux_sound hP hQ sel k (W ∪ {pv.2}) (I \ {pv.1})
      (U \ twoStepRemovedSet G hQ pv.1 pv.2) W_out
      (Set.sdiff_subset.trans hI_sub) hcard' ?_ ?_ ?_ ?_ hrun'
    · rintro p₀ ⟨hp₀P, hp₀I'⟩
      by_cases hp₀_eq : p₀ = pv.1
      · subst p₀
        refine ⟨pv.2, ⟨Or.inr rfl, hvp⟩, fun u ⟨huW', hup₀⟩ ↦ huW'.elim
          (fun huW ↦
            False.elim (Set.eq_empty_iff_forall_notMem.mp (hdisj_I pv.1 hpI) u ⟨huW, hup₀⟩))
          id⟩
      · have hdisj_p : Disjoint p₀ pv.1 := hP.pairwiseDisjoint hp₀P (hI_sub hpI) hp₀_eq
        obtain ⟨u₀, ⟨hu₀W, hu₀p⟩, huniq⟩ := hrep_done p₀ ⟨hp₀P, fun hp₀I ↦ hp₀I' ⟨hp₀I, hp₀_eq⟩⟩
        refine ⟨u₀, ⟨Or.inl hu₀W, hu₀p⟩, fun u ⟨huW', hup₀⟩ ↦ huniq u ⟨?_, hup₀⟩⟩
        exact huW'.elim id fun hu_eq ↦ False.elim (Set.disjoint_left.mp hdisj_p hup₀ (hu_eq ▸ hvp))
    · rintro p' ⟨hp'I, hp'ne⟩
      have hdisj_p : Disjoint p' pv.1 := hP.pairwiseDisjoint (hI_sub hp'I) (hI_sub hpI) hp'ne
      ext u
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro (huW | rfl) hup'
      · exact Set.eq_empty_iff_forall_notMem.mp (hdisj_I p' hp'I) u ⟨huW, hup'⟩
      · exact Set.disjoint_left.mp hdisj_p hup' hvp
    · intro q hq x hx y hy hxy hadj
      rcases hx with ⟨hxW | rfl, hxq⟩ <;> rcases hy with ⟨hyW | rfl, hyq⟩
      · exact hind q hq ⟨hxW, hxq⟩ ⟨hyW, hyq⟩ hxy hadj
      · exact hsafe x hxW pv.2 hvU ((partOf_eq_of_mem hQ hq hxq).symm ▸ hyq) hadj
      · exact hsafe y hyW pv.2 hvU ((partOf_eq_of_mem hQ hq hyq).symm ▸ hxq) hadj.symm
      · exact hxy rfl
    · rintro w (hwW | rfl) u ⟨huU, hu_rem⟩ hu_part hadj
      · exact hsafe w hwW u huU hu_part hadj
      · exact hu_rem (Or.inr ⟨hadj, hu_part⟩)

/-- **Soundness of two-step greedy vertex selection**: on a finite graph `G` with partitions `P` and
`Q`, whenever `greedyVertexSelection G P hQ sel` returns `some W`, `W` is a feasible set of
representatives of `(G, P, Q)`. -/
theorem isFeasibleRepresentativeSet_of_greedyVertexSelection_eq_some [Finite V]
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q)
    {sel : Set V → Set (Set V) → Set V → Set V × V} {W : Set V}
    (hrun : greedyVertexSelection G P hQ sel = some W) :
    IsFeasibleRepresentativeSet G P Q W :=
  greedyAux_sound hP hQ sel P.ncard ∅ P Set.univ W Set.Subset.rfl rfl
    (fun _ h ↦ False.elim (h.2 h.1)) (fun _ _ ↦ Set.empty_inter _)
    (fun _ _ _ h ↦ False.elim h.1) (fun _ h ↦ False.elim h) hrun

/-- Combining a successful run `greedyVertexSelection G P hQ sel = some W` with any proper vertex
coloring `C` of `quotientGraph G Q W` produces a double-partition coloring of `(G, P, Q)`. -/
theorem exists_doublePartitionColoring_of_greedyVertexSelection_eq_some [Finite V]
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q)
    {sel : Set V → Set (Set V) → Set V → Set V × V} {W : Set V}
    (hrun : greedyVertexSelection G P hQ sel = some W) {α : Type*}
    (C : (quotientGraph G Q W).Coloring α) :
    ∃ c : V → Option α, IsDoublePartitionColoring G P Q c ∧ coloredSet c = W :=
  (isFeasibleRepresentativeSet_of_greedyVertexSelection_eq_some hP hQ hrun
    ).exists_doublePartitionColoring_of_quotientColoring hQ C

private lemma greedyAux_succeeds_of_forall_isIndepSet [Finite V]
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q)
    (hQ_indep : ∀ q ∈ Q, G.IsIndepSet q)
    {sel : Set V → Set (Set V) → Set V → Set V × V} (hsel : IsSelectionRule sel) :
    ∀ (k : ℕ) (W : Set V) (I : Set (Set V)) (U : Set V),
      I ⊆ P → I.ncard = k → (∀ p ∈ I, (p ∩ U).Nonempty) →
      ∃ W_out : Set V, greedyVertexSelectionAux G hQ sel k W I U = some W_out
  | 0, W, I, _, hI_sub, hI_card, _ => by
    have hI_emp : I = ∅ := (Set.ncard_eq_zero ((finite_of_isPartition hP).subset hI_sub)).mp hI_card
    exact ⟨W, greedyVertexSelectionAux_zero.mpr ⟨hI_emp, rfl⟩⟩
  | k + 1, W, I, U, hI_sub, hI_card, hIU_ne => by
    have hI_fin : I.Finite := (finite_of_isPartition hP).subset hI_sub
    have hI_ne : I.Nonempty := (Set.ncard_pos hI_fin).mp (by omega)
    have hsel_valid := hsel W I U hI_ne hIU_ne
    set pv := sel W I U
    have hcard' : (I \ {pv.1}).ncard = k := by
      rw [Set.ncard_sdiff_singleton_of_mem hsel_valid.1, hI_card, Nat.add_sub_cancel]
    have hnext_ne : ∀ p' ∈ I \ {pv.1},
        (p' ∩ (U \ twoStepRemovedSet G hQ pv.1 pv.2)).Nonempty := by
      rintro p' ⟨hp'I, hp'ne⟩
      obtain ⟨u, hup', huU⟩ := hIU_ne p' hp'I
      have hdisj : Disjoint p' pv.1 :=
        hP.pairwiseDisjoint (hI_sub hp'I) (hI_sub hsel_valid.1) hp'ne
      refine ⟨u, hup', huU, ?_⟩
      rintro (⟨hupv, -⟩ | ⟨hadj, hu_part⟩)
      · exact Set.disjoint_left.mp hdisj hup' hupv
      · exact hQ_indep (partOf hQ pv.2) (partOf_mem hQ pv.2) (mem_partOf hQ pv.2) hu_part
          (G.ne_of_adj hadj) hadj
    obtain ⟨W_out, hrec⟩ := greedyAux_succeeds_of_forall_isIndepSet hP hQ hQ_indep hsel k
      (W ∪ {pv.2}) (I \ {pv.1}) (U \ twoStepRemovedSet G hQ pv.1 pv.2)
      (Set.sdiff_subset.trans hI_sub) hcard' hnext_ne
    exact ⟨W_out, (greedyVertexSelectionAux_succ_of_ne_empty hI_ne.ne_empty hsel_valid
      hnext_ne).trans hrec⟩

/-- **Universal success under `Q`-stability**: whenever every part `q ∈ Q` is an independent set in
`G`, `greedyVertexSelection` terminates successfully with a feasible set of representatives for
every valid selection rule `sel`. -/
theorem exists_greedyVertexSelection_eq_some_of_forall_isIndepSet [Finite V]
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q)
    (hQ_indep : ∀ q ∈ Q, G.IsIndepSet q)
    {sel : Set V → Set (Set V) → Set V → Set V × V} (hsel : IsSelectionRule sel) :
    ∃ W : Set V,
      greedyVertexSelection G P hQ sel = some W ∧ IsFeasibleRepresentativeSet G P Q W := by
  have hinit : ∀ p ∈ P, (p ∩ Set.univ).Nonempty := fun p hp ↦ by
    rw [Set.inter_univ]; exact Setoid.nonempty_of_mem_partition hP hp
  obtain ⟨W, hrun⟩ := greedyAux_succeeds_of_forall_isIndepSet hP hQ hQ_indep hsel P.ncard ∅ P
    Set.univ Set.Subset.rfl rfl hinit
  exact ⟨W, hrun, isFeasibleRepresentativeSet_of_greedyVertexSelection_eq_some hP hQ hrun⟩

/-- For any finite VCP instance `(G, singletonPartition V, singletonPartition V)` and any valid
selection rule `sel`, `greedyVertexSelection` succeeds and returns `Set.univ`. -/
theorem exists_greedyVertexSelection_vcp [Finite V] (G : SimpleGraph V)
    {sel : Set V → Set (Set V) → Set V → Set V × V} (hsel : IsSelectionRule sel) :
    greedyVertexSelection G (singletonPartition V) (isPartition_singletonPartition V) sel =
      some Set.univ ∧
      IsFeasibleRepresentativeSet G (singletonPartition V) (singletonPartition V) Set.univ := by
  obtain ⟨W, hrun, hfeas⟩ := exists_greedyVertexSelection_eq_some_of_forall_isIndepSet
    (isPartition_singletonPartition V) (isPartition_singletonPartition V)
    (fun q hq ↦ by
      obtain ⟨v, rfl⟩ := mem_singletonPartition_iff.mp hq
      exact Set.subsingleton_singleton.pairwise _) hsel
  have hW_univ : W = Set.univ := by
    ext v; simp only [Set.mem_univ, iff_true]
    obtain ⟨w, ⟨hwW, hwv⟩, -⟩ := hfeas.1 {v} (singleton_mem_singletonPartition v)
    rwa [Set.mem_singleton_iff.mp hwv] at hwW
  subst hW_univ; exact ⟨hrun, hfeas⟩

/-- For any finite PCP instance `(G, P, singletonPartition V)` with `hP : Setoid.IsPartition P` and
any valid selection rule `sel`, `greedyVertexSelection` always succeeds. -/
theorem exists_greedyVertexSelection_pcp [Finite V] (G : SimpleGraph V)
    (hP : Setoid.IsPartition P)
    {sel : Set V → Set (Set V) → Set V → Set V × V} (hsel : IsSelectionRule sel) :
    ∃ W : Set V,
      greedyVertexSelection G P (isPartition_singletonPartition V) sel = some W ∧
        IsFeasibleRepresentativeSet G P (singletonPartition V) W :=
  exists_greedyVertexSelection_eq_some_of_forall_isIndepSet hP
    (isPartition_singletonPartition V) (fun q hq ↦ by
      obtain ⟨v, rfl⟩ := mem_singletonPartition_iff.mp hq
      exact Set.subsingleton_singleton.pairwise _) hsel

/-- For any hypergraph `H` with `H.vertexSet.Finite` and any valid selection rule `sel`,
`greedyVertexSelection` always succeeds on the CFCP conflict-graph instance. -/
theorem exists_greedyVertexSelection_cfcp {H : Hypergraph V} (hV : H.vertexSet.Finite)
    {sel : Set (Flag H) → Set (Set (Flag H)) → Set (Flag H) → Set (Flag H) × Flag H}
    (hsel : IsSelectionRule sel) :
    ∃ W : Set (Flag H),
      greedyVertexSelection (conflictGraph H) (conflictEdgePartition H)
        (isPartition_conflictVertPartition H) sel = some W ∧
      IsFeasibleRepresentativeSet (conflictGraph H) (conflictEdgePartition H)
        (conflictVertPartition H) W := by
  have : Finite (Flag H) := finite_flag_of_finite_vertexSet hV
  refine exists_greedyVertexSelection_eq_some_of_forall_isIndepSet
    (isPartition_conflictEdgePartition H) (isPartition_conflictVertPartition H) (fun q hq ↦ ?_) hsel
  obtain ⟨v, -, rfl⟩ := (mem_conflictVertPartition_iff (H := H)).mp hq
  exact isIndepSet_vertFlagSet H v

/-- On any finite-vertex hypergraph `H` with nonempty hyperedges, `greedyVertexSelection` succeeds
for every valid selection rule `sel`, and any coloring of the resulting contracted quotient graph
induces a partial conflict-free coloring of `H`. -/
theorem exists_cfColoring_of_greedyVertexSelection_cfcp {H : Hypergraph V}
    (hV : H.vertexSet.Finite) (hne : H.HasNonemptyEdges)
    {sel : Set (Flag H) → Set (Set (Flag H)) → Set (Flag H) → Set (Flag H) × Flag H}
    (hsel : IsSelectionRule sel) :
    ∃ W : Set (Flag H),
      greedyVertexSelection (conflictGraph H) (conflictEdgePartition H)
        (isPartition_conflictVertPartition H) sel = some W ∧
      IsFeasibleRepresentativeSet (conflictGraph H) (conflictEdgePartition H)
        (conflictVertPartition H) W ∧
      ∀ {α : Type*}, (quotientGraph (conflictGraph H) (conflictVertPartition H) W).Coloring α →
        ∃ c : V → Option α, H.IsPartialCFColoring c := by
  have : Finite (Flag H) := finite_flag_of_finite_vertexSet hV
  obtain ⟨W, hrun, hfeas⟩ := exists_greedyVertexSelection_cfcp hV hsel
  refine ⟨W, hrun, hfeas, fun C ↦ ?_⟩
  obtain ⟨c', hc', -⟩ :=
    hfeas.exists_doublePartitionColoring_of_quotientColoring (isPartition_conflictVertPartition H) C
  exact ⟨dpcpToCFColoring H c', isPartialCFColoring_dpcpToCFColoring hne hc'⟩

end TwoStepGreedy

/-! ### 2. Concrete Degree Scores (`Deg`, `QDeg`, `SQDeg`) and LCP Failure Witness -/

section ScoresAndFailure

variable {V : Type*} {G : SimpleGraph V} {Q : Set (Set V)}

/-- `Deg` score of vertex `v` in `G[U]`: the surviving degree `(G.neighborSet v ∩ U).ncard`. -/
noncomputable def degScore (G : SimpleGraph V) (U : Set V) (v : V) : ℕ :=
  (G.neighborSet v ∩ U).ncard

theorem degScore_def (G : SimpleGraph V) (U : Set V) (v : V) :
    degScore G U v = (G.neighborSet v ∩ U).ncard := rfl

/-- On `U = Set.univ` over a finite decidable graph, `degScore` recovers `G.degree v`. -/
@[simp]
theorem degScore_univ_eq_degree [Fintype V] [DecidableRel G.Adj] (v : V) :
    degScore G Set.univ v = G.degree v := by
  have hset : G.neighborSet v = (G.neighborFinset v : Set V) := (G.coe_neighborFinset v).symm
  rw [degScore_def, Set.inter_univ]
  exact (congrArg Set.ncard hset).trans
    ((Set.ncard_coe_finset _).trans (G.card_neighborFinset_eq_degree v))

/-- `QDeg` score of vertex `v` in `G[U]`: the number of parts `q ∈ Q` intersected by
`G.neighborSet v ∩ U`. -/
noncomputable def qDegScore (G : SimpleGraph V) (Q : Set (Set V)) (U : Set V) (v : V) : ℕ :=
  (activeParts Q (G.neighborSet v ∩ U)).ncard

theorem qDegScore_def (G : SimpleGraph V) (Q : Set (Set V)) (U : Set V) (v : V) :
    qDegScore G Q U v = (activeParts Q (G.neighborSet v ∩ U)).ncard := rfl

/-- On a finite vertex type `V` with partition `Q`, `qDegScore G Q U v ≤ degScore G U v`. -/
theorem qDegScore_le_degScore [Finite V] (hQ : Setoid.IsPartition Q) (U : Set V) (v : V) :
    qDegScore G Q U v ≤ degScore G U v := by
  rw [qDegScore_def, activeParts_eq_image_partOf hQ, degScore_def]
  exact Set.ncard_image_le (Set.toFinite _)

/-- `SQDeg` score of candidate vertex `v` given already-selected vertices `W`: the degree of
`partOf hQ v` in the contracted quotient graph `quotientGraph G Q (insert v W)`. -/
noncomputable def sqDegScore (G : SimpleGraph V) (hQ : Setoid.IsPartition Q)
    (W : Set V) (v : V) : ℕ :=
  ((quotientGraph G Q (insert v W)).neighborSet
    ⟨partOf hQ v, partOf_mem hQ v, v, Set.mem_insert v W, mem_partOf hQ v⟩).ncard

theorem sqDegScore_def (G : SimpleGraph V) (hQ : Setoid.IsPartition Q) (W : Set V) (v : V) :
    sqDegScore G hQ W v =
      ((quotientGraph G Q (insert v W)).neighborSet
        ⟨partOf hQ v, partOf_mem hQ v, v, Set.mem_insert v W, mem_partOf hQ v⟩).ncard := rfl

/-- When no vertices have been selected yet (`W = ∅`), `sqDegScore` vanishes at every vertex. -/
@[simp]
theorem sqDegScore_empty (G : SimpleGraph V) (hQ : Setoid.IsPartition Q) (v : V) :
    sqDegScore G hQ ∅ v = 0 := by
  have hemp : (quotientGraph G Q (insert v ∅)).neighborSet
      ⟨partOf hQ v, partOf_mem hQ v, v, Set.mem_insert v ∅, mem_partOf hQ v⟩ = ∅ := by
    ext ⟨q, hqQ, w, hw, hwq⟩
    simp only [mem_neighborSet, quotientGraph_adj, Set.mem_empty_iff_false, iff_false, not_and]
    intro hne
    have hwv : w = v := by simpa using hw
    subst w
    exact False.elim (hne (Subtype.ext (partOf_eq_of_mem hQ hqQ hwq)))
  rw [sqDegScore_def, hemp, Set.ncard_empty]

/-- Canonical greedy selection rule built from a vertex score `score : Set V → Set V → V → ℕ`:
picks `p ∈ I` minimizing `(p ∩ U).ncard`, then `v ∈ p ∩ U` minimizing `score W U v`, breaking ties
by `((G.neighborSet v ∩ U) ∩ partOf hQ v).ncard`. -/
noncomputable def minScoreSelectionRule [Nonempty V] (G : SimpleGraph V)
    (hQ : Setoid.IsPartition Q) (score : Set V → Set V → V → ℕ)
    (W : Set V) (I : Set (Set V)) (U : Set V) : Set V × V := by
  classical
  exact
    if h : I.Nonempty ∧ ∀ p ∈ I, (p ∩ U).Nonempty then
      let fPart : Set V → ℕ := fun p ↦ (p ∩ U).ncard
      let p := (Nat.sInf_mem (h.1.image fPart)).choose
      have hpI : p ∈ I := (Nat.sInf_mem (h.1.image fPart)).choose_spec.1
      let fSc : V → ℕ := score W U
      let cand : Set V := {v ∈ p ∩ U | fSc v = sInf (fSc '' (p ∩ U))}
      have hcand : cand.Nonempty :=
        let ⟨v₀, hv₀, hv₀_eq⟩ := Nat.sInf_mem ((h.2 p hpI).image fSc); ⟨v₀, hv₀, hv₀_eq⟩
      let fTie : V → ℕ := fun v ↦ ((G.neighborSet v ∩ U) ∩ partOf hQ v).ncard
      (p, (Nat.sInf_mem (hcand.image fTie)).choose)
    else (∅, Classical.arbitrary V)

/-- For every score function `score`, `minScoreSelectionRule G hQ score` satisfies
`IsSelectionRule`. -/
theorem isSelectionRule_minScoreSelectionRule [Nonempty V] (G : SimpleGraph V)
    (hQ : Setoid.IsPartition Q) (score : Set V → Set V → V → ℕ) :
    IsSelectionRule (minScoreSelectionRule G hQ score) := by
  classical
  intro W I U hI hIU
  dsimp only [minScoreSelectionRule]
  rw [dite_eq_left_of_eq_true (eq_true ⟨hI, hIU⟩)]
  let fPart : Set V → ℕ := fun p ↦ (p ∩ U).ncard
  have hpI : (Nat.sInf_mem (hI.image fPart)).choose ∈ I :=
    (Nat.sInf_mem (hI.image fPart)).choose_spec.1
  let p := (Nat.sInf_mem (hI.image fPart)).choose
  let fSc : V → ℕ := score W U
  let cand : Set V := {v ∈ p ∩ U | fSc v = sInf (fSc '' (p ∩ U))}
  have hcand : cand.Nonempty :=
    let ⟨v₀, hv₀, hv₀_eq⟩ := Nat.sInf_mem ((hIU p hpI).image fSc); ⟨v₀, hv₀, hv₀_eq⟩
  let fTie : V → ℕ := fun v ↦ ((G.neighborSet v ∩ U) ∩ partOf hQ v).ncard
  exact ⟨hpI, (Nat.sInf_mem (hcand.image fTie)).choose_spec.1.1⟩

/-- Concrete `Deg` vertex-selection rule. -/
noncomputable def degSelectionRule [Nonempty V] (G : SimpleGraph V)
    (hQ : Setoid.IsPartition Q) : Set V → Set (Set V) → Set V → Set V × V :=
  minScoreSelectionRule G hQ fun _ U v ↦ degScore G U v

/-- Concrete `QDeg` vertex-selection rule. -/
noncomputable def qDegSelectionRule [Nonempty V] (G : SimpleGraph V)
    (hQ : Setoid.IsPartition Q) : Set V → Set (Set V) → Set V → Set V × V :=
  minScoreSelectionRule G hQ fun _ U v ↦ qDegScore G Q U v

/-- Concrete `SQDeg` vertex-selection rule. -/
noncomputable def sqDegSelectionRule [Nonempty V] (G : SimpleGraph V)
    (hQ : Setoid.IsPartition Q) : Set V → Set (Set V) → Set V → Set V × V :=
  minScoreSelectionRule G hQ fun W _ v ↦ sqDegScore G hQ W v

/-- `degSelectionRule` satisfies `IsSelectionRule`. -/
theorem isSelectionRule_degSelectionRule [Nonempty V] (G : SimpleGraph V)
    (hQ : Setoid.IsPartition Q) : IsSelectionRule (degSelectionRule G hQ) :=
  isSelectionRule_minScoreSelectionRule G hQ _

/-- `qDegSelectionRule` satisfies `IsSelectionRule`. -/
theorem isSelectionRule_qDegSelectionRule [Nonempty V] (G : SimpleGraph V)
    (hQ : Setoid.IsPartition Q) : IsSelectionRule (qDegSelectionRule G hQ) :=
  isSelectionRule_minScoreSelectionRule G hQ _

/-- `sqDegSelectionRule` satisfies `IsSelectionRule`. -/
theorem isSelectionRule_sqDegSelectionRule [Nonempty V] (G : SimpleGraph V)
    (hQ : Setoid.IsPartition Q) : IsSelectionRule (sqDegSelectionRule G hQ) :=
  isSelectionRule_minScoreSelectionRule G hQ _

/-- Admissible color lists on `K₂` (`⊤ : SimpleGraph (Fin 2)`) for the LCP failure witness:
vertex `0` admits `{0, 1}` (`Set.univ`), while vertex `1` admits only `{0}`. -/
def lcpFailureLists : Fin 2 → Set (Fin 2) := ![Set.univ, {0}]

theorem lcpFailureLists_def : lcpFailureLists = ![Set.univ, {0}] := rfl

/-- The LCP-derived DPCP instance on `(⊤ : SimpleGraph (Fin 2), lcpFailureLists)` is feasible. -/
theorem isDPCPFeasible_lcpFailure :
    IsDPCPFeasible (lcpGraph (⊤ : SimpleGraph (Fin 2)) lcpFailureLists)
      (lcpVertPartition lcpFailureLists) (lcpColorPartition lcpFailureLists) := by
  refine ⟨2, (isListColorable_iff_isDoublePartitionColorable (k := 2)).mp ?_⟩
  let c : Fin 2 → Fin 2 := ![1, 0]
  refine ⟨c, ⟨fun u v hadj ↦ ?_, fun v ↦ ?_⟩, Set.toFinite _,
    (Set.ncard_le_card _).trans_eq (by simp)⟩
  · fin_cases u <;> fin_cases v <;> simp [c] at hadj ⊢
  · fin_cases v <;> simp [c, lcpFailureLists]

/-- Valid selection rule on the LCP failure witness that picks `(0, 0)` from `lcpVertPart _ 0`
whenever available, and picks an arbitrary surviving vertex of an available part otherwise. -/
noncomputable def lcpFailureSelectionRule :
    Set (LCPVert lcpFailureLists) → Set (Set (LCPVert lcpFailureLists)) →
      Set (LCPVert lcpFailureLists) →
      Set (LCPVert lcpFailureLists) × LCPVert lcpFailureLists := by
  classical
  let x₀₀ : LCPVert lcpFailureLists := ⟨(0, 0), by simp [lcpFailureLists]⟩
  exact fun _ I U ↦
    if lcpVertPart lcpFailureLists 0 ∈ I ∧ x₀₀ ∈ lcpVertPart lcpFailureLists 0 ∩ U then
      (lcpVertPart lcpFailureLists 0, x₀₀)
    else if h : I.Nonempty ∧ ∀ p ∈ I, (p ∩ U).Nonempty then
      (h.1.choose, (h.2 h.1.choose h.1.choose_spec).choose)
    else (∅, x₀₀)

/-- `lcpFailureSelectionRule` is a valid selection rule (`IsSelectionRule`). -/
theorem isSelectionRule_lcpFailureSelectionRule :
    IsSelectionRule lcpFailureSelectionRule := by
  classical
  intro W I U hI hIU; dsimp only [lcpFailureSelectionRule]; split_ifs with h0 h1
  · exact h0
  · exact ⟨hI.choose_spec, (hIU hI.choose hI.choose_spec).choose_spec⟩
  · exact False.elim (h1 ⟨hI, hIU⟩)

/-- **Failure of two-step greedy vertex selection on a feasible LCP-derived DPCP instance**:
selecting `(0, 0) ∈ P_0` removes `(1, 0)` via `N((0, 0)) ∩ Q_0`, leaving `P_1 = {(1, 0)}` empty so
that `greedyVertexSelection` returns `none`. -/
theorem greedyVertexSelection_lcpFailure_eq_none :
    greedyVertexSelection (lcpGraph (⊤ : SimpleGraph (Fin 2)) lcpFailureLists)
      (lcpVertPartition lcpFailureLists) (isPartition_lcpColorPartition lcpFailureLists)
      lcpFailureSelectionRule = none := by
  classical
  let x₀₀ : LCPVert lcpFailureLists := ⟨(0, 0), by simp [lcpFailureLists]⟩
  let x₁₀ : LCPVert lcpFailureLists := ⟨(1, 0), by simp [lcpFailureLists]⟩
  have hp_ne : lcpVertPart lcpFailureLists 1 ≠ lcpVertPart lcpFailureLists 0 := fun heq ↦
    absurd (mem_lcpVertPart_iff.mp (show x₁₀ ∈ lcpVertPart lcpFailureLists 0 from heq ▸ rfl))
      (by decide)
  have hcardP : (lcpVertPartition lcpFailureLists).ncard = 2 := by
    rw [lcpVertPartition_def]
    have hinj : Function.Injective (lcpVertPart lcpFailureLists) := fun u v huv ↦ by
      fin_cases u <;> fin_cases v <;> first | rfl | exact False.elim (hp_ne huv) |
        exact False.elim (hp_ne huv.symm)
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [greedyVertexSelection_def, hcardP]
  have hP_ne : lcpVertPartition lcpFailureLists ≠ ∅ :=
    Set.Nonempty.ne_empty ⟨lcpVertPart lcpFailureLists 0, ⟨0, rfl⟩⟩
  have hok : lcpVertPart lcpFailureLists 0 ∈ lcpVertPartition lcpFailureLists ∧
      x₀₀ ∈ lcpVertPart lcpFailureLists 0 ∩ Set.univ := ⟨⟨0, rfl⟩, rfl, trivial⟩
  have hsel_eq : lcpFailureSelectionRule ∅ (lcpVertPartition lcpFailureLists) Set.univ =
      (lcpVertPart lcpFailureLists 0, x₀₀) := by
    dsimp only [lcpFailureSelectionRule]; split_ifs <;> rfl
  have hfail : ¬ ∀ p' ∈ lcpVertPartition lcpFailureLists \ {lcpVertPart lcpFailureLists 0},
      (p' ∩ (Set.univ \ twoStepRemovedSet (lcpGraph (⊤ : SimpleGraph (Fin 2)) lcpFailureLists)
        (isPartition_lcpColorPartition lcpFailureLists)
        (lcpVertPart lcpFailureLists 0) x₀₀)).Nonempty := by
    intro hall
    obtain ⟨y, hy1, -, hy_not_rem⟩ := hall (lcpVertPart lcpFailureLists 1) ⟨⟨1, rfl⟩, hp_ne⟩
    have hy_fst : y.1.1 = 1 := hy1
    have hy_mem : y.1.2 ∈ lcpFailureLists y.1.1 := y.2
    rw [hy_fst] at hy_mem
    have hy_eq : y = x₁₀ := Subtype.ext (Prod.ext hy_fst (by simpa [lcpFailureLists] using hy_mem))
    subst y; refine hy_not_rem (Or.inr ⟨Or.inl (by decide), ?_⟩)
    rw [partOf_eq_of_mem (isPartition_lcpColorPartition lcpFailureLists)
      ⟨⟨x₀₀, rfl⟩, 0, rfl⟩ rfl]; rfl
  exact greedyVertexSelectionAux_succ_eq_none hP_ne (by rwa [hsel_eq]) (by rwa [hsel_eq])

end ScoresAndFailure

/-! ### 3. One-Step Color Assignment, Conflict Removal, and Invariants -/

section OneStepHeuristic

variable {V α : Type*} {G : SimpleGraph V} {Q : Set (Set V)}

/-- Saturation degree of vertex `v` under `c`: distinct colors appearing on `G.neighborSet v`. -/
noncomputable def saturationDeg (G : SimpleGraph V) (c : V → Option α) (v : V) : ℕ :=
  {a : α | ∃ w ∈ G.neighborSet v, c w = some a}.ncard

theorem saturationDeg_def (G : SimpleGraph V) (c : V → Option α) (v : V) :
    saturationDeg G c v = {a : α | ∃ w ∈ G.neighborSet v, c w = some a}.ncard := rfl

/-- Constraint `(C2)` for partial colorings: within every `q ∈ Q`, all colored vertices receive the
same color. -/
def IsPartConstantColoring (Q : Set (Set V)) (c : V → Option α) : Prop :=
  ∀ q ∈ Q, ∀ ⦃u v : V⦄, u ∈ q → v ∈ q → ∀ ⦃a b : α⦄, c u = some a → c v = some b → a = b

theorem isPartConstantColoring_def (Q : Set (Set V)) (c : V → Option α) :
    IsPartConstantColoring Q c =
      (∀ q ∈ Q, ∀ ⦃u v : V⦄, u ∈ q → v ∈ q →
        ∀ ⦃a b : α⦄, c u = some a → c v = some b → a = b) := rfl

/-- Admissible one-step color rule for a newly selected vertex `v`: if `partOf hQ v` already has a
colored vertex, `a` must equal that part's color; otherwise, `a` must not appear on `N(v)`. -/
def IsAdmissibleOneStepColor (G : SimpleGraph V) (hQ : Setoid.IsPartition Q)
    (c : V → Option α) (v : V) (a : α) : Prop :=
  ((∃ w ∈ partOf hQ v, (c w).isSome) → ∃ w ∈ partOf hQ v, c w = some a) ∧
    ((∀ w ∈ partOf hQ v, c w = none) → ∀ w ∈ G.neighborSet v, c w ≠ some a)

/-- Surviving-vertex invariant for the one-step heuristic: whenever a surviving vertex `u ∈ U`
belongs to a `Q`-part that already has forced color `a`, no `c`-colored vertex of color `a` is
adjacent to `u`. -/
def IsOneStepSurvivingConsistent (G : SimpleGraph V) (hQ : Setoid.IsPartition Q)
    (c : V → Option α) (U : Set V) : Prop :=
  ∀ u ∈ U, ∀ w₀ ∈ partOf hQ u, ∀ a : α, c w₀ = some a →
    ∀ w : V, c w = some a → ¬ G.Adj u w

/-- Additional vertices invalidated in the one-step heuristic upon assigning color `a` to `v` on
top of `c`: vertices in `partOf hQ v` adjacent to a vertex colored `a`, plus neighbors `u` of `v`
with `partOf hQ u ≠ partOf hQ v` whose `Q`-part already contains a vertex colored `a`. -/
def oneStepConflictSet (G : SimpleGraph V) (hQ : Setoid.IsPartition Q)
    (c : V → Option α) (v : V) (a : α) : Set V :=
  {u ∈ partOf hQ v | ∃ w : V, c w = some a ∧ G.Adj u w} ∪
    {u ∈ G.neighborSet v | partOf hQ u ≠ partOf hQ v ∧ ∃ w ∈ partOf hQ u, c w = some a}

theorem oneStepConflictSet_def (G : SimpleGraph V) (hQ : Setoid.IsPartition Q)
    (c : V → Option α) (v : V) (a : α) :
    oneStepConflictSet G hQ c v a =
      {u ∈ partOf hQ v | ∃ w : V, c w = some a ∧ G.Adj u w} ∪
        {u ∈ G.neighborSet v | partOf hQ u ≠ partOf hQ v ∧ ∃ w ∈ partOf hQ u, c w = some a} := rfl

/-- Assigning `some a` (`IsAdmissibleOneStepColor`) to a surviving vertex `v ∈ U` preserves
`IsPartialProperColoring`. -/
theorem isPartialProperColoring_update_of_admissible [DecidableEq V]
    {hQ : Setoid.IsPartition Q} {c : V → Option α} {U : Set V} {v : V} {a : α}
    (hc_prop : IsPartialProperColoring G c)
    (hsurv : IsOneStepSurvivingConsistent G hQ c U)
    (hvU : v ∈ U) (hadm : IsAdmissibleOneStepColor G hQ c v a) :
    IsPartialProperColoring G (Function.update c v (some a)) := by
  have hno_nbr : ∀ w : V, c w = some a → ¬ G.Adj v w := by
    by_cases hex : ∃ w₀ ∈ partOf hQ v, (c w₀).isSome
    · obtain ⟨w₀, hw₀, hw₀_col⟩ := hadm.1 hex; exact hsurv v hvU w₀ hw₀ a hw₀_col
    · have hnone : ∀ w₀ ∈ partOf hQ v, c w₀ = none := fun w₀ hw₀ ↦
        Option.not_isSome_iff_eq_none.mp fun hs ↦ hex ⟨w₀, hw₀, hs⟩
      exact fun w hcw hadj ↦ hadm.2 hnone w hadj hcw
  intro x y hadj b hcx hcy
  by_cases hxv : x = v <;> by_cases hyv : y = v
  · exact False.elim (G.ne_of_adj hadj (hxv.trans hyv.symm))
  · subst x; rw [Function.update_self, Option.some.injEq] at hcx; subst b
    rw [Function.update_of_ne hyv] at hcy; exact hno_nbr y hcy hadj
  · subst y; rw [Function.update_self, Option.some.injEq] at hcy; subst b
    rw [Function.update_of_ne hxv] at hcx; exact hno_nbr x hcx hadj.symm
  · rw [Function.update_of_ne hxv] at hcx; rw [Function.update_of_ne hyv] at hcy
    exact hc_prop hadj b hcx hcy

/-- Assigning `some a` (`IsAdmissibleOneStepColor`) to `v` preserves constraint `(C2)`
(`IsPartConstantColoring Q`). -/
theorem isPartConstantColoring_update_of_admissible [DecidableEq V]
    {hQ : Setoid.IsPartition Q} {c : V → Option α} {v : V} {a : α}
    (hc_c2 : IsPartConstantColoring Q c) (hadm : IsAdmissibleOneStepColor G hQ c v a) :
    IsPartConstantColoring Q (Function.update c v (some a)) := by
  intro q hq x y hxq hyq b₁ b₂ hcx hcy
  by_cases hxv : x = v <;> by_cases hyv : y = v
  · subst x; subst y; rw [Function.update_self, Option.some.injEq] at hcx hcy
    exact hcx.symm.trans hcy
  · subst x; rw [Function.update_self, Option.some.injEq] at hcx; subst b₁
    rw [Function.update_of_ne hyv] at hcy
    have hy_part : y ∈ partOf hQ v := (partOf_eq_of_mem hQ hq hxq).symm ▸ hyq
    obtain ⟨w₀, hw₀, hw₀_col⟩ := hadm.1 ⟨y, hy_part, by simp [hcy]⟩
    exact hc_c2 (partOf hQ v) (partOf_mem hQ v) hw₀ hy_part hw₀_col hcy
  · subst y; rw [Function.update_self, Option.some.injEq] at hcy; subst b₂
    rw [Function.update_of_ne hxv] at hcx
    have hx_part : x ∈ partOf hQ v := (partOf_eq_of_mem hQ hq hyq).symm ▸ hxq
    obtain ⟨w₀, hw₀, hw₀_col⟩ := hadm.1 ⟨x, hx_part, by simp [hcx]⟩
    exact hc_c2 (partOf hQ v) (partOf_mem hQ v) hx_part hw₀ hcx hw₀_col
  · rw [Function.update_of_ne hxv] at hcx; rw [Function.update_of_ne hyv] at hcy
    exact hc_c2 q hq hxq hyq hcx hcy

/-- Removing `{v}`, `twoStepRemovedSet G hQ p v`, and `oneStepConflictSet G hQ c v a` from `U`
preserves `IsOneStepSurvivingConsistent` after updating `c` at `v` to `some a`. -/
theorem isOneStepSurvivingConsistent_diff [DecidableEq V]
    {hQ : Setoid.IsPartition Q} {c : V → Option α} {U p : Set V} {v : V} {a : α}
    (hsurv : IsOneStepSurvivingConsistent G hQ c U) :
    IsOneStepSurvivingConsistent G hQ (Function.update c v (some a))
      (U \ ({v} ∪ twoStepRemovedSet G hQ p v ∪ oneStepConflictSet G hQ c v a)) := by
  rintro u ⟨huU, hu_rem⟩ w₀ hw₀ b hcw₀ w hcw hadj
  have hnot_two : u ∉ twoStepRemovedSet G hQ p v := fun h ↦ hu_rem (Or.inl (Or.inr h))
  have hnot_one : u ∉ oneStepConflictSet G hQ c v a := fun h ↦ hu_rem (Or.inr h)
  by_cases hw₀v : w₀ = v <;> by_cases hwv : w = v
  · subst w₀; subst w
    exact hnot_two (Or.inr ⟨hadj.symm, (mem_partOf_comm hQ).mp hw₀⟩)
  · subst w₀; rw [Function.update_self, Option.some.injEq] at hcw₀; subst b
    rw [Function.update_of_ne hwv] at hcw
    exact hnot_one (Or.inl ⟨(mem_partOf_comm hQ).mp hw₀, w, hcw, hadj⟩)
  · subst w; rw [Function.update_self, Option.some.injEq] at hcw; subst b
    rw [Function.update_of_ne hw₀v] at hcw₀
    by_cases hpart : partOf hQ u = partOf hQ v
    · exact hnot_two (Or.inr ⟨hadj.symm, hpart ▸ mem_partOf hQ u⟩)
    · exact hnot_one (Or.inr ⟨hadj.symm, hpart, w₀, hw₀, hcw₀⟩)
  · rw [Function.update_of_ne hw₀v] at hcw₀; rw [Function.update_of_ne hwv] at hcw
    exact hsurv u huU w₀ hw₀ b hcw₀ w hcw hadj

/-- Every vertex in `(G.neighborSet v ∩ partOf hQ v) ∪ oneStepConflictSet G hQ c v a` can never be
colored in any partial proper `(C2)`-extension `c''` of `Function.update c v (some a)`. -/
theorem not_isSome_of_mem_oneStepRemoved [DecidableEq V]
    {hQ : Setoid.IsPartition Q} {c c'' : V → Option α} {v u : V} {a : α}
    (hcv : c v = none)
    (hext : ∀ x : V, ∀ b : α, Function.update c v (some a) x = some b → c'' x = some b)
    (hc''_prop : IsPartialProperColoring G c'')
    (hc''_c2 : IsPartConstantColoring Q c'')
    (hu : u ∈ (G.neighborSet v ∩ partOf hQ v) ∪ oneStepConflictSet G hQ c v a) :
    ¬ (c'' u).isSome := by
  intro hsome
  obtain ⟨b, hcu⟩ := Option.isSome_iff_exists.mp hsome
  have hcv'' : c'' v = some a := hext v a (Function.update_self v (some a) c)
  rcases hu with ⟨hadj, hu_part⟩ | (⟨hu_part, w, hcw, hadj⟩ | ⟨hadj, _, w, hw_part, hcw⟩)
  · have hba := hc''_c2 (partOf hQ v) (partOf_mem hQ v) hu_part (mem_partOf hQ v) hcu hcv''
    exact hc''_prop hadj a hcv'' (hba ▸ hcu)
  · have hwv : w ≠ v := fun h ↦ by simp [h, hcv] at hcw
    have hcw'' : c'' w = some a := hext w a (by rwa [Function.update_of_ne hwv])
    have hba := hc''_c2 (partOf hQ v) (partOf_mem hQ v) hu_part (mem_partOf hQ v) hcu hcv''
    exact hc''_prop hadj a (hba ▸ hcu) hcw''
  · have hwv : w ≠ v := fun h ↦ by simp [h, hcv] at hcw
    have hcw'' : c'' w = some a := hext w a (by rwa [Function.update_of_ne hwv])
    have hba := hc''_c2 (partOf hQ u) (partOf_mem hQ u) (mem_partOf hQ u) hw_part hcu hcw''
    exact hc''_prop hadj a hcv'' (hba ▸ hcu)

/-- Exact characterization inside `partOf hQ v`: for any uncolored vertex `u ∈ partOf hQ v` with
`u ≠ v` and `c v = none`, when `Function.update c v (some a)` is a partial proper `(C2)`-coloring,
there exists a partial proper `(C2)`-extension `c''` of `Function.update c v (some a)` coloring `u`
if and only if `u ∉ (G.neighborSet v ∩ partOf hQ v) ∪ oneStepConflictSet G hQ c v a`. -/
theorem exists_extension_isSome_partOf_iff [DecidableEq V]
    {hQ : Setoid.IsPartition Q} {c : V → Option α} {v u : V} {a : α}
    (hcv : c v = none) (hcu : c u = none) (huv : u ≠ v) (hu_part : u ∈ partOf hQ v)
    (hc'_prop : IsPartialProperColoring G (Function.update c v (some a)))
    (hc'_c2 : IsPartConstantColoring Q (Function.update c v (some a))) :
    (∃ c'' : V → Option α,
      (∀ x : V, ∀ b : α, Function.update c v (some a) x = some b → c'' x = some b) ∧
        IsPartialProperColoring G c'' ∧ IsPartConstantColoring Q c'' ∧ (c'' u).isSome) ↔
      u ∉ (G.neighborSet v ∩ partOf hQ v) ∪ oneStepConflictSet G hQ c v a := by
  refine ⟨fun ⟨c'', hext, hprop, hc2, hsome⟩ hu_mem ↦
    not_isSome_of_mem_oneStepRemoved hcv hext hprop hc2 hu_mem hsome, fun hu_not_mem ↦ ?_⟩
  refine ⟨Function.update (Function.update c v (some a)) u (some a), ?_, ?_, ?_, by simp⟩
  · intro x b hx
    by_cases hxu : x = u
    · subst x; simp [Function.update_of_ne huv, hcu] at hx
    · rwa [Function.update_of_ne hxu]
  · intro x y hadj b hcx hcy
    by_cases hxu : x = u <;> by_cases hyu : y = u
    · exact False.elim (G.ne_of_adj hadj (hxu.trans hyu.symm))
    · subst x; rw [Function.update_self, Option.some.injEq] at hcx; subst b
      rw [Function.update_of_ne hyu] at hcy
      by_cases hyv : y = v
      · subst y; exact hu_not_mem (Or.inl ⟨hadj.symm, hu_part⟩)
      · rw [Function.update_of_ne hyv] at hcy
        exact hu_not_mem (Or.inr (Or.inl ⟨hu_part, y, hcy, hadj⟩))
    · subst y; rw [Function.update_self, Option.some.injEq] at hcy; subst b
      rw [Function.update_of_ne hxu] at hcx
      by_cases hxv : x = v
      · subst x; exact hu_not_mem (Or.inl ⟨hadj, hu_part⟩)
      · rw [Function.update_of_ne hxv] at hcx
        exact hu_not_mem (Or.inr (Or.inl ⟨hu_part, x, hcx, hadj.symm⟩))
    · rw [Function.update_of_ne hxu] at hcx; rw [Function.update_of_ne hyu] at hcy
      exact hc'_prop hadj b hcx hcy
  · have hv_part : v ∈ partOf hQ u := (mem_partOf_comm hQ).mp hu_part
    have hcv' : Function.update c v (some a) v = some a := Function.update_self v (some a) c
    exact isPartConstantColoring_update_of_admissible (G := G) hc'_c2
      ⟨fun _ ↦ ⟨v, hv_part, hcv'⟩,
        fun hnone ↦ False.elim (Option.some_ne_none a (hcv'.symm.trans (hnone v hv_part)))⟩

end OneStepHeuristic

end Papers.arxiv_2610_09154
