module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09785.GraphStates

/-!
# Edge Pivoting and `O(k + n)` Stabilizer Circuits for Graph States

This module completes Section 3.3 of Cardinal, McCarty, and Yuditsky,
*"Biclique decompositions from Welzl orders"* (`arXiv:2606.09785`), proving edge-pivot symmetry,
**Lemma `lem:pivotStabilizer`**, and **Theorem `thm:quantumCircuit`**.

## Main definitions

* `Papers.«arxiv-2606.09785».pivot`: edge pivoting `G × uv := G * u * v * u` (`main.tex:642-644`).

## Main results

* `Papers.«arxiv-2606.09785».pivot_comm`: `G * u * v * u = G * v * u * v` for any edge `u v`
  (`main.tex:643`, `[RWAndVM, Cor. 2.2]`).
* `Papers.«arxiv-2606.09785».pivot_stabilizerCircuit`: **Lemma `lem:pivotStabilizer`**
  (`main.tex:792-795`), constructing `|G × uv⟩` from `|G⟩` with at most
  `15 + 2 * (deg_G(u) + deg_G(v))` stabilizer gates.
* `Papers.«arxiv-2606.09785».graphState_stabilizerCircuit_of_bicliqueDecomp` and
  `Papers.«arxiv-2606.09785».exists_stabilizerCircuit_size_le_linear`: **Theorem
  `thm:quantumCircuit`** (`main.tex:800-803`), constructing `|G⟩` from `|0⟩^{⊗ n}` via a stabilizer
  circuit of size at most `15 * bicliqueCoverSize ℬ + 3 * n` (`≤ 15 * (k + n)`).
-/

namespace Papers.arxiv_2606_09785

open Cslib.Quantum

public section

section QuantumCircuits

/-! ### 1. Edge Pivoting (`lem:pivotStabilizer`) -/

/-- Edge pivot `G × uv := G * u * v * u` (`main.tex:642-644`). -/
def pivot {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  localComplement (localComplement (localComplement G u) v) u

private lemma localComplement_adj_of_adj {V : Type*} {G : SimpleGraph V} {u v x : V}
    (huv : G.Adj u v) (hxv : x ≠ v) :
    (localComplement G u).Adj v x ↔
      ((G.Adj u x ∧ ¬ G.Adj v x) ∨ (¬ G.Adj u x ∧ G.Adj v x)) := by
  rw [localComplement_adj]
  simp only [Ne.symm hxv, ne_eq, not_false_eq_true, true_and, huv]

private lemma pivot_step2_adj_u {V : Type*} {G : SimpleGraph V} {u v x : V} (huv : G.Adj u v) :
    (localComplement (localComplement G u) v).Adj u x ↔ (x = v ∨ (x ≠ u ∧ G.Adj v x)) := by
  have hne : u ≠ v := G.ne_of_adj huv
  rw [localComplement_adj]
  have h1v : (localComplement G u).Adj v u := by
    rw [SimpleGraph.adj_comm, localComplement_adj_self]; exact huv
  by_cases hxu : x = u
  · subst hxu; simp [hne]
  · by_cases hxv : x = v
    · rcases hxv with rfl
      have h1_uv : (localComplement G u).Adj u x := (localComplement_adj_self G u x).mpr huv
      simp [hne, h1_uv]
    · have h1vx := localComplement_adj_of_adj huv hxv
      have h1ux : (localComplement G u).Adj u x ↔ G.Adj u x := localComplement_adj_self G u x
      simp only [hxu, hxv, Ne.symm hxu, ne_eq, not_false_eq_true, true_and, false_or, h1v, h1vx,
        h1ux]
      by_cases hux : G.Adj u x <;> by_cases hvx : G.Adj v x <;> simp [hux, hvx]

private lemma pivot_adj_u {V : Type*} {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) (x : V) :
    (pivot G u v).Adj u x ↔ (x = v ∨ (x ≠ u ∧ G.Adj v x)) := by
  rw [pivot, localComplement_adj_self, pivot_step2_adj_u huv]

private lemma pivot_adj_v {V : Type*} {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) (x : V) :
    (pivot G u v).Adj v x ↔ (x = u ∨ (x ≠ v ∧ G.Adj u x)) := by
  have hne : u ≠ v := G.ne_of_adj huv
  by_cases hxu : x = u
  · rcases hxu with rfl
    have hvu : (pivot G x v).Adj v x := ((pivot_adj_u huv v).mpr (Or.inl rfl)).symm
    simp [hvu]
  · by_cases hxv : x = v
    · rcases hxv with rfl
      simp [hne.symm]
    · rw [pivot, localComplement_adj]
      have h2uv : (localComplement (localComplement G u) v).Adj u v :=
        (pivot_step2_adj_u huv).mpr (Or.inl rfl)
      have h2ux : (localComplement (localComplement G u) v).Adj u x ↔ G.Adj v x := by
        rw [pivot_step2_adj_u huv]; simp [hxu, hxv]
      have h2vx : (localComplement (localComplement G u) v).Adj v x ↔
          ((G.Adj u x ∧ ¬ G.Adj v x) ∨ (¬ G.Adj u x ∧ G.Adj v x)) := by
        rw [localComplement_adj_self, localComplement_adj_of_adj huv hxv]
      simp only [hxu, hxv, Ne.symm hxv, ne_eq, not_false_eq_true, true_and, false_or, h2uv, h2ux,
        h2vx]
      by_cases hux : G.Adj u x <;> by_cases hvx : G.Adj v x <;> simp [hux, hvx]

/-- Explicit characterization of adjacency in `G × uv` on vertices outside `{u, v}`
(`main.tex:644`, `[RWAndVM, Prop. 2.1]`). -/
private lemma pivot_adj_of_ne {V : Type*} {G : SimpleGraph V} {u v a b : V} (huv : G.Adj u v)
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
    (pivot G u v).Adj a b ↔
      a ≠ b ∧
        ((((G.Adj u a ∧ G.Adj v b) ↔ ¬ (G.Adj v a ∧ G.Adj u b)) ∧ ¬ G.Adj a b) ∨
          (¬ ((G.Adj u a ∧ G.Adj v b) ↔ ¬ (G.Adj v a ∧ G.Adj u b)) ∧ G.Adj a b)) := by
  let G1 := localComplement G u
  let G2 := localComplement G1 v
  have h1va : G1.Adj v a ↔ ((G.Adj u a ∧ ¬ G.Adj v a) ∨ (¬ G.Adj u a ∧ G.Adj v a)) :=
    localComplement_adj_of_adj huv hav
  have h1vb : G1.Adj v b ↔ ((G.Adj u b ∧ ¬ G.Adj v b) ∨ (¬ G.Adj u b ∧ G.Adj v b)) :=
    localComplement_adj_of_adj huv hbv
  have h2ua : G2.Adj u a ↔ G.Adj v a := by
    rw [show G2 = localComplement (localComplement G u) v from rfl, pivot_step2_adj_u huv]
    simp [hau, hav]
  have h2ub : G2.Adj u b ↔ G.Adj v b := by
    rw [show G2 = localComplement (localComplement G u) v from rfl, pivot_step2_adj_u huv]
    simp [hbu, hbv]
  have hG3 : (pivot G u v).Adj a b ↔
      a ≠ b ∧ (((G2.Adj u a ∧ G2.Adj u b) ∧ ¬ G2.Adj a b) ∨
        (¬ (G2.Adj u a ∧ G2.Adj u b) ∧ G2.Adj a b)) :=
    localComplement_adj G2 u a b
  have hG2 : G2.Adj a b ↔
      a ≠ b ∧ (((G1.Adj v a ∧ G1.Adj v b) ∧ ¬ G1.Adj a b) ∨
        (¬ (G1.Adj v a ∧ G1.Adj v b) ∧ G1.Adj a b)) :=
    localComplement_adj G1 v a b
  have hG1 : G1.Adj a b ↔
      a ≠ b ∧ (((G.Adj u a ∧ G.Adj u b) ∧ ¬ G.Adj a b) ∨
        (¬ (G.Adj u a ∧ G.Adj u b) ∧ G.Adj a b)) :=
    localComplement_adj G u a b
  rw [hG3, h2ua, h2ub, hG2, h1va, h1vb, hG1]
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, ne_eq, not_false_eq_true, true_and]
    by_cases h1 : G.Adj u a <;> by_cases h2 : G.Adj v a <;>
      by_cases h3 : G.Adj u b <;> by_cases h4 : G.Adj v b <;>
      by_cases h5 : G.Adj a b <;> simp [h1, h2, h3, h4, h5]

/-- Pivoting is symmetric in the two endpoints of an edge: `G * u * v * u = G * v * u * v`
(`main.tex:643`, `[RWAndVM, Cor. 2.2]`). -/
theorem pivot_comm {V : Type*} {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    pivot G u v = pivot G v u := by
  ext a b
  by_cases hau : a = u
  · subst hau
    rw [pivot_adj_u huv, pivot_adj_v huv.symm]
  · by_cases hav : a = v
    · subst hav
      rw [pivot_adj_v huv, pivot_adj_u huv.symm]
    · by_cases hbu : b = u
      · subst hbu
        rw [(pivot G b v).adj_comm, pivot_adj_u huv, (pivot G v b).adj_comm, pivot_adj_v huv.symm]
      · by_cases hbv : b = v
        · subst hbv
          rw [(pivot G u b).adj_comm, pivot_adj_v huv, (pivot G b u).adj_comm, pivot_adj_u huv.symm]
        · rw [pivot_adj_of_ne huv hau hav hbu hbv, pivot_adj_of_ne huv.symm hav hau hbv hbu]
          have heq : ((G.Adj u a ∧ G.Adj v b) ↔ ¬ (G.Adj v a ∧ G.Adj u b)) ↔
              ((G.Adj v a ∧ G.Adj u b) ↔ ¬ (G.Adj u a ∧ G.Adj v b)) := by tauto
          simp only [heq]

/-- **Lemma `lem:pivotStabilizer`** (`main.tex:792-795`):
for any `n`-qubit graph state `|G⟩` and any edge `u v` of `G`, there exists a stabilizer circuit
of size at most `15 + 2 * (deg_G(u) + deg_G(v))` transforming `|G⟩` into `|G × uv⟩`. -/
theorem pivot_stabilizerCircuit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : G.Adj u v) :
    ∃ C : Circuit n,
      IsStabilizerCircuit C ∧
      C.length ≤ 15 + 2 * ((G.neighborFinset u).card + (G.neighborFinset v).card) ∧
      C.eval (graphState G) = graphState (pivot G u v) := by
  let G1 := localComplement G u
  let G2 := localComplement G1 v
  let _ : DecidableRel G1.Adj := Classical.decRel G1.Adj
  let _ : DecidableRel G2.Adj := Classical.decRel G2.Adj
  obtain ⟨C1, hS1, hL1, hE1⟩ := localComplement_stabilizerCircuit G u
  obtain ⟨C2, hS2, hL2, hE2⟩ := localComplement_stabilizerCircuit G1 v
  obtain ⟨C3, hS3, hL3, hE3⟩ := localComplement_stabilizerCircuit G2 u
  refine ⟨C1 ++ C2 ++ C3,
    isStabilizerCircuit_append (isStabilizerCircuit_append hS1 hS2) hS3, ?_, ?_⟩
  · have hdeg1 : (G1.neighborFinset v).card ≤
        (G.neighborFinset u).card + (G.neighborFinset v).card := by
      have hsub : G1.neighborFinset v ⊆ G.neighborFinset u ∪ G.neighborFinset v := by
        intro w hw
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, G1,
          localComplement_adj] at hw ⊢
        by_cases huw : G.Adj u w
        · exact Or.inl huw
        · rcases hw.2 with ⟨⟨_, h2⟩, _⟩ | ⟨_, hvw⟩
          · exact absurd h2 huw
          · exact Or.inr hvw
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hdeg2 : (G2.neighborFinset u).card = (G.neighborFinset v).card := by
      refine Finset.card_bij (fun w _ ↦ if w = v then u else w) ?_ ?_ ?_
      · intro w hw
        simp only [SimpleGraph.mem_neighborFinset] at hw ⊢
        rw [show G2 = localComplement (localComplement G u) v from rfl,
          pivot_step2_adj_u huv] at hw
        split_ifs with h
        · exact huv.symm
        · rcases hw with rfl | ⟨_, hvw⟩
          · exact absurd rfl h
          · exact hvw
      · intro w₁ hw₁ w₂ hw₂ hEq
        simp only [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
        have h1ne : w₁ ≠ u := (G2.ne_of_adj hw₁).symm
        have h2ne : w₂ ≠ u := (G2.ne_of_adj hw₂).symm
        split_ifs at hEq with h1 h2
        · exact h1.trans h2.symm
        · exact absurd hEq.symm h2ne
        · exact absurd hEq h1ne
        · exact hEq
      · intro w hw
        simp only [SimpleGraph.mem_neighborFinset] at hw
        by_cases hwu : w = u
        · rcases hwu with rfl
          refine ⟨v, ?_, by simp⟩
          simp only [SimpleGraph.mem_neighborFinset]
          rw [show G2 = localComplement (localComplement G w) v from rfl, pivot_step2_adj_u huv]
          exact Or.inl rfl
        · have hwv : w ≠ v := (G.ne_of_adj hw).symm
          refine ⟨w, ?_, by simp [hwv]⟩
          simp only [SimpleGraph.mem_neighborFinset]
          rw [show G2 = localComplement (localComplement G u) v from rfl, pivot_step2_adj_u huv]
          exact Or.inr ⟨hwu, hw⟩
    simp only [List.length_append, hL1, hL2, hL3]
    omega
  · rw [Circuit.eval_append, Circuit.eval_append, hE1, hE2, hE3]; rfl

/-! ### 2. Main Theorem `thm:quantumCircuit`: Stabilizer Circuit of Size `O(k + n)` -/

/-- Toggling a list of pairs `(x, y)` with `x ≠ y` in sequence via `CZ` gates. -/
private noncomputable def toggleEdgeList {n : ℕ} :
    SimpleGraph (Fin n) → List (Fin n × Fin n) → SimpleGraph (Fin n)
  | H, [] => H
  | H, (x, y) :: rest => toggleEdgeList (toggleEdge H x y) rest

private lemma toggleEdgeList_append {n : ℕ} (G : SimpleGraph (Fin n))
    (l₁ l₂ : List (Fin n × Fin n)) :
    toggleEdgeList G (l₁ ++ l₂) = toggleEdgeList (toggleEdgeList G l₁) l₂ := by
  induction l₁ generalizing G with
  | nil => rfl
  | cons p rest ih => exact ih (toggleEdge G p.1 p.2)

private lemma toggleEdgeList_stabilizerCircuit {n : ℕ} (H : SimpleGraph (Fin n))
    (edges : List (Fin n × Fin n)) (hne : ∀ p ∈ edges, p.1 ≠ p.2) :
    ∃ C : Circuit n,
      IsStabilizerCircuit C ∧
      C.length = edges.length ∧
      C.eval (graphState H) = graphState (toggleEdgeList H edges) := by
  induction edges generalizing H with
  | nil => exact ⟨[], isStabilizerCircuit_nil, rfl, by simp [toggleEdgeList]⟩
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    have hxy : x ≠ y := hne (x, y) List.mem_cons_self
    obtain ⟨C', hS', hL', hE'⟩ :=
      ih (toggleEdge H x y) (fun q hq ↦ hne q (List.mem_cons_of_mem _ hq))
    refine ⟨czPlaced x y hxy :: C',
      isStabilizerCircuit_cons (czPlaced_mem_stabilizerBasis x y hxy) hS', by simp [hL'], ?_⟩
    rw [Circuit.eval_cons, eval_czPlaced_graphState H hxy, hE']
    rfl

/-- Graph obtained by toggling every edge between `A` and `B` (for disjoint `A, B`). -/
private def toggleBiclique {V : Type*} (H : SimpleGraph V) (A B : Finset V) : SimpleGraph V where
  Adj a b := a ≠ b ∧
    ((((a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A)) ∧ ¬ H.Adj a b) ∨
      (¬ ((a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A)) ∧ H.Adj a b))
  symm := ⟨fun a b ⟨hne, h⟩ ↦ by
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨hp, hna⟩ | ⟨hnp, ha⟩
    · exact Or.inl ⟨by tauto, fun hba ↦ hna hba.symm⟩
    · exact Or.inr ⟨by tauto, ha.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Toggling edges `(w, x)` for all `x ∈ L` (with `L.Nodup` and `w ∉ L`). -/
private lemma toggleEdgeList_star_adj {n : ℕ} (H : SimpleGraph (Fin n)) (w : Fin n)
    (L : List (Fin n)) (hnd : L.Nodup) (hw : w ∉ L) (a b : Fin n) :
    (toggleEdgeList H (L.map (fun x ↦ (w, x)))).Adj a b ↔
      a ≠ b ∧
        ((((a = w ∧ b ∈ L) ∨ (b = w ∧ a ∈ L)) ∧ ¬ H.Adj a b) ∨
          (¬ ((a = w ∧ b ∈ L) ∨ (b = w ∧ a ∈ L)) ∧ H.Adj a b)) := by
  induction L generalizing H with
  | nil =>
    simp only [List.map_nil, toggleEdgeList, List.not_mem_nil, and_false, or_self, false_and,
      not_false_eq_true, true_and, false_or]
    exact ⟨fun h ↦ ⟨H.ne_of_adj h, h⟩, fun h ↦ h.2⟩
  | cons x rest ih =>
    obtain ⟨hx_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hw_rest : w ∉ rest := fun hr ↦ hw (List.mem_cons_of_mem _ hr)
    simp only [List.map_cons, toggleEdgeList]
    rw [ih (toggleEdge H w x) hnd_rest hw_rest, toggleEdge_adj]
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ne_eq, not_false_eq_true, true_and, List.mem_cons]
      by_cases haw : a = w
      · subst haw
        have hbw : b ≠ a := Ne.symm hab
        by_cases hbx : b = x
        · subst hbx; simp [hbw, hx_not]
        · simp [hbw, hbx]
      · by_cases hbw : b = w
        · subst hbw
          by_cases hax : a = x
          · subst hax; simp [haw, hx_not]
          · simp [haw, hax]
        · simp [haw, hbw]

/-- One biclique-toggle step of `thm:quantumCircuit` (`main.tex:809-812`):
given isolated auxiliary vertices `u ≠ v` and disjoint `A, B ⊆ Fin n \ {u, v}`, there is a
stabilizer circuit of size `≤ 15 * (A.card + B.card)` taking `|H⟩` to `|toggleBiclique H A B⟩`. -/
private lemma toggleBiclique_stabilizerCircuit {n : ℕ} (H : SimpleGraph (Fin n))
    {u v : Fin n} (huv : u ≠ v) (hu_iso : ∀ x, ¬ H.Adj u x) (hv_iso : ∀ x, ¬ H.Adj v x)
    {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (huA : u ∉ A) (hvA : v ∉ A) (huB : u ∉ B) (hvB : v ∉ B) :
    ∃ C : Circuit n,
      IsStabilizerCircuit C ∧
      C.length ≤ 15 * (A.card + B.card) ∧
      C.eval (graphState H) = graphState (toggleBiclique H A B) := by
  classical
  by_cases hne : A.Nonempty ∧ B.Nonempty
  · let LA := A.toList
    let LB := B.toList
    have hndA : LA.Nodup := Finset.nodup_toList A
    have hndB : LB.Nodup := Finset.nodup_toList B
    have huLA : u ∉ LA := by simpa [LA] using huA
    have hvLA : v ∉ LA := by simpa [LA] using hvA
    have huLB : u ∉ LB := by simpa [LB] using huB
    have hvLB : v ∉ LB := by simpa [LB] using hvB
    let edges1 : List (Fin n × Fin n) :=
      (u, v) :: (LA.map fun a ↦ (u, a)) ++ (LB.map fun b ↦ (v, b))
    have hne1 : ∀ p ∈ edges1, p.1 ≠ p.2 := fun p hp ↦ by
      simp only [edges1, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hp
      rcases hp with rfl | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact huv
      · intro h; dsimp only at h; subst h; exact huLA ha
      · intro h; dsimp only at h; subst h; exact hvLB hb
    let H0 := toggleEdge H u v
    let H0a := toggleEdgeList H0 (LA.map fun a ↦ (u, a))
    let H1 := toggleEdgeList H0a (LB.map fun b ↦ (v, b))
    have hH1_eq : toggleEdgeList H edges1 = H1 := by
      simpa [edges1, H0, H0a, H1, toggleEdgeList] using
        toggleEdgeList_append H0 (LA.map fun a ↦ (u, a)) (LB.map fun b ↦ (v, b))
    obtain ⟨C1, hS1, hL1, hE1⟩ := toggleEdgeList_stabilizerCircuit H edges1 hne1
    rw [hH1_eq] at hE1
    have hH1_adj : ∀ a b : Fin n, H1.Adj a b ↔
        ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∨
        ((a = u ∧ b ∈ A) ∨ (b = u ∧ a ∈ A)) ∨
        ((a = v ∧ b ∈ B) ∨ (b = v ∧ a ∈ B)) ∨
        H.Adj a b := fun a b ↦ by
      simp only [H1, H0a, H0]
      rw [toggleEdgeList_star_adj H0a v LB hndB hvLB,
        toggleEdgeList_star_adj H0 u LA hndA huLA, toggleEdge_adj]
      have hLA : ∀ x, x ∈ LA ↔ x ∈ A := fun x ↦ Finset.mem_toList
      have hLB : ∀ x, x ∈ LB ↔ x ∈ B := fun x ↦ Finset.mem_toList
      simp only [hLA, hLB]
      by_cases hab : a = b
      · subst hab
        simp only [ne_eq, not_true_eq_false, false_and, false_iff]
        rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | hH)
        · exact huv (h1.symm.trans h2)
        · exact huv (h2.symm.trans h1)
        · exact huA (h1 ▸ h2)
        · exact huA (h1 ▸ h2)
        · exact hvB (h1 ▸ h2)
        · exact hvB (h1 ▸ h2)
        · exact H.loopless.irrefl a hH
      · simp only [hab, ne_eq, not_false_eq_true, true_and]
        by_cases hau : a = u
        · subst hau
          have hna : ¬ H.Adj a b := hu_iso b
          by_cases hbv : b = v
          · subst hbv; simp [huv, huA, huB, hvA, hna]
          · simp [hbv, huv, huA, hna]
        · by_cases hav : a = v
          · subst hav
            have hna : ¬ H.Adj a b := hv_iso b
            by_cases hbu : b = u
            · subst hbu; simp [huv.symm, huB, hvA, hvB, hna]
            · simp [hbu, huv.symm, hvB, hna]
          · by_cases hbu : b = u
            · subst hbu
              have hna : ¬ H.Adj a b := fun h ↦ hu_iso a h.symm
              simp [hau, hav, huv, huA, hna]
            · by_cases hbv : b = v
              · subst hbv
                have hna : ¬ H.Adj a b := fun h ↦ hv_iso a h.symm
                simp [hau, hav, hbu, hvB, hna]
              · simp [hau, hav, hbu, hbv]
    have hH1_uv : H1.Adj u v := (hH1_adj u v).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))
    have hdeg_u : (H1.neighborFinset u).card ≤ A.card + 1 := by
      have hsub : H1.neighborFinset u ⊆ insert v A := by
        intro w hw
        simp only [SimpleGraph.mem_neighborFinset, hH1_adj] at hw
        simp only [Finset.mem_insert]
        rcases hw with (⟨_, rfl⟩ | ⟨h, _⟩) | (⟨_, hwA⟩ | ⟨rfl, hu⟩) | (⟨h, _⟩ | ⟨_, h⟩) | hH
        · exact Or.inl rfl
        · exact absurd h huv
        · exact Or.inr hwA
        · exact absurd hu huA
        · exact absurd h huv
        · exact absurd h huB
        · exact absurd hH (hu_iso w)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le v A)
    have hdeg_v : (H1.neighborFinset v).card ≤ B.card + 1 := by
      have hsub : H1.neighborFinset v ⊆ insert u B := by
        intro w hw
        simp only [SimpleGraph.mem_neighborFinset, hH1_adj] at hw
        simp only [Finset.mem_insert]
        rcases hw with (⟨h, _⟩ | ⟨_, rfl⟩) | (⟨h, _⟩ | ⟨_, h⟩) | (⟨_, hwB⟩ | ⟨rfl, hv⟩) | hH
        · exact absurd h huv.symm
        · exact Or.inl rfl
        · exact absurd h huv.symm
        · exact absurd h hvA
        · exact Or.inr hwB
        · exact absurd hv hvB
        · exact absurd hH (hv_iso w)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le u B)
    let H2 := pivot H1 u v
    obtain ⟨C2, hS2, hL2, hE2⟩ := pivot_stabilizerCircuit H1 hH1_uv
    let edges3 : List (Fin n × Fin n) :=
      (u, v) :: (LB.map fun b ↦ (u, b)) ++ (LA.map fun a ↦ (v, a))
    have hne3 : ∀ p ∈ edges3, p.1 ≠ p.2 := fun p hp ↦ by
      simp only [edges3, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hp
      rcases hp with rfl | ⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩
      · exact huv
      · intro h; dsimp only at h; subst h; exact huLB hb
      · intro h; dsimp only at h; subst h; exact hvLA ha
    obtain ⟨C3, hS3, hL3, hE3⟩ := toggleEdgeList_stabilizerCircuit H2 edges3 hne3
    have hfinal : toggleEdgeList H2 edges3 = toggleBiclique H A B := by
      have hrew : toggleEdgeList H2 edges3 =
          toggleEdgeList (toggleEdgeList (toggleEdge H2 u v) (LB.map fun b ↦ (u, b)))
            (LA.map fun a ↦ (v, a)) := by
        simpa [edges3, toggleEdgeList] using
          toggleEdgeList_append (toggleEdge H2 u v) (LB.map fun b ↦ (u, b)) (LA.map fun a ↦ (v, a))
      rw [hrew]
      ext a b
      rw [toggleEdgeList_star_adj _ v LA hndA hvLA,
        toggleEdgeList_star_adj _ u LB hndB huLB, toggleEdge_adj]
      have hLA : ∀ x, x ∈ LA ↔ x ∈ A := fun x ↦ Finset.mem_toList
      have hLB : ∀ x, x ∈ LB ↔ x ∈ B := fun x ↦ Finset.mem_toList
      simp only [hLA, hLB, toggleBiclique]
      by_cases hab : a = b
      · simp [hab]
      · simp only [hab, ne_eq, not_false_eq_true, true_and]
        have hH1_ux : ∀ x, x ≠ u → x ≠ v → (H1.Adj u x ↔ x ∈ A) := fun x hxu hxv ↦ by
          rw [hH1_adj]; simp [huv, hxu, hxv, huA, huB, hu_iso x]
        have hH1_vx : ∀ x, x ≠ u → x ≠ v → (H1.Adj v x ↔ x ∈ B) := fun x hxu hxv ↦ by
          rw [hH1_adj]; simp [huv.symm, hxu, hxv, hvB, hvA, hv_iso x]
        by_cases hau : a = u
        · subst hau
          have hna : ¬ H.Adj a b := hu_iso b
          by_cases hbv : b = v
          · subst hbv
            have h2uv : H2.Adj a b := (pivot_adj_u hH1_uv b).mpr (Or.inl rfl)
            simp [huv, huA, huB, hvA, hvB, h2uv, hna]
          · have h2ub : H2.Adj a b ↔ b ∈ B := by
              rw [pivot_adj_u hH1_uv]
              simp [hbv, Ne.symm hab, hH1_vx b (Ne.symm hab) hbv]
            simp [hbv, huv, huA, huB, h2ub, hna]
        · by_cases hav : a = v
          · subst hav
            have hna : ¬ H.Adj a b := hv_iso b
            by_cases hbu : b = u
            · subst hbu
              have h2vu : H2.Adj a b := (pivot_adj_v hH1_uv b).mpr (Or.inl rfl)
              simp [huv.symm, huA, huB, hvA, hvB, h2vu, hna]
            · have h2va : H2.Adj a b ↔ b ∈ A := by
                rw [pivot_adj_v hH1_uv]
                simp [hbu, Ne.symm hab, hH1_ux b hbu (Ne.symm hab)]
              simp [hbu, huv.symm, hvB, hvA, h2va, hna]
          · by_cases hbu : b = u
            · subst hbu
              have hna : ¬ H.Adj a b := fun h ↦ hu_iso a h.symm
              have h2au : H2.Adj a b ↔ a ∈ B := by
                rw [H2.adj_comm, pivot_adj_u hH1_uv]
                simp [hau, hav, hH1_vx a hau hav]
              simp [hau, hav, huv, huA, huB, h2au, hna]
            · by_cases hbv : b = v
              · subst hbv
                have hna : ¬ H.Adj a b := fun h ↦ hv_iso a h.symm
                have h2av : H2.Adj a b ↔ a ∈ A := by
                  rw [H2.adj_comm, pivot_adj_v hH1_uv]
                  simp [hau, hav, hH1_ux a hau hav]
                simp [hau, hav, hbu, hvB, hvA, h2av, hna]
              · have hH1_ab : H1.Adj a b ↔ H.Adj a b := by
                  rw [hH1_adj]; simp [hau, hav, hbu, hbv]
                have h2ab : H2.Adj a b ↔
                    ((((a ∈ A ∧ b ∈ B) ↔ ¬ (a ∈ B ∧ b ∈ A)) ∧ ¬ H.Adj a b) ∨
                      (¬ ((a ∈ A ∧ b ∈ B) ↔ ¬ (a ∈ B ∧ b ∈ A)) ∧ H.Adj a b)) := by
                  rw [pivot_adj_of_ne hH1_uv hau hav hbu hbv]
                  simp only [hab, ne_eq, not_false_eq_true, true_and, hH1_ux a hau hav,
                    hH1_vx a hau hav, hH1_ux b hbu hbv, hH1_vx b hbu hbv, hH1_ab]
                have hdisj_iff : ((a ∈ A ∧ b ∈ B) ↔ ¬ (a ∈ B ∧ b ∈ A)) ↔
                    ((a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A)) := by
                  constructor
                  · intro h
                    by_cases h1 : a ∈ A ∧ b ∈ B
                    · exact Or.inl h1
                    · have h2 : a ∈ B ∧ b ∈ A := by
                        by_contra h2; exact h1 (h.mpr h2)
                      exact Or.inr h2
                  · rintro (⟨haA, hbB⟩ | ⟨haB, hbA⟩)
                    · exact ⟨fun _ ⟨haB, _⟩ ↦ Finset.disjoint_left.mp hdisj haA haB,
                        fun _ ↦ ⟨haA, hbB⟩⟩
                    · exact ⟨fun ⟨haA, _⟩ _ ↦ Finset.disjoint_left.mp hdisj haA haB,
                        fun h ↦ absurd ⟨haB, hbA⟩ h⟩
                simp only [hau, hav, hbu, hbv, false_and, and_false, or_self, not_false_eq_true,
                  true_and, false_or, h2ab, hdisj_iff]
    refine ⟨C1 ++ C2 ++ C3,
      isStabilizerCircuit_append (isStabilizerCircuit_append hS1 hS2) hS3, ?_, ?_⟩
    · have hA1 : 1 ≤ A.card := Finset.card_pos.mpr hne.1
      have hB1 : 1 ≤ B.card := Finset.card_pos.mpr hne.2
      have hL1' : C1.length = 1 + A.card + B.card := by
        rw [hL1]; simp [edges1, LA, LB]; omega
      have hL3' : C3.length = 1 + B.card + A.card := by
        rw [hL3]; simp [edges3, LA, LB]; omega
      simp only [List.length_append]
      omega
    · rw [Circuit.eval_append, Circuit.eval_append, hE1, hE2, hE3, hfinal]
  · have hEq : toggleBiclique H A B = H := by
      ext a b
      have hno : ¬ ((a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A)) := by
        rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · exact hne ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        · exact hne ⟨⟨b, hb⟩, ⟨a, ha⟩⟩
      simp only [toggleBiclique, hno, false_and, not_false_eq_true, true_and, false_or]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨H.ne_of_adj h, h⟩⟩
    exact ⟨[], isStabilizerCircuit_nil, by simp, by rw [hEq]; simp⟩

private lemma biclique_size_eq_add_card {n : ℕ} {G : SimpleGraph (Fin n)} (B : Biclique G) :
    B.size = B.left.card + B.right.card := by
  rw [← B.card_vertices]
  have hEq : B.vertices = B.left ∪ B.right := by ext v; simp
  rw [hEq, Finset.card_union_of_disjoint B.disjoint]

/-- **Theorem `thm:quantumCircuit`** (`main.tex:800-803`):
for every `n`-vertex graph `G` and every biclique decomposition `ℬ` of `G`, there exists a
stabilizer circuit `C` over `{H, S, CZ}` of size at most `15 * bicliqueCoverSize ℬ + 3 * n`
that constructs the graph state `|G⟩` from `|0⟩^{⊗ n}`. -/
theorem graphState_stabilizerCircuit_of_bicliqueDecomp {n : ℕ} (G : SimpleGraph (Fin n))
    {ℬ : List (Biclique G)} (hdec : IsBicliqueDecomposition ℬ) :
    ∃ C : Circuit n,
      IsStabilizerCircuit C ∧
      C.length ≤ 15 * bicliqueCoverSize ℬ + 3 * n ∧
      C.run (fun _ ↦ false) = graphState G := by
  classical
  by_cases hn : n < 2
  · have hbot : G = ⊥ := by
      ext a b
      have hab : a = b := by omega
      subst hab; simp
    refine ⟨allHadamardCircuit n, isStabilizerCircuit_allHadamard n, ?_, ?_⟩
    · rw [length_allHadamard]; omega
    · rw [hbot]; exact run_allHadamardCircuit n
  · push Not at hn
    let u : Fin n := ⟨0, by omega⟩
    let v : Fin n := ⟨1, by omega⟩
    have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
    let strip (B : Biclique G) : Finset (Fin n) × Finset (Fin n) :=
      (B.left.filter fun x ↦ x ≠ u ∧ x ≠ v, B.right.filter fun x ↦ x ≠ u ∧ x ≠ v)
    have hfold : ∀ (L : List (Biclique G)) (H : SimpleGraph (Fin n)),
        (∀ x, ¬ H.Adj u x) → (∀ x, ¬ H.Adj v x) →
        ∃ (H' : SimpleGraph (Fin n)) (C : Circuit n),
          IsStabilizerCircuit C ∧
          C.length ≤ 15 * bicliqueCoverSize L ∧
          (∀ x, ¬ H'.Adj u x) ∧ (∀ x, ¬ H'.Adj v x) ∧
          (∀ a b : Fin n, a ≠ u → a ≠ v → b ≠ u → b ≠ v →
            (H'.Adj a b ↔
              if (L.countP fun B ↦ decide (B.CoversEdge a b)) % 2 = 1 then
                ¬ H.Adj a b
              else H.Adj a b)) ∧
          C.eval (graphState H) = graphState H' := by
      intro L
      induction L with
      | nil =>
        intro H hu hv
        refine ⟨H, [], isStabilizerCircuit_nil, by simp, hu, hv, fun a b _ _ _ _ ↦ by simp,
          by simp⟩
      | cons B rest ih =>
        intro H hu hv
        let A := (strip B).1
        let Bset := (strip B).2
        have hdisj : Disjoint A Bset :=
          B.disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have huA : u ∉ A := by simp [A, strip]
        have hvA : v ∉ A := by simp [A, strip]
        have huB : u ∉ Bset := by simp [Bset, strip]
        have hvB : v ∉ Bset := by simp [Bset, strip]
        obtain ⟨C1, hS1, hL1, hE1⟩ :=
          toggleBiclique_stabilizerCircuit H huv hu hv hdisj huA hvA huB hvB
        let H1 := toggleBiclique H A Bset
        have hu1 : ∀ x, ¬ H1.Adj u x := fun x hx ↦ by
          simp only [H1, toggleBiclique, huA, huB, false_and, or_self,
            not_false_eq_true, true_and, false_or] at hx
          exact hu x hx.2
        have hv1 : ∀ x, ¬ H1.Adj v x := fun x hx ↦ by
          simp only [H1, toggleBiclique, hvA, hvB, false_and, or_self,
            not_false_eq_true, true_and, false_or] at hx
          exact hv x hx.2
        obtain ⟨H', C2, hS2, hL2, hu', hv', hadj', hE2⟩ := ih H1 hu1 hv1
        refine ⟨H', C1 ++ C2, isStabilizerCircuit_append hS1 hS2, ?_, hu', hv', ?_, ?_⟩
        · have hAc : A.card ≤ B.left.card := Finset.card_filter_le _ _
          have hBc : Bset.card ≤ B.right.card := Finset.card_filter_le _ _
          rw [List.length_append, bicliqueCoverSize_cons, biclique_size_eq_add_card]
          omega
        · intro a b hau hav hbu hbv
          rw [hadj' a b hau hav hbu hbv]
          have hcov_iff : B.CoversEdge a b ↔ (a ∈ A ∧ b ∈ Bset) ∨ (a ∈ Bset ∧ b ∈ A) := by
            rw [B.coversEdge_iff]
            simp only [A, Bset, strip, Finset.mem_filter]
            tauto
          have hH1_ab : H1.Adj a b ↔ if B.CoversEdge a b then ¬ H.Adj a b else H.Adj a b := by
            simp only [H1, toggleBiclique, ← hcov_iff]
            by_cases hab : a = b
            · subst hab
              have hnc : ¬ B.CoversEdge a a := fun hc ↦ G.loopless.irrefl a (B.adj_of_coversEdge hc)
              simp [hnc]
            · by_cases hcov : B.CoversEdge a b <;> simp [hab, hcov]
          rw [hH1_ab, List.countP_cons]
          by_cases hcov : B.CoversEdge a b
          · simp only [hcov, decide_true, ↓reduceIte]
            by_cases hpar : (rest.countP fun B' ↦ decide (B'.CoversEdge a b)) % 2 = 1
            · have hpar' : (rest.countP (fun B' ↦ decide (B'.CoversEdge a b)) + 1) % 2 ≠ 1 := by
                omega
              simp [hpar, hpar']
            · have hpar' : (rest.countP (fun B' ↦ decide (B'.CoversEdge a b)) + 1) % 2 = 1 := by
                omega
              simp [hpar, hpar']
          · simp only [hcov, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        · rw [Circuit.eval_append, hE1, hE2]
    obtain ⟨Htilde, Cmid, hSmid, hLmid, huT, hvT, hadjT, hEmid⟩ :=
      hfold ℬ ⊥ (fun _ h ↦ h) (fun _ h ↦ h)
    have hHtilde_eq : ∀ a b : Fin n, a ≠ u → a ≠ v → b ≠ u → b ≠ v →
        (Htilde.Adj a b ↔ G.Adj a b) := fun a b hau hav hbu hbv ↦ by
      rw [hadjT a b hau hav hbu hbv]
      by_cases hG : G.Adj a b
      · have hcnt := (isBicliqueDecomposition_iff ℬ).mp hdec hG
        simp [hG, hcnt]
      · have hcnt : ℬ.countP (fun B ↦ decide (B.CoversEdge a b)) = 0 := by
          rw [List.countP_eq_zero]
          intro B _ hcov
          exact hG (B.adj_of_coversEdge (of_decide_eq_true hcov))
        simp [hG, hcnt]
    let nuList := (Finset.univ.filter fun w : Fin n ↦ w ≠ u ∧ w ≠ v ∧ G.Adj u w).toList
    let nvList := (Finset.univ.filter fun w : Fin n ↦ w ≠ u ∧ w ≠ v ∧ G.Adj v w).toList
    let incEdges : List (Fin n × Fin n) :=
      (if G.Adj u v then [(u, v)] else []) ++
      (nuList.map fun w ↦ (u, w)) ++
      (nvList.map fun w ↦ (v, w))
    have hne_inc : ∀ p ∈ incEdges, p.1 ≠ p.2 := fun p hp ↦ by
      simp only [incEdges, List.mem_append, List.mem_map] at hp
      rcases hp with (h1 | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
      · split_ifs at h1 with h
        · rw [List.mem_singleton.mp h1]; exact huv
        · exact nomatch h1
      · simp only [nuList, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact hw.1.symm
      · simp only [nvList, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact hw.2.1.symm
    obtain ⟨Cinc, hSinc, hLinc, hEinc⟩ := toggleEdgeList_stabilizerCircuit Htilde incEdges hne_inc
    have hinc_eq : toggleEdgeList Htilde incEdges = G := by
      have hrew : toggleEdgeList Htilde incEdges =
          toggleEdgeList
            (toggleEdgeList
              (toggleEdgeList Htilde (if G.Adj u v then [(u, v)] else []))
              (nuList.map fun w ↦ (u, w)))
            (nvList.map fun w ↦ (v, w)) := by
        simp only [incEdges, toggleEdgeList_append]
      rw [hrew]
      have hnd_u : nuList.Nodup := Finset.nodup_toList _
      have hnd_v : nvList.Nodup := Finset.nodup_toList _
      have hu_not_u : u ∉ nuList := by simp [nuList]
      have hv_not_v : v ∉ nvList := by simp [nvList]
      ext a b
      rw [toggleEdgeList_star_adj _ v nvList hnd_v hv_not_v,
        toggleEdgeList_star_adj _ u nuList hnd_u hu_not_u]
      have hbase : ∀ x y : Fin n,
          (toggleEdgeList Htilde (if G.Adj u v then [(u, v)] else [])).Adj x y ↔
            Htilde.Adj x y ∨ (G.Adj u v ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) := fun x y ↦ by
        by_cases hGuv : G.Adj u v
        · simp only [hGuv, ↓reduceIte, toggleEdgeList, toggleEdge_adj, true_and]
          by_cases hxy : x = y
          · subst hxy
            simp only [ne_eq, not_true_eq_false, false_and, Htilde.loopless.irrefl, false_or,
              false_iff]
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact huv (h1.symm.trans h2)
            · exact huv (h2.symm.trans h1)
          · simp only [hxy, ne_eq, not_false_eq_true, true_and]
            by_cases hp : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
            · have hno : ¬ Htilde.Adj x y := by
                rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact huT v
                · exact hvT u
              simp [hp, hno]
            · simp [hp]
        · simp [hGuv, toggleEdgeList]
      rw [hbase]
      have hmem_u : ∀ x, x ∈ nuList ↔ x ≠ u ∧ x ≠ v ∧ G.Adj u x := fun x ↦ by simp [nuList]
      have hmem_v : ∀ x, x ∈ nvList ↔ x ≠ u ∧ x ≠ v ∧ G.Adj v x := fun x ↦ by simp [nvList]
      simp only [hmem_u, hmem_v]
      by_cases hab : a = b
      · subst hab; simp
      · simp only [hab, ne_eq, not_false_eq_true, true_and]
        by_cases hau : a = u
        · rw [hau]
          have hbu : b ≠ u := fun h ↦ hab (hau.trans h.symm)
          by_cases hbv : b = v
          · rw [hbv]; simp [huv, huT]
          · simp [hbv, huv, hbu, huT]
        · by_cases hav : a = v
          · rw [hav]
            have hbv : b ≠ v := fun h ↦ hab (hav.trans h.symm)
            by_cases hbu : b = u
            · rw [hbu]; simp [huv.symm, hvT, G.adj_comm v u]
            · simp [hbu, huv.symm, hbv, hvT]
          · by_cases hbu : b = u
            · rw [hbu]
              have hno : ¬ Htilde.Adj a u := fun h ↦ huT a h.symm
              simp [hau, hav, huv, hno, G.adj_comm a u]
            · by_cases hbv : b = v
              · rw [hbv]
                have hno : ¬ Htilde.Adj a v := fun h ↦ hvT a h.symm
                simp [hau, hav, huv.symm, hno, G.adj_comm a v]
              · simp [hau, hav, hbu, hbv, hHtilde_eq a b hau hav hbu hbv]
    refine ⟨allHadamardCircuit n ++ Cmid ++ Cinc,
      isStabilizerCircuit_append
        (isStabilizerCircuit_append (isStabilizerCircuit_allHadamard n) hSmid) hSinc, ?_, ?_⟩
    · have hnu_le : nuList.length ≤ n - 2 := by
        have hsub : (Finset.univ.filter fun w : Fin n ↦ w ≠ u ∧ w ≠ v ∧ G.Adj u w) ⊆
            Finset.univ \ {u, v} := fun w hw ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          simp [hw.1, hw.2.1]
        have hcard : (Finset.univ \ ({u, v} : Finset (Fin n))).card = n - 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_pair huv]
        simpa [nuList] using (Finset.card_le_card hsub).trans (le_of_eq hcard)
      have hnv_le : nvList.length ≤ n - 2 := by
        have hsub : (Finset.univ.filter fun w : Fin n ↦ w ≠ u ∧ w ≠ v ∧ G.Adj v w) ⊆
            Finset.univ \ {u, v} := fun w hw ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          simp [hw.1, hw.2.1]
        have hcard : (Finset.univ \ ({u, v} : Finset (Fin n))).card = n - 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_pair huv]
        simpa [nvList] using (Finset.card_le_card hsub).trans (le_of_eq hcard)
      have hinc_le : incEdges.length ≤ 2 * n := by
        simp only [incEdges, List.length_append, List.length_map]
        split_ifs <;> simp <;> omega
      simp only [List.length_append, length_allHadamard, hLinc]
      omega
    · rw [Circuit.run, Circuit.eval_append, Circuit.eval_append,
        ← Circuit.run, run_allHadamardCircuit n, hEmid, hEinc, hinc_eq]

/-- Asymptotic `O(k + n)` formulation of **Theorem `thm:quantumCircuit`** (`main.tex:800-803`):
there exists an absolute constant `C > 0` (`C = 15`) such that every `n`-qubit graph state `|G⟩`
whose graph has a biclique decomposition of size `k` is prepared from `|0⟩^{⊗ n}` by a stabilizer
circuit of size at most `C * (k + n)`. -/
theorem exists_stabilizerCircuit_size_le_linear {n : ℕ} (G : SimpleGraph (Fin n))
    {ℬ : List (Biclique G)} (hdec : IsBicliqueDecomposition ℬ) :
    ∃ C : Circuit n,
      IsStabilizerCircuit C ∧
      C.length ≤ 15 * (bicliqueCoverSize ℬ + n) ∧
      C.run (fun _ ↦ false) = graphState G := by
  obtain ⟨C, hS, hL, hR⟩ := graphState_stabilizerCircuit_of_bicliqueDecomp G hdec
  exact ⟨C, hS, by omega, hR⟩

end QuantumCircuits

end

end Papers.arxiv_2606_09785
