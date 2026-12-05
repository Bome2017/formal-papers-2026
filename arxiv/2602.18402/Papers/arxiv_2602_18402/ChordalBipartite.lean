module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ákos Dúcz, Anna Gujgiczer, "Domination
   and packing in graphs", arXiv:2602.18402, https://arxiv.org/abs/2602.18402. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Packing
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.Chordal.DoublyLexical
public import PaperLib.Combinatorics.SimpleGraph.Chordal.StronglyChordal
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Domination and Packing in Chordal Bipartite Graphs

Formalization of Section 4 of Ákos Dúcz and Anna Gujgiczer, *Domination and packing in graphs*
(`arXiv:2602.18402`), verified under standard Lean axioms.

## Main declarations

- `isChordal_bipartiteSplit_of_isBipartiteWith`: completing one color class `A` of a bipartite
  graph `G` into a clique produces a chordal split graph `G.bipartiteSplit A`.
- `isStronglyChordal_bipartiteSplit_of_isChordalBipartite`: if `G` is chordal bipartite with
  bipartition `(A, B)`, then `G.bipartiteSplit A` is strongly chordal, proved via the paper's
  new-edge parity and odd-chord case analysis.
- `isChordalBipartite_of_isStronglyChordal_bipartiteSplit` and
  `isStronglyChordal_bipartiteSplit_iff`: converse and full equivalence `G.bipartiteSplit A` is
  strongly chordal if and only if `G` is chordal bipartite.
- `isDominatingSet_union_of_isBipartiteWith`: the union `D_A ∪ D_B` of dominating sets in
  `G.bipartiteSplit A` and `G.bipartiteSplit B` dominates `G` when `(A, B)` covers `V(G)`.
- `dominationNumber_le_two_mul_packingNumber_of_isChordalBipartite`: `γ(G) ≤ 2 ρ(G)` for every
  finite chordal bipartite graph `G`.
- `isChordalBipartite_and_dominationNumber_eq_two_mul_packingNumber_cycleGraph_four`: sharpness
  witness `cycleGraph 4` (`γ(C_4) = 2 = 2 ρ(C_4)`).

## Source correspondence

- `main.tex` (Section 4, lines 393–424):
  - `\label{lem:split_lemma}`: `isChordal_bipartiteSplit_of_isBipartiteWith`,
    `isStronglyChordal_bipartiteSplit_of_isChordalBipartite`,
    `isChordalBipartite_of_isStronglyChordal_bipartiteSplit`,
    `isStronglyChordal_bipartiteSplit_iff`.
  - Section 4 main theorem: `isDominatingSet_union_of_isBipartiteWith`,
    `dominationNumber_le_two_mul_packingNumber_of_isChordalBipartite`.
  - Constant-`2` sharpness on `C_4`:
    `isChordalBipartite_and_dominationNumber_eq_two_mul_packingNumber_cycleGraph_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_18402

open SimpleGraph

/-! ### 1. Bipartite Split Equivalence (`split_A(G)` Strongly Chordal iff `G` Chordal Bipartite) -/

section SplitLemma

variable {V : Type*}

private lemma not_adj_of_notMem_left {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {u v : V} (hu : u ∉ A) (hv : v ∉ A) : ¬ G.Adj u v := by
  intro hadj
  rcases hAB.mem_of_adj hadj with ⟨huA, _⟩ | ⟨_, hvA⟩
  · exact hu huA
  · exact hv hvA

private lemma not_bipartiteSplit_adj_of_notMem {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {u v : V} (hu : u ∉ A) (hv : v ∉ A) :
    ¬ (G.bipartiteSplit A).Adj u v := by
  rw [bipartiteSplit_adj]
  rintro (hadj | ⟨_, huA, _⟩)
  · exact not_adj_of_notMem_left hAB hu hv hadj
  · exact hu huA

private lemma mem_iff_not_mem_of_adj_of_isBipartiteWith {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {u v : V} (hadj : G.Adj u v) : u ∈ A ↔ v ∉ A := by
  rcases hAB.mem_of_adj hadj with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
  · exact ⟨fun _ ↦ Set.disjoint_right.mp hAB.disjoint hvB, fun _ ↦ huA⟩
  · exact ⟨fun huA ↦ absurd huA (Set.disjoint_right.mp hAB.disjoint huB), fun hnv ↦ absurd hvA hnv⟩

private lemma cycleVert_injective {H : SimpleGraph V} {u : V} {c : H.Walk u u}
    (hc : c.IsCycle) : Function.Injective (fun r : Fin c.length ↦ c.getVert r.val) := by
  intro r s hrs
  exact Fin.ext (hc.getVert_injOn' (by simp; omega) (by simp; omega) hrs)

private lemma cycleVert_getVert_succ_eq {H : SimpleGraph V} {u : V} {c : H.Walk u u}
    (hc : c.IsCycle) [NeZero c.length] (r : Fin c.length) :
    c.getVert (r.val + 1) = c.getVert (r + 1).val := by
  have hL : 3 ≤ c.length := hc.three_le_length
  have h1 : (1 : Fin c.length).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < c.length)]
  by_cases hr : r.val + 1 < c.length
  · have hval : (r + 1).val = r.val + 1 := by
      rw [Fin.val_add, h1, Nat.mod_eq_of_lt hr]
    rw [hval]
  · have hrl : r.val + 1 = c.length := by omega
    have hval : (r + 1).val = 0 := by
      rw [Fin.val_add, h1, hrl, Nat.mod_self]
    rw [hrl, c.getVert_length, hval, c.getVert_zero]

private lemma cycleVert_adj_add_one {H : SimpleGraph V} {u : V} {c : H.Walk u u}
    (hc : c.IsCycle) [NeZero c.length] (r : Fin c.length) :
    H.Adj (c.getVert r.val) (c.getVert (r + 1).val) := by
  rw [← cycleVert_getVert_succ_eq hc r]
  exact c.adj_getVert_succ r.isLt

private lemma cycleVert_mem_edges_iff {H : SimpleGraph V} {u : V} {c : H.Walk u u}
    (hc : c.IsCycle) [NeZero c.length] (r s : Fin c.length) :
    s(c.getVert r.val, c.getVert s.val) ∈ c.edges ↔ s = r + 1 ∨ r = s + 1 := by
  have hinj := cycleVert_injective hc
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · obtain ⟨k, hk, heq⟩ := c.mk_mem_edges_iff_exists.mp hmem
    let k₀ : Fin c.length := ⟨k, hk⟩
    change s(c.getVert k₀.val, c.getVert (k₀.val + 1)) = s(c.getVert r.val, c.getVert s.val)
      at heq
    rw [cycleVert_getVert_succ_eq hc k₀] at heq
    rcases Sym2.eq_iff.mp heq with ⟨hkr, hks⟩ | ⟨hks, hkr⟩
    · exact .inl ((hinj hks).symm.trans (congrArg (· + 1) (hinj hkr)))
    · exact .inr ((hinj hkr).symm.trans (congrArg (· + 1) (hinj hks)))
  · rintro (rfl | rfl)
    · exact c.mk_mem_edges_iff_exists.mpr
        ⟨r.val, r.isLt, by rw [cycleVert_getVert_succ_eq hc r]⟩
    · rw [Sym2.eq_swap]
      exact c.mk_mem_edges_iff_exists.mpr
        ⟨s.val, s.isLt, by rw [cycleVert_getVert_succ_eq hc s]⟩

private lemma not_isChordless_of_fin_adj {H : SimpleGraph V} {u : V} {c : H.Walk u u}
    (hc : c.IsCycle) [NeZero c.length] {r s : Fin c.length}
    (hadj : H.Adj (c.getVert r.val) (c.getVert s.val))
    (h1 : s ≠ r + 1) (h2 : r ≠ s + 1) : ¬ c.IsChordless := by
  intro hcl
  have hmem := hcl.mem_edges (c.getVert_mem_support r.val) (c.getVert_mem_support s.val) hadj
  rcases (cycleVert_mem_edges_iff hc r s).mp hmem with h | h
  · exact h1 h
  · exact h2 h

private lemma hasOddChord_of_fin_adj {H : SimpleGraph V} {u : V} {c : H.Walk u u}
    (hc : c.IsCycle) [NeZero c.length] {r s : Fin c.length}
    (hpar : r.val % 2 ≠ s.val % 2)
    (hadj : H.Adj (c.getVert r.val) (c.getVert s.val))
    (h1 : s ≠ r + 1) (h2 : r ≠ s + 1) : c.HasOddChord := by
  rw [Walk.hasOddChord_iff_mod_two_ne]
  refine ⟨r.val, r.isLt, s.val, s.isLt, hpar, hadj, ?_⟩
  rw [cycleVert_mem_edges_iff hc r s]
  rintro (h | h)
  · exact h1 h
  · exact h2 h

private lemma fin_val_add_one_mod_two_ne {L : ℕ} [NeZero L] (hL : 2 ≤ L) (heven : Even L)
    (r : Fin L) : (r + 1).val % 2 ≠ r.val % 2 := by
  have h1 : (1 : Fin L).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
  rw [Fin.val_add, h1]
  by_cases hlt : r.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hrl : r.val + 1 = L := by omega
    rw [hrl, Nat.mod_self]
    obtain ⟨m, hm⟩ := heven
    omega

private lemma fin_val_add_two_mod_two {L : ℕ} [NeZero L] (hL : 2 ≤ L) (heven : Even L)
    (r : Fin L) : (r + 2).val % 2 = r.val % 2 := by
  have h2eq : (2 : Fin L) = 1 + 1 := Fin.ext (by simp [Fin.val_add, Nat.mod_add_mod])
  rw [h2eq, ← add_assoc]
  have ha := fin_val_add_one_mod_two_ne hL heven (r + 1)
  have hb := fin_val_add_one_mod_two_ne hL heven r
  omega

private lemma fin_val_add_four_mod_two {L : ℕ} [NeZero L] (hL : 2 ≤ L) (heven : Even L)
    (r : Fin L) : (r + 4).val % 2 = r.val % 2 := by
  have h4eq : (4 : Fin L) = 2 + 2 := Fin.ext (by simp [Fin.val_add, Nat.mod_add_mod])
  rw [h4eq, ← add_assoc, fin_val_add_two_mod_two hL heven, fin_val_add_two_mod_two hL heven]

private lemma cycle_mem_iff_of_forall_adj {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {u : V} :
    ∀ {L : ℕ} (v : ℕ → V), (v 0 = u) → (∀ i < L, G.Adj (v i) (v (i + 1))) →
      ∀ i ≤ L, (v i ∈ A ↔ (if i % 2 = 0 then u ∈ A else u ∉ A)) := by
  intro L v hv0 hadj i hi
  induction i with
  | zero => simp [hv0]
  | succ i ih =>
    have hstep : v (i + 1) ∈ A ↔ v i ∉ A :=
      mem_iff_not_mem_of_adj_of_isBipartiteWith hAB (hadj i (by omega)).symm
    have hih := ih (by omega)
    by_cases hev : i % 2 = 0
    · have hod : (i + 1) % 2 ≠ 0 := by omega
      simp only [hev, ↓reduceIte, hod] at hih ⊢
      exact hstep.trans (not_congr hih)
    · have hev1 : (i + 1) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte, hev1] at hih ⊢
      exact hstep.trans ((not_congr hih).trans not_not)

private lemma isCycle_even_length_and_mem_iff {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {u : V} (c : G.Walk u u) :
    Even c.length ∧
      ∀ i ≤ c.length, c.getVert i ∈ A ↔ (if i % 2 = 0 then u ∈ A else u ∉ A) := by
  have hmem := cycle_mem_iff_of_forall_adj hAB (L := c.length) c.getVert c.getVert_zero
    (fun i hi ↦ c.adj_getVert_succ hi)
  have hL := hmem c.length le_rfl
  rw [c.getVert_length] at hL
  have hmod : c.length % 2 = 0 := by
    by_contra hne
    simp only [hne, ↓reduceIte] at hL
    exact iff_not_self hL
  exact ⟨Nat.even_iff.mpr hmod, hmem⟩

private lemma even_newEdges_card {L : ℕ} [NeZero L] (heven : Even L)
    {P : Fin L → Prop} [DecidablePred P]
    (hstep : ∀ r : Fin L, ¬ (¬ P r ∧ ¬ P (r + 1))) :
    Even (Finset.univ.filter fun r : Fin L ↦ P r ∧ P (r + 1)).card := by
  classical
  let f : Fin L → ℤ := fun r ↦ if P r then 1 else 0
  let d : Fin L → ℤ := fun r ↦ f (r + 1) - f r
  let newEdges : Finset (Fin L) := Finset.univ.filter fun r : Fin L ↦ P r ∧ P (r + 1)
  have hsum_d : ∑ r : Fin L, d r = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ r : Fin L, f (r + 1) = ∑ r : Fin L, f r :=
      Fintype.sum_equiv (Equiv.addRight (1 : Fin L)) _ _ fun _ ↦ rfl
    rw [hshift, sub_self]
  have hdvd : ∀ r : Fin L, (2 : ℤ) ∣ (if P r ∧ P (r + 1) then (0 : ℤ) else 1) - d r := by
    intro r
    dsimp only [d, f]
    by_cases hr : P r <;> by_cases hr1 : P (r + 1)
    · simp [hr, hr1]
    · simp [hr, hr1]
    · simp [hr, hr1]
    · exact absurd ⟨hr, hr1⟩ (hstep r)
  have hsum_dvd : (2 : ℤ) ∣
      ∑ r : Fin L, ((if P r ∧ P (r + 1) then (0 : ℤ) else 1) - d r) :=
    Finset.dvd_sum fun r _ ↦ hdvd r
  rw [Finset.sum_sub_distrib, hsum_d, sub_zero] at hsum_dvd
  have hcount : ∑ r : Fin L, (if P r ∧ P (r + 1) then (0 : ℤ) else 1) =
      (L : ℤ) - (newEdges.card : ℤ) := by
    have hsplit : ∀ r : Fin L, (if P r ∧ P (r + 1) then (0 : ℤ) else 1) =
        1 - if P r ∧ P (r + 1) then (1 : ℤ) else 0 := by
      intro r
      split_ifs <;> norm_num
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_boole]
    rfl
  rw [hcount] at hsum_dvd
  obtain ⟨m, hm⟩ := heven
  have hLdvd : (2 : ℤ) ∣ (L : ℤ) := ⟨(m : ℤ), by omega⟩
  have hcard_dvd : (2 : ℤ) ∣ (newEdges.card : ℤ) := by
    obtain ⟨k, hk⟩ := hsum_dvd
    obtain ⟨q, hq⟩ := hLdvd
    exact ⟨q - k, by omega⟩
  obtain ⟨q, hq⟩ := hcard_dvd
  dsimp only [newEdges] at hq
  have hnn : (0 : ℤ) ≤ ((Finset.univ.filter fun r : Fin L ↦ P r ∧ P (r + 1)).card : ℤ) :=
    Int.natCast_nonneg _
  have hq0 : 0 ≤ q := by omega
  exact ⟨q.toNat, by omega⟩

private lemma hasOddChord_of_disjoint_newEdges {V : Type*} {G : SimpleGraph V} {A : Set V}
    {u : V} {c : (G.bipartiteSplit A).Walk u u} (hc : c.IsCycle)
    (hlen : 6 ≤ c.length) (heven : Even c.length) [NeZero c.length]
    {i j : Fin c.length} (hiA : c.getVert i.val ∈ A ∧ c.getVert (i + 1).val ∈ A)
    (hjA : c.getVert j.val ∈ A ∧ c.getVert (j + 1).val ∈ A)
    (hij : i ≠ j) (hi1j : i + 1 ≠ j) (hj1i : j + 1 ≠ i) :
    c.HasOddChord := by
  have hinj := cycleVert_injective hc
  have hL2 : 2 ≤ c.length := by omega
  have h2eq : (2 : Fin c.length) = 1 + 1 :=
    Fin.ext (by simp [Fin.val_add, Nat.mod_add_mod])
  have h4eq : (4 : Fin c.length) = 2 + 2 :=
    Fin.ext (by simp [Fin.val_add, Nat.mod_add_mod])
  have splitAdj : ∀ r s : Fin c.length, r ≠ s →
      c.getVert r.val ∈ A → c.getVert s.val ∈ A →
      (G.bipartiteSplit A).Adj (c.getVert r.val) (c.getVert s.val) :=
    fun r s hrs hr hs ↦ bipartiteSplit_adj.mpr (.inr ⟨hinj.ne hrs, hr, hs⟩)
  by_cases hpar : i.val % 2 ≠ j.val % 2
  · exact hasOddChord_of_fin_adj hc hpar (splitAdj i j hij hiA.1 hjA.1) hi1j.symm hj1i.symm
  · have hpar_ij1 : i.val % 2 ≠ (j + 1).val % 2 := by
      have hj1 := fin_val_add_one_mod_two_ne hL2 heven j
      omega
    have hpar_i1j : (i + 1).val % 2 ≠ j.val % 2 := by
      have hi1 := fin_val_add_one_mod_two_ne hL2 heven i
      omega
    by_cases heq1 : i = j + 2
    · have hij1_ne : i + 1 ≠ j := hi1j
      have hnot1 : j ≠ (i + 1) + 1 := by
        intro heq
        have hj_eq : j = j + 4 := by
          calc j = (i + 1) + 1 := heq
            _ = i + 2 := by rw [add_assoc, ← h2eq]
            _ = (j + 2) + 2 := by rw [heq1]
            _ = j + 4 := by rw [add_assoc, ← h4eq]
        have h4 : (4 : Fin c.length) = 0 :=
          (add_left_cancel (show j + 4 = j + 0 by rw [← hj_eq, add_zero]))
        have h4v := congrArg Fin.val h4
        simp [Nat.mod_eq_of_lt (by omega : 4 < c.length)] at h4v
      have hnot2 : i + 1 ≠ j + 1 := fun heq ↦ hij (add_right_cancel heq)
      exact hasOddChord_of_fin_adj hc hpar_i1j
        (splitAdj (i + 1) j hij1_ne hiA.2 hjA.1) hnot1 hnot2
    · have hij1_ne : i ≠ j + 1 := hj1i.symm
      have hnot1 : j + 1 ≠ i + 1 := fun heq ↦ hij (add_right_cancel heq).symm
      have hnot2 : i ≠ (j + 1) + 1 := fun heq ↦ heq1 (by rwa [add_assoc, ← h2eq] at heq)
      exact hasOddChord_of_fin_adj hc hpar_ij1
        (splitAdj i (j + 1) hij1_ne hiA.1 hjA.2) hnot1 hnot2

private lemma hasOddChord_of_adjacent_newEdges {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {u : V} {c : (G.bipartiteSplit A).Walk u u}
    (hc : c.IsCycle) (hlen : 6 ≤ c.length) (heven : Even c.length) [NeZero c.length]
    (hnoDisj : ∀ i j : Fin c.length,
      (c.getVert i.val ∈ A ∧ c.getVert (i + 1).val ∈ A) →
      (c.getVert j.val ∈ A ∧ c.getVert (j + 1).val ∈ A) →
      ¬ (i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i))
    {i : Fin c.length} (hi : c.getVert i.val ∈ A ∧ c.getVert (i + 1).val ∈ A)
    (hi1 : c.getVert (i + 1).val ∈ A ∧ c.getVert (i + 2).val ∈ A) :
    c.HasOddChord := by
  have h1val : (1 : Fin c.length).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < c.length)]
  have h2eq : (2 : Fin c.length) = 1 + 1 :=
    Fin.ext (by simp [Fin.val_add, Nat.mod_add_mod])
  have h3eq : (3 : Fin c.length) = 2 + 1 :=
    Fin.ext (by simp [Fin.val_add, Nat.mod_add_mod])
  have h4eq : (4 : Fin c.length) = 2 + 2 :=
    Fin.ext (by simp [Fin.val_add, Nat.mod_add_mod])
  have h2ne0 : (2 : Fin c.length) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2 < c.length)] at hv
  have h3ne0 : (3 : Fin c.length) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 3 < c.length)] at hv
  have h4ne0 : (4 : Fin c.length) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 4 < c.length)] at hv
  have honly : ∀ k : Fin c.length,
      (c.getVert k.val ∈ A ∧ c.getVert (k + 1).val ∈ A) → k = i ∨ k = i + 1 := by
    intro k hk
    by_contra hnot
    rw [not_or] at hnot
    have hk_i : k + 1 = i := by
      have hnd := hnoDisj i k hi hk
      by_contra hne
      exact hnd ⟨Ne.symm hnot.1, fun heq ↦ hnot.2 heq.symm, hne⟩
    have hnd1 := hnoDisj (i + 1) k (by rwa [add_assoc, ← h2eq]) hk
    apply hnd1
    refine ⟨Ne.symm hnot.2, ?_, fun heq ↦ hnot.1 (add_right_cancel heq)⟩
    intro heq
    have hsum : i + 3 = i + 0 := by
      calc i + 3 = i + (1 + 1 + 1) := by rw [h3eq, h2eq]
        _ = ((i + 1) + 1) + 1 := by simp only [add_assoc]
        _ = k + 1 := by rw [heq]
        _ = i + 0 := by rw [hk_i, add_zero]
    exact h3ne0 (add_left_cancel hsum)
  have halt : ∀ t : ℕ, (ht : t < c.length - 2) →
      (c.getVert (i + ⟨2 + t, by omega⟩).val ∈ A ↔ t % 2 = 0) := by
    intro t ht
    induction t with
    | zero =>
      have heq2 : (⟨2 + 0, by omega⟩ : Fin c.length) = 2 := by
        ext; simp [Nat.mod_eq_of_lt (by omega : 2 < c.length)]
      simpa [heq2] using hi1.2
    | succ t iht =>
      have ht' : t < c.length - 2 := by omega
      have hih := iht ht'
      let r : Fin c.length := i + ⟨2 + t, by omega⟩
      have hr_succ : i + ⟨2 + (t + 1), by omega⟩ = r + 1 := by
        rw [add_assoc]; congr 1; ext
        rw [Fin.val_add]
        dsimp only
        rw [h1val, Nat.mod_eq_of_lt (by omega : 2 + t + 1 < c.length)]; omega
      have hr_not_new : ¬ (c.getVert r.val ∈ A ∧ c.getVert (r + 1).val ∈ A) := by
        intro hr_new
        rcases honly r hr_new with hri | hri1
        · rw [← add_zero i] at hri
          have h2t : (⟨2 + t, by omega⟩ : Fin c.length) = 0 := add_left_cancel hri
          have hv := congrArg Fin.val h2t
          rw [Fin.val_zero] at hv
          dsimp only at hv
          omega
        · have h2t : (⟨2 + t, by omega⟩ : Fin c.length) = 1 := add_left_cancel hri1
          have hv := congrArg Fin.val h2t
          rw [h1val] at hv
          dsimp only at hv
          omega
      have hr_adj := cycleVert_adj_add_one hc r
      have hr_either : c.getVert r.val ∈ A ∨ c.getVert (r + 1).val ∈ A := by
        by_contra hboth
        rw [not_or] at hboth
        exact not_bipartiteSplit_adj_of_notMem hAB hboth.1 hboth.2 hr_adj
      rw [hr_succ]
      by_cases hrA : c.getVert r.val ∈ A
      · have hr1A : c.getVert (r + 1).val ∉ A := fun h1 ↦ hr_not_new ⟨hrA, h1⟩
        have hte : t % 2 = 0 := hih.mp hrA
        have hod : (t + 1) % 2 ≠ 0 := by omega
        simp [hr1A, hod]
      · have hr1A : c.getVert (r + 1).val ∈ A := hr_either.resolve_left hrA
        have hto : t % 2 ≠ 0 := fun h ↦ hrA (hih.mpr h)
        have hev : (t + 1) % 2 = 0 := by omega
        simp [hr1A, hev]
  have h4A : c.getVert (i + 4).val ∈ A := by
    have h4eq' : (⟨2 + 2, by omega⟩ : Fin c.length) = 4 := by
      ext; simp [Nat.mod_eq_of_lt (by omega : 4 < c.length)]
    have h22 := (halt 2 (by omega)).mpr (by decide)
    rwa [h4eq'] at h22
  have hinj := cycleVert_injective hc
  have hne : i + 1 ≠ i + 4 := fun h ↦ h3ne0 (by
    have h13 : (1 : Fin c.length) + 3 = 4 := Fin.ext (by simp [Fin.val_add, Nat.mod_add_mod])
    have hsum : (i + 1) + 3 = (i + 1) + 0 := by
      calc (i + 1) + 3 = i + (1 + 3) := add_assoc i 1 3
        _ = i + 4 := by rw [h13]
        _ = (i + 1) + 0 := by rw [← h, add_zero]
    exact add_left_cancel hsum)
  have hadj : (G.bipartiteSplit A).Adj (c.getVert (i + 1).val) (c.getVert (i + 4).val) :=
    bipartiteSplit_adj.mpr (.inr ⟨hinj.ne hne, hi.2, h4A⟩)
  have hpar : (i + 1).val % 2 ≠ (i + 4).val % 2 := by
    have h1 := fin_val_add_one_mod_two_ne (by omega) heven i
    have h4 := fin_val_add_four_mod_two (by omega) heven i
    omega
  have hnot1 : i + 4 ≠ (i + 1) + 1 := fun h ↦ h2ne0 (by
    have hsum : (i + 2) + 2 = (i + 2) + 0 := by
      calc (i + 2) + 2 = i + (2 + 2) := add_assoc i 2 2
        _ = i + 4 := by rw [← h4eq]
        _ = (i + 1) + 1 := h
        _ = (i + 2) + 0 := by rw [add_assoc, ← h2eq, add_zero]
    exact add_left_cancel hsum)
  have hnot2 : i + 1 ≠ (i + 4) + 1 := fun h ↦ h4ne0 (by
    have h41 : (4 : Fin c.length) + 1 = 1 + 4 := add_comm 4 1
    have hsum : (i + 1) + 4 = (i + 1) + 0 := by
      calc (i + 1) + 4 = i + (1 + 4) := add_assoc i 1 4
        _ = i + (4 + 1) := by rw [h41]
        _ = (i + 4) + 1 := (add_assoc i 4 1).symm
        _ = (i + 1) + 0 := by rw [← h, add_zero]
    exact add_left_cancel hsum)
  exact hasOddChord_of_fin_adj hc hpar hadj hnot1 hnot2

/-- Completing one color class `A` of any bipartite graph `G` into a clique produces a chordal
split graph `G.bipartiteSplit A`. -/
theorem isChordal_bipartiteSplit_of_isBipartiteWith {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) : (G.bipartiteSplit A).IsChordal := by
  intro u c hc hlen hcl
  have : NeZero c.length := ⟨by omega⟩
  have h1val : (1 : Fin c.length).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < c.length)]
  let i₀ : Fin c.length := ⟨0, by omega⟩
  let i₁ : Fin c.length := ⟨1, by omega⟩
  let i₂ : Fin c.length := ⟨2, by omega⟩
  let i₃ : Fin c.length := ⟨3, by omega⟩
  let ilast : Fin c.length := ⟨c.length - 1, by omega⟩
  have hi₁_eq : i₀ + 1 = i₁ := by
    ext; simp [i₀, i₁, Nat.mod_eq_of_lt (by omega : 1 < c.length)]
  have hi₂_eq : i₁ + 1 = i₂ := by
    ext; simp [i₁, i₂, Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < c.length)]
  have hi₃_eq : i₂ + 1 = i₃ := by
    ext; simp [i₂, i₃, Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < c.length)]
  have hilast_eq : ilast + 1 = i₀ := by
    ext; simp [ilast, i₀, Fin.val_add, show c.length - 1 + 1 % c.length = c.length by
      rw [Nat.mod_eq_of_lt (by omega : 1 < c.length)]; omega]
  have hinj := cycleVert_injective hc
  by_cases h0A : c.getVert i₀.val ∈ A
  · by_cases h2A : c.getVert i₂.val ∈ A
    · have hne : i₀ ≠ i₂ := fun h ↦ by have hv := congrArg Fin.val h; simp [i₀, i₂] at hv
      have hadj : (G.bipartiteSplit A).Adj (c.getVert i₀.val) (c.getVert i₂.val) :=
        bipartiteSplit_adj.mpr (.inr ⟨hinj.ne hne, h0A, h2A⟩)
      have hnot1 : i₂ ≠ i₀ + 1 := fun h ↦ by
        rw [hi₁_eq] at h; have hv := congrArg Fin.val h; simp [i₁, i₂] at hv
      have hnot2 : i₀ ≠ i₂ + 1 := fun h ↦ by
        rw [hi₃_eq] at h; have hv := congrArg Fin.val h; simp [i₀, i₃] at hv
      exact not_isChordless_of_fin_adj hc hadj hnot1 hnot2 hcl
    · have h1A : c.getVert i₁.val ∈ A := by
        by_contra h1n
        have hadj12 : (G.bipartiteSplit A).Adj (c.getVert i₁.val) (c.getVert i₂.val) :=
          hi₂_eq ▸ cycleVert_adj_add_one hc i₁
        exact not_bipartiteSplit_adj_of_notMem hAB h1n h2A hadj12
      have h3A : c.getVert i₃.val ∈ A := by
        by_contra h3n
        have hadj23 : (G.bipartiteSplit A).Adj (c.getVert i₂.val) (c.getVert i₃.val) :=
          hi₃_eq ▸ cycleVert_adj_add_one hc i₂
        exact not_bipartiteSplit_adj_of_notMem hAB h2A h3n hadj23
      have hne : i₁ ≠ i₃ := fun h ↦ by have hv := congrArg Fin.val h; simp [i₁, i₃] at hv
      have hadj : (G.bipartiteSplit A).Adj (c.getVert i₁.val) (c.getVert i₃.val) :=
        bipartiteSplit_adj.mpr (.inr ⟨hinj.ne hne, h1A, h3A⟩)
      have hnot1 : i₃ ≠ i₁ + 1 := fun h ↦ by
        rw [hi₂_eq] at h; have hv := congrArg Fin.val h; simp [i₂, i₃] at hv
      have hnot2 : i₁ ≠ i₃ + 1 := fun h ↦ by
        have hv := congrArg Fin.val h
        rw [Fin.val_add, h1val] at hv
        simp only [i₁, i₃] at hv
        by_cases hL4 : c.length = 4
        · rw [hL4] at hv; simp at hv
        · rw [Nat.mod_eq_of_lt (by omega : 3 + 1 < c.length)] at hv; omega
      exact not_isChordless_of_fin_adj hc hadj hnot1 hnot2 hcl
  · have h1A : c.getVert i₁.val ∈ A := by
      by_contra h1n
      have hadj01 : (G.bipartiteSplit A).Adj (c.getVert i₀.val) (c.getVert i₁.val) :=
        hi₁_eq ▸ cycleVert_adj_add_one hc i₀
      exact not_bipartiteSplit_adj_of_notMem hAB h0A h1n hadj01
    have hlastA : c.getVert ilast.val ∈ A := by
      by_contra hln
      have hadj_last0 : (G.bipartiteSplit A).Adj (c.getVert ilast.val) (c.getVert i₀.val) :=
        hilast_eq ▸ cycleVert_adj_add_one hc ilast
      exact not_bipartiteSplit_adj_of_notMem hAB hln h0A hadj_last0
    have hne : i₁ ≠ ilast := fun h ↦ by
      have hv := congrArg Fin.val h; simp [i₁, ilast] at hv; omega
    have hadj : (G.bipartiteSplit A).Adj (c.getVert i₁.val) (c.getVert ilast.val) :=
      bipartiteSplit_adj.mpr (.inr ⟨hinj.ne hne, h1A, hlastA⟩)
    have hnot1 : ilast ≠ i₁ + 1 := fun h ↦ by
      rw [hi₂_eq] at h; have hv := congrArg Fin.val h; simp [i₂, ilast] at hv; omega
    have hnot2 : i₁ ≠ ilast + 1 := fun h ↦ by
      rw [hilast_eq] at h; have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
    exact not_isChordless_of_fin_adj hc hadj hnot1 hnot2 hcl

/-- If `G` is a chordal bipartite graph with bipartition `(A, B)`, then completing `A` into a
clique yields a strongly chordal graph `G.bipartiteSplit A`. -/
theorem isStronglyChordal_bipartiteSplit_of_isChordalBipartite {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) (hG : G.IsChordalBipartite) :
    (G.bipartiteSplit A).IsStronglyChordal := by
  classical
  rw [isStronglyChordal_iff]
  refine ⟨isChordal_bipartiteSplit_of_isBipartiteWith hAB, fun u c hc heven hlen ↦ ?_⟩
  have : NeZero c.length := ⟨by omega⟩
  have h2eq : (2 : Fin c.length) = 1 + 1 :=
    Fin.ext (by simp [Fin.val_add, Nat.mod_add_mod])
  let isNew : Fin c.length → Prop := fun r ↦
    c.getVert r.val ∈ A ∧ c.getVert (r + 1).val ∈ A
  by_cases hexNew : ∃ r : Fin c.length, isNew r
  · let newEdges : Finset (Fin c.length) := Finset.univ.filter isNew
    have hstep : ∀ r : Fin c.length,
        ¬ (c.getVert r.val ∉ A ∧ c.getVert (r + 1).val ∉ A) := by
      intro r ⟨hr, hr1⟩
      exact not_bipartiteSplit_adj_of_notMem hAB hr hr1 (cycleVert_adj_add_one hc r)
    have heven_new : Even newEdges.card :=
      even_newEdges_card heven (P := fun r ↦ c.getVert r.val ∈ A) hstep
    obtain ⟨r₀, hr₀⟩ := hexNew
    have hpos_new : 0 < newEdges.card :=
      Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
    have h2_new : 2 ≤ newEdges.card := by
      obtain ⟨m, hm⟩ := heven_new
      omega
    by_cases hdisj :
        ∃ i ∈ newEdges, ∃ j ∈ newEdges, i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i
    · obtain ⟨i, hi, j, hj, hij, hi1j, hj1i⟩ := hdisj
      exact hasOddChord_of_disjoint_newEdges hc hlen heven
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hij hi1j hj1i
    · have hnoDisj : ∀ i j : Fin c.length,
          isNew i → isNew j → ¬ (i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i) :=
        fun i j hi hj hnd ↦
          hdisj ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
            j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hnd⟩
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < newEdges.card)
      have ha_new : isNew a := (Finset.mem_filter.mp ha).2
      have hb_new : isNew b := (Finset.mem_filter.mp hb).2
      have hadj_ab : b = a + 1 ∨ a = b + 1 := by
        by_contra hno
        rw [not_or] at hno
        exact hnoDisj a b ha_new hb_new ⟨hab, fun h ↦ hno.1 h.symm, fun h ↦ hno.2 h.symm⟩
      rcases hadj_ab with rfl | rfl
      · exact hasOddChord_of_adjacent_newEdges hAB hc hlen heven hnoDisj ha_new
          (by simpa only [isNew, add_assoc, ← h2eq] using hb_new)
      · exact hasOddChord_of_adjacent_newEdges hAB hc hlen heven hnoDisj hb_new
          (by simpa only [isNew, add_assoc, ← h2eq] using ha_new)
  · push Not at hexNew
    have hG_adj : ∀ r : Fin c.length, G.Adj (c.getVert r.val) (c.getVert (r + 1).val) := by
      intro r
      have hadj' := cycleVert_adj_add_one hc r
      rcases bipartiteSplit_adj.mp hadj' with h | ⟨_, h1, h2⟩
      · exact h
      · exact (hexNew r ⟨h1, h2⟩).elim
    have hEdges : ∀ e, e ∈ c.edges → e ∈ G.edgeSet := by
      intro e he
      induction e with | h x y =>
      obtain ⟨k, hk, heq⟩ := c.mk_mem_edges_iff_exists.mp he
      let k₀ : Fin c.length := ⟨k, hk⟩
      change s(c.getVert k₀.val, c.getVert (k₀.val + 1)) = s(x, y) at heq
      rw [cycleVert_getVert_succ_eq hc k₀] at heq
      rw [← heq]
      exact hG_adj k₀
    let cG : G.Walk u u := c.transfer G hEdges
    have hcG : cG.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨?_⟩, ?_, ?_⟩
      · rw [Walk.edges_transfer]; exact hc.edges_nodup
      · intro hnil
        have hlen0 : cG.length = 0 := by rw [hnil, Walk.length_nil]
        rw [Walk.length_transfer] at hlen0
        omega
      · rw [Walk.support_transfer]; exact hc.support_nodup
    have hclG : ¬ cG.IsChordless :=
      hG.not_isChordless hcG (by rw [Walk.length_transfer]; exact hlen)
    rw [Walk.isChordless_iff_forall_mem_edges] at hclG
    push Not at hclG
    obtain ⟨x, y, hx, hy, hadjG, hnotMem⟩ := hclG
    rw [Walk.support_transfer] at hx hy
    rw [Walk.edges_transfer] at hnotMem
    have getFin : ∀ z ∈ c.support, ∃ r : Fin c.length, c.getVert r.val = z := by
      intro z hz
      obtain ⟨k, hkz, hkL⟩ := Walk.mem_support_iff_exists_getVert.mp hz
      by_cases hlt : k < c.length
      · exact ⟨⟨k, hlt⟩, hkz⟩
      · have hk_eq : k = c.length := by omega
        subst hk_eq
        rw [c.getVert_length] at hkz
        exact ⟨⟨0, by omega⟩, by simpa [c.getVert_zero] using hkz⟩
    obtain ⟨r, rfl⟩ := getFin x hx
    obtain ⟨s, rfl⟩ := getFin y hy
    have hmem_v : ∀ r : Fin c.length,
        c.getVert r.val ∈ A ↔ (if r.val % 2 = 0 then u ∈ A else u ∉ A) := by
      have hfor : ∀ i < c.length, G.Adj (c.getVert i) (c.getVert (i + 1)) := by
        intro i hi
        let r₀ : Fin c.length := ⟨i, hi⟩
        change G.Adj (c.getVert r₀.val) (c.getVert (r₀.val + 1))
        rw [cycleVert_getVert_succ_eq hc r₀]
        exact hG_adj r₀
      intro r
      exact cycle_mem_iff_of_forall_adj hAB c.getVert c.getVert_zero hfor r.val (by omega)
    have hpar_rs : r.val % 2 ≠ s.val % 2 := by
      intro hpar
      have hxA := mem_iff_not_mem_of_adj_of_isBipartiteWith hAB hadjG
      have hrA := hmem_v r
      have hsA := hmem_v s
      by_cases hev : r.val % 2 = 0
      · have hevs : s.val % 2 = 0 := hpar ▸ hev
        simp only [hev, hevs, ↓reduceIte] at hrA hsA
        tauto
      · have hevs : s.val % 2 ≠ 0 := fun h ↦ hev (hpar.trans h)
        simp only [hev, hevs, ↓reduceIte] at hrA hsA
        tauto
    rw [Walk.hasOddChord_iff_mod_two_ne]
    exact ⟨r.val, r.isLt, s.val, s.isLt, hpar_rs, le_bipartiteSplit G A hadjG, hnotMem⟩

/-- Conversely, if `G.bipartiteSplit A` is strongly chordal for a bipartition `(A, B)` of `G`,
then `G` is chordal bipartite. -/
theorem isChordalBipartite_of_isStronglyChordal_bipartiteSplit {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) (hG : (G.bipartiteSplit A).IsStronglyChordal) :
    G.IsChordalBipartite := by
  rw [isChordalBipartite_iff]
  refine ⟨hAB.isBipartite, fun u c hc hlen hcl ↦ ?_⟩
  obtain ⟨heven, hmem⟩ := isCycle_even_length_and_mem_iff hAB c
  let c' : (G.bipartiteSplit A).Walk u u := c.mapLe (le_bipartiteSplit G A)
  have hc' : c'.IsCycle := hc.map Function.injective_id
  have heven' : Even c'.length := by simpa [c'] using heven
  have hlen' : 6 ≤ c'.length := by simpa [c'] using hlen
  have hodd := hG.hasOddChord hc' heven' hlen'
  obtain ⟨i, hi, j, hj, hpar, hadj', hnotMem⟩ := Walk.hasOddChord_iff_mod_two_ne.mp hodd
  have hi_eq : c'.getVert i = c.getVert i := by simp [c']
  have hj_eq : c'.getVert j = c.getVert j := by simp [c']
  have hlen_eq : c'.length = c.length := by simp [c']
  rw [hlen_eq] at hi hj
  rw [hi_eq, hj_eq] at hadj' hnotMem
  rw [Walk.edges_mapLe_eq_edges] at hnotMem
  have hnot_both : ¬ (c.getVert i ∈ A ∧ c.getVert j ∈ A) := by
    rintro ⟨hiA, hjA⟩
    have hi_iff := hmem i (by omega)
    have hj_iff := hmem j (by omega)
    by_cases hev : i % 2 = 0
    · have hod : j % 2 ≠ 0 := fun h ↦ hpar (by omega)
      simp only [hev, ↓reduceIte, hod] at hi_iff hj_iff
      exact hj_iff.mp hjA (hi_iff.mp hiA)
    · have hev_j : j % 2 = 0 := by omega
      simp only [hev, ↓reduceIte, hev_j] at hi_iff hj_iff
      exact hi_iff.mp hiA (hj_iff.mp hjA)
  have hadjG : G.Adj (c.getVert i) (c.getVert j) := by
    rcases bipartiteSplit_adj.mp hadj' with h | ⟨_, h1, h2⟩
    · exact h
    · exact (hnot_both ⟨h1, h2⟩).elim
  exact hnotMem (hcl.mem_edges (c.getVert_mem_support i) (c.getVert_mem_support j) hadjG)

/-- Characterization of chordal bipartite graphs via bipartite splits: for any bipartition
`(A, B)` of `G`, `G.bipartiteSplit A` is strongly chordal if and only if `G` is chordal
bipartite. -/
theorem isStronglyChordal_bipartiteSplit_iff {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) :
    (G.bipartiteSplit A).IsStronglyChordal ↔ G.IsChordalBipartite :=
  ⟨isChordalBipartite_of_isStronglyChordal_bipartiteSplit hAB,
    isStronglyChordal_bipartiteSplit_of_isChordalBipartite hAB⟩

end SplitLemma

/-! ### 2. Domination–Packing Bound for Chordal Bipartite Graphs and Sharpness -/

section DominationPackingBound

private lemma exists_isBipartiteWith_union_eq_univ {V : Type*} {G : SimpleGraph V}
    (hG : G.IsBipartite) : ∃ A B : Set V, G.IsBipartiteWith A B ∧ A ∪ B = Set.univ := by
  obtain ⟨col⟩ := hG
  refine ⟨{v | col v = 0}, {v | col v = 1}, ⟨?_, ?_⟩, ?_⟩
  · rw [Set.disjoint_left]
    intro v hv0 hv1
    simp only [Set.mem_ofPred_eq] at hv0 hv1
    rw [hv0] at hv1
    cases hv1
  · intro v w hvw
    have hne := col.valid hvw
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
      rcases Nat.eq_zero_or_pos x.val with hx | hx
      · exact .inl (Fin.ext hx)
      · exact .inr (Fin.ext (by have := x.isLt; omega))
    rcases h01 (col v) with hv | hv <;> rcases h01 (col w) with hw | hw
    · exact (hne (hv.trans hw.symm)).elim
    · exact .inl ⟨hv, hw⟩
    · exact .inr ⟨hv, hw⟩
    · exact (hne (hv.trans hw.symm)).elim
  · ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases Nat.eq_zero_or_pos (col v).val with hx | hx
    · exact .inl (Fin.ext hx)
    · exact .inr (Fin.ext (by have := (col v).isLt; omega))

/-- For a bipartition `(A, B)` covering `V(G)`, the union `D_A ∪ D_B` of dominating sets of
`G.bipartiteSplit A` and `G.bipartiteSplit B` is a dominating set of `G`. -/
theorem isDominatingSet_union_of_isBipartiteWith {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ) {D_A D_B : Set V}
    (hDA : (G.bipartiteSplit A).IsDominatingSet D_A)
    (hDB : (G.bipartiteSplit B).IsDominatingSet D_B) :
    G.IsDominatingSet (D_A ∪ D_B) := by
  rw [isDominatingSet_iff]
  intro v hv
  have hvA : v ∉ D_A := fun h ↦ hv (.inl h)
  have hvB : v ∉ D_B := fun h ↦ hv (.inr h)
  have hv_mem : v ∈ A ∪ B := hcov ▸ Set.mem_univ v
  rcases hv_mem with hv_in_A | hv_in_B
  · have hv_not_B : v ∉ B := Set.disjoint_left.mp hAB.disjoint hv_in_A
    obtain ⟨d, hd, hadj⟩ := hDB v hvB
    refine ⟨d, .inr hd, ?_⟩
    rcases bipartiteSplit_adj.mp hadj with h | ⟨_, hvB', _⟩
    · exact h
    · exact (hv_not_B hvB').elim
  · have hv_not_A : v ∉ A := Set.disjoint_right.mp hAB.disjoint hv_in_B
    obtain ⟨d, hd, hadj⟩ := hDA v hvA
    refine ⟨d, .inl hd, ?_⟩
    rcases bipartiteSplit_adj.mp hadj with h | ⟨_, hvA', _⟩
    · exact h
    · exact (hv_not_A hvA').elim

/-- For every finite chordal bipartite graph `G`, the domination number is at most twice the
packing number: `γ(G) ≤ 2 ρ(G)`. -/
theorem dominationNumber_le_two_mul_packingNumber_of_isChordalBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsChordalBipartite) :
    G.dominationNumber ≤ 2 * G.packingNumber := by
  classical
  obtain ⟨A, B, hAB, hcov⟩ := exists_isBipartiteWith_union_eq_univ hG.isBipartite
  let G_A := G.bipartiteSplit A
  let G_B := G.bipartiteSplit B
  have hSA : G_A.IsStronglyChordal :=
    isStronglyChordal_bipartiteSplit_of_isChordalBipartite hAB hG
  have hSB : G_B.IsStronglyChordal :=
    isStronglyChordal_bipartiteSplit_of_isChordalBipartite hAB.symm hG
  have hdom_eq_A : G_A.dominationNumber = G_A.packingNumber := hSA.dominationNumber_eq_packingNumber
  have hdom_eq_B : G_B.dominationNumber = G_B.packingNumber := hSB.dominationNumber_eq_packingNumber
  have hpack_A : G_A.packingNumber ≤ G.packingNumber := packingNumber_anti (le_bipartiteSplit G A)
  have hpack_B : G_B.packingNumber ≤ G.packingNumber := packingNumber_anti (le_bipartiteSplit G B)
  obtain ⟨D_A, hDA, hDA_card⟩ := G_A.exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨D_B, hDB, hDB_card⟩ := G_B.exists_isDominatingSet_card_eq_dominationNumber
  have hdom_union : G.IsDominatingSet (((D_A ∪ D_B : Finset V) : Set V)) := by
    rw [Finset.coe_union]
    exact isDominatingSet_union_of_isBipartiteWith hAB hcov hDA hDB
  calc
    G.dominationNumber ≤ (D_A ∪ D_B).card := G.dominationNumber_le_of_isDominatingSet hdom_union
    _ ≤ D_A.card + D_B.card := Finset.card_union_le D_A D_B
    _ ≤ 2 * max D_A.card D_B.card := by omega
    _ = 2 * max G_A.packingNumber G_B.packingNumber := by
        rw [hDA_card, hDB_card, hdom_eq_A, hdom_eq_B]
    _ ≤ 2 * G.packingNumber := Nat.mul_le_mul_left 2 (max_le hpack_A hpack_B)

/-- Sharpness of the constant `2` for chordal bipartite graphs: `cycleGraph 4` is chordal
bipartite and satisfies `γ(C_4) = 2 = 2 ρ(C_4)`. -/
theorem isChordalBipartite_and_dominationNumber_eq_two_mul_packingNumber_cycleGraph_four :
    (cycleGraph 4).IsChordalBipartite ∧
      (cycleGraph 4).dominationNumber = 2 * (cycleGraph 4).packingNumber := by
  refine ⟨isChordalBipartite_cycleGraph_four, ?_⟩
  rw [dominationNumber_cycleGraph_four, packingNumber_cycleGraph_four]

end DominationPackingBound

end Papers.arxiv_2602_18402
