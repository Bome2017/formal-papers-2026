module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2608_08296.PRAM
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# CSR Adjacency-Array Encoding of Finite Simple Graphs

This module encodes a finite simple graph `G : SimpleGraph (Fin n)` into PRAM shared memory in
Compressed Sparse Row (CSR) format (`adjOff` of length `n + 1` and `adjData` of length `2 * m`),
matching Section 2 of Hutton and Melrod (`arXiv:2608.08296`, `main.tex` L201–202).

## Main definitions

- `CSRGraph`: faithful CSR adjacency-array encoding of `G : SimpleGraph (Fin n)` in `Mem`.

## Main results

- `CSRGraph.off_end_eq_two_mul_edges`: `mem adjOff n = 2 * G.edgeFinset.card`.
- `CSRGraph.exists_pos_of_adj`: every neighbor of `v` appears in `v`'s CSR slice.
- `CSRGraph.exists_of_graph`: every `SimpleGraph (Fin n)` with `n, 2 * m < 2 ^ w` has a CSR
  encoding in PRAM memory.
-/

public section

namespace Papers.arxiv_2608_08296

/-- Faithful Compressed Sparse Row (CSR) adjacency-array encoding of `G : SimpleGraph (Fin n)`
in shared PRAM memory `mem` at array handles `adjOff` and `adjData`, with all entries fitting
in `w`-bit machine words. -/
structure CSRGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : ℕ) (mem : Mem) (adjOff adjData : ArrId) : Prop where
  /-- Initial offset is zero. -/
  off_zero : mem adjOff 0 = 0
  /-- Vertex `v`'s adjacency slice length equals `G.degree v`. -/
  off_succ : ∀ v : Fin n, mem adjOff (v.val + 1) = mem adjOff v.val + G.degree v
  /-- Total directed adjacency entries equal `2 * m` and fit in `w` bits. -/
  total_lt : mem adjOff n < 2 ^ w
  /-- Every vertex index `n` fits in `w` bits. -/
  n_lt : n < 2 ^ w
  /-- Each adjacency entry of `v` is a neighbor of `v` in `G`. -/
  adj_mem : ∀ v : Fin n, ∀ k, mem adjOff v.val ≤ k → k < mem adjOff (v.val + 1) →
    ∃ hlt : mem adjData k < n, G.Adj v ⟨mem adjData k, hlt⟩
  /-- Neighbor entries in `v`'s adjacency slice are pairwise distinct. -/
  adj_nodup : ∀ v : Fin n, ∀ k₁ k₂,
    mem adjOff v.val ≤ k₁ → k₁ < mem adjOff (v.val + 1) →
    mem adjOff v.val ≤ k₂ → k₂ < mem adjOff (v.val + 1) →
    mem adjData k₁ = mem adjData k₂ → k₁ = k₂

/-- The final CSR offset `mem adjOff n` equals `2 * G.edgeFinset.card`. -/
theorem CSRGraph.off_end_eq_two_mul_edges {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : ℕ} {mem : Mem} {adjOff adjData : ArrId}
    (hG : CSRGraph G w mem adjOff adjData) :
    mem adjOff n = 2 * G.edgeFinset.card := by
  have hsum : ∀ k (hk : k ≤ n),
      mem adjOff k = ∑ i ∈ Finset.univ.filter (fun v : Fin n ↦ v.val < k), G.degree i := by
    intro k hk
    induction k with
    | zero =>
      simp [hG.off_zero]
    | succ k ih =>
      have hklt : k < n := Nat.lt_of_succ_le hk
      let vk : Fin n := ⟨k, hklt⟩
      have hfilt : Finset.univ.filter (fun v : Fin n ↦ v.val < k + 1) =
          insert vk (Finset.univ.filter (fun v : Fin n ↦ v.val < k)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, vk,
          Fin.ext_iff]
        omega
      have hnotmem : vk ∉ Finset.univ.filter (fun v : Fin n ↦ v.val < k) := by
        simp [vk]
      rw [hG.off_succ vk, ih (Nat.le_of_lt hklt), hfilt, Finset.sum_insert hnotmem, add_comm]
  have hall : Finset.univ.filter (fun v : Fin n ↦ v.val < n) = Finset.univ := by
    ext v; simp
  rw [hsum n (le_refl n), hall, SimpleGraph.sum_degrees_eq_twice_card_edges]

/-- Every neighbor `u` of `v` in `G` appears at a unique position in `v`'s CSR slice. -/
theorem CSRGraph.exists_pos_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : ℕ} {mem : Mem} {adjOff adjData : ArrId}
    (hG : CSRGraph G w mem adjOff adjData) {v u : Fin n} (hadj : G.Adj v u) :
    ∃ k, mem adjOff v.val ≤ k ∧ k < mem adjOff (v.val + 1) ∧ mem adjData k = u.val := by
  let lo := mem adjOff v.val
  let hi := mem adjOff (v.val + 1)
  let s := Finset.Ico lo hi
  have hsCard : s.card = G.degree v := by
    simp [s, lo, hi, hG.off_succ v]
  let f : ℕ → ℕ := fun k ↦ mem adjData k
  have hinj : Set.InjOn f (s : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, s, Finset.mem_Ico] at hk₁ hk₂
    exact hG.adj_nodup v k₁ k₂ hk₁.1 hk₁.2 hk₂.1 hk₂.2 heq
  have hsub : s.image f ⊆ (G.neighborFinset v).image Fin.val := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    simp only [s, Finset.mem_Ico] at hk
    rcases hG.adj_mem v k hk.1 hk.2 with ⟨hlt, ha⟩
    exact Finset.mem_image.mpr ⟨⟨mem adjData k, hlt⟩, (G.mem_neighborFinset v _).mpr ha, rfl⟩
  have hcardEq : (s.image f).card = ((G.neighborFinset v).image Fin.val).card := by
    rw [Finset.card_image_of_injOn hinj, hsCard,
      Finset.card_image_of_injective _ Fin.val_injective, G.card_neighborFinset_eq_degree]
  have hEq : s.image f = (G.neighborFinset v).image Fin.val :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcardEq.symm)
  have huMem : u.val ∈ s.image f := by
    rw [hEq]
    exact Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj, rfl⟩
  rcases Finset.mem_image.mp huMem with ⟨k, hk, hfk⟩
  simp only [s, Finset.mem_Ico] at hk
  exact ⟨k, hk.1, hk.2, hfk⟩

/-- Every CSR adjacency-array offset `mem adjOff k` (`k ≤ n`) is monotone. -/
theorem CSRGraph.off_mono {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : ℕ} {mem : Mem} {adjOff adjData : ArrId}
    (hG : CSRGraph G w mem adjOff adjData) {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    mem adjOff i ≤ mem adjOff j := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi; exact le_refl _
  | succ j ih =>
    by_cases hEq : i = j + 1
    · subst hEq; exact le_refl _
    · have hij' : i ≤ j := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hij hEq)
      have hjlt : j < n := Nat.lt_of_succ_le hjn
      calc mem adjOff i ≤ mem adjOff j := ih hij' (Nat.le_of_lt hjlt)
        _ ≤ mem adjOff j + G.degree ⟨j, hjlt⟩ := Nat.le_add_right _ _
        _ = mem adjOff (j + 1) := (hG.off_succ ⟨j, hjlt⟩).symm

/-- Every CSR adjacency-array offset `mem adjOff k` (`k ≤ n`) fits in `w` bits. -/
theorem CSRGraph.off_lt {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : ℕ} {mem : Mem} {adjOff adjData : ArrId}
    (hG : CSRGraph G w mem adjOff adjData) {k : ℕ} (hk : k ≤ n) :
    mem adjOff k < 2 ^ w :=
  lt_of_le_of_lt (hG.off_mono hk (le_refl n)) hG.total_lt

/-- Every `G : SimpleGraph (Fin n)` with `2 * m < 2^w` and `n < 2^w` admits a CSR encoding. -/
theorem CSRGraph.exists_of_graph {n w : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adjOff adjData : ArrId) (hne : adjOff ≠ adjData)
    (hn : n < 2 ^ w) (hm : 2 * G.edgeFinset.card < 2 ^ w) :
    ∃ mem : Mem, CSRGraph G w mem adjOff adjData := by
  classical
  let off : ℕ → ℕ := fun k ↦
    ∑ i ∈ Finset.univ.filter (fun v : Fin n ↦ v.val < k), G.degree i
  let nbrList (v : Fin n) : List ℕ :=
    ((G.neighborFinset v).toList).map Fin.val
  have hlen (v : Fin n) : (nbrList v).length = G.degree v := by
    simp [nbrList, G.card_neighborFinset_eq_degree]
  have hnodup (v : Fin n) : (nbrList v).Nodup :=
    (Finset.nodup_toList _).map Fin.val_injective
  have hoffSucc (v : Fin n) : off (v.val + 1) = off v.val + G.degree v := by
    have hfilt : Finset.univ.filter (fun u : Fin n ↦ u.val < v.val + 1) =
        insert v (Finset.univ.filter (fun u : Fin n ↦ u.val < v.val)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : v ∉ Finset.univ.filter (fun u : Fin n ↦ u.val < v.val) := by simp
    dsimp only [off]
    rw [hfilt, Finset.sum_insert hnot, add_comm]
  have hoffMono : ∀ i j, i ≤ j → j ≤ n → off i ≤ off j := by
    intro i j hij hjn
    induction j with
    | zero => rw [Nat.eq_zero_of_le_zero hij]
    | succ j ih =>
      by_cases he : i = j + 1
      · rw [he]
      · have hjlt : j < n := Nat.lt_of_succ_le hjn
        calc off i ≤ off j := ih (by omega) (Nat.le_of_lt hjlt)
          _ ≤ off j + G.degree ⟨j, hjlt⟩ := Nat.le_add_right _ _
          _ = off (j + 1) := (hoffSucc ⟨j, hjlt⟩).symm
  let mem : Mem := fun aid k ↦
    if aid = adjOff then off k
    else if aid = adjData then
      if h : ∃ v : Fin n, off v.val ≤ k ∧ k < off (v.val + 1) then
        let v := Classical.choose h
        (nbrList v).getD (k - off v.val) 0
      else 0
    else 0
  have hmemOff : ∀ k, mem adjOff k = off k := fun k ↦ by simp [mem]
  have hmemData : ∀ v : Fin n, ∀ k, off v.val ≤ k → k < off (v.val + 1) →
      mem adjData k = (nbrList v).getD (k - off v.val) 0 := by
    intro v k hlo hhi
    have hex : ∃ u : Fin n, off u.val ≤ k ∧ k < off (u.val + 1) := ⟨v, hlo, hhi⟩
    have hstep : mem adjData k =
        (nbrList (Classical.choose hex)).getD (k - off (Classical.choose hex).val) 0 := by
      simp [mem, hne.symm, hex]
    rw [hstep]
    have hspec := Classical.choose_spec hex
    have hEq : Classical.choose hex = v := by
      by_contra hneV
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hneV) with hlt | hgt
      · have hle := hoffMono ((Classical.choose hex).val + 1) v.val hlt (Nat.le_of_lt v.isLt)
        omega
      · have hle := hoffMono (v.val + 1) (Classical.choose hex).val hgt
          (Nat.le_of_lt (Classical.choose hex).isLt)
        omega
    rw [hEq]
  refine ⟨mem, ?_⟩
  refine
    { off_zero := by simp [hmemOff, off]
      off_succ := fun v ↦ by simp [hmemOff, hoffSucc]
      total_lt := by
        rw [hmemOff]
        have hall : Finset.univ.filter (fun v : Fin n ↦ v.val < n) = Finset.univ := by
          ext v; simp
        simpa [off, hall, SimpleGraph.sum_degrees_eq_twice_card_edges] using hm
      n_lt := hn
      adj_mem := fun v k hlo hhi ↦ by
        rw [hmemOff] at hlo hhi
        rw [hmemData v k hlo hhi]
        have hltLen : k - off v.val < (nbrList v).length := by
          rw [hlen v]; rw [hoffSucc v] at hhi; omega
        have hget : (nbrList v).getD (k - off v.val) 0 = (nbrList v)[k - off v.val] := by
          simp [List.getD_eq_getElem?_getD, hltLen]
        rw [hget]
        have hmemL : (nbrList v)[k - off v.val] ∈ nbrList v := List.getElem_mem hltLen
        rcases List.mem_map.mp hmemL with ⟨u, hu, heq⟩
        have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_toList.mp hu)
        refine ⟨by rw [← heq]; exact u.isLt, ?_⟩
        convert hadj using 1
        ext; exact heq.symm
      adj_nodup := fun v k₁ k₂ hlo₁ hhi₁ hlo₂ hhi₂ heq ↦ by
        rw [hmemOff] at hlo₁ hhi₁ hlo₂ hhi₂
        rw [hmemData v k₁ hlo₁ hhi₁, hmemData v k₂ hlo₂ hhi₂] at heq
        have hlt₁ : k₁ - off v.val < (nbrList v).length := by
          rw [hlen v]; rw [hoffSucc v] at hhi₁; omega
        have hlt₂ : k₂ - off v.val < (nbrList v).length := by
          rw [hlen v]; rw [hoffSucc v] at hhi₂; omega
        have hget₁ : (nbrList v).getD (k₁ - off v.val) 0 = (nbrList v)[k₁ - off v.val] := by
          simp [List.getD_eq_getElem?_getD, hlt₁]
        have hget₂ : (nbrList v).getD (k₂ - off v.val) 0 = (nbrList v)[k₂ - off v.val] := by
          simp [List.getD_eq_getElem?_getD, hlt₂]
        rw [hget₁, hget₂] at heq
        have hidx := (List.Nodup.getElem_inj_iff (hnodup v)).mp heq
        omega }

end Papers.arxiv_2608_08296
