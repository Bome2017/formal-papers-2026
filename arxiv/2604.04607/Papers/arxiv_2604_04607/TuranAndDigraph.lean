module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichan Liu, Bjarne Schülke, Xin Zhang,
   "Bootstrap percolation of extension hypergraphs", arXiv:2604.04607 (v1),
   https://arxiv.org/abs/2604.04607v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import PaperLib.Combinatorics.Digraph.Tournament

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Turán and Digraph Chain Lemmas for Bootstrap Percolation of Extension Hypergraphs

Turán clique-extraction, tournament in-degree averaging, and the inductive tournament chain
contradiction used in the upper-bound proof of the `F^{(k)}(G)`-bootstrap percolation running
time.

## Main declarations

* `Papers.arxiv_2604_04607.exists_finset_isClique_of_edgeFinset_gt`: Turán's theorem wrapper
  producing an `(r + 1)`-clique in a finite graph with at most `n * D` missing edges when
  `r * (2 * D + 1) < n`.
* `Papers.arxiv_2604_04607.exists_inNeighbor_card_ge_third`: averaging in an induced
  subtournament on `I` with `3 ≤ #I` gives a vertex `v ∈ I` with `#I ≤ 3 * |N⁻_I(v)|`.
* `Papers.arxiv_2604_04607.digraph_tournament_chain_contradiction`: inductive chain
  contradiction on a subtournament `D[K]` when every arc `(j, i)` witnesses a vertex in
  `N j ∩ (S i \ N i)` and `#K ≥ max 2 (3 * (3 * t)^s)` with `t < s`.

## Source correspondence

- `main.tex` (`arXiv:2604.04607v1`):
  - Section 3, Turán clique step: `exists_finset_isClique_of_edgeFinset_gt`.
  - Section 3, tournament averaging: `exists_inNeighbor_card_ge_third`.
  - Section 3, inductive chain contradiction: `digraph_tournament_chain_contradiction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_04607

open Finset

/-- Turán's theorem wrapper: if a finite simple graph `A` on `N > r * (2 * D + 1)` vertices
(with `1 ≤ r`) satisfies `N.choose 2 ≤ #A.edgeFinset + N * D`, then `A` contains an
`(r + 1)`-clique. -/
theorem exists_finset_isClique_of_edgeFinset_gt {V : Type*} [Fintype V]
    (A : SimpleGraph V) [DecidableRel A.Adj] {r D : ℕ} (hr : 1 ≤ r)
    (hN : r * (2 * D + 1) < Fintype.card V)
    (hE : (Fintype.card V).choose 2 ≤ #A.edgeFinset + Fintype.card V * D) :
    ∃ S : Finset V, #S = r + 1 ∧ A.IsClique (S : Set V) := by
  by_contra hno
  rcases r with _ | r
  · omega
  have hcf : A.CliqueFree (r + 2) := fun S hS ↦ hno ⟨S, hS.card_eq, hS.isClique⟩
  have hcard : #A.edgeFinset ≤ SimpleGraph.turanNumber (Fintype.card V) (r + 1) :=
    hcf.card_edgeFinset_le
  have hturan : 2 * (r + 1) * #A.edgeFinset ≤ r * Fintype.card V ^ 2 := by
    simpa using (Nat.mul_le_mul_left (2 * (r + 1)) hcard).trans
      (SimpleGraph.mul_turanNumber_le (n := Fintype.card V) (r := r + 1))
  set N := Fintype.card V
  have hN_pos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
  have hchoose : 2 * N.choose 2 = N * (N - 1) := by
    rw [Nat.choose_two_right, mul_comm,
      Nat.div_mul_cancel (Nat.even_mul_pred_self N).two_dvd]
  have h2E : N * (N - 1) ≤ 2 * #A.edgeFinset + 2 * N * D := by
    calc N * (N - 1) = 2 * N.choose 2 := hchoose.symm
      _ ≤ 2 * (#A.edgeFinset + N * D) := Nat.mul_le_mul_left 2 hE
      _ = 2 * #A.edgeFinset + 2 * N * D := by rw [Nat.mul_add, ← Nat.mul_assoc]
  have hNN : N * N = N * (N - 1) + N := by
    nth_rw 2 [← Nat.sub_add_cancel hN_pos]
    rw [Nat.mul_add, Nat.mul_one]
  have hbound : r * N ^ 2 + N * N ≤ r * N ^ 2 + N * ((r + 1) * (2 * D + 1)) := by
    calc r * N ^ 2 + N * N
        = (r + 1) * (N * N) := by rw [Nat.add_mul, Nat.one_mul, sq]
      _ = (r + 1) * (N * (N - 1)) + (r + 1) * N := by rw [hNN, Nat.mul_add]
      _ ≤ (r + 1) * (2 * #A.edgeFinset + 2 * N * D) + (r + 1) * N :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (r + 1) h2E) _
      _ = 2 * (r + 1) * #A.edgeFinset + N * ((r + 1) * (2 * D + 1)) := by
          have h1 : (r + 1) * (2 * #A.edgeFinset + 2 * N * D) + (r + 1) * N =
              2 * (r + 1) * #A.edgeFinset + ((r + 1) * (2 * N * D) + (r + 1) * N) := by
            rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc (r + 1) 2 #A.edgeFinset,
              Nat.mul_comm (r + 1) 2]
          have h2 : (r + 1) * (2 * N * D) + (r + 1) * N = N * ((r + 1) * (2 * D + 1)) := by
            calc (r + 1) * (2 * N * D) + (r + 1) * N
                = (r + 1) * (N * (2 * D)) + (r + 1) * (N * 1) := by
                  rw [Nat.mul_right_comm 2 N D, Nat.mul_comm (2 * D) N, Nat.mul_one N]
              _ = (r + 1) * (N * (2 * D + 1)) := by rw [← Nat.mul_add, ← Nat.mul_add]
              _ = N * ((r + 1) * (2 * D + 1)) := Nat.mul_left_comm _ _ _
          rw [h1, h2]
      _ ≤ r * N ^ 2 + N * ((r + 1) * (2 * D + 1)) := Nat.add_le_add_right hturan _
  have hle : N * N ≤ N * ((r + 1) * (2 * D + 1)) := Nat.add_le_add_iff_left.mp hbound
  have hle' : N ≤ (r + 1) * (2 * D + 1) := Nat.le_of_mul_le_mul_left hle hN_pos
  omega

private lemma isTournament_induce_of_subset {V : Type*} (D : Digraph V) {K I : Finset V}
    (hT : (D.induce (K : Set V)).IsTournament) (hIK : I ⊆ K) :
    (D.induce (I : Set V)).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun v hv ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [Digraph.induce_adj] at hv
    exact hT.isLoopless.not_adj_self ⟨v.1, hIK v.2⟩ (Digraph.induce_adj.mpr hv)
  · have huv' : (⟨u.1, hIK u.2⟩ : ↥(K : Set V)) ≠ ⟨v.1, hIK v.2⟩ :=
      fun h ↦ huv (Subtype.ext (congrArg (fun z : ↥(K : Set V) ↦ z.1) h))
    simpa [Digraph.induce_adj] using hT.adj_iff_not_adj huv'

/-- Averaging in-degrees on a subtournament `D[I]` of size at least `3` gives a vertex `v ∈ I`
with `#I ≤ 3 * |N⁻_I(v)|`. -/
theorem exists_inNeighbor_card_ge_third {V : Type*}
    (D : Digraph V) [DecidableRel D.Adj] (K : Finset V)
    (hT : (D.induce (K : Set V)).IsTournament)
    {I : Finset V} (hIK : I ⊆ K) (hI : 3 ≤ #I) :
    ∃ v ∈ I, #I ≤ 3 * #(I.filter fun j ↦ D.Adj j v) := by
  let D₁ := D.induce (I : Set V)
  have hT₁ : D₁.IsTournament := isTournament_induce_of_subset D hT hIK
  have hcardI : Fintype.card ↥(I : Set V) = #I := by simp
  have hsum : ∑ v : ↥(I : Set V), D₁.inDegree v = (#I).choose 2 := by
    rw [Digraph.sum_inDegree_eq_arcCount, hT₁.arcCount_eq_choose_two, hcardI]
  have hdeg (v : ↥(I : Set V)) : D₁.inDegree v = #(I.filter fun j ↦ D.Adj j v.1) := by
    classical
    rw [Digraph.inDegree_eq_card_filter]
    refine Finset.card_bij (fun u _ ↦ u.1)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨u.2, by
        rw [Finset.mem_filter] at hu
        exact Digraph.induce_adj.mp hu.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ?_)
    rcases Finset.mem_filter.mp hj with ⟨hjI, hjv⟩
    exact ⟨⟨j, hjI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Digraph.induce_adj.mpr hjv⟩, rfl⟩
  by_contra hno
  push Not at hno
  have hlt : ∀ v : ↥(I : Set V), 3 * D₁.inDegree v + 1 ≤ #I := fun v ↦ by
    rw [hdeg v]
    exact hno v.1 v.2
  have hsum_le : ∑ v : ↥(I : Set V), (3 * D₁.inDegree v + 1) ≤
      ∑ _v : ↥(I : Set V), #I := Finset.sum_le_sum fun v _ ↦ hlt v
  have hchoose : 2 * (#I).choose 2 = #I * (#I - 1) := by
    rw [Nat.choose_two_right, mul_comm,
      Nat.div_mul_cancel (Nat.even_mul_pred_self #I).two_dvd]
  have hcalc : 3 * (#I).choose 2 + #I ≤ #I * #I := by
    have hL : ∑ v : ↥(I : Set V), (3 * D₁.inDegree v + 1) = 3 * (#I).choose 2 + #I := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
        Finset.card_univ, hcardI, smul_eq_mul, mul_one]
    have hR : ∑ _v : ↥(I : Set V), #I = #I * #I := by
      rw [Finset.sum_const, Finset.card_univ, hcardI, smul_eq_mul]
    omega
  have hdouble : 3 * (#I * (#I - 1)) + 2 * #I ≤ 2 * (#I * #I) := by
    calc 3 * (#I * (#I - 1)) + 2 * #I
        = 3 * (2 * (#I).choose 2) + 2 * #I := by rw [hchoose]
      _ = 2 * (3 * (#I).choose 2 + #I) := by rw [Nat.mul_add, Nat.mul_left_comm 2 3]
      _ ≤ 2 * (#I * #I) := Nat.mul_le_mul_left 2 hcalc
  have hII : #I * #I = #I * (#I - 1) + #I := by
    nth_rw 2 [← Nat.sub_add_cancel (by omega : 1 ≤ #I)]
    rw [Nat.mul_add, Nat.mul_one]
  have hmul : 6 ≤ #I * (#I - 1) := Nat.mul_le_mul hI (by omega : 2 ≤ #I - 1)
  omega

/-- Inductive tournament chain contradiction: if `D[K]` is a tournament with `2 ≤ #K` and
`3 * (3 * t)^s ≤ #K` (where `t < s`), and every arc `(j, i)` in `D[K]` witnesses an element in
`N j ∩ (S i \ N i)` with `N v ⊆ S v` and `#(S v) ≤ t` on `K`, then `False`. -/
theorem digraph_tournament_chain_contradiction {V W : Type*} [DecidableEq W]
    (D : Digraph V) (K : Finset V) (hT : (D.induce (K : Set V)).IsTournament)
    (S N : V → Finset W) (hNS : ∀ v ∈ K, N v ⊆ S v)
    (t : ℕ) (ht : ∀ v ∈ K, #(S v) ≤ t)
    (harc : ∀ ⦃j i : V⦄, j ∈ K → i ∈ K → D.Adj j i →
      (N j ∩ (S i \ N i)).Nonempty)
    {s : ℕ} (hs_le : t < s) (hK : 3 * (3 * t) ^ s ≤ #K) (hK2 : 2 ≤ #K) :
    False := by
  rcases Nat.eq_zero_or_pos t with rfl | _
  · have h1lt : 1 < #K := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
    have hab' : (⟨a, ha⟩ : ↥(K : Set V)) ≠ ⟨b, hb⟩ :=
      fun h ↦ hab (congrArg (fun z : ↥(K : Set V) ↦ z.1) h)
    have hbot : ∀ {u v : V}, u ∈ K → v ∈ K → D.Adj u v → False := by
      intro u v hu hv huv
      obtain ⟨w, hw⟩ := harc hu hv huv
      have hwS : w ∈ S v := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).2).1
      have hcard : 0 < #(S v) := Finset.card_pos.mpr ⟨w, hwS⟩
      have hle := ht v hv
      omega
    rcases hT.adj_or_adj hab' with h1 | h2
    · exact hbot ha hb (Digraph.induce_adj.mp h1)
    · exact hbot hb ha (Digraph.induce_adj.mp h2)
  have hind : ∀ m : ℕ, m ≤ s →
      ∃ (I : Finset V) (i : Fin m → V) (x : Fin m → W),
        I ⊆ K ∧
        #K ≤ (3 * t) ^ m * #I ∧
        (∀ α : Fin m, i α ∈ K) ∧
        (∀ α : Fin m, x α ∈ S (i α) \ N (i α)) ∧
        (∀ α : Fin m, ∀ j ∈ I, x α ∈ N j) ∧
        (∀ α β : Fin m, α < β → x α ∈ N (i β)) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨K, Fin.elim0, Fin.elim0, Subset.rfl, by simp,
        fun α ↦ α.elim0, fun α ↦ α.elim0, fun α ↦ α.elim0, fun α ↦ α.elim0⟩
    | succ m ih =>
      obtain ⟨I, i, x, hIK, hI_size, hiK, hxSN, hxI, hxN⟩ := ih (Nat.le_of_succ_le hm)
      have h3t_pos : 0 < 3 * t := by omega
      have hpow_le : (3 * t) ^ m * 3 ≤ (3 * t) ^ s * 3 :=
        Nat.mul_le_mul_right 3 (Nat.pow_le_pow_right h3t_pos (Nat.le_of_lt hm))
      have hI3_mul : (3 * t) ^ m * 3 ≤ (3 * t) ^ m * #I := by
        calc (3 * t) ^ m * 3 ≤ (3 * t) ^ s * 3 := hpow_le
          _ = 3 * (3 * t) ^ s := Nat.mul_comm _ _
          _ ≤ #K := hK
          _ ≤ (3 * t) ^ m * #I := hI_size
      have hI3 : 3 ≤ #I := Nat.le_of_mul_le_mul_left hI3_mul (Nat.pow_pos h3t_pos)
      classical
      obtain ⟨v, hvI, hv_card⟩ := exists_inNeighbor_card_ge_third D K hT hIK hI3
      let I' := I.filter fun j ↦ D.Adj j v
      have hI'I : I' ⊆ I := Finset.filter_subset _ _
      have hI'K : I' ⊆ K := hI'I.trans hIK
      have hvK : v ∈ K := hIK hvI
      have hI'_pos : 0 < #I' := by dsimp only [I']; omega
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hI'_pos
      obtain ⟨w₀, hw₀⟩ := harc (hI'K hj₀) hvK (Finset.mem_filter.mp hj₀).2
      let T := S v \ N v
      have hT_ne : T.Nonempty := ⟨w₀, (Finset.mem_inter.mp hw₀).2⟩
      have hT_le : #T ≤ t := (Finset.card_le_card Finset.sdiff_subset).trans (ht v hvK)
      have hcover : I' ⊆ T.biUnion fun w ↦ I'.filter fun j ↦ w ∈ N j := by
        intro j hj
        obtain ⟨w, hw⟩ := harc (hI'K hj) hvK (Finset.mem_filter.mp hj).2
        rcases Finset.mem_inter.mp hw with ⟨hwN, hwT⟩
        exact Finset.mem_biUnion.mpr ⟨w, hwT, Finset.mem_filter.mpr ⟨hj, hwN⟩⟩
      have hsum_ge : #I' ≤ ∑ w ∈ T, #(I'.filter fun j ↦ w ∈ N j) :=
        (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      have hex_w : ∃ w ∈ T, #I' ≤ t * #(I'.filter fun j ↦ w ∈ N j) := by
        by_contra hno
        push Not at hno
        have hlt : ∑ w ∈ T, (t * #(I'.filter fun j ↦ w ∈ N j)) < ∑ _w ∈ T, #I' :=
          Finset.sum_lt_sum_of_nonempty hT_ne fun w hw ↦ hno w hw
        have hL : ∑ w ∈ T, (t * #(I'.filter fun j ↦ w ∈ N j)) =
            t * ∑ w ∈ T, #(I'.filter fun j ↦ w ∈ N j) := by
          rw [Finset.mul_sum]
        have hR : ∑ _w ∈ T, #I' = #T * #I' := by
          rw [Finset.sum_const, smul_eq_mul]
        have hmul_le : t * #I' ≤ t * ∑ w ∈ T, #(I'.filter fun j ↦ w ∈ N j) :=
          Nat.mul_le_mul_left t hsum_ge
        have hTR : #T * #I' ≤ t * #I' := Nat.mul_le_mul_right #I' hT_le
        omega
      obtain ⟨w, hwT, hw_card⟩ := hex_w
      let I_new := I'.filter fun j ↦ w ∈ N j
      have hInew_I : I_new ⊆ I := (Finset.filter_subset _ _).trans hI'I
      let i' : Fin (m + 1) → V := fun α ↦ if h : α.1 < m then i ⟨α.1, h⟩ else v
      let x' : Fin (m + 1) → W := fun α ↦ if h : α.1 < m then x ⟨α.1, h⟩ else w
      refine ⟨I_new, i', x', hInew_I.trans hIK, ?_, ?_, ?_, ?_, ?_⟩
      · calc #K ≤ (3 * t) ^ m * #I := hI_size
          _ ≤ (3 * t) ^ m * (3 * #I') := Nat.mul_le_mul_left _ hv_card
          _ ≤ (3 * t) ^ m * (3 * (t * #I_new)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 hw_card)
          _ = (3 * t) ^ (m + 1) * #I_new := by
              rw [pow_succ, Nat.mul_assoc, ← Nat.mul_assoc 3 t #I_new]
      · intro α; dsimp only [i']; split_ifs with h
        · exact hiK ⟨α.1, h⟩
        · exact hvK
      · intro α; dsimp only [i', x']; split_ifs with h
        · exact hxSN ⟨α.1, h⟩
        · exact hwT
      · intro α j hj; dsimp only [x']; split_ifs with h
        · exact hxI ⟨α.1, h⟩ j (hInew_I hj)
        · exact (Finset.mem_filter.mp hj).2
      · intro α β hαβ
        have hαm : α.1 < m := by
          have : α.1 < β.1 := hαβ
          have : β.1 < m + 1 := β.2
          omega
        dsimp only [i', x']
        split_ifs with hβm
        · exact hxN ⟨α.1, hαm⟩ ⟨β.1, hβm⟩ hαβ
        · exact hxI ⟨α.1, hαm⟩ v hvI
  obtain ⟨_, i, x, -, -, hiK, hxSN, -, hxN⟩ := hind s le_rfl
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le t) hs_le
  let last : Fin s := ⟨s - 1, Nat.sub_lt hs_pos Nat.one_pos⟩
  have hx_inj : Function.Injective x := by
    intro α β hxy
    rcases lt_trichotomy α β with h | rfl | h
    · have h1 := hxN α β h
      have h2 := (Finset.mem_sdiff.mp (hxSN β)).2
      exact False.elim (h2 (hxy ▸ h1))
    · rfl
    · have h1 := hxN β α h
      have h2 := (Finset.mem_sdiff.mp (hxSN α)).2
      exact False.elim (h2 (hxy.symm ▸ h1))
  have hx_sub : (Finset.univ : Finset (Fin s)).image x ⊆ S (i last) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨α, -, rfl⟩
    by_cases hα : α = last
    · subst hα
      exact (Finset.mem_sdiff.mp (hxSN last)).1
    · have hlt : α < last := by
        change α.1 < s - 1
        have hne : α.1 ≠ s - 1 := fun h ↦ hα (Fin.ext h)
        have hle : α.1 < s := α.2
        omega
      exact hNS (i last) (hiK last) (hxN α last hlt)
  have hcard : s ≤ #(S (i last)) := by
    calc s = #(Finset.univ : Finset (Fin s)) := by simp
      _ = #((Finset.univ : Finset (Fin s)).image x) :=
          (Finset.card_image_of_injective _ hx_inj).symm
      _ ≤ #(S (i last)) := Finset.card_le_card hx_sub
  have hle := ht (i last) (hiK last)
  omega

end Papers.arxiv_2604_04607
