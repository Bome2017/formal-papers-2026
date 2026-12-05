module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozef Kratica, Mirjana Čangalović, Vera
   Kovačević-Vujčić, "The strong and doubly metric dimensions of Johnson and Kneser graphs",
   arXiv:2605.06837 (v1), https://arxiv.org/abs/2605.06837v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06837.Basic
public import Papers.arxiv_2605_06837.JohnsonKneserPrelim

/-!
# Table 1 (`gurk`): Strong Metric Dimension of Small Kneser Graphs (`2k + 1 ≤ n ≤ 3k - 2`)

This module formalizes the exact vertex and edge counts and strong metric dimension bounds and
exact value for small Kneser graphs (`2k + 1 ≤ n ≤ 3k - 2`) from Section 2 of Kratica,
Čangalović, and Kovačević-Vujčić (*The strong and doubly metric dimensions of Johnson and Kneser
graphs*, `arXiv:2605.06837v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_06837.table1_vertex_edge_counts`: exact `|V|` and `|E|` for `K_{7,3}`,
  `K_{9,4}`, `K_{10,4}`, `K_{11,5}`, `K_{12,5}`, and `K_{13,5}`.
* `Papers.arxiv_2605_06837.strongMetricDim_kneserGraph_fin_seven_three`: exact value
  `strongMetricDim (K_{7,3}) = 30`.
* `Papers.arxiv_2605_06837.strongMetricDim_kneserGraph_fin_nine_four_le`: upper bound
  `strongMetricDim (K_{9,4}) ≤ 115`.
* `Papers.arxiv_2605_06837.table1_upper_bounds`: upper bounds `strongMetricDim (K_{10,4}) ≤ 182`,
  `strongMetricDim (K_{12,5}) ≤ 756`, and `strongMetricDim (K_{13,5}) ≤ 1122`.
* `Papers.arxiv_2605_06837.strongMetricDim_kneserGraph_fin_eleven_five_le`: upper bound
  `strongMetricDim (K_{11,5}) ≤ 425`.

## Source correspondence

* `paper.tex` (`arXiv:2605.06837v1`), Section 2, Table `\ref{gurk}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_06837

open Finset

section Table1Kneser

private lemma card_kneserGraph_fin (n k : ℕ) :
    Fintype.card {s : Finset (Fin n) // s.card = k} = n.choose k := by
  rw [SimpleGraph.card_finset_card_eq, Fintype.card_fin]

private lemma card_edgeFinset_kneserGraph_fin {n k : ℕ} (hk : 1 ≤ k) :
    (SimpleGraph.kneserGraph (Fin n) k).edgeFinset.card =
      n.choose k * (n - k).choose k / 2 := by
  have hreg := isRegularOfDegree_kneserGraph (V := Fin n) (k := k) hk
  have hhs := (SimpleGraph.kneserGraph (Fin n) k).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : {s : Finset (Fin n) // s.card = k},
      (SimpleGraph.kneserGraph (Fin n) k).degree v =
      n.choose k * (n - k).choose k := by
    simp_rw [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      card_kneserGraph_fin, Fintype.card_fin]
  rw [hsum] at hhs
  omega

private lemma ne_of_inter_card_lt {n k : ℕ} {X Y : {s : Finset (Fin n) // s.card = k}}
    (h : (X.1 ∩ Y.1).card < k) : X ≠ Y := by
  intro heq
  subst heq
  rw [Finset.inter_self, X.2] at h
  omega

private lemma eq_of_inter_card_eq {n k : ℕ} {X Y : {s : Finset (Fin n) // s.card = k}}
    (h : (X.1 ∩ Y.1).card = k) : X = Y := by
  apply Subtype.ext
  have hX : X.1 ∩ Y.1 = X.1 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h, X.2])
  have hY : X.1 ∩ Y.1 = Y.1 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h, Y.2])
  exact hX.symm.trans hY

private lemma exists_kneser_adj_fin {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (A : {s : Finset (Fin n) // s.card = k}) :
    (SimpleGraph.kneserGraph (Fin n) k).neighborSet A |>.Nonempty := by
  have hrem : k ≤ (Finset.univ \ A.1).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, A.2]
    omega
  obtain ⟨C₀, hCsub, hCcard⟩ := (Finset.univ \ A.1).exists_subset_card_eq hrem
  refine ⟨⟨C₀, hCcard⟩, (SimpleGraph.kneserGraph_adj_iff_disjoint hk _ _).mpr ?_⟩
  exact Finset.disjoint_left.mpr fun x hxA hxC ↦ (Finset.mem_sdiff.mp (hCsub hxC)).2 hxA

/-- Exact vertex and edge counts for the small Kneser graphs `K_{7,3}`, `K_{9,4}`, `K_{10,4}`,
`K_{11,5}`, `K_{12,5}`, and `K_{13,5}`. -/
theorem table1_vertex_edge_counts :
    Fintype.card {s : Finset (Fin 7) // s.card = 3} = 35 ∧
      (SimpleGraph.kneserGraph (Fin 7) 3).edgeFinset.card = 70 ∧
    Fintype.card {s : Finset (Fin 9) // s.card = 4} = 126 ∧
      (SimpleGraph.kneserGraph (Fin 9) 4).edgeFinset.card = 315 ∧
    Fintype.card {s : Finset (Fin 10) // s.card = 4} = 210 ∧
      (SimpleGraph.kneserGraph (Fin 10) 4).edgeFinset.card = 1575 ∧
    Fintype.card {s : Finset (Fin 11) // s.card = 5} = 462 ∧
      (SimpleGraph.kneserGraph (Fin 11) 5).edgeFinset.card = 1386 ∧
    Fintype.card {s : Finset (Fin 12) // s.card = 5} = 792 ∧
      (SimpleGraph.kneserGraph (Fin 12) 5).edgeFinset.card = 8316 ∧
    Fintype.card {s : Finset (Fin 13) // s.card = 5} = 1287 ∧
      (SimpleGraph.kneserGraph (Fin 13) 5).edgeFinset.card = 36036 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_kneserGraph_fin]; decide
  · rw [card_edgeFinset_kneserGraph_fin (by omega)]; decide
  · rw [card_kneserGraph_fin]; decide
  · rw [card_edgeFinset_kneserGraph_fin (by omega)]; decide
  · rw [card_kneserGraph_fin]; decide
  · rw [card_edgeFinset_kneserGraph_fin (by omega)]; decide
  · rw [card_kneserGraph_fin]; decide
  · rw [card_edgeFinset_kneserGraph_fin (by omega)]; decide
  · rw [card_kneserGraph_fin]; decide
  · rw [card_edgeFinset_kneserGraph_fin (by omega)]; decide
  · rw [card_kneserGraph_fin]; decide
  · rw [card_edgeFinset_kneserGraph_fin (by omega)]; decide

private lemma nat_ceil_rat_div {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ⌈((a : ℚ) / (b : ℚ))⌉₊ = (a + b - 1) / b := by
  have hb0 : (0 : ℚ) < b := by exact_mod_cast hb
  have hpos : 1 ≤ (a + b - 1) / b := Nat.div_pos (by omega) hb
  rw [Nat.ceil_eq_iff (by omega), Nat.cast_sub hpos, Nat.cast_one]
  set q := (a + b - 1) / b
  set r := (a + b - 1) % b
  have hmod : b * q + r = a + b - 1 := Nat.div_add_mod (a + b - 1) b
  have hlt : r < b := Nat.mod_lt (a + b - 1) hb
  have hlt_nat : q * b < a + b := by rw [Nat.mul_comm q b]; omega
  have hle_nat : a ≤ q * b := by rw [Nat.mul_comm q b]; omega
  constructor
  · rw [sub_lt_iff_lt_add, ← mul_lt_mul_iff_left₀ hb0]
    calc ((q : ℕ) : ℚ) * (b : ℚ) < (a : ℚ) + (b : ℚ) := by exact_mod_cast hlt_nat
      _ = ((a : ℚ) / (b : ℚ) + 1) * (b : ℚ) := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hb0.ne']
  · rw [div_le_iff₀ hb0]
    exact_mod_cast hle_nat

private lemma nat_ceil_rat_inv {b : ℕ} (hb : 0 < b) : ⌈((b : ℚ)⁻¹)⌉₊ = 1 := by
  rw [← one_div, ← Nat.cast_one (R := ℚ), nat_ceil_rat_div Nat.one_pos hb, Nat.add_sub_cancel_left]
  exact Nat.div_self hb

private lemma exists_disjoint_with_inter_of_lt {n k s₀ s₁ : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n)
    (A B : {s : Finset (Fin n) // s.card = k})
    (hs₀ : (A.1 ∩ B.1).card = s₀) (hs₁ : s₁ ≤ k - s₀)
    (hs₁_up : k - s₁ ≤ n - (2 * k - s₀)) :
    ∃ C : {s : Finset (Fin n) // s.card = k}, Disjoint A.1 C.1 ∧ (C.1 ∩ B.1).card = s₁ := by
  have hBA_card : (B.1 \ A.1).card = k - s₀ := by
    have := Finset.card_sdiff_add_card_inter B.1 A.1
    rw [B.2, Finset.inter_comm, hs₀] at this; omega
  have hAB_union : (A.1 ∪ B.1).card = 2 * k - s₀ := by
    have := Finset.card_union_add_card_inter A.1 B.1
    rw [A.2, B.2, hs₀] at this; omega
  have hcomp_card : (Finset.univ \ (A.1 ∪ B.1)).card = n - (2 * k - s₀) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hAB_union]
  obtain ⟨U, hUsub, hUcard⟩ := (B.1 \ A.1).exists_subset_card_eq (by omega : s₁ ≤ (B.1 \ A.1).card)
  obtain ⟨R, hRsub, hRcard⟩ :=
    (Finset.univ \ (A.1 ∪ B.1)).exists_subset_card_eq (by omega : k - s₁ ≤ _)
  have hdisj_UR : Disjoint U R := Finset.disjoint_left.mpr fun x hxU hxR ↦
    (Finset.mem_sdiff.mp (hRsub hxR)).2
      (Finset.mem_union_right _ (Finset.mem_sdiff.mp (hUsub hxU)).1)
  let C : {s : Finset (Fin n) // s.card = k} :=
    ⟨U ∪ R, by rw [Finset.card_union_of_disjoint hdisj_UR, hUcard, hRcard]; omega⟩
  have hAC : Disjoint A.1 C.1 := Finset.disjoint_left.mpr fun x hxA hxC ↦ by
    rcases Finset.mem_union.mp hxC with hxU | hxR
    · exact (Finset.mem_sdiff.mp (hUsub hxU)).2 hxA
    · exact (Finset.mem_sdiff.mp (hRsub hxR)).2 (Finset.mem_union_left _ hxA)
  have hCB : C.1 ∩ B.1 = U := by
    ext x
    simp only [C, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hxU | hxR, hxB⟩
      · exact hxU
      · exact ((Finset.mem_sdiff.mp (hRsub hxR)).2 (Finset.mem_union_right _ hxB)).elim
    · intro hxU
      exact ⟨Or.inl hxU, (Finset.mem_sdiff.mp (hUsub hxU)).1⟩
  exact ⟨C, hAC, by rw [hCB, hUcard]⟩

private lemma mmd_kneserGraph_fin_dist_ge_bound {n k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k < n)
    (hmax : ∀ {A B : {s : Finset (Fin n) // s.card = k}},
      A ≠ B → (SimpleGraph.kneserGraph (Fin n) k).dist A B <
        (SimpleGraph.kneserGraph (Fin n) k).diam →
      ∃ C : {s : Finset (Fin n) // s.card = k}, Disjoint A.1 C.1 ∧
        (SimpleGraph.kneserGraph (Fin n) k).dist A B <
          (SimpleGraph.kneserGraph (Fin n) k).dist C B)
    (A B : {s : Finset (Fin n) // s.card = k}) :
    MutuallyMaximallyDistant (SimpleGraph.kneserGraph (Fin n) k) A B ↔
      (SimpleGraph.kneserGraph (Fin n) k).dist A B =
        (SimpleGraph.kneserGraph (Fin n) k).diam := by
  have hne_V : Nonempty {s : Finset (Fin n) // s.card = k} := ⟨A⟩
  have hconn := connected_kneserGraph (V := Fin n) (k := k) hk (by simpa using hn)
  constructor
  · intro hmmd
    by_contra hne
    have hAB_ne : A ≠ B := by
      rintro rfl
      exact absurd hmmd
        (not_mutuallyMaximallyDistant_self (exists_kneser_adj_fin hk (by omega) A))
    have hlt : (SimpleGraph.kneserGraph (Fin n) k).dist A B <
        (SimpleGraph.kneserGraph (Fin n) k).diam :=
      lt_of_le_of_ne
        (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hconn)) hne
    obtain ⟨C, hdisj, hgt⟩ := hmax hAB_ne hlt
    have hAC : (SimpleGraph.kneserGraph (Fin n) k).Adj A C :=
      (SimpleGraph.kneserGraph_adj_iff_disjoint hk A C).mpr hdisj
    have hle := ((mutuallyMaximallyDistant_iff_dist hconn A B).mp hmmd).1 C hAC
    rw [SimpleGraph.dist_comm (u := B) (v := C)] at hle
    omega
  · exact mutuallyMaximallyDistant_of_dist_eq_diam hconn

private lemma strongResolvingGraph_kneser_eq_of_dist_eq_diam {n k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k < n)
    (hiff : ∀ A B : {s : Finset (Fin n) // s.card = k},
      MutuallyMaximallyDistant (SimpleGraph.kneserGraph (Fin n) k) A B ↔
        (SimpleGraph.kneserGraph (Fin n) k).dist A B =
          (SimpleGraph.kneserGraph (Fin n) k).diam) :
    ∀ I : Finset {s : Finset (Fin n) // s.card = k},
      (∀ A ∈ I, ∀ B ∈ I, A ≠ B →
        (SimpleGraph.kneserGraph (Fin n) k).dist A B ≠
          (SimpleGraph.kneserGraph (Fin n) k).diam) →
      strongMetricDim (SimpleGraph.kneserGraph (Fin n) k) ≤ n.choose k - I.card := by
  intro I hI
  have hconn := connected_kneserGraph (V := Fin n) (k := k) hk (by simpa using hn)
  rw [strongMetricDim_eq_card_sub_indepNum hconn, card_kneserGraph_fin]
  have hI_ind :
      (strongResolvingGraph (SimpleGraph.kneserGraph (Fin n) k)).IsIndepSet (I : Set _) := by
    intro A hA B hB hne hadj
    rw [strongResolvingGraph_adj, hiff] at hadj
    exact hI A hA B hB hne hadj.2
  have hle : I.card ≤ (strongResolvingGraph (SimpleGraph.kneserGraph (Fin n) k)).indepNum :=
    hI_ind.card_le_indepNum
  omega

private lemma dist_kneser73 {X Y : {s : Finset (Fin 7) // s.card = 3}} (hXY : X ≠ Y) :
    (SimpleGraph.kneserGraph (Fin 7) 3).dist X Y =
      if (X.1 ∩ Y.1).card = 0 then 1
      else if (X.1 ∩ Y.1).card = 2 then 2 else 3 := by
  rw [dist_kneserGraph_eq_min_ceil (by omega) (by simp) X Y, Fintype.card_fin]
  have hs_le : (X.1 ∩ Y.1).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq X.2
  have hne3 : (X.1 ∩ Y.1).card ≠ 3 := fun h3 ↦ hXY (eq_of_inter_card_eq h3)
  rcases (show (X.1 ∩ Y.1).card = 0 ∨ (X.1 ∩ Y.1).card = 1 ∨
      (X.1 ∩ Y.1).card = 2 by omega) with hs | hs | hs <;>
    simp [hs]

private lemma mmd_kneserGraph_fin_seven_three_iff (A B : {s : Finset (Fin 7) // s.card = 3}) :
    MutuallyMaximallyDistant (SimpleGraph.kneserGraph (Fin 7) 3) A B ↔
      (A.1 ∩ B.1).card = 1 := by
  have hdiam : (SimpleGraph.kneserGraph (Fin 7) 3).diam = 3 := by
    rw [diam_kneserGraph_fin_eq_ceil_add_one (by omega) (by omega)]; norm_num
  have hmmd := mmd_kneserGraph_fin_dist_ge_bound (n := 7) (k := 3) (by omega) (by omega)
    (fun {A B} hne hlt ↦ by
      rw [hdiam] at hlt
      rw [dist_kneser73 hne] at hlt ⊢
      have hs_le : (A.1 ∩ B.1).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
      have hne3 : (A.1 ∩ B.1).card ≠ 3 := fun h3 ↦ hne (eq_of_inter_card_eq h3)
      rcases hs_eq : (A.1 ∩ B.1).card with _ | _ | _ | n
      · obtain ⟨C, hAC, hCB⟩ := exists_disjoint_with_inter_of_lt (n := 7) (k := 3)
          (s₀ := 0) (s₁ := 2) (by omega) (by omega) A B hs_eq (by omega) (by omega)
        exact ⟨C, hAC, by rw [dist_kneser73 (ne_of_inter_card_lt (by omega)), hCB]; simp⟩
      · exfalso; simp [hs_eq] at hlt
      · obtain ⟨C, hAC, hCB⟩ := exists_disjoint_with_inter_of_lt (n := 7) (k := 3)
          (s₀ := 2) (s₁ := 1) (by omega) (by omega) A B hs_eq (by omega) (by omega)
        exact ⟨C, hAC, by rw [dist_kneser73 (ne_of_inter_card_lt (by omega)), hCB]; simp⟩
      · exfalso; omega) A B
  rw [hmmd, hdiam]
  constructor
  · intro hd
    by_contra hne1
    have hAB_ne : A ≠ B := fun h ↦ by
      subst h
      have h0 : (SimpleGraph.kneserGraph (Fin 7) 3).dist A A = 0 := SimpleGraph.dist_self
      omega
    have hs_le : (A.1 ∩ B.1).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
    have hne3 : (A.1 ∩ B.1).card ≠ 3 := fun h3 ↦ hAB_ne (eq_of_inter_card_eq h3)
    rw [dist_kneser73 hAB_ne] at hd
    split_ifs at hd <;> omega
  · intro hs1
    have hAB_ne : A ≠ B := ne_of_inter_card_lt (by omega)
    rw [dist_kneser73 hAB_ne, hs1]
    simp

private lemma indep_kneser73_card_le_five (I : Finset {s : Finset (Fin 7) // s.card = 3})
    (hI : (strongResolvingGraph (SimpleGraph.kneserGraph (Fin 7) 3)).IsIndepSet (I : Set _)) :
    I.card ≤ 5 := by
  have hno1 : ∀ A ∈ I, ∀ B ∈ I, (A.1 ∩ B.1).card ≠ 1 := by
    intro A hA B hB h1
    by_cases heq : A = B
    · subst heq; rw [Finset.inter_self, A.2] at h1; omega
    · exact hI hA hB heq ((strongResolvingGraph_adj _ _ _).mpr
        ⟨heq, (mmd_kneserGraph_fin_seven_three_iff A B).mpr h1⟩)
  by_cases hdisj_ex : ∃ A ∈ I, ∃ B ∈ I, Disjoint A.1 B.1
  · obtain ⟨A, hAI, B, hBI, hdisj⟩ := hdisj_ex
    have hunion_card : (A.1 ∪ B.1).card = 6 := by
      rw [Finset.card_union_of_disjoint hdisj, A.2, B.2]
    have hx_card : (Finset.univ \ (A.1 ∪ B.1)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hunion_card]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hx_card
    have hx_mem : x ∉ A.1 ∧ x ∉ B.1 := by
      have hx' : x ∈ Finset.univ \ (A.1 ∪ B.1) := hx ▸ Finset.mem_singleton_self x
      simpa using hx'
    have hsub_or : ∀ C ∈ I, C.1 ⊆ insert x A.1 ∨ C.1 ⊆ insert x B.1 := by
      intro C hCI
      have hCA : (C.1 ∩ A.1).card ≠ 1 := hno1 C hCI A hAI
      have hCB : (C.1 ∩ B.1).card ≠ 1 := hno1 C hCI B hBI
      have hsum_le : (C.1 ∩ A.1).card + (C.1 ∩ B.1).card ≤ 3 := by
        have hdj : Disjoint (C.1 ∩ A.1) (C.1 ∩ B.1) := Finset.disjoint_left.mpr fun z hz1 hz2 ↦
          Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hz1).2 (Finset.mem_inter.mp hz2).2
        have hsub : (C.1 ∩ A.1) ∪ (C.1 ∩ B.1) ⊆ C.1 :=
          Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdj, C.2] at hle
        exact hle
      have hsum_ge : 3 ≤ (C.1 ∩ A.1).card + (C.1 ∩ B.1).card + 1 := by
        have hunion_sub :
            C.1 ⊆ (C.1 ∩ A.1) ∪ (C.1 ∩ B.1) ∪ (Finset.univ \ (A.1 ∪ B.1)) := by
          intro z hzC
          by_cases hzA : z ∈ A.1
          · exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzC, hzA⟩))
          · by_cases hzB : z ∈ B.1
            · exact Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzC, hzB⟩))
            · exact Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzA, hzB]⟩)
        have hle := Finset.card_le_card hunion_sub
        have hu1 := Finset.card_union_le ((C.1 ∩ A.1) ∪ (C.1 ∩ B.1)) (Finset.univ \ (A.1 ∪ B.1))
        have hu2 := Finset.card_union_le (C.1 ∩ A.1) (C.1 ∩ B.1)
        have hxc : (Finset.univ \ (A.1 ∪ B.1)).card = 1 := hx_card
        rw [C.2] at hle
        omega
      have hcas : (C.1 ∩ A.1).card ≥ 2 ∨ (C.1 ∩ B.1).card ≥ 2 := by omega
      rcases hcas with h2 | h2
      · left
        intro z hzC
        by_contra hnz
        have hzx : z ≠ x := fun h ↦ hnz (h ▸ Finset.mem_insert_self x A.1)
        have hzA : z ∉ A.1 := fun h ↦ hnz (Finset.mem_insert_of_mem h)
        by_cases hzB : z ∈ B.1
        · have hCB_pos : 1 ≤ (C.1 ∩ B.1).card :=
            Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzC, hzB⟩⟩
          omega
        · have hzU : z ∈ Finset.univ \ (A.1 ∪ B.1) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzA, hzB]⟩
          rw [hx, Finset.mem_singleton] at hzU
          exact hzx hzU
      · right
        intro z hzC
        by_contra hnz
        have hzx : z ≠ x := fun h ↦ hnz (h ▸ Finset.mem_insert_self x B.1)
        have hzB : z ∉ B.1 := fun h ↦ hnz (Finset.mem_insert_of_mem h)
        by_cases hzA : z ∈ A.1
        · have hCA_pos : 1 ≤ (C.1 ∩ A.1).card :=
            Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzC, hzA⟩⟩
          omega
        · have hzU : z ∈ Finset.univ \ (A.1 ∪ B.1) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzA, hzB]⟩
          rw [hx, Finset.mem_singleton] at hzU
          exact hzx hzU
    have hnot_both : ¬ ((∃ C₁ ∈ I, C₁ ≠ A ∧ C₁.1 ⊆ insert x A.1) ∧
                        (∃ C₂ ∈ I, C₂ ≠ B ∧ C₂.1 ⊆ insert x B.1)) := by
      rintro ⟨⟨C₁, hC₁I, hC₁ne, hC₁sub⟩, ⟨C₂, hC₂I, hC₂ne, hC₂sub⟩⟩
      have hxC₁ : x ∈ C₁.1 := by
        by_contra hnx
        have hsubA : C₁.1 ⊆ A.1 := fun z hz ↦
          (Finset.mem_insert.mp (hC₁sub hz)).elim (fun h ↦ (hnx (h ▸ hz)).elim) id
        exact hC₁ne (Subtype.ext (Finset.eq_of_subset_of_card_le hsubA (by rw [C₁.2, A.2])))
      have hxC₂ : x ∈ C₂.1 := by
        by_contra hnx
        have hsubB : C₂.1 ⊆ B.1 := fun z hz ↦
          (Finset.mem_insert.mp (hC₂sub hz)).elim (fun h ↦ (hnx (h ▸ hz)).elim) id
        exact hC₂ne (Subtype.ext (Finset.eq_of_subset_of_card_le hsubB (by rw [C₂.2, B.2])))
      have hinter_eq : C₁.1 ∩ C₂.1 = {x} := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hz1, hz2⟩
          rcases Finset.mem_insert.mp (hC₁sub hz1) with rfl | hzA
          · rfl
          · rcases Finset.mem_insert.mp (hC₂sub hz2) with rfl | hzB
            · rfl
            · exact (Finset.disjoint_left.mp hdisj hzA hzB).elim
        · rintro rfl; exact ⟨hxC₁, hxC₂⟩
      have hcard1 : (C₁.1 ∩ C₂.1).card = 1 := by rw [hinter_eq, Finset.card_singleton]
      exact hno1 C₁ hC₁I C₂ hC₂I hcard1
    let IA := I.filter fun C ↦ C.1 ⊆ insert x A.1
    let IB := I.filter fun C ↦ C.1 ⊆ insert x B.1
    have hI_sub : I ⊆ IA ∪ IB := fun C hCI ↦ by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hsub_or C hCI with h | h
      · exact Or.inl ⟨hCI, h⟩
      · exact Or.inr ⟨hCI, h⟩
    have hIA_le : IA.card ≤ 4 := by
      have hinj : ∀ C ∈ IA, C.1 ∈ (insert x A.1).powersetCard 3 := fun C hC ↦
        Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hC).2, C.2⟩
      calc IA.card = (IA.image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ((insert x A.1).powersetCard 3).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr hinj)
        _ = (insert x A.1).card.choose 3 := Finset.card_powersetCard _ _
        _ = 4 := by rw [Finset.card_insert_of_notMem hx_mem.1, A.2]; decide
    have hIB_le : IB.card ≤ 4 := by
      have hinj : ∀ C ∈ IB, C.1 ∈ (insert x B.1).powersetCard 3 := fun C hC ↦
        Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hC).2, C.2⟩
      calc IB.card = (IB.image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ((insert x B.1).powersetCard 3).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr hinj)
        _ = (insert x B.1).card.choose 3 := Finset.card_powersetCard _ _
        _ = 4 := by rw [Finset.card_insert_of_notMem hx_mem.2, B.2]; decide
    by_cases hA_only : ∃ C₁ ∈ I, C₁ ≠ A ∧ C₁.1 ⊆ insert x A.1
    · have hIB_sub : IB ⊆ {B} := fun C hC ↦ by
        rw [Finset.mem_singleton]
        by_contra hne
        exact hnot_both
          ⟨hA_only, ⟨C, (Finset.mem_filter.mp hC).1, hne, (Finset.mem_filter.mp hC).2⟩⟩
      calc I.card ≤ (IA ∪ IB).card := Finset.card_le_card hI_sub
        _ ≤ IA.card + IB.card := Finset.card_union_le _ _
        _ ≤ 4 + 1 :=
            Nat.add_le_add hIA_le ((Finset.card_le_card hIB_sub).trans_eq (Finset.card_singleton B))
    · have hIA_sub : IA ⊆ {A} := fun C hC ↦ by
        rw [Finset.mem_singleton]
        by_contra hne
        exact hA_only ⟨C, (Finset.mem_filter.mp hC).1, hne, (Finset.mem_filter.mp hC).2⟩
      calc I.card ≤ (IA ∪ IB).card := Finset.card_le_card hI_sub
        _ ≤ IA.card + IB.card := Finset.card_union_le _ _
        _ ≤ 1 + 4 :=
            Nat.add_le_add ((Finset.card_le_card hIA_sub).trans_eq (Finset.card_singleton A)) hIB_le
  · push Not at hdisj_ex
    have hall2 : ∀ A ∈ I, ∀ B ∈ I, A ≠ B → (A.1 ∩ B.1).card = 2 := by
      intro A hA B hB hne
      have h0 : (A.1 ∩ B.1).card ≠ 0 := fun h ↦
        hdisj_ex A hA B hB (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h))
      have h1 : (A.1 ∩ B.1).card ≠ 1 := hno1 A hA B hB
      have hle : (A.1 ∩ B.1).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
      have hne3 : (A.1 ∩ B.1).card ≠ 3 := fun h3 ↦ hne (eq_of_inter_card_eq h3)
      omega
    by_cases hle1 : I.card ≤ 1
    · omega
    · obtain ⟨A, hAI, B, hBI, hAB⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
      have h2 := hall2 A hAI B hBI hAB
      let P : Finset (Fin 7) := A.1 ∩ B.1
      have hP_card : P.card = 2 := h2
      by_cases hsubP : ∀ C ∈ I, P ⊆ C.1
      · have hinj : Function.Injective (fun C : I ↦ (C.1.1 \ P)) := by
          intro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ heq
          dsimp only at heq
          apply Subtype.ext; apply Subtype.ext
          rw [← Finset.sdiff_union_of_subset (hsubP C₁ h₁),
            ← Finset.sdiff_union_of_subset (hsubP C₂ h₂), heq]
        have himg : ∀ C ∈ I, C.1 \ P ∈ (Finset.univ \ P).powersetCard 1 := fun C hC ↦
          Finset.mem_powersetCard.mpr ⟨fun z hz ↦ by
            rw [Finset.mem_sdiff] at hz ⊢; exact ⟨Finset.mem_univ z, hz.2⟩,
            by rw [Finset.card_sdiff_of_subset (hsubP C hC), C.2, hP_card]⟩
        have hle_univ : I.card ≤ ((Finset.univ \ P).powersetCard 1).card := by
          have h1 : I.card = (I.attach.image fun C : I ↦ C.1.1 \ P).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
          rw [h1]
          exact Finset.card_le_card (Finset.image_subset_iff.mpr fun C _ ↦ himg C.1 C.2)
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, hP_card] at hle_univ
        norm_num at hle_univ; omega
      · push Not at hsubP
        obtain ⟨C, hCI, hnotP⟩ := hsubP
        have hCA : (C.1 ∩ A.1).card = 2 :=
          hall2 C hCI A hAI (fun h ↦ hnotP (h ▸ Finset.inter_subset_left))
        have hCB : (C.1 ∩ B.1).card = 2 :=
          hall2 C hCI B hBI (fun h ↦ hnotP (h ▸ Finset.inter_subset_right))
        let U : Finset (Fin 7) := A.1 ∪ B.1
        have hU_card : U.card = 4 := by
          have hcu := Finset.card_union_add_card_inter A.1 B.1
          change U.card + (A.1 ∩ B.1).card = A.1.card + B.1.card at hcu
          rw [A.2, B.2, h2] at hcu; omega
        have hCU : C.1 ⊆ U := by
          have h1 : P ∩ C.1 ⊂ P := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.inter_subset_left, fun h ↦ hnotP (h ▸ Finset.inter_subset_right)⟩
          have hPC_le : (P ∩ C.1).card ≤ 1 := by
            have := Finset.card_lt_card h1; omega
          have hinter_sub : (C.1 ∩ A.1) ∪ (C.1 ∩ B.1) ⊆ C.1 :=
            Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
          have hinter_eq : (C.1 ∩ A.1) ∩ (C.1 ∩ B.1) = P ∩ C.1 := by
            ext z; simp [P, Finset.mem_inter]; tauto
          have hcu_card : ((C.1 ∩ A.1) ∪ (C.1 ∩ B.1)).card ≥ 3 := by
            have := Finset.card_union_add_card_inter (C.1 ∩ A.1) (C.1 ∩ B.1)
            rw [hCA, hCB, hinter_eq] at this; omega
          have hC_eq : (C.1 ∩ A.1) ∪ (C.1 ∩ B.1) = C.1 :=
            Finset.eq_of_subset_of_card_le hinter_sub (by rw [C.2]; omega)
          rw [← hC_eq]
          exact Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
            (Finset.inter_subset_right.trans Finset.subset_union_right)
        have hall_U : ∀ D ∈ I, D.1 ⊆ U := by
          intro D hDI
          by_cases hDA : D = A
          · exact hDA ▸ Finset.subset_union_left
          · by_cases hDB : D = B
            · exact hDB ▸ Finset.subset_union_right
            · by_cases hDC : D = C
              · exact hDC ▸ hCU
              · by_contra hnotU
                obtain ⟨d, hdD, hdU⟩ := Finset.not_subset.mp hnotU
                have hDA2 := hall2 D hDI A hAI hDA
                have hDB2 := hall2 D hDI B hBI hDB
                have hDC2 := hall2 D hDI C hCI hDC
                have hdA : d ∉ A.1 := fun h ↦ hdU (Finset.mem_union_left _ h)
                have hdB : d ∉ B.1 := fun h ↦ hdU (Finset.mem_union_right _ h)
                have hdC : d ∉ C.1 := fun h ↦ hdU (hCU h)
                have hD_er : (D.1.erase d).card = 2 := by rw [Finset.card_erase_of_mem hdD, D.2]
                have hDA_eq : D.1 ∩ A.1 = D.1.erase d := Finset.eq_of_subset_of_card_le
                  (fun z hz ↦ Finset.mem_erase.mpr
                    ⟨fun hzd ↦ hdA (hzd ▸ (Finset.mem_inter.mp hz).2),
                      (Finset.mem_inter.mp hz).1⟩) (by rw [hDA2, hD_er])
                have hDB_eq : D.1 ∩ B.1 = D.1.erase d := Finset.eq_of_subset_of_card_le
                  (fun z hz ↦ Finset.mem_erase.mpr
                    ⟨fun hzd ↦ hdB (hzd ▸ (Finset.mem_inter.mp hz).2),
                      (Finset.mem_inter.mp hz).1⟩) (by rw [hDB2, hD_er])
                have hDC_eq : D.1 ∩ C.1 = D.1.erase d := Finset.eq_of_subset_of_card_le
                  (fun z hz ↦ Finset.mem_erase.mpr
                    ⟨fun hzd ↦ hdC (hzd ▸ (Finset.mem_inter.mp hz).2),
                      (Finset.mem_inter.mp hz).1⟩) (by rw [hDC2, hD_er])
                have hsub_P : D.1.erase d ⊆ P := fun z hz ↦ by
                  have h1 : z ∈ D.1 ∩ A.1 := hDA_eq ▸ hz
                  have h2' : z ∈ D.1 ∩ B.1 := hDB_eq ▸ hz
                  exact Finset.mem_inter.mpr
                    ⟨(Finset.mem_inter.mp h1).2, (Finset.mem_inter.mp h2').2⟩
                have heq_P : D.1.erase d = P :=
                  Finset.eq_of_subset_of_card_le hsub_P (by rw [hD_er, hP_card])
                have hP_sub_C : P ⊆ C.1 := fun z hz ↦ by
                  have : z ∈ D.1 ∩ C.1 := hDC_eq ▸ heq_P ▸ hz
                  exact (Finset.mem_inter.mp this).2
                exact hnotP hP_sub_C
        have hinj : ∀ D ∈ I, D.1 ∈ U.powersetCard 3 := fun D hD ↦
          Finset.mem_powersetCard.mpr ⟨hall_U D hD, D.2⟩
        have h4 : I.card ≤ 4 := by
          calc I.card = (I.image Subtype.val).card :=
                (Finset.card_image_of_injective _ Subtype.val_injective).symm
            _ ≤ (U.powersetCard 3).card :=
                Finset.card_le_card (Finset.image_subset_iff.mpr hinj)
            _ = U.card.choose 3 := Finset.card_powersetCard _ _
            _ = 4 := by rw [hU_card]; decide
        omega

/-- Exact strong metric dimension of the Kneser graph on `3`-subsets of `Fin 7`:
`strongMetricDim (K_{7,3}) = 30`. -/
theorem strongMetricDim_kneserGraph_fin_seven_three :
    strongMetricDim (SimpleGraph.kneserGraph (Fin 7) 3) = 30 := by
  have hconn := connected_kneserGraph (V := Fin 7) (k := 3) (by omega) (by simp)
  rw [strongMetricDim_eq_card_sub_indepNum hconn, card_kneserGraph_fin]
  have hind_eq : (strongResolvingGraph (SimpleGraph.kneserGraph (Fin 7) 3)).indepNum = 5 := by
    apply le_antisymm
    · obtain ⟨I, hI_ind⟩ :=
        (strongResolvingGraph (SimpleGraph.kneserGraph (Fin 7) 3)).exists_isNIndepSet_indepNum
      exact hI_ind.card_eq ▸ indep_kneser73_card_le_five I hI_ind.isIndepSet
    · let S4 : Finset (Fin 7) := {0, 1, 2, 3}
      let p1 : Finset {s : Finset (Fin 7) // s.card = 3} :=
        (S4.powersetCard 3).attach.map
          ⟨fun x ↦ ⟨x.1, (Finset.mem_powersetCard.mp x.2).2⟩,
           fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Subtype.mk.injEq] at h; subst h; rfl⟩
      let B₀ : {s : Finset (Fin 7) // s.card = 3} := ⟨{4, 5, 6}, by decide⟩
      let I : Finset {s : Finset (Fin 7) // s.card = 3} := insert B₀ p1
      have hB₀_not : B₀ ∉ p1 := by
        intro h
        simp only [p1, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at h
        obtain ⟨s, hs, hEq⟩ := h
        have h4 : (4 : Fin 7) ∈ s := by
          have : (4 : Fin 7) ∈ B₀.1 := by simp [B₀]
          have hEq' : s = B₀.1 := congrArg Subtype.val hEq
          rw [hEq']; exact this
        have hs4 := (Finset.mem_powersetCard.mp hs).1 h4
        simp [S4] at hs4
      have hp1_card : p1.card = 4 := by
        simp [p1, Finset.card_powersetCard, S4]
      have hI_card : I.card = 5 := by
        rw [Finset.card_insert_of_notMem hB₀_not, hp1_card]
      have hI_ind :
          (strongResolvingGraph (SimpleGraph.kneserGraph (Fin 7) 3)).IsIndepSet (I : Set _) := by
        intro A hA B hB hne hadj
        rw [strongResolvingGraph_adj, mmd_kneserGraph_fin_seven_three_iff] at hadj
        have hinter1 := hadj.2
        have hmem_S4_or : ∀ X ∈ I, X.1 ⊆ S4 ∨ X = B₀ := fun X hX ↦ by
          rcases Finset.mem_insert.mp hX with rfl | hXp
          · exact Or.inr rfl
          · simp only [p1, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hXp
            obtain ⟨s, hs, rfl⟩ := hXp
            exact Or.inl (Finset.mem_powersetCard.mp hs).1
        rcases hmem_S4_or A hA with hA4 | rfl <;> rcases hmem_S4_or B hB with hB4 | rfl
        · have hu : (A.1 ∪ B.1).card ≤ 4 :=
            (Finset.card_le_card (Finset.union_subset hA4 hB4)).trans (by decide : S4.card ≤ 4)
          have := Finset.card_union_add_card_inter A.1 B.1
          rw [A.2, B.2, hinter1] at this; omega
        · have hdisj : Disjoint A.1 B₀.1 := Finset.disjoint_left.mpr fun z hzA hzB ↦ by
            have hzS4 := hA4 hzA
            simp only [S4, B₀, Finset.mem_insert, Finset.mem_singleton] at hzS4 hzB
            rcases hzS4 with rfl | rfl | rfl | rfl <;> simp at hzB
          rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hinter1
          omega
        · have hdisj : Disjoint B₀.1 B.1 := Finset.disjoint_left.mpr fun z hzA hzB ↦ by
            have hzS4 := hB4 hzB
            simp only [S4, B₀, Finset.mem_insert, Finset.mem_singleton] at hzS4 hzA
            rcases hzS4 with rfl | rfl | rfl | rfl <;> simp at hzA
          rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hinter1
          omega
        · exact hne rfl
      exact hI_card ▸ hI_ind.card_le_indepNum
  rw [hind_eq]
  decide

private lemma dist_kneser94 {X Y : {s : Finset (Fin 9) // s.card = 4}} (hXY : X ≠ Y) :
    (SimpleGraph.kneserGraph (Fin 9) 4).dist X Y =
      if (X.1 ∩ Y.1).card = 0 then 1
      else if (X.1 ∩ Y.1).card = 1 then 3
      else if (X.1 ∩ Y.1).card = 2 then 4 else 2 := by
  rw [dist_kneserGraph_eq_min_ceil (by omega) (by simp) X Y, Fintype.card_fin]
  have hs_le : (X.1 ∩ Y.1).card ≤ 4 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq X.2
  have hne4 : (X.1 ∩ Y.1).card ≠ 4 := fun h4 ↦ hXY (eq_of_inter_card_eq h4)
  rcases (show (X.1 ∩ Y.1).card = 0 ∨ (X.1 ∩ Y.1).card = 1 ∨
      (X.1 ∩ Y.1).card = 2 ∨ (X.1 ∩ Y.1).card = 3 by omega) with h | h | h | h <;>
    simp [h]

/-- Constructive upper bound `strongMetricDim (K_{9,4}) ≤ 115` via an 11-element independent set
in `strongResolvingGraph (K_{9,4})`. -/
theorem strongMetricDim_kneserGraph_fin_nine_four_le :
    strongMetricDim (SimpleGraph.kneserGraph (Fin 9) 4) ≤ 115 := by
  have hmmd : ∀ A B : {s : Finset (Fin 9) // s.card = 4},
      MutuallyMaximallyDistant (SimpleGraph.kneserGraph (Fin 9) 4) A B ↔
        (SimpleGraph.kneserGraph (Fin 9) 4).dist A B =
          (SimpleGraph.kneserGraph (Fin 9) 4).diam := by
    refine mmd_kneserGraph_fin_dist_ge_bound (by omega) (by omega) (fun {A B} hne hlt ↦ ?_)
    have hdiam : (SimpleGraph.kneserGraph (Fin 9) 4).diam = 4 := by
      rw [diam_kneserGraph_fin_eq_ceil_add_one (by omega) (by omega)]; norm_num
    rw [hdiam] at hlt
    rw [dist_kneser94 hne] at hlt ⊢
    have hs_le : (A.1 ∩ B.1).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
    have hne4 : (A.1 ∩ B.1).card ≠ 4 := fun h4 ↦ hne (eq_of_inter_card_eq h4)
    rcases hs_eq : (A.1 ∩ B.1).card with _ | _ | _ | _ | _
    · obtain ⟨C, hAC, hCB⟩ := exists_disjoint_with_inter_of_lt (n := 9) (k := 4)
        (s₀ := 0) (s₁ := 3) (by omega) (by omega) A B hs_eq (by omega) (by omega)
      refine ⟨C, hAC, ?_⟩
      rw [dist_kneser94 (ne_of_inter_card_lt (by omega)), hCB]
      simp
    · obtain ⟨C, hAC, hCB⟩ := exists_disjoint_with_inter_of_lt (n := 9) (k := 4)
        (s₀ := 1) (s₁ := 2) (by omega) (by omega) A B hs_eq (by omega) (by omega)
      refine ⟨C, hAC, ?_⟩
      rw [dist_kneser94 (ne_of_inter_card_lt (by omega)), hCB]
      simp
    · exfalso; simp [hs_eq] at hlt
    · obtain ⟨C, hAC, hCB⟩ := exists_disjoint_with_inter_of_lt (n := 9) (k := 4)
        (s₀ := 3) (s₁ := 1) (by omega) (by omega) A B hs_eq (by omega) (by omega)
      refine ⟨C, hAC, ?_⟩
      rw [dist_kneser94 (ne_of_inter_card_lt (by omega)), hCB]
      simp
    · exfalso; omega
  let S3 : Finset (Fin 9) := {0, 1, 2}
  let T5 : Finset (Fin 9) := {3, 4, 5, 6, 7}
  let p1 : Finset {s : Finset (Fin 9) // s.card = 4} :=
    ((Finset.univ \ S3).powersetCard 1).attach.map
      ⟨fun x ↦ ⟨S3 ∪ x.1, by
        have hx := Finset.mem_powersetCard.mp x.2
        have hdisj : Disjoint S3 x.1 := Finset.disjoint_left.mpr fun z hzS hzX ↦
          (Finset.mem_sdiff.mp (hx.1 hzX)).2 hzS
        rw [Finset.card_union_of_disjoint hdisj, hx.2]; decide⟩,
       fun x y h ↦ Subtype.ext (by
        have hx := Finset.mem_powersetCard.mp x.2
        have hy := Finset.mem_powersetCard.mp y.2
        have hdx : Disjoint S3 x.1 := Finset.disjoint_left.mpr fun z hzS hzX ↦
          (Finset.mem_sdiff.mp (hx.1 hzX)).2 hzS
        have hdy : Disjoint S3 y.1 := Finset.disjoint_left.mpr fun z hzS hzY ↦
          (Finset.mem_sdiff.mp (hy.1 hzY)).2 hzS
        have := congrArg (· \ S3) (congrArg Subtype.val h)
        simpa [Finset.union_sdiff_cancel_left hdx, Finset.union_sdiff_cancel_left hdy] using this)⟩
  let p2 : Finset {s : Finset (Fin 9) // s.card = 4} :=
    (T5.powersetCard 4).attach.map
      ⟨fun x ↦ ⟨x.1, (Finset.mem_powersetCard.mp x.2).2⟩,
       fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Subtype.mk.injEq] at h; subst h; rfl⟩
  have hp12_disj : Disjoint p1 p2 := Finset.disjoint_left.mpr fun X hX1 hX2 ↦ by
    simp only [p1, p2, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hX1 hX2
    obtain ⟨x, _, rfl⟩ := hX1
    obtain ⟨y, hy, hEq⟩ := hX2
    have h0 : (0 : Fin 9) ∈ S3 ∪ x := Finset.mem_union_left _ (by simp [S3])
    have hEq' : y = S3 ∪ x := congrArg Subtype.val hEq
    rw [← hEq'] at h0
    have := (Finset.mem_powersetCard.mp hy).1 h0
    simp [T5] at this
  have hI_card : (p1 ∪ p2).card = 11 := by
    rw [Finset.card_union_of_disjoint hp12_disj]
    have hc1 : p1.card = 6 := by
      rw [Finset.card_map, Finset.card_attach, Finset.card_powersetCard]; decide
    have hc2 : p2.card = 5 := by simp [p2, Finset.card_powersetCard, T5]
    omega
  have hdiam : (SimpleGraph.kneserGraph (Fin 9) 4).diam = 4 := by
    rw [diam_kneserGraph_fin_eq_ceil_add_one (by omega) (by omega)]; norm_num
  have hle := strongResolvingGraph_kneser_eq_of_dist_eq_diam (n := 9) (k := 4)
    (by omega) (by omega) hmmd (p1 ∪ p2) (fun A hA B hB hne ↦ by
      rw [hdiam, dist_kneser94 hne]
      have hne2 : (A.1 ∩ B.1).card ≠ 2 := by
        intro h2
        rcases Finset.mem_union.mp hA with hA1 | hA2 <;>
            rcases Finset.mem_union.mp hB with hB1 | hB2
        · simp only [p1, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hA1 hB1
          obtain ⟨x, _, rfl⟩ := hA1; obtain ⟨y, _, rfl⟩ := hB1
          have hsub : S3 ⊆ (S3 ∪ x) ∩ (S3 ∪ y) := Finset.subset_inter Finset.subset_union_left
            Finset.subset_union_left
          have hcard : 3 ≤ ((S3 ∪ x) ∩ (S3 ∪ y)).card :=
            (by decide : 3 ≤ S3.card).trans (Finset.card_le_card hsub)
          change ((S3 ∪ x) ∩ (S3 ∪ y)).card = 2 at h2
          omega
        · simp only [p1, p2, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hA1 hB2
          obtain ⟨x, hx, rfl⟩ := hA1; obtain ⟨y, hy, rfl⟩ := hB2
          have hdisjST : Disjoint S3 T5 := by decide
          have hinter_sub : (S3 ∪ x) ∩ y ⊆ x := fun z hz ↦ by
            rcases Finset.mem_union.mp (Finset.mem_inter.mp hz).1 with hzS | hzX
            · exact (Finset.disjoint_left.mp hdisjST hzS ((Finset.mem_powersetCard.mp hy).1
                (Finset.mem_inter.mp hz).2)).elim
            · exact hzX
          have hle1 := (Finset.card_le_card hinter_sub).trans_eq (Finset.mem_powersetCard.mp hx).2
          change ((S3 ∪ x) ∩ y).card = 2 at h2
          omega
        · simp only [p1, p2, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hA2 hB1
          obtain ⟨y, hy, rfl⟩ := hA2; obtain ⟨x, hx, rfl⟩ := hB1
          have hdisjST : Disjoint S3 T5 := by decide
          have hinter_sub : y ∩ (S3 ∪ x) ⊆ x := fun z hz ↦ by
            rcases Finset.mem_union.mp (Finset.mem_inter.mp hz).2 with hzS | hzX
            · exact (Finset.disjoint_left.mp hdisjST hzS ((Finset.mem_powersetCard.mp hy).1
                (Finset.mem_inter.mp hz).1)).elim
            · exact hzX
          have hle1 := (Finset.card_le_card hinter_sub).trans_eq (Finset.mem_powersetCard.mp hx).2
          change (y ∩ (S3 ∪ x)).card = 2 at h2
          omega
        · simp only [p2, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hA2 hB2
          obtain ⟨x, hx, rfl⟩ := hA2; obtain ⟨y, hy, rfl⟩ := hB2
          have hu : (x ∪ y).card ≤ 5 :=
            (Finset.card_le_card (Finset.union_subset (Finset.mem_powersetCard.mp hx).1
              (Finset.mem_powersetCard.mp hy).1)).trans (by decide : T5.card ≤ 5)
          have hcard := Finset.card_union_add_card_inter x y
          change (x ∩ y).card = 2 at h2
          rw [(Finset.mem_powersetCard.mp hx).2, (Finset.mem_powersetCard.mp hy).2, h2] at hcard
          omega
      split_ifs <;> omega)
  rw [hI_card] at hle
  simpa using hle.trans (by decide : Nat.choose 9 4 - 11 ≤ 115)

private theorem strongMetricDim_kneserGraph_fin_le_of_contain_pair {n k t : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k < n) (ht : t ≤ k)
    (hmmd : ∀ A B : {s : Finset (Fin n) // s.card = k},
      MutuallyMaximallyDistant (SimpleGraph.kneserGraph (Fin n) k) A B →
        (A.1 ∩ B.1).card < t) :
    strongMetricDim (SimpleGraph.kneserGraph (Fin n) k) ≤ n.choose k - (n - t).choose (k - t) := by
  have hconn := connected_kneserGraph (V := Fin n) (k := k) hk (by simpa using hn)
  rw [strongMetricDim_eq_card_sub_indepNum hconn, card_kneserGraph_fin]
  have htn : t ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨T₀, -, hT₀⟩ := (Finset.univ : Finset (Fin n)).exists_subset_card_eq htn
  let I : Finset {s : Finset (Fin n) // s.card = k} :=
    ((Finset.univ \ T₀).powersetCard (k - t)).attach.map
      ⟨fun x ↦ ⟨T₀ ∪ x.1, by
        have hx := Finset.mem_powersetCard.mp x.2
        have hdisj : Disjoint T₀ x.1 := Finset.disjoint_left.mpr fun z hzT hzX ↦
          (Finset.mem_sdiff.mp (hx.1 hzX)).2 hzT
        rw [Finset.card_union_of_disjoint hdisj, hT₀, hx.2]; omega⟩,
       fun x y h ↦ Subtype.ext (by
        have hx := Finset.mem_powersetCard.mp x.2
        have hy := Finset.mem_powersetCard.mp y.2
        have hdx : Disjoint T₀ x.1 := Finset.disjoint_left.mpr fun z hzT hzX ↦
          (Finset.mem_sdiff.mp (hx.1 hzX)).2 hzT
        have hdy : Disjoint T₀ y.1 := Finset.disjoint_left.mpr fun z hzT hzY ↦
          (Finset.mem_sdiff.mp (hy.1 hzY)).2 hzT
        have := congrArg (· \ T₀) (congrArg Subtype.val h)
        simpa [Finset.union_sdiff_cancel_left hdx, Finset.union_sdiff_cancel_left hdy] using this)⟩
  have hI_card : I.card = (n - t).choose (k - t) := by
    rw [Finset.card_map, Finset.card_attach, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hT₀]
  have hI_ind :
      (strongResolvingGraph (SimpleGraph.kneserGraph (Fin n) k)).IsIndepSet (I : Set _) := by
    intro A hA B hB hne hadj
    rw [strongResolvingGraph_adj] at hadj
    have hlt := hmmd A B hadj.2
    simp only [I, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
      Subtype.exists] at hA hB
    obtain ⟨x, _, rfl⟩ := hA; obtain ⟨y, _, rfl⟩ := hB
    have hsub : T₀ ⊆ (T₀ ∪ x) ∩ (T₀ ∪ y) := Finset.subset_inter Finset.subset_union_left
      Finset.subset_union_left
    have hge : t ≤ ((T₀ ∪ x) ∩ (T₀ ∪ y)).card := hT₀ ▸ Finset.card_le_card hsub
    change ((T₀ ∪ x) ∩ (T₀ ∪ y)).card < t at hlt
    omega
  have hle := hI_ind.card_le_indepNum
  rw [hI_card] at hle
  omega

private lemma dist_kneser104 {X Y : {s : Finset (Fin 10) // s.card = 4}} (hXY : X ≠ Y) :
    (SimpleGraph.kneserGraph (Fin 10) 4).dist X Y =
      if (X.1 ∩ Y.1).card = 0 then 1
      else if (X.1 ∩ Y.1).card = 1 then 3 else 2 := by
  rw [dist_kneserGraph_eq_min_ceil (by omega) (by simp) X Y, Fintype.card_fin]
  have hs_le : (X.1 ∩ Y.1).card ≤ 4 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq X.2
  have hne4 : (X.1 ∩ Y.1).card ≠ 4 := fun h4 ↦ hXY (eq_of_inter_card_eq h4)
  rcases (show (X.1 ∩ Y.1).card = 0 ∨ (X.1 ∩ Y.1).card = 1 ∨
      (X.1 ∩ Y.1).card = 2 ∨ (X.1 ∩ Y.1).card = 3 by omega) with h | h | h | h
  · rw [h]
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.reduceMul, Nat.cast_zero, zero_div,
      Nat.ceil_zero, mul_zero, zero_add, ↓reduceIte]
    rw [nat_ceil_rat_div (by omega) (by omega)]
    decide
  · rw [h]
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.cast_one, ↓reduceIte, Nat.one_ne_zero]
    rw [show (1 : ℚ) / ((2 : ℕ) : ℚ) = ((2 : ℕ) : ℚ)⁻¹ by norm_num,
      nat_ceil_rat_div (by omega) (by omega), nat_ceil_rat_inv (by omega)]
    decide
  · rw [h]
    simp only [Nat.reduceSub, Nat.reduceMul, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    rw [show ((2 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = 1 by norm_num, Nat.ceil_one]
    decide
  · rw [h]
    simp only [Nat.reduceSub, Nat.reduceMul, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    rw [show ((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = ((2 : ℕ) : ℚ)⁻¹ by norm_num,
      nat_ceil_rat_div (by omega) (by omega), nat_ceil_rat_inv (by omega)]
    decide

private lemma inter_card_cases_five {n : ℕ} {X Y : {s : Finset (Fin n) // s.card = 5}}
    (hXY : X ≠ Y) :
    (X.1 ∩ Y.1).card = 0 ∨ (X.1 ∩ Y.1).card = 1 ∨ (X.1 ∩ Y.1).card = 2 ∨
      (X.1 ∩ Y.1).card = 3 ∨ (X.1 ∩ Y.1).card = 4 := by
  have hs_le : (X.1 ∩ Y.1).card ≤ 5 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq X.2
  have hne5 : (X.1 ∩ Y.1).card ≠ 5 := fun h5 ↦ hXY (eq_of_inter_card_eq h5)
  omega

private lemma dist_kneser125 {X Y : {s : Finset (Fin 12) // s.card = 5}} (hXY : X ≠ Y) :
    (SimpleGraph.kneserGraph (Fin 12) 5).dist X Y =
      if (X.1 ∩ Y.1).card = 0 then 1
      else if (X.1 ∩ Y.1).card = 1 ∨ (X.1 ∩ Y.1).card = 2 then 3 else 2 := by
  rw [dist_kneserGraph_eq_min_ceil (by omega) (by simp) X Y, Fintype.card_fin]
  rcases inter_card_cases_five hXY with h | h | h | h | h
  · rw [h]
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.reduceMul, Nat.cast_zero, zero_div,
      Nat.ceil_zero, mul_zero, zero_add, ↓reduceIte]
    rw [nat_ceil_rat_div (by omega) (by omega)]
    decide
  · rw [h]
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.cast_one, ↓reduceIte, Nat.one_ne_zero, true_or]
    rw [show (1 : ℚ) / ((2 : ℕ) : ℚ) = ((2 : ℕ) : ℚ)⁻¹ by norm_num,
      nat_ceil_rat_div (by omega) (by omega), nat_ceil_rat_inv (by omega)]
    decide
  · rw [h]
    simp only [Nat.reduceSub, Nat.reduceMul, ↓reduceIte,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_true]
    rw [nat_ceil_rat_div (by omega) (by omega), nat_ceil_rat_div (by omega) (by omega)]
    decide
  · rw [h]
    simp only [Nat.reduceSub, Nat.reduceMul, ↓reduceIte,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    rw [nat_ceil_rat_div (by omega) (by omega), nat_ceil_rat_div (by omega) (by omega)]
    decide
  · rw [h]
    simp only [Nat.reduceSub, Nat.reduceMul, ↓reduceIte,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    rw [show ((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = ((2 : ℕ) : ℚ)⁻¹ by norm_num,
      nat_ceil_rat_div (by omega) (by omega), nat_ceil_rat_inv (by omega)]
    decide

private lemma dist_kneser135 {X Y : {s : Finset (Fin 13) // s.card = 5}} (hXY : X ≠ Y) :
    (SimpleGraph.kneserGraph (Fin 13) 5).dist X Y =
      if (X.1 ∩ Y.1).card = 0 then 1
      else if (X.1 ∩ Y.1).card = 1 then 3 else 2 := by
  rw [dist_kneserGraph_eq_min_ceil (by omega) (by simp) X Y, Fintype.card_fin]
  rcases inter_card_cases_five hXY with h | h | h | h | h
  · rw [h]
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.reduceMul, Nat.cast_zero, zero_div,
      Nat.ceil_zero, mul_zero, zero_add, ↓reduceIte]
    rw [nat_ceil_rat_div (by omega) (by omega)]
    decide
  · rw [h]
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.cast_one, ↓reduceIte, Nat.one_ne_zero]
    rw [show (1 : ℚ) / ((3 : ℕ) : ℚ) = ((3 : ℕ) : ℚ)⁻¹ by norm_num,
      nat_ceil_rat_div (by omega) (by omega), nat_ceil_rat_inv (by omega)]
    decide
  · rw [h]
    simp only [Nat.reduceSub, Nat.reduceMul, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    rw [nat_ceil_rat_div (by omega) (by omega), nat_ceil_rat_div (by omega) (by omega)]
    decide
  · rw [h]
    simp only [Nat.reduceSub, Nat.reduceMul, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    rw [nat_ceil_rat_div (by omega) (by omega), nat_ceil_rat_div (by omega) (by omega)]
    decide
  · rw [h]
    simp only [Nat.reduceSub, Nat.reduceMul, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    rw [show ((1 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) = ((3 : ℕ) : ℚ)⁻¹ by norm_num,
      nat_ceil_rat_div (by omega) (by omega), nat_ceil_rat_inv (by omega)]
    decide

/-- Constructive upper bounds `strongMetricDim (K_{10,4}) ≤ 182`,
`strongMetricDim (K_{12,5}) ≤ 756`, and `strongMetricDim (K_{13,5}) ≤ 1122` via `t`-containing
independent sets in the corresponding strong resolving graphs. -/
theorem table1_upper_bounds :
    strongMetricDim (SimpleGraph.kneserGraph (Fin 10) 4) ≤ 182 ∧
    strongMetricDim (SimpleGraph.kneserGraph (Fin 12) 5) ≤ 756 ∧
    strongMetricDim (SimpleGraph.kneserGraph (Fin 13) 5) ≤ 1122 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : strongMetricDim (SimpleGraph.kneserGraph (Fin 10) 4) ≤
        Nat.choose 10 4 - Nat.choose (10 - 2) (4 - 2) := by
      refine strongMetricDim_kneserGraph_fin_le_of_contain_pair (by omega) (by omega) (by omega)
        (fun A B hmmd ↦ ?_)
      have hne_V : Nonempty {s : Finset (Fin 10) // s.card = 4} := ⟨A⟩
      have hconn := connected_kneserGraph (V := Fin 10) (k := 4) (by omega) (by simp)
      rw [mutuallyMaximallyDistant_iff_dist hconn] at hmmd
      by_contra hge
      push Not at hge
      have hAB_ne : A ≠ B := by
        rintro rfl
        exact absurd ((mutuallyMaximallyDistant_iff_dist hconn A A).mpr hmmd)
          (not_mutuallyMaximallyDistant_self (exists_kneser_adj_fin (by omega) (by omega) A))
      have hs_le : (A.1 ∩ B.1).card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
      have hne4 : (A.1 ∩ B.1).card ≠ 4 := fun h4 ↦ hAB_ne (eq_of_inter_card_eq h4)
      rcases (show (A.1 ∩ B.1).card = 2 ∨ (A.1 ∩ B.1).card = 3 by omega) with hs | hs
      · obtain ⟨C, hAC, hCB⟩ := exists_disjoint_with_inter_of_lt (n := 10) (k := 4)
          (s₀ := 2) (s₁ := 1) (by omega) (by omega) A B hs (by omega) (by omega)
        have hCB_ne : C ≠ B := ne_of_inter_card_lt (by omega)
        have hle := hmmd.1 C ((SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) A C).mpr hAC)
        rw [SimpleGraph.dist_comm (u := B) (v := C), dist_kneser104 hAB_ne, dist_kneser104 hCB_ne,
          hs, hCB] at hle
        simp at hle
      · obtain ⟨C, hAC, hCB⟩ := exists_disjoint_with_inter_of_lt (n := 10) (k := 4)
          (s₀ := 3) (s₁ := 1) (by omega) (by omega) A B hs (by omega) (by omega)
        have hCB_ne : C ≠ B := ne_of_inter_card_lt (by omega)
        have hle := hmmd.1 C ((SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) A C).mpr hAC)
        rw [SimpleGraph.dist_comm (u := B) (v := C), dist_kneser104 hAB_ne, dist_kneser104 hCB_ne,
          hs, hCB] at hle
        simp at hle
    exact h1.trans (by decide)
  · have h2 : strongMetricDim (SimpleGraph.kneserGraph (Fin 12) 5) ≤
        Nat.choose 12 5 - Nat.choose (12 - 3) (5 - 3) := by
      refine strongMetricDim_kneserGraph_fin_le_of_contain_pair (by omega) (by omega) (by omega)
        (fun A B hmmd ↦ ?_)
      have hne_V : Nonempty {s : Finset (Fin 12) // s.card = 5} := ⟨A⟩
      have hconn := connected_kneserGraph (V := Fin 12) (k := 5) (by omega) (by simp)
      rw [mutuallyMaximallyDistant_iff_dist hconn] at hmmd
      by_contra hge
      push Not at hge
      have hAB_ne : A ≠ B := by
        rintro rfl
        exact absurd ((mutuallyMaximallyDistant_iff_dist hconn A A).mpr hmmd)
          (not_mutuallyMaximallyDistant_self (exists_kneser_adj_fin (by omega) (by omega) A))
      have hs_le : (A.1 ∩ B.1).card ≤ 5 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
      have hne5 : (A.1 ∩ B.1).card ≠ 5 := fun h5 ↦ hAB_ne (eq_of_inter_card_eq h5)
      rcases (show (A.1 ∩ B.1).card = 3 ∨ (A.1 ∩ B.1).card = 4 by omega) with hs | hs
      · obtain ⟨C, hAC, hCB⟩ := exists_disjoint_with_inter_of_lt (n := 12) (k := 5)
          (s₀ := 3) (s₁ := 1) (by omega) (by omega) A B hs (by omega) (by omega)
        have hCB_ne : C ≠ B := ne_of_inter_card_lt (by omega)
        have hle := hmmd.1 C ((SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) A C).mpr hAC)
        rw [SimpleGraph.dist_comm (u := B) (v := C), dist_kneser125 hAB_ne, dist_kneser125 hCB_ne,
          hs, hCB] at hle
        simp at hle
      · obtain ⟨C, hAC, hCB⟩ := exists_disjoint_with_inter_of_lt (n := 12) (k := 5)
          (s₀ := 4) (s₁ := 1) (by omega) (by omega) A B hs (by omega) (by omega)
        have hCB_ne : C ≠ B := ne_of_inter_card_lt (by omega)
        have hle := hmmd.1 C ((SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) A C).mpr hAC)
        rw [SimpleGraph.dist_comm (u := B) (v := C), dist_kneser125 hAB_ne, dist_kneser125 hCB_ne,
          hs, hCB] at hle
        simp at hle
    exact h2.trans (by decide)
  · have h3 : strongMetricDim (SimpleGraph.kneserGraph (Fin 13) 5) ≤
        Nat.choose 13 5 - Nat.choose (13 - 2) (5 - 2) := by
      refine strongMetricDim_kneserGraph_fin_le_of_contain_pair (by omega) (by omega) (by omega)
        (fun A B hmmd ↦ ?_)
      have hne_V : Nonempty {s : Finset (Fin 13) // s.card = 5} := ⟨A⟩
      have hconn := connected_kneserGraph (V := Fin 13) (k := 5) (by omega) (by simp)
      rw [mutuallyMaximallyDistant_iff_dist hconn] at hmmd
      by_contra hge
      push Not at hge
      have hAB_ne : A ≠ B := by
        rintro rfl
        exact absurd ((mutuallyMaximallyDistant_iff_dist hconn A A).mpr hmmd)
          (not_mutuallyMaximallyDistant_self (exists_kneser_adj_fin (by omega) (by omega) A))
      have hs_le : (A.1 ∩ B.1).card ≤ 5 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
      have hne5 : (A.1 ∩ B.1).card ≠ 5 := fun h5 ↦ hAB_ne (eq_of_inter_card_eq h5)
      rcases (show (A.1 ∩ B.1).card = 2 ∨ (A.1 ∩ B.1).card = 3 ∨
          (A.1 ∩ B.1).card = 4 by omega) with hs | hs | hs
      · obtain ⟨C, hAC, hCB⟩ := exists_disjoint_with_inter_of_lt (n := 13) (k := 5)
          (s₀ := 2) (s₁ := 1) (by omega) (by omega) A B hs (by omega) (by omega)
        have hCB_ne : C ≠ B := ne_of_inter_card_lt (by omega)
        have hle := hmmd.1 C ((SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) A C).mpr hAC)
        rw [SimpleGraph.dist_comm (u := B) (v := C), dist_kneser135 hAB_ne, dist_kneser135 hCB_ne,
          hs, hCB] at hle
        simp at hle
      · obtain ⟨C, hAC, hCB⟩ := exists_disjoint_with_inter_of_lt (n := 13) (k := 5)
          (s₀ := 3) (s₁ := 1) (by omega) (by omega) A B hs (by omega) (by omega)
        have hCB_ne : C ≠ B := ne_of_inter_card_lt (by omega)
        have hle := hmmd.1 C ((SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) A C).mpr hAC)
        rw [SimpleGraph.dist_comm (u := B) (v := C), dist_kneser135 hAB_ne, dist_kneser135 hCB_ne,
          hs, hCB] at hle
        simp at hle
      · obtain ⟨C, hAC, hCB⟩ := exists_disjoint_with_inter_of_lt (n := 13) (k := 5)
          (s₀ := 4) (s₁ := 1) (by omega) (by omega) A B hs (by omega) (by omega)
        have hCB_ne : C ≠ B := ne_of_inter_card_lt (by omega)
        have hle := hmmd.1 C ((SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) A C).mpr hAC)
        rw [SimpleGraph.dist_comm (u := B) (v := C), dist_kneser135 hAB_ne, dist_kneser135 hCB_ne,
          hs, hCB] at hle
        simp at hle
    exact h3.trans (by decide)

private lemma dist_kneser115 {X Y : {s : Finset (Fin 11) // s.card = 5}} (hXY : X ≠ Y) :
    (SimpleGraph.kneserGraph (Fin 11) 5).dist X Y =
      if (X.1 ∩ Y.1).card = 0 then 1
      else if (X.1 ∩ Y.1).card = 1 then 3
      else if (X.1 ∩ Y.1).card = 2 then 5
      else if (X.1 ∩ Y.1).card = 3 then 4 else 2 := by
  rw [dist_kneserGraph_eq_min_ceil (by omega) (by simp) X Y, Fintype.card_fin]
  rcases inter_card_cases_five hXY with h | h | h | h | h <;> simp [h]

/-- Constructive upper bound `strongMetricDim (K_{11,5}) ≤ 425`, witnessed by the explicit
37-element independent set in `strongResolvingGraph (K_{11,5})` consisting of the 31 `5`-subsets of
`{0, ..., 10}` containing at least `4` elements of `{0, 1, 2, 3, 4}` together with the 6
`5`-subsets of `{5, 6, 7, 8, 9, 10}`. -/
theorem strongMetricDim_kneserGraph_fin_eleven_five_le :
    strongMetricDim (SimpleGraph.kneserGraph (Fin 11) 5) ≤ 425 := by
  have hmmd : ∀ A B : {s : Finset (Fin 11) // s.card = 5},
      MutuallyMaximallyDistant (SimpleGraph.kneserGraph (Fin 11) 5) A B ↔
        (SimpleGraph.kneserGraph (Fin 11) 5).dist A B =
          (SimpleGraph.kneserGraph (Fin 11) 5).diam := by
    refine mmd_kneserGraph_fin_dist_ge_bound (by omega) (by omega) (fun {A B} hne hlt ↦ ?_)
    have hdiam : (SimpleGraph.kneserGraph (Fin 11) 5).diam = 5 := by
      rw [diam_kneserGraph_fin_eq_ceil_add_one (by omega) (by omega)]; norm_num
    rw [hdiam] at hlt
    rw [dist_kneser115 hne] at hlt ⊢
    have hs_le : (A.1 ∩ B.1).card ≤ 5 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
    have hne5 : (A.1 ∩ B.1).card ≠ 5 := fun h5 ↦ hne (eq_of_inter_card_eq h5)
    rcases hs_eq : (A.1 ∩ B.1).card with _ | _ | _ | _ | _ | _
    · obtain ⟨C, hAC, hCB⟩ := exists_disjoint_with_inter_of_lt (n := 11) (k := 5)
        (s₀ := 0) (s₁ := 4) (by omega) (by omega) A B hs_eq (by omega) (by omega)
      refine ⟨C, hAC, ?_⟩
      rw [dist_kneser115 (ne_of_inter_card_lt (by omega)), hCB]
      simp
    · obtain ⟨C, hAC, hCB⟩ := exists_disjoint_with_inter_of_lt (n := 11) (k := 5)
        (s₀ := 1) (s₁ := 3) (by omega) (by omega) A B hs_eq (by omega) (by omega)
      refine ⟨C, hAC, ?_⟩
      rw [dist_kneser115 (ne_of_inter_card_lt (by omega)), hCB]
      simp
    · exfalso; simp [hs_eq] at hlt
    · obtain ⟨C, hAC, hCB⟩ := exists_disjoint_with_inter_of_lt (n := 11) (k := 5)
        (s₀ := 3) (s₁ := 2) (by omega) (by omega) A B hs_eq (by omega) (by omega)
      refine ⟨C, hAC, ?_⟩
      rw [dist_kneser115 (ne_of_inter_card_lt (by omega)), hCB]
      simp
    · obtain ⟨C, hAC, hCB⟩ := exists_disjoint_with_inter_of_lt (n := 11) (k := 5)
        (s₀ := 4) (s₁ := 1) (by omega) (by omega) A B hs_eq (by omega) (by omega)
      refine ⟨C, hAC, ?_⟩
      rw [dist_kneser115 (ne_of_inter_card_lt (by omega)), hCB]
      simp
    · exfalso; omega
  let S5 : Finset (Fin 11) := {0, 1, 2, 3, 4}
  let T6 : Finset (Fin 11) := {5, 6, 7, 8, 9, 10}
  have hS5_card : S5.card = 5 := by decide
  have hT6_card : T6.card = 6 := by decide
  have hST_disj : Disjoint S5 T6 := by decide
  have hST_univ : S5 ∪ T6 = Finset.univ := by decide
  let I : Finset {s : Finset (Fin 11) // s.card = 5} :=
    Finset.univ.filter fun X ↦ 4 ≤ (X.1 ∩ S5).card ∨ X.1 ⊆ T6
  have hI_card : I.card = 37 := by
    let pA : Finset {s : Finset (Fin 11) // s.card = 5} :=
      ((S5.powersetCard 4).product (T6.powersetCard 1)).attach.map
        ⟨fun p ↦ ⟨p.1.1 ∪ p.1.2, by
          have hp := Finset.mem_product.mp p.2
          have hdisj := hST_disj.mono (Finset.mem_powersetCard.mp hp.1).1
            (Finset.mem_powersetCard.mp hp.2).1
          rw [Finset.card_union_of_disjoint hdisj, (Finset.mem_powersetCard.mp hp.1).2,
            (Finset.mem_powersetCard.mp hp.2).2]⟩,
         fun p q h ↦ Subtype.ext (by
          have hp := Finset.mem_product.mp p.2
          have hq := Finset.mem_product.mp q.2
          have hp1 := (Finset.mem_powersetCard.mp hp.1).1
          have hp2 := (Finset.mem_powersetCard.mp hp.2).1
          have hq1 := (Finset.mem_powersetCard.mp hq.1).1
          have hq2 := (Finset.mem_powersetCard.mp hq.2).1
          have hval := Subtype.mk.inj h
          have h1 : p.1.1 = q.1.1 := by
            have := congrArg (· ∩ S5) hval
            simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp1,
              Finset.inter_eq_left.mpr hq1, Finset.disjoint_iff_inter_eq_empty.mp
                (hST_disj.symm.mono_left hp2),
              Finset.disjoint_iff_inter_eq_empty.mp (hST_disj.symm.mono_left hq2)] using this
          have h2 : p.1.2 = q.1.2 := by
            have := congrArg (· ∩ T6) hval
            simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp2,
              Finset.inter_eq_left.mpr hq2, Finset.disjoint_iff_inter_eq_empty.mp
                (hST_disj.mono_left hp1),
              Finset.disjoint_iff_inter_eq_empty.mp (hST_disj.mono_left hq1)] using this
          exact Prod.ext h1 h2)⟩
    let s5 : {s : Finset (Fin 11) // s.card = 5} := ⟨S5, hS5_card⟩
    let pB : Finset {s : Finset (Fin 11) // s.card = 5} :=
      (T6.powersetCard 5).attach.map
        ⟨fun x ↦ ⟨x.1, (Finset.mem_powersetCard.mp x.2).2⟩,
         fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Subtype.mk.injEq] at h; subst h; rfl⟩
    have hI_eq : I = insert s5 (pA ∪ pB) := by
      ext X
      simp only [I, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (h4 | hT)
        · have hle5 : (X.1 ∩ S5).card ≤ 5 :=
            (Finset.card_le_card Finset.inter_subset_right).trans_eq hS5_card
          rcases (show (X.1 ∩ S5).card = 5 ∨ (X.1 ∩ S5).card = 4 by omega) with h5 | h4'
          · left
            apply Subtype.ext
            have hS : X.1 ∩ S5 = S5 :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h5, hS5_card])
            have hX : X.1 ∩ S5 = X.1 :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h5, X.2])
            exact hX.symm.trans hS
          · right; left
            simp only [pA, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
            refine ⟨(X.1 ∩ S5, X.1 ∩ T6), Finset.mem_product.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, h4'⟩,
                Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ?_⟩⟩, Subtype.ext ?_⟩
            · have hu : (X.1 ∩ S5) ∪ (X.1 ∩ T6) = X.1 := by
                rw [← Finset.inter_union_distrib_left, hST_univ, Finset.inter_univ]
              have hd : Disjoint (X.1 ∩ S5) (X.1 ∩ T6) :=
                hST_disj.mono Finset.inter_subset_right Finset.inter_subset_right
              have hc := Finset.card_union_of_disjoint hd
              have hx2 : X.1.card = 5 := X.2
              rw [hu, hx2, h4'] at hc
              exact Nat.add_left_cancel (hc.symm.trans (rfl : 5 = 4 + 1))
            · change (X.1 ∩ S5) ∪ (X.1 ∩ T6) = X.1
              rw [← Finset.inter_union_distrib_left, hST_univ, Finset.inter_univ]
        · right; right
          simp only [pB, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
            Finset.mem_powersetCard]
          exact ⟨X.1, ⟨hT, X.2⟩, rfl⟩
      · rintro (rfl | hp | hp)
        · left; rw [Finset.inter_self, hS5_card]; omega
        · left
          simp only [pA, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hp
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp
          have hab' := Finset.mem_product.mp hab
          have ha := Finset.mem_powersetCard.mp hab'.1
          have hsub : a ⊆ (a ∪ b) ∩ S5 := Finset.subset_inter Finset.subset_union_left ha.1
          change 4 ≤ ((a ∪ b) ∩ S5).card
          have hc := ha.2 ▸ Finset.card_le_card hsub
          exact hc
        · right
          simp only [pB, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
            Finset.mem_powersetCard] at hp
          obtain ⟨a, ⟨ha, _⟩, rfl⟩ := hp
          exact ha
    have hs5_not : s5 ∉ pA ∪ pB := by
      intro h
      rcases Finset.mem_union.mp h with hp | hp
      · simp only [pA, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hp
        obtain ⟨⟨a, b⟩, hab, hEq⟩ := hp
        have hab' := Finset.mem_product.mp hab
        have hb := Finset.mem_powersetCard.mp hab'.2
        have hbc : b.card = 1 := hb.2
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < b.card)
        have hzT := hb.1 hz
        have hEq' : a ∪ b = S5 := congrArg Subtype.val hEq
        have hzS : z ∈ S5 := hEq' ▸ Finset.mem_union_right a hz
        exact Finset.disjoint_left.mp hST_disj hzS hzT
      · simp only [pB, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_powersetCard] at hp
        obtain ⟨a, ⟨ha, _⟩, hEq⟩ := hp
        have h0 : (0 : Fin 11) ∈ S5 := by simp [S5]
        have hEq' : a = S5 := congrArg Subtype.val hEq
        have h0T := ha (hEq'.symm ▸ h0)
        exact Finset.disjoint_left.mp hST_disj h0 h0T
    have hpAB_disj : Disjoint pA pB := Finset.disjoint_left.mpr fun X hA hB ↦ by
      simp only [pA, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hA
      simp only [pB, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_powersetCard] at hB
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hA
      obtain ⟨y, ⟨hy, _⟩, hEq⟩ := hB
      have hab' := Finset.mem_product.mp hab
      have ha := Finset.mem_powersetCard.mp hab'.1
      have hac : a.card = 4 := ha.2
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < a.card)
      have hzS := ha.1 hz
      have hEq' : y = a ∪ b := congrArg Subtype.val hEq
      have hzT := hy (hEq'.symm ▸ Finset.mem_union_left b hz)
      exact Finset.disjoint_left.mp hST_disj hzS hzT
    rw [hI_eq, Finset.card_insert_of_notMem hs5_not, Finset.card_union_of_disjoint hpAB_disj]
    have hcA : pA.card = 30 := by
      simp [pA, Finset.card_product, Finset.card_powersetCard, hS5_card, hT6_card]
    have hcB : pB.card = 6 := by
      simp [pB, Finset.card_powersetCard, hT6_card]
    omega
  have hdiam : (SimpleGraph.kneserGraph (Fin 11) 5).diam = 5 := by
    rw [diam_kneserGraph_fin_eq_ceil_add_one (by omega) (by omega)]; norm_num
  have hle := strongResolvingGraph_kneser_eq_of_dist_eq_diam (n := 11) (k := 5)
    (by omega) (by omega) hmmd I (fun A hA B hB hne ↦ by
      rw [hdiam, dist_kneser115 hne]
      have hne2 : (A.1 ∩ B.1).card ≠ 2 := by
        intro h2
        rw [Finset.mem_filter] at hA hB
        rcases hA.2 with hA4 | hAT <;> rcases hB.2 with hB4 | hBT
        · have hsub : (A.1 ∩ S5) ∩ (B.1 ∩ S5) ⊆ A.1 ∩ B.1 :=
            Finset.inter_subset_inter Finset.inter_subset_left Finset.inter_subset_left
          have hu : ((A.1 ∩ S5) ∪ (B.1 ∩ S5)).card ≤ 5 :=
            (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
              Finset.inter_subset_right)).trans_eq hS5_card
          have hcard := Finset.card_union_add_card_inter (A.1 ∩ S5) (B.1 ∩ S5)
          have hle_AB := Finset.card_le_card hsub
          omega
        · have hinter_sub : A.1 ∩ B.1 ⊆ A.1 \ S5 := fun z hz ↦ by
            rw [Finset.mem_inter] at hz; rw [Finset.mem_sdiff]
            exact ⟨hz.1, fun hzS ↦ Finset.disjoint_left.mp hST_disj hzS (hBT hz.2)⟩
          have hle1 : (A.1 \ S5).card ≤ 1 := by
            have := Finset.card_sdiff_add_card_inter A.1 S5; rw [A.2] at this; omega
          have := (Finset.card_le_card hinter_sub).trans hle1
          omega
        · have hinter_sub : A.1 ∩ B.1 ⊆ B.1 \ S5 := fun z hz ↦ by
            rw [Finset.mem_inter] at hz; rw [Finset.mem_sdiff]
            exact ⟨hz.2, fun hzS ↦ Finset.disjoint_left.mp hST_disj hzS (hAT hz.1)⟩
          have hle1 : (B.1 \ S5).card ≤ 1 := by
            have := Finset.card_sdiff_add_card_inter B.1 S5; rw [B.2] at this; omega
          have := (Finset.card_le_card hinter_sub).trans hle1
          omega
        · have hu : (A.1 ∪ B.1).card ≤ 6 :=
            (Finset.card_le_card (Finset.union_subset hAT hBT)).trans_eq hT6_card
          have hcard := Finset.card_union_add_card_inter A.1 B.1
          rw [A.2, B.2, h2] at hcard; omega
      split_ifs <;> omega)
  rw [hI_card] at hle
  simpa using hle.trans (by decide : Nat.choose 11 5 - 37 ≤ 425)

end Table1Kneser

end Papers.arxiv_2605_06837
