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
# Strong Metric Dimension of Johnson and Kneser Graphs

This module formalizes the main theorems of Section 2 of Kratica, Čangalović, and Kovačević-Vujčić
(*The strong and doubly metric dimensions of Johnson and Kneser graphs*, `arXiv:2605.06837v1`),
under standard Lean axioms:

1. **Johnson graphs `J_{n,k}`**:
   - `mutuallyMaximallyDistant_johnsonGraph_iff`: vertices `A, B` of `SimpleGraph.johnsonGraph V k`
     are mutually maximally distant iff `d_J(A, B) = k`.
   - `strongResolvingGraph_johnsonGraph`: `(J_{n,k})_{SR} = K_{n,k}` for `1 ≤ k` and `2 * k ≤ n`.
   - `strongMetricDim_johnsonGraph` / `strongMetricDim_johnsonGraph_fin`:
     `strongMetricDim (J_{n,k}) = (n - 1).choose k`.
2. **Kneser graphs `K_{n,k}` for `n ≥ 3k - 1`**:
   - `strongResolvingGraph_kneserGraph`: `(K_{n,k})_{SR} = (K_{n,k})ᶜ` for `k ≥ 2`, `n ≥ 3k - 1`.
   - `strongResolvingGraph_kneserGraph_fin_three_one_ne_compl`: counterexample at `(n, k) = (3, 1)`
     showing why `k ≥ 2` is required for `(K_{n,k})_{SR} = (K_{n,k})ᶜ`.
   - `strongMetricDim_kneserGraph` / `strongMetricDim_kneserGraph_fin`:
     `strongMetricDim (K_{n,k}) = n.choose k - n / k`.

## Main declarations

* `Papers.arxiv_2605_06837.mutuallyMaximallyDistant_johnsonGraph_iff`
* `Papers.arxiv_2605_06837.strongResolvingGraph_johnsonGraph`
* `Papers.arxiv_2605_06837.strongMetricDim_johnsonGraph`
* `Papers.arxiv_2605_06837.strongMetricDim_johnsonGraph_fin`
* `Papers.arxiv_2605_06837.strongResolvingGraph_kneserGraph`
* `Papers.arxiv_2605_06837.strongResolvingGraph_kneserGraph_fin_three_one_ne_compl`
* `Papers.arxiv_2605_06837.strongMetricDim_kneserGraph`
* `Papers.arxiv_2605_06837.strongMetricDim_kneserGraph_fin`

## Source correspondence

* `paper.tex` (`arXiv:2605.06837v1`), Subsection 1.2 & Section 2:
  * Lemma `\ref{sdimjl}`: `mutuallyMaximallyDistant_johnsonGraph_iff`.
  * Proposition `\ref{sdimj}`: `strongResolvingGraph_johnsonGraph`, `strongMetricDim_johnsonGraph`,
    `strongMetricDim_johnsonGraph_fin`.
  * Theorem `\ref{k3s}` and `paper.tex` line 324: `strongResolvingGraph_kneserGraph`,
    `strongResolvingGraph_kneserGraph_fin_three_one_ne_compl`,
    `strongMetricDim_kneserGraph`, `strongMetricDim_kneserGraph_fin`.

## Formalization Notes

In Subsection 1.2 (`paper.tex` lines 317–324), the identity $(K_{n,k})_{\mathrm{SR}} =
\overline{K_{n,k}}$ for $n \ge 3k - 1$ requires $k \ge 2$ (as stated explicitly in Theorem
`\ref{k3s}`): for $(n, k) = (3, 1)$, $K_{3,1} \cong K_3$ has diameter $1$, so
$(K_{3,1})_{\mathrm{SR}} = K_{3,1} \ne \overline{K_{3,1}}$
(`strongResolvingGraph_kneserGraph_fin_three_one_ne_compl`).
-/

@[expose] public section

namespace Papers.arxiv_2605_06837

open Finset

/-! ### 1. Strong Metric Dimension of Johnson Graphs -/

section JohnsonStrongMetric

/-- In `SimpleGraph.johnsonGraph V k` with `2 * k ≤ Fintype.card V` and `1 ≤ k`, two vertices
`A, B` are mutually maximally distant if and only if `d_J(A, B) = k` (equivalently `A ∩ B = ∅`). -/
theorem mutuallyMaximallyDistant_johnsonGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ Fintype.card V) (A B : {s : Finset V // s.card = k}) :
    MutuallyMaximallyDistant (SimpleGraph.johnsonGraph V k) A B ↔
      (SimpleGraph.johnsonGraph V k).dist A B = k := by
  have hk_le : k ≤ Fintype.card V := by omega
  have hne_V : Nonempty {s : Finset V // s.card = k} := ⟨A⟩
  have hconn := SimpleGraph.connected_johnsonGraph hk_le
  rw [mutuallyMaximallyDistant_iff_dist hconn]
  constructor
  · intro ⟨hA, _⟩
    by_contra hne
    have hle : (SimpleGraph.johnsonGraph V k).dist A B ≤ k := by
      calc (SimpleGraph.johnsonGraph V k).dist A B
          ≤ (SimpleGraph.johnsonGraph V k).diam :=
            SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hconn)
        _ = k := diam_johnsonGraph_of_two_mul_le hn
    have hlt : (SimpleGraph.johnsonGraph V k).dist A B < k := lt_of_le_of_ne hle hne
    rw [SimpleGraph.dist_johnsonGraph] at hlt
    have hinter_pos : 0 < (A.1 ∩ B.1).card := by
      have : (A.1 ∩ B.1).card ≤ k :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
      omega
    obtain ⟨a, ha_inter⟩ := Finset.card_pos.mp hinter_pos
    have haA : a ∈ A.1 := (Finset.mem_inter.mp ha_inter).1
    have haB : a ∈ B.1 := (Finset.mem_inter.mp ha_inter).2
    have hunion_lt : (A.1 ∪ B.1).card < 2 * k := by
      have hu := Finset.card_union_add_card_inter A.1 B.1
      rw [A.2, B.2] at hu
      omega
    have hcompl_pos : 0 < (Finset.univ \ (A.1 ∪ B.1)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp hcompl_pos
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hb_mem
    have hbA : b ∉ A.1 := hb_mem.2.1
    have hbB : b ∉ B.1 := hb_mem.2.2
    have hbnA : b ∉ A.1.erase a := fun h ↦ hbA (Finset.erase_subset _ _ h)
    let C : {s : Finset V // s.card = k} :=
      ⟨insert b (A.1.erase a), by
        rw [Finset.card_insert_of_notMem hbnA, Finset.card_erase_of_mem haA, A.2]; omega⟩
    have hAC : (SimpleGraph.johnsonGraph V k).Adj A C := by
      rw [SimpleGraph.johnsonGraph_adj]
      have hinter_AC : A.1 ∩ C.1 = A.1.erase a := by
        ext x
        simp only [C, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun ⟨hxA, h⟩ ↦ h.elim (fun h' ↦ (hbA (h' ▸ hxA)).elim) id,
          fun ⟨hna, hxA⟩ ↦ ⟨hxA, Or.inr ⟨hna, hxA⟩⟩⟩
      dsimp only [C] at hinter_AC ⊢
      rw [hinter_AC, Finset.card_erase_of_mem haA, A.2]
      omega
    have hCB_sub : C.1 ∩ B.1 ⊂ A.1 ∩ B.1 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
      · simp only [C, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase] at hx ⊢
        rcases hx with ⟨rfl | ⟨_, hxA⟩, hxB⟩
        · exact (hbB hxB).elim
        · exact ⟨hxA, hxB⟩
      · have haC : a ∈ C.1 ∩ B.1 := heq.symm ▸ ha_inter
        simp only [C, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase] at haC
        rcases haC.1 with rfl | ⟨hne', _⟩
        · exact hbA haA
        · exact hne' rfl
    have hCB_lt : (C.1 ∩ B.1).card < (A.1 ∩ B.1).card := Finset.card_lt_card hCB_sub
    have hle_C := hA C hAC
    rw [SimpleGraph.dist_comm, SimpleGraph.dist_johnsonGraph,
      SimpleGraph.dist_johnsonGraph] at hle_C
    have hCB_le : (C.1 ∩ B.1).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq C.2
    have hAB_le : (A.1 ∩ B.1).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
    omega
  · intro hd
    have hle : ∀ X Y : {s : Finset V // s.card = k},
        (SimpleGraph.johnsonGraph V k).dist X Y ≤ k := by
      intro X Y
      calc (SimpleGraph.johnsonGraph V k).dist X Y
          ≤ (SimpleGraph.johnsonGraph V k).diam :=
            SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hconn)
        _ = k := diam_johnsonGraph_of_two_mul_le hn
    refine ⟨fun w _ ↦ (hle B w).trans_eq hd.symm, fun w _ ↦ (hle A w).trans_eq hd.symm⟩

/-- For `1 ≤ k` and `2 * k ≤ Fintype.card V`, the strong resolving graph of
`SimpleGraph.johnsonGraph V k` equals `SimpleGraph.kneserGraph V k`. -/
theorem strongResolvingGraph_johnsonGraph {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k ≤ Fintype.card V) :
    strongResolvingGraph (SimpleGraph.johnsonGraph V k) = SimpleGraph.kneserGraph V k := by
  ext A B
  rw [strongResolvingGraph_adj, mutuallyMaximallyDistant_johnsonGraph_iff hk hn,
    SimpleGraph.dist_johnsonGraph, SimpleGraph.kneserGraph_adj_iff_disjoint hk]
  constructor
  · rintro ⟨_, hdist⟩
    have hinter0 : (A.1 ∩ B.1).card = 0 := by
      have hle : (A.1 ∩ B.1).card ≤ k :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
      omega
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
  · intro hdisj
    have hne : A ≠ B := by
      rintro rfl
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [A.2]; omega : 0 < A.1.card)
      exact Finset.disjoint_left.mp hdisj ha ha
    have hinter0 : (A.1 ∩ B.1).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj)
    exact ⟨hne, by rw [hinter0, Nat.sub_zero]⟩

/-- For `1 ≤ k` and `2 * k ≤ Fintype.card V`, the strong metric dimension of
`SimpleGraph.johnsonGraph V k` equals `(Fintype.card V - 1).choose k`. -/
theorem strongMetricDim_johnsonGraph {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k ≤ Fintype.card V) :
    strongMetricDim (SimpleGraph.johnsonGraph V k) = (Fintype.card V - 1).choose k := by
  have hk_le : k ≤ Fintype.card V := by omega
  have hconn := SimpleGraph.connected_johnsonGraph hk_le
  rw [strongMetricDim_eq_card_sub_indepNum hconn, strongResolvingGraph_johnsonGraph hk hn,
    SimpleGraph.card_finset_card_eq, SimpleGraph.indepNum_kneserGraph hk hn]
  have hcard_ge : 1 ≤ Fintype.card V := by omega
  have hpascal := Nat.choose_succ_succ (Fintype.card V - 1) (k - 1)
  have h1 : (Fintype.card V - 1).succ = Fintype.card V := by omega
  have h2 : (k - 1).succ = k := by omega
  rw [h1, h2] at hpascal
  omega

/-- Specialization of `strongMetricDim_johnsonGraph` to `Fin n`. -/
theorem strongMetricDim_johnsonGraph_fin {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    strongMetricDim (SimpleGraph.johnsonGraph (Fin n) k) = (n - 1).choose k := by
  simpa using strongMetricDim_johnsonGraph (V := Fin n) hk (by simpa using hn)

end JohnsonStrongMetric

/-! ### 2. Strong Metric Dimension of Kneser Graphs (`n ≥ 3k - 1`) -/

section KneserStrongMetric

/-- For `k ≥ 2` and `3 * k - 1 ≤ Fintype.card V`, the strong resolving graph of
`SimpleGraph.kneserGraph V k` equals `(SimpleGraph.kneserGraph V k)ᶜ`. -/
theorem strongResolvingGraph_kneserGraph {V : Type*} [Fintype V] {k : ℕ}
    (hk : 2 ≤ k) (hn : 3 * k - 1 ≤ Fintype.card V) :
    strongResolvingGraph (SimpleGraph.kneserGraph V k) = (SimpleGraph.kneserGraph V k)ᶜ := by
  classical
  have hconn := connected_kneserGraph (V := V) (k := k) (by omega) (by omega)
  have hediam : (SimpleGraph.kneserGraph V k).ediam = 2 :=
    SimpleGraph.ediam_kneserGraph_eq_two hk hn
  have hdiam : (SimpleGraph.kneserGraph V k).diam = 2 := by
    rw [SimpleGraph.diam, hediam, ENat.toNat_ofNat]
  ext A B
  rw [strongResolvingGraph_adj, SimpleGraph.compl_adj]
  constructor
  · rintro ⟨hne, hmmd⟩
    refine ⟨hne, fun hadj ↦ ?_⟩
    have hdisj : Disjoint A.1 B.1 := hadj.2
    obtain ⟨b, hbB⟩ := Finset.card_pos.mp (by rw [B.2]; omega : 0 < B.1.card)
    have hbA : b ∉ A.1 := Finset.disjoint_right.mp hdisj hbB
    have hcompl_card : k - 1 ≤ (Finset.univ \ (A.1 ∪ B.1)).card := by
      have hu : (A.1 ∪ B.1).card = 2 * k := by
        rw [Finset.card_union_of_disjoint hdisj, A.2, B.2, two_mul]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hu]
      omega
    obtain ⟨R, hR_sub, hR_card⟩ :=
      (Finset.univ \ (A.1 ∪ B.1)).exists_subset_card_eq hcompl_card
    have hbR : b ∉ R := fun h ↦
      (Finset.mem_sdiff.mp (hR_sub h)).2 (Finset.mem_union_right _ hbB)
    let C : {s : Finset V // s.card = k} :=
      ⟨insert b R, by rw [Finset.card_insert_of_notMem hbR, hR_card]; omega⟩
    have hAC : (SimpleGraph.kneserGraph V k).Adj A C :=
      (SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) A C).mpr <|
        Finset.disjoint_left.mpr fun x hxA hxC ↦ by
          rcases Finset.mem_insert.mp hxC with rfl | hxR
          · exact hbA hxA
          · exact (Finset.mem_sdiff.mp (hR_sub hxR)).2 (Finset.mem_union_left _ hxA)
    have hCB_not_disj : ¬ Disjoint B.1 C.1 :=
      Finset.not_disjoint_iff.mpr ⟨b, hbB, Finset.mem_insert_self b R⟩
    have hCB_not_adj : ¬ (SimpleGraph.kneserGraph V k).Adj B C := fun h ↦ hCB_not_disj h.2
    have hCB_ne : B ≠ C := by
      intro hEq
      have hB_sub : B.1 ⊆ insert b R := congrArg Subtype.val hEq ▸ subset_rfl
      obtain ⟨b', hb'B, hb'ne⟩ := Finset.exists_mem_ne (by rw [B.2]; omega : 1 < B.1.card) b
      have hb'C := hB_sub hb'B
      rcases Finset.mem_insert.mp hb'C with rfl | hb'R
      · exact hb'ne rfl
      · exact (Finset.mem_sdiff.mp (hR_sub hb'R)).2 (Finset.mem_union_right _ hb'B)
    have hd_AB : (SimpleGraph.kneserGraph V k).dist A B = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have hd_BC_gt : 1 < (SimpleGraph.kneserGraph V k).dist B C :=
      hconn.one_lt_dist_of_ne_of_not_adj hCB_ne hCB_not_adj
    have hle := ((mutuallyMaximallyDistant_iff_dist hconn A B).mp hmmd).1 C hAC
    omega
  · rintro ⟨hne, hnadj⟩
    refine ⟨hne, ?_⟩
    have hne_dist : 1 < (SimpleGraph.kneserGraph V k).dist A B :=
      hconn.one_lt_dist_of_ne_of_not_adj hne hnadj
    have hediam_ne : (SimpleGraph.kneserGraph V k).ediam ≠ ⊤ := by
      rw [hediam]; exact ENat.natCast_ne_top 2
    have hle_dist : (SimpleGraph.kneserGraph V k).dist A B ≤ 2 := by
      calc (SimpleGraph.kneserGraph V k).dist A B
          ≤ (SimpleGraph.kneserGraph V k).diam := SimpleGraph.dist_le_diam hediam_ne
        _ = 2 := hdiam
    have hd_eq : (SimpleGraph.kneserGraph V k).dist A B = 2 := by omega
    rw [← hdiam] at hd_eq
    exact mutuallyMaximallyDistant_of_dist_eq_diam hconn hd_eq

/-- Boundary counterexample at `(n, k) = (3, 1)` (`n ≥ 3 * k - 1`, `n > 2 * k`, `k = 1`):
`strongResolvingGraph (K_{3,1}) ≠ (K_{3,1})ᶜ`, confirming that `2 ≤ k` is required in
`strongResolvingGraph_kneserGraph`. -/
theorem strongResolvingGraph_kneserGraph_fin_three_one_ne_compl :
    strongResolvingGraph (SimpleGraph.kneserGraph (Fin 3) 1) ≠
      (SimpleGraph.kneserGraph (Fin 3) 1)ᶜ := by
  intro hEq
  let A : {s : Finset (Fin 3) // s.card = 1} := ⟨{0}, by decide⟩
  let B : {s : Finset (Fin 3) // s.card = 1} := ⟨{1}, by decide⟩
  have heq_one : SimpleGraph.kneserGraph (Fin 3) 1 = SimpleGraph.johnsonGraph (Fin 3) 1 :=
    (SimpleGraph.johnsonGraph_one_eq_kneserGraph_one (Fin 3)).symm
  have hadj_sr : (strongResolvingGraph (SimpleGraph.kneserGraph (Fin 3) 1)).Adj A B := by
    rw [heq_one, strongResolvingGraph_johnsonGraph (by omega) (by decide),
      SimpleGraph.kneserGraph_adj_iff_disjoint (by omega)]
    decide
  have hadj_compl : (SimpleGraph.kneserGraph (Fin 3) 1)ᶜ.Adj A B := hEq ▸ hadj_sr
  rw [SimpleGraph.compl_adj, SimpleGraph.kneserGraph_adj_iff_disjoint (by omega)] at hadj_compl
  exact hadj_compl.2 (by decide)

/-- For `k ≥ 2` and `3 * k - 1 ≤ Fintype.card V`, the strong metric dimension of
`SimpleGraph.kneserGraph V k` equals `(Fintype.card V).choose k - Fintype.card V / k`. -/
theorem strongMetricDim_kneserGraph {V : Type*} [Fintype V] {k : ℕ}
    (hk : 2 ≤ k) (hn : 3 * k - 1 ≤ Fintype.card V) :
    strongMetricDim (SimpleGraph.kneserGraph V k) =
      (Fintype.card V).choose k - Fintype.card V / k := by
  classical
  have hconn := connected_kneserGraph (V := V) (k := k) (by omega) (by omega)
  rw [strongMetricDim_eq_card_sub_indepNum hconn, strongResolvingGraph_kneserGraph hk hn,
    SimpleGraph.card_finset_card_eq, SimpleGraph.indepNum_compl,
    SimpleGraph.cliqueNum_kneserGraph (by omega)]

/-- Specialization of `strongMetricDim_kneserGraph` to `Fin n`. -/
theorem strongMetricDim_kneserGraph_fin {n k : ℕ} (hk : 2 ≤ k) (hn : 3 * k - 1 ≤ n) :
    strongMetricDim (SimpleGraph.kneserGraph (Fin n) k) = n.choose k - n / k := by
  simpa using strongMetricDim_kneserGraph (V := Fin n) hk (by simpa using hn)

end KneserStrongMetric

end Papers.arxiv_2605_06837
