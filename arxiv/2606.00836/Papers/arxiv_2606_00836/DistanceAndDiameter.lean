module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung Nguyen, Tung T. Nguyen, "On gcd-graphs
   over matrix rings", arXiv:2606.00836, https://arxiv.org/abs/2606.00836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2606_00836.RankSum

import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Distances, Connectedness, and Diameter of Matrix Gcd-Graphs

Formalization of Section 3.3 of Dung Nguyen and Tung T. Nguyen,
*On gcd-graphs over matrix rings* (`involve-final.tex`),
establishing the distance formula for non-adjacent matrices, connectedness of nonempty matrix
gcd-graphs, the exact diameter formula, concrete witnessing pairs attaining the diameter, and
explicit numerical examples over $\mathbb{Z}/2\mathbb{Z}$.

## Main declarations

* **Walk-length and rank-sum bridge**: `Matrix.rank_sub_le_length_mul_of_le`,
  `Matrix.rank_sub_le_length_mul_max`, `Matrix.edist_gcdGraph_le_of_rank_le`.
* **Distance between non-adjacent matrices**: `Matrix.edist_gcdGraph_eq_of_not_adj`,
  `Matrix.dist_gcdGraph_eq_of_not_adj`, `Matrix.edist_gcdGraph_strictMono_eq_of_not_adj`,
  `Matrix.dist_gcdGraph_strictMono_eq_of_not_adj`.
* **Connectedness and diameter**: `Matrix.connected_gcdGraph`,
  `Matrix.connected_gcdGraph_strictMono`, `Matrix.ediam_gcdGraph_eq`, `Matrix.diam_gcdGraph_eq`,
  `Matrix.exists_pair_dist_eq_diam_gcdGraph`, `Matrix.ediam_gcdGraph_strictMono_eq`,
  `Matrix.diam_gcdGraph_strictMono_eq`, `Matrix.exists_pair_dist_eq_diam_gcdGraph_strictMono`.
* **Concrete witnesses over `ZMod 2`**:
  `Matrix.diam_gcdGraph_fin_four_zmod_two_singleton_one`,
  `Matrix.diam_gcdGraph_fin_four_zmod_two_singleton_four`.

## Source correspondence

* `involve-final.tex`:
  - Theorem 3.13:
    `Matrix.edist_gcdGraph_eq_of_not_adj`, `Matrix.dist_gcdGraph_eq_of_not_adj`,
    `Matrix.edist_gcdGraph_strictMono_eq_of_not_adj`,
    `Matrix.dist_gcdGraph_strictMono_eq_of_not_adj`.
  - Theorem 3.14:
    `Matrix.connected_gcdGraph`, `Matrix.connected_gcdGraph_strictMono`,
    `Matrix.ediam_gcdGraph_eq`, `Matrix.diam_gcdGraph_eq`,
    `Matrix.exists_pair_dist_eq_diam_gcdGraph`, `Matrix.ediam_gcdGraph_strictMono_eq`,
    `Matrix.diam_gcdGraph_strictMono_eq`, `Matrix.exists_pair_dist_eq_diam_gcdGraph_strictMono`.
-/

@[expose] public section

namespace Papers.arxiv_2606_00836

namespace Matrix

open _root_.Matrix

/-! ### Section 1: Walk-Length and Rank-Sum Bridge -/

section WalkRankBridge

/-- Along any walk `p` from `A` to `B` in `Matrix.gcdGraph n F I`, if every rank in `I` is at
most `M`, then `(B - A).rank ≤ p.length * M`. -/
theorem rank_sub_le_length_mul_of_le {n : ℕ} {F : Type*} [Field F] {I : Set ℕ} {M : ℕ}
    (hIM : ∀ k ∈ I, k ≤ M) {A B : Matrix (Fin n) (Fin n) F}
    (p : (gcdGraph n F I).Walk A B) :
    (B - A).rank ≤ p.length * M := by
  induction p with
  | nil => simp
  | @cons A C B hadj q ih =>
    have hCA : (C - A).rank ≤ M := by
      rw [show C - A = -(A - C) by abel, Matrix.rank_neg]
      exact hIM _ ((gcdGraph_adj I A C).mp hadj).2
    calc
      (B - A).rank = ((B - C) + (C - A)).rank := by rw [sub_add_sub_cancel]
      _ ≤ (B - C).rank + (C - A).rank := Matrix.rank_add_le _ _
      _ ≤ q.length * M + M := add_le_add ih hCA
      _ = (SimpleGraph.Walk.cons hadj q).length * M := by
        rw [SimpleGraph.Walk.length_cons, Nat.succ_mul]

/-- Along any walk `p` from `A` to `B` in `Matrix.gcdGraph n F (I : Set ℕ)` with `I` nonempty,
`(B - A).rank ≤ p.length * I.max' hIne`. -/
theorem rank_sub_le_length_mul_max {n : ℕ} {F : Type*} [Field F] {I : Finset ℕ}
    (hIne : I.Nonempty) {A B : Matrix (Fin n) (Fin n) F}
    (p : (gcdGraph n F (I : Set ℕ)).Walk A B) :
    (B - A).rank ≤ p.length * I.max' hIne :=
  rank_sub_le_length_mul_of_le (fun _ hk ↦ I.le_max' _ hk) p

/-- Upper bound on extended distance in `Matrix.gcdGraph n F I`: if `2 ≤ n`, `k ∈ I`, `k ≤ n`,
`2 ≤ m`, and `(B - A).rank ≤ m * k`, then `(gcdGraph n F I).edist A B ≤ m`. -/
theorem edist_gcdGraph_le_of_rank_le {n m k : ℕ} {F : Type*} [Field F] {I : Set ℕ}
    (hn : 2 ≤ n) (hkI : k ∈ I) (hk : k ≤ n) (hm : 2 ≤ m)
    {A B : Matrix (Fin n) (Fin n) F} (hrank : (B - A).rank ≤ m * k) :
    (gcdGraph n F I).edist A B ≤ m := by
  obtain ⟨f, hf, hsum⟩ := exists_sum_rank_eq_of_le hn hk hm (B - A) hrank
  have hex : ∃ p : (gcdGraph n F I).Walk A B, p.length ≤ m := by
    rw [gcdGraph_def, SimpleGraph.exists_walk_length_le_addCayley_iff_mem]
    refine ⟨List.ofFn f, by rw [List.length_ofFn], fun g hg ↦ ?_, ?_⟩
    · rw [List.mem_ofFn] at hg
      obtain ⟨i, rfl⟩ := hg
      exact Or.inl ((mem_gcdGenSet I (f i)).mpr (by rw [hf i]; exact hkI))
    · rw [List.sum_ofFn, hsum, sub_eq_neg_add]
  obtain ⟨p, hp⟩ := hex
  exact p.edist_le.trans (Nat.cast_le.mpr hp)

end WalkRankBridge

/-! ### Section 2: Distance Between Non-Adjacent Matrices -/

section Distance

private lemma nat_ceil_div_le_iff {r k d : ℕ} (hk : 1 ≤ k) :
    Nat.ceil ((r : ℚ) / (k : ℚ)) ≤ d ↔ r ≤ d * k := by
  have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  rw [Nat.ceil_le, div_le_iff₀ hkpos]
  norm_cast

private lemma dist_eq_of_edist_eq {V : Type*} {G : SimpleGraph V} {u v : V} {m : ℕ}
    (hed : G.edist u v = m) : G.dist u v = m := by
  have hreach : G.Reachable u v := by
    rw [← SimpleGraph.edist_ne_top_iff_reachable, hed]
    exact ENat.natCast_ne_top _
  exact Nat.cast_injective (R := ℕ∞) (hreach.coe_dist_eq_edist.trans hed)

private lemma diam_eq_of_ediam_eq {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hed : G.ediam = m) : G.diam = m := by
  have hne : G.ediam ≠ ⊤ := by
    rw [hed]
    exact ENat.natCast_ne_top _
  exact Nat.cast_injective (R := ℕ∞) ((SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne).trans hed)

private lemma strictMono_image_nonempty {r : ℕ} (hr : 1 ≤ r) (k : Fin r → ℕ) :
    (Finset.univ.image k).Nonempty :=
  ⟨k ⟨0, hr⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private lemma strictMono_image_max' {r : ℕ} (hr : 1 ≤ r) (k : Fin r → ℕ) (hk : StrictMono k)
    (hne : (Finset.univ.image k).Nonempty) :
    (Finset.univ.image k).max' hne = k ⟨r - 1, by omega⟩ := by
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le _ _ _ fun m hm ↦ ?_
    rcases Finset.mem_image.mp hm with ⟨i, -, rfl⟩
    exact hk.monotone (show i ≤ ⟨r - 1, by omega⟩ from Nat.le_pred_of_lt i.2)
  · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-- Extended distance between two distinct non-adjacent matrices `A` and `B` in
`Matrix.gcdGraph n F (I : Set ℕ)`: for `2 ≤ n`, nonempty `I`, and `∀ k ∈ I, 1 ≤ k ∧ k ≤ n`,
`(gcdGraph n F (I : Set ℕ)).edist A B = max 2 ⌈(B - A).rank / I.max' hIne⌉`. -/
theorem edist_gcdGraph_eq_of_not_adj {n : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (I : Finset ℕ) (hIne : I.Nonempty) (hI : ∀ k ∈ I, 1 ≤ k ∧ k ≤ n)
    (A B : Matrix (Fin n) (Fin n) F) (hAB : A ≠ B)
    (hnadj : ¬ (gcdGraph n F (I : Set ℕ)).Adj A B) :
    (gcdGraph n F (I : Set ℕ)).edist A B =
      ↑(max 2 (Nat.ceil (((B - A).rank : ℚ) / (I.max' hIne : ℚ)))) := by
  let kmax := I.max' hIne
  have hkmax_mem : kmax ∈ I := I.max'_mem hIne
  have hkmax_pos : 1 ≤ kmax := (hI kmax hkmax_mem).1
  have hkmax_le : kmax ≤ n := (hI kmax hkmax_mem).2
  let m : ℕ := max 2 (Nat.ceil (((B - A).rank : ℚ) / (kmax : ℚ)))
  refine le_antisymm ?_ ?_
  · have hle : (B - A).rank ≤ m * kmax :=
      (nat_ceil_div_le_iff hkmax_pos).mp (le_max_right 2 _)
    exact edist_gcdGraph_le_of_rank_le hn (Finset.mem_coe.mpr hkmax_mem) hkmax_le
      (le_max_left 2 _) hle
  · rw [SimpleGraph.edist, le_iInf_iff]
    intro p
    rw [Nat.cast_le]
    have hp0 : p.length ≠ 0 := fun h0 ↦ hAB (SimpleGraph.Walk.eq_of_length_eq_zero h0)
    have hp1 : p.length ≠ 1 := fun h1 ↦ hnadj (SimpleGraph.Walk.adj_of_length_eq_one h1)
    have hp2 : 2 ≤ p.length := by omega
    have hpceil : Nat.ceil (((B - A).rank : ℚ) / (kmax : ℚ)) ≤ p.length :=
      (nat_ceil_div_le_iff hkmax_pos).mpr (rank_sub_le_length_mul_max hIne p)
    exact max_le hp2 hpceil

/-- Graph distance between two distinct non-adjacent matrices `A` and `B` in
`Matrix.gcdGraph n F (I : Set ℕ)`: for `2 ≤ n`, nonempty `I`, and `∀ k ∈ I, 1 ≤ k ∧ k ≤ n`,
`(gcdGraph n F (I : Set ℕ)).dist A B = max 2 ⌈(B - A).rank / I.max' hIne⌉`. -/
theorem dist_gcdGraph_eq_of_not_adj {n : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (I : Finset ℕ) (hIne : I.Nonempty) (hI : ∀ k ∈ I, 1 ≤ k ∧ k ≤ n)
    (A B : Matrix (Fin n) (Fin n) F) (hAB : A ≠ B)
    (hnadj : ¬ (gcdGraph n F (I : Set ℕ)).Adj A B) :
    (gcdGraph n F (I : Set ℕ)).dist A B =
      max 2 (Nat.ceil (((B - A).rank : ℚ) / (I.max' hIne : ℚ))) :=
  dist_eq_of_edist_eq (edist_gcdGraph_eq_of_not_adj hn I hIne hI A B hAB hnadj)

/-- Strictly increasing tuple form of `Matrix.edist_gcdGraph_eq_of_not_adj`: for `2 ≤ n`,
`1 ≤ r`, `StrictMono k`, and `∀ i, 1 ≤ k i ∧ k i ≤ n`, the extended distance between distinct
non-adjacent `A` and `B` in `Matrix.gcdGraph n F (Set.range k)` is
`max 2 ⌈(B - A).rank / k ⟨r - 1, _⟩⌉`. -/
theorem edist_gcdGraph_strictMono_eq_of_not_adj {n r : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (hr : 1 ≤ r) (k : Fin r → ℕ) (hk_mono : StrictMono k)
    (hk : ∀ i, 1 ≤ k i ∧ k i ≤ n) (A B : Matrix (Fin n) (Fin n) F) (hAB : A ≠ B)
    (hnadj : ¬ (gcdGraph n F (Set.range k)).Adj A B) :
    (gcdGraph n F (Set.range k)).edist A B =
      ↑(max 2 (Nat.ceil (((B - A).rank : ℚ) / (k ⟨r - 1, by omega⟩ : ℚ)))) := by
  let I : Finset ℕ := Finset.univ.image k
  have hcoe : (I : Set ℕ) = Set.range k := by simp [I]
  have hIne : I.Nonempty := strictMono_image_nonempty hr k
  have hI : ∀ m ∈ I, 1 ≤ m ∧ m ≤ n := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, -, rfl⟩
    exact hk i
  rw [← hcoe] at hnadj ⊢
  rw [edist_gcdGraph_eq_of_not_adj hn I hIne hI A B hAB hnadj,
    strictMono_image_max' hr k hk_mono hIne]

/-- Strictly increasing tuple form of `Matrix.dist_gcdGraph_eq_of_not_adj`: for `2 ≤ n`, `1 ≤ r`,
`StrictMono k`, and `∀ i, 1 ≤ k i ∧ k i ≤ n`, the distance between distinct non-adjacent `A` and
`B` in `Matrix.gcdGraph n F (Set.range k)` is `max 2 ⌈(B - A).rank / k ⟨r - 1, _⟩⌉`. -/
theorem dist_gcdGraph_strictMono_eq_of_not_adj {n r : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (hr : 1 ≤ r) (k : Fin r → ℕ) (hk_mono : StrictMono k)
    (hk : ∀ i, 1 ≤ k i ∧ k i ≤ n) (A B : Matrix (Fin n) (Fin n) F) (hAB : A ≠ B)
    (hnadj : ¬ (gcdGraph n F (Set.range k)).Adj A B) :
    (gcdGraph n F (Set.range k)).dist A B =
      max 2 (Nat.ceil (((B - A).rank : ℚ) / (k ⟨r - 1, by omega⟩ : ℚ))) :=
  dist_eq_of_edist_eq (edist_gcdGraph_strictMono_eq_of_not_adj hn hr k hk_mono hk A B hAB hnadj)

end Distance

/-! ### Section 3: Connectedness and Diameter of Matrix Gcd-Graphs -/

section ConnectedAndDiameter

/-- Every matrix gcd-graph `Matrix.gcdGraph n F (I : Set ℕ)` with `2 ≤ n`, nonempty `I`, and
`∀ k ∈ I, 1 ≤ k ∧ k ≤ n` is connected. -/
theorem connected_gcdGraph {n : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (I : Finset ℕ) (hIne : I.Nonempty) (hI : ∀ k ∈ I, 1 ≤ k ∧ k ≤ n) :
    (gcdGraph n F (I : Set ℕ)).Connected := by
  refine ⟨fun A B ↦ ?_⟩
  let kmax := I.max' hIne
  have hkmax_mem : kmax ∈ I := I.max'_mem hIne
  have hkmax_pos : 1 ≤ kmax := (hI kmax hkmax_mem).1
  have hkmax_le : kmax ≤ n := (hI kmax hkmax_mem).2
  let m : ℕ := max 2 (B - A).rank
  have hrank : (B - A).rank ≤ m * kmax :=
    (le_max_right 2 _).trans (Nat.le_mul_of_pos_right m hkmax_pos)
  have hed : (gcdGraph n F (I : Set ℕ)).edist A B ≤ m :=
    edist_gcdGraph_le_of_rank_le hn (Finset.mem_coe.mpr hkmax_mem) hkmax_le
      (le_max_left 2 _) hrank
  exact SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top m) hed)

/-- Strictly increasing tuple form of `Matrix.connected_gcdGraph`: for `2 ≤ n`, `1 ≤ r`,
`StrictMono k`, and `∀ i, 1 ≤ k i ∧ k i ≤ n`, `Matrix.gcdGraph n F (Set.range k)` is connected.
-/
theorem connected_gcdGraph_strictMono {n r : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (hr : 1 ≤ r) (k : Fin r → ℕ) (hk_mono : StrictMono k)
    (hk : ∀ i, 1 ≤ k i ∧ k i ≤ n) :
    (gcdGraph n F (Set.range k)).Connected := by
  refine ⟨fun A B ↦ ?_⟩
  by_cases hAB : A = B
  · subst hAB
    exact SimpleGraph.Reachable.refl A
  · by_cases hadj : (gcdGraph n F (Set.range k)).Adj A B
    · exact hadj.reachable
    · have hed := edist_gcdGraph_strictMono_eq_of_not_adj hn hr k hk_mono hk A B hAB hadj
      rw [← SimpleGraph.edist_ne_top_iff_reachable, hed]
      exact ENat.natCast_ne_top _

private lemma max_two_ceil_sdiff_Icc_eq {n : ℕ} (hn : 2 ≤ n) {I : Finset ℕ} (hIne : I.Nonempty)
    (hI : ∀ k ∈ I, 1 ≤ k ∧ k ≤ n) (hJne : (Finset.Icc 1 n \ I).Nonempty) :
    max 2 (Nat.ceil (((Finset.Icc 1 n \ I).max' hJne : ℚ) / (I.max' hIne : ℚ))) =
      max 2 (Nat.ceil ((n : ℚ) / (I.max' hIne : ℚ))) := by
  set kmax := I.max' hIne
  set kstar := (Finset.Icc 1 n \ I).max' hJne
  have hkmax_mem : kmax ∈ I := I.max'_mem hIne
  have hkmax_pos : 1 ≤ kmax := (hI kmax hkmax_mem).1
  have hkmax_le : kmax ≤ n := (hI kmax hkmax_mem).2
  have hkstar_mem : kstar ∈ Finset.Icc 1 n \ I := Finset.max'_mem _ hJne
  have hkstar_le : kstar ≤ n := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkstar_mem).1).2
  rcases eq_or_lt_of_le hkmax_le with hEq | hLt
  · have hkmax_q : (0 : ℚ) < (kmax : ℚ) := Nat.cast_pos.mpr hkmax_pos
    have h1 : Nat.ceil ((n : ℚ) / (kmax : ℚ)) = 1 := by
      rw [← hEq, div_self hkmax_q.ne', Nat.ceil_one]
    have h2 : Nat.ceil ((kstar : ℚ) / (kmax : ℚ)) ≤ 1 := by
      rw [nat_ceil_div_le_iff hkmax_pos, one_mul, hEq]
      exact hkstar_le
    rw [h1]
    omega
  · have hn_not_mem : n ∉ I := fun hnI ↦ Nat.not_le_of_lt hLt (I.le_max' n hnI)
    have hn_mem : n ∈ Finset.Icc 1 n \ I :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hn_not_mem⟩
    have hkstar_eq : kstar = n := le_antisymm hkstar_le (Finset.le_max' _ n hn_mem)
    rw [hkstar_eq]

private lemma exists_pair_edist_eq_max_two_ceil {n : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (I : Finset ℕ) (hIne : I.Nonempty) (hI : ∀ k ∈ I, 1 ≤ k ∧ k ≤ n)
    (hJne : (Finset.Icc 1 n \ I).Nonempty) :
    ∃ A B : Matrix (Fin n) (Fin n) F,
      (B - A).rank = (Finset.Icc 1 n \ I).max' hJne ∧
        (gcdGraph n F (I : Set ℕ)).edist A B =
          ↑(max 2 (Nat.ceil ((n : ℚ) / (I.max' hIne : ℚ)))) := by
  let kstar := (Finset.Icc 1 n \ I).max' hJne
  have hkstar_mem : kstar ∈ Finset.Icc 1 n \ I := Finset.max'_mem _ hJne
  have hkstar_icc := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkstar_mem).1
  have hkstar_not : kstar ∉ I := (Finset.mem_sdiff.mp hkstar_mem).2
  let A : Matrix (Fin n) (Fin n) F := 0
  let B : Matrix (Fin n) (Fin n) F := rankNormalForm F n n kstar
  have hrank : (B - A).rank = kstar := by
    rw [sub_zero, rankNormalForm_rank (le_min hkstar_icc.2 hkstar_icc.2)]
  have hAB : A ≠ B := by
    intro hEq
    rw [← hEq, sub_self, Matrix.rank_zero] at hrank
    omega
  have hnadj : ¬ (gcdGraph n F (I : Set ℕ)).Adj A B := by
    rw [gcdGraph_adj]
    intro ⟨_, hmem⟩
    rw [show A - B = -(B - A) by abel, Matrix.rank_neg, hrank] at hmem
    exact hkstar_not (Finset.mem_coe.mp hmem)
  refine ⟨A, B, hrank, ?_⟩
  rw [edist_gcdGraph_eq_of_not_adj hn I hIne hI A B hAB hnadj, hrank,
    max_two_ceil_sdiff_Icc_eq hn hIne hI hJne]

/-- Extended diameter of a non-empty, non-complete matrix gcd-graph
`Matrix.gcdGraph n F (I : Set ℕ)`: for `2 ≤ n`, `1 ≤ I.card`, `I.card ≤ n - 1`, and
`∀ k ∈ I, 1 ≤ k ∧ k ≤ n`, `(gcdGraph n F (I : Set ℕ)).ediam = ↑(max 2 ⌈n / I.max' _⌉)`. -/
theorem ediam_gcdGraph_eq {n : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (I : Finset ℕ) (hI_card_pos : 1 ≤ I.card) (hI_card_lt : I.card ≤ n - 1)
    (hI : ∀ k ∈ I, 1 ≤ k ∧ k ≤ n) :
    (gcdGraph n F (I : Set ℕ)).ediam =
      ↑(max 2 (Nat.ceil ((n : ℚ) / (I.max' (Finset.card_pos.mp hI_card_pos) : ℚ)))) := by
  let hIne : I.Nonempty := Finset.card_pos.mp hI_card_pos
  let kmax := I.max' hIne
  have hkmax_mem : kmax ∈ I := I.max'_mem hIne
  have hkmax_pos : 1 ≤ kmax := (hI kmax hkmax_mem).1
  have hkmax_le : kmax ≤ n := (hI kmax hkmax_mem).2
  let M : ℕ := max 2 (Nat.ceil ((n : ℚ) / (kmax : ℚ)))
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.ediam_le_of_edist_le fun X Y ↦ ?_
    have hle : (Y - X).rank ≤ M * kmax :=
      (Y - X).rank_le_height.trans ((nat_ceil_div_le_iff hkmax_pos).mp (le_max_right 2 _))
    exact edist_gcdGraph_le_of_rank_le hn (Finset.mem_coe.mpr hkmax_mem) hkmax_le
      (le_max_left 2 _) hle
  · have hJne : (Finset.Icc 1 n \ I).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcard
      omega
    obtain ⟨A, B, -, hed⟩ := exists_pair_edist_eq_max_two_ceil (F := F) hn I hIne hI hJne
    exact hed ▸ SimpleGraph.edist_le_ediam

/-- Diameter of a non-empty, non-complete matrix gcd-graph `Matrix.gcdGraph n F (I : Set ℕ)`:
for `2 ≤ n`, `1 ≤ I.card`, `I.card ≤ n - 1`, and `∀ k ∈ I, 1 ≤ k ∧ k ≤ n`,
`(gcdGraph n F (I : Set ℕ)).diam = max 2 ⌈n / I.max' _⌉`. -/
theorem diam_gcdGraph_eq {n : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (I : Finset ℕ) (hI_card_pos : 1 ≤ I.card) (hI_card_lt : I.card ≤ n - 1)
    (hI : ∀ k ∈ I, 1 ≤ k ∧ k ≤ n) :
    (gcdGraph n F (I : Set ℕ)).diam =
      max 2 (Nat.ceil ((n : ℚ) / (I.max' (Finset.card_pos.mp hI_card_pos) : ℚ))) :=
  diam_eq_of_ediam_eq (ediam_gcdGraph_eq hn I hI_card_pos hI_card_lt hI)

/-- Existence of a diameter-attaining pair whose difference has rank equal to the largest positive
integer `≤ n` outside `I`: for `2 ≤ n`, `1 ≤ I.card`, `I.card ≤ n - 1`, and
`∀ k ∈ I, 1 ≤ k ∧ k ≤ n`, there exist `A, B` with `(B - A).rank = (Finset.Icc 1 n \ I).max' _`
and `(gcdGraph n F (I : Set ℕ)).dist A B = (gcdGraph n F (I : Set ℕ)).diam`. -/
theorem exists_pair_dist_eq_diam_gcdGraph {n : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (I : Finset ℕ) (hI_card_pos : 1 ≤ I.card) (hI_card_lt : I.card ≤ n - 1)
    (hI : ∀ k ∈ I, 1 ≤ k ∧ k ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) F,
      (B - A).rank =
        (Finset.Icc 1 n \ I).max' (by
          rw [Finset.sdiff_nonempty]
          intro hsub
          have hcard := Finset.card_le_card hsub
          rw [Nat.card_Icc] at hcard
          omega) ∧
        (gcdGraph n F (I : Set ℕ)).dist A B = (gcdGraph n F (I : Set ℕ)).diam := by
  have hIne : I.Nonempty := Finset.card_pos.mp hI_card_pos
  have hJne : (Finset.Icc 1 n \ I).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  obtain ⟨A, B, hrank, hed⟩ := exists_pair_edist_eq_max_two_ceil (F := F) hn I hIne hI hJne
  refine ⟨A, B, hrank, ?_⟩
  rw [diam_gcdGraph_eq hn I hI_card_pos hI_card_lt hI, dist_eq_of_edist_eq hed]

/-- Strictly increasing tuple form of `Matrix.ediam_gcdGraph_eq`: for `2 ≤ n`, `1 ≤ r`,
`r ≤ n - 1`, `StrictMono k`, and `∀ i, 1 ≤ k i ∧ k i ≤ n`,
`(gcdGraph n F (Set.range k)).ediam = ↑(max 2 ⌈n / k ⟨r - 1, _⟩⌉)`. -/
theorem ediam_gcdGraph_strictMono_eq {n r : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1)
    (k : Fin r → ℕ) (hk_mono : StrictMono k) (hk : ∀ i, 1 ≤ k i ∧ k i ≤ n) :
    (gcdGraph n F (Set.range k)).ediam =
      ↑(max 2 (Nat.ceil ((n : ℚ) / (k ⟨r - 1, by omega⟩ : ℚ)))) := by
  let I : Finset ℕ := Finset.univ.image k
  have hcoe : (I : Set ℕ) = Set.range k := by simp [I]
  have hcard : I.card = r := by
    rw [Finset.card_image_of_injective _ hk_mono.injective, Finset.card_univ, Fintype.card_fin]
  have hI_card_pos : 1 ≤ I.card := hcard.symm ▸ hr1
  have hI_card_lt : I.card ≤ n - 1 := hcard.symm ▸ hrn
  have hI : ∀ m ∈ I, 1 ≤ m ∧ m ≤ n := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, -, rfl⟩
    exact hk i
  rw [← hcoe, ediam_gcdGraph_eq hn I hI_card_pos hI_card_lt hI,
    strictMono_image_max' hr1 k hk_mono (Finset.card_pos.mp hI_card_pos)]

/-- Strictly increasing tuple form of `Matrix.diam_gcdGraph_eq`: for `2 ≤ n`, `1 ≤ r`,
`r ≤ n - 1`, `StrictMono k`, and `∀ i, 1 ≤ k i ∧ k i ≤ n`,
`(gcdGraph n F (Set.range k)).diam = max 2 ⌈n / k ⟨r - 1, _⟩⌉`. -/
theorem diam_gcdGraph_strictMono_eq {n r : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1)
    (k : Fin r → ℕ) (hk_mono : StrictMono k) (hk : ∀ i, 1 ≤ k i ∧ k i ≤ n) :
    (gcdGraph n F (Set.range k)).diam =
      max 2 (Nat.ceil ((n : ℚ) / (k ⟨r - 1, by omega⟩ : ℚ))) :=
  diam_eq_of_ediam_eq (ediam_gcdGraph_strictMono_eq hn hr1 hrn k hk_mono hk)

/-- Strictly increasing tuple form of `Matrix.exists_pair_dist_eq_diam_gcdGraph`: for `2 ≤ n`,
`1 ≤ r`, `r ≤ n - 1`, `StrictMono k`, and `∀ i, 1 ≤ k i ∧ k i ≤ n`, there exist `A, B` with
`(B - A).rank` equal to the largest positive integer `≤ n` outside `Set.range k` and
`(gcdGraph n F (Set.range k)).dist A B = (gcdGraph n F (Set.range k)).diam`. -/
theorem exists_pair_dist_eq_diam_gcdGraph_strictMono {n r : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1)
    (k : Fin r → ℕ) (hk_mono : StrictMono k) (hk : ∀ i, 1 ≤ k i ∧ k i ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) F,
      (B - A).rank =
        (Finset.Icc 1 n \ Finset.univ.image k).max' (by
          rw [Finset.sdiff_nonempty]
          intro hsub
          have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
          rw [Nat.card_Icc, Finset.card_univ, Fintype.card_fin] at hcard
          omega) ∧
        (gcdGraph n F (Set.range k)).dist A B = (gcdGraph n F (Set.range k)).diam := by
  let I : Finset ℕ := Finset.univ.image k
  have hcoe : (I : Set ℕ) = Set.range k := by simp [I]
  have hcard : I.card = r := by
    rw [Finset.card_image_of_injective _ hk_mono.injective, Finset.card_univ, Fintype.card_fin]
  have hI_card_pos : 1 ≤ I.card := hcard.symm ▸ hr1
  have hI_card_lt : I.card ≤ n - 1 := hcard.symm ▸ hrn
  have hI : ∀ m ∈ I, 1 ≤ m ∧ m ≤ n := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, -, rfl⟩
    exact hk i
  rw [← hcoe]
  exact exists_pair_dist_eq_diam_gcdGraph hn I hI_card_pos hI_card_lt hI

end ConnectedAndDiameter

/-! ### Section 4: Concrete Witnesses over ZMod 2 -/

section Witnesses

/-- Concrete diameter witness: `Matrix.gcdGraph 4 (ZMod 2) {1}` has diameter `4`. -/
theorem diam_gcdGraph_fin_four_zmod_two_singleton_one :
    (gcdGraph 4 (ZMod 2) {1}).diam = 4 := by
  rw [← Finset.coe_singleton 1,
    diam_gcdGraph_eq (by omega) {1} (by simp) (by simp)
      (fun k hk ↦ by simp only [Finset.mem_singleton] at hk; omega),
    Finset.max'_singleton]
  norm_num

/-- Concrete diameter witness: `Matrix.gcdGraph 4 (ZMod 2) {4}` has diameter `2`. -/
theorem diam_gcdGraph_fin_four_zmod_two_singleton_four :
    (gcdGraph 4 (ZMod 2) {4}).diam = 2 := by
  rw [← Finset.coe_singleton 4,
    diam_gcdGraph_eq (by omega) {4} (by simp) (by simp)
      (fun k hk ↦ by simp only [Finset.mem_singleton] at hk; omega),
    Finset.max'_singleton]
  norm_num

end Witnesses

end Matrix

end Papers.arxiv_2606_00836
