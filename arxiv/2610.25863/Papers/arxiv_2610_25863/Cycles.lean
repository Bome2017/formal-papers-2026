module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Togni, "On Multi-label radio
   Labelings of Graphs", arXiv:2610.25863v2, https://arxiv.org/abs/2610.25863. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RadioLabeling
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Papers.arxiv_2610_25863.Paths

/-!
# Multi-Label Radio Labelings of Cycles (Section 4)

Formalization of the cycle-graph `(m, 2)`-radio labeling bounds and constructions in Section 4 of
Olivier Togni, *On Multi-label radio Labelings of Graphs* (`arXiv:2610.25863v2`), stated on
canonical
`SimpleGraph.cycleGraph` carriers under standard Lean axioms. In addition to the modular upper-bound
construction on `C_{5p}`, we supply a boundary-free cyclic block and 7-window lower-bound proof
establishing `5 * m - 1 ≤ (cycleGraph n).multiRadioNumber m 2` for all `n ≥ 5` and `m ≥ 1`.

## Main declarations

* `Papers.arxiv_2610_25863.cycleGraph_block_card_sum_le` and
  `Papers.arxiv_2610_25863.cycleGraph_blockZero_card_sum_le`: exact boundary-free cyclic block
  bounds `∑ i : Fin n, (ℓ i ∩ [b, b + 4]).card ≤ n` and
  `7 * ∑ i : Fin n, (ℓ i ∩ {0, 1, 2, 3}).card ≤ 6 * n` for `(m, 2)`-radio labelings of
  `cycleGraph n` (`n ≥ 5`).
* `Papers.arxiv_2610_25863.cycleGraph_multiRadioNumber_two_ge`: universal cycle lower bound
  `5 * m - 1 ≤ (cycleGraph n).multiRadioNumber m 2` for all `n ≥ 5` and `m ≥ 1`.
* `Papers.arxiv_2610_25863.cycleGraph_mul_five_multiRadioNumber_two_le` and
  `Papers.arxiv_2610_25863.cycleGraph_mul_five_multiRadioNumber_two`: modular upper bound and
  exact evaluation `(cycleGraph (5 * p)).multiRadioNumber m 2 = 5 * m - 1` for all `m ≥ 1` and
  `p ≥ 1`.
* `Papers.arxiv_2610_25863.tableTwoSeqFive`, `Papers.arxiv_2610_25863.tableTwoSeqEight`,
  `Papers.arxiv_2610_25863.isMultiRadioLabeling_tableTwoSeqFive`, and
  `Papers.arxiv_2610_25863.isMultiRadioLabeling_tableTwoSeqEight`: the length-5 and length-8
  `(m, 2)`-radio labelings of `cycleGraph 5` and `cycleGraph 8` with span at most `5 * m` for
  `2 ≤ m ≤ 4`.
* `Papers.arxiv_2610_25863.exists_eq_five_mul_add_eight_mul`,
  `Papers.arxiv_2610_25863.cycleBlockConcat`, and
  `Papers.arxiv_2610_25863.cycleGraph_multiRadioNumber_two_le_five_mul`: Frobenius
  decomposition `n = 5 * a + 8 * b` for `n ≥ 28`, block concatenation along `cycleGraph`, and the
  upper bound `(cycleGraph n).multiRadioNumber m 2 ≤ 5 * m` for `2 ≤ m ≤ 4` and `n ≥ 28`.
* `Papers.arxiv_2610_25863.cycleGraph_multiRadioNumber_two_bounds`: two-sided sandwich
  `5 * m - 1 ≤ (cycleGraph n).multiRadioNumber m 2 ≤ 5 * m` for `2 ≤ m ≤ 4` and `n ≥ 28`,
  together with concrete exactness and Frobenius-sharpness witnesses.

## Source correspondence

* `mlcol2.tex` (`arXiv:2610.25863v2`), Section 4, lines 479–542:
  - Proposition at lines 480–483 (`\lambda_2^m(C_{5p}) = 5m - 1` and `\lambda_2^m(C_n) \le 5m`
    for `2 \le m \le 4`, `n \ge 28`).
  - Proof of the `C_{5p}` modular labeling at lines 484–485.
  - Block-concatenation argument on `C_n` (`n = 5i + 8j`, `n \ge 28`) at line 487.
  - Table `\label{tbm2}` at lines 489–541 (`(m, 2)`-radio labelings of `C_5` and `C_8` for
    `m \in \{2, 3, 4\}`).
-/

public section

namespace Papers.arxiv_2610_25863

open SimpleGraph

/-! ### 1. Cyclic Shifts and `(m, 2)`-Radio Characterization on `cycleGraph` -/

private def cycShift {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (k : ℕ) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩

@[simp]
private lemma cycShift_val {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (k : ℕ) :
    (cycShift hn i k).val = (i.val + k) % n := rfl

private lemma cycShift_add {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (k₁ k₂ : ℕ) :
    cycShift hn (cycShift hn i k₁) k₂ = cycShift hn i (k₁ + k₂) :=
  Fin.ext (by simp [Nat.mod_add_mod, Nat.add_assoc])

private lemma add_sub_mod_eq_mul {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    k + (n - k % n) = n * (k / n + 1) := by
  have hlt : k % n < n := Nat.mod_lt k hn
  have hdiv : n * (k / n) + k % n = k := Nat.div_add_mod k n
  rw [Nat.mul_add, Nat.mul_one]
  omega

private def cycShiftEquiv {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : Fin n ≃ Fin n where
  toFun i := cycShift hn i k
  invFun i := cycShift hn i (n - k % n)
  left_inv i := by
    dsimp only
    rw [cycShift_add, add_sub_mod_eq_mul hn k]
    exact Fin.ext (by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt])
  right_inv i := by
    dsimp only
    rw [cycShift_add, Nat.add_comm, add_sub_mod_eq_mul hn k]
    exact Fin.ext (by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt])

private lemma cycShift_injective {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Function.Injective (fun i : Fin n ↦ cycShift hn i k) :=
  (cycShiftEquiv hn k).injective

private lemma sum_cycShift {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (f : Fin n → ℕ) :
    (∑ i : Fin n, f (cycShift hn i k)) = ∑ i : Fin n, f i :=
  Equiv.sum_comp (cycShiftEquiv hn k) f

private lemma cycShift_ne_self {n : ℕ} (hn : 1 ≤ n) (i : Fin n) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) : cycShift hn i k ≠ i := by
  intro heq
  have hval : (i.val + k) % n = i.val := congrArg Fin.val heq
  by_cases hlt : i.val + k < n
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have hlt2 : i.val + k - n < n := by have := i.isLt; omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at hval
    omega

private lemma cycleGraph_adj_iff_cycShift {n : ℕ} (hn : 2 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔
      v = cycShift (by omega) u 1 ∨ u = cycShift (by omega) v 1 := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hshift : ∀ x : Fin (n' + 2), cycShift (by omega) x 1 = x + 1 := fun x ↦
    Fin.ext (by simp [Fin.val_add])
  rw [hshift u, hshift v, cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add,
    add_comm 1 v, add_comm 1 u, or_comm]

private lemma cycleGraph_edist_cycShift_one_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (cycleGraph n).edist i (cycShift (by omega) i 1) ≤ 1 := by
  have hadj : (cycleGraph n).Adj i (cycShift (by omega) i 1) :=
    (cycleGraph_adj_iff_cycShift hn i _).mpr (Or.inl rfl)
  exact (edist_eq_one_iff_adj.mpr hadj).le

private lemma cycleGraph_edist_cycShift_two_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (cycleGraph n).edist i (cycShift (by omega) i 2) ≤ 2 := by
  have h1 := cycleGraph_edist_cycShift_one_le hn i
  have h2 := cycleGraph_edist_cycShift_one_le hn (cycShift (by omega) i 1)
  rw [cycShift_add] at h2
  calc (cycleGraph n).edist i (cycShift (by omega) i 2)
      ≤ (cycleGraph n).edist i (cycShift (by omega) i 1) +
          (cycleGraph n).edist (cycShift (by omega) i 1) (cycShift (by omega) i 2) :=
        SimpleGraph.edist_triangle
    _ ≤ (1 : ℕ∞) + (1 : ℕ∞) := add_le_add h1 h2
    _ = (2 : ℕ∞) := by norm_num

private lemma isMultiRadioLabeling_cycleGraph_two_iff {n m : ℕ} (hn : 3 ≤ n)
    {ℓ : Fin n → Finset ℕ} :
    (cycleGraph n).IsMultiRadioLabeling m 2 ℓ ↔
      (∀ v : Fin n, (ℓ v).card = m) ∧
      (∀ v : Fin n, Nat.IsFinsetSeparated 3 (ℓ v)) ∧
      (∀ v : Fin n, Nat.IsFinsetPairSeparated 2 (ℓ v) (ℓ (cycShift (by omega) v 1))) ∧
      (∀ v : Fin n, Nat.IsFinsetPairSeparated 1 (ℓ v) (ℓ (cycShift (by omega) v 2))) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  refine ⟨fun hℓ ↦ ⟨hℓ.card_eq, hℓ.isFinsetSeparated, fun v ↦ ?_, fun v ↦ ?_⟩, ?_⟩
  · exact hℓ.isFinsetPairSeparated_of_edist_le (d := 1)
      (cycShift_ne_self hn1 v (by decide) (by omega)).symm
      (cycleGraph_edist_cycShift_one_le hn2 v)
  · exact hℓ.isFinsetPairSeparated_of_edist_le (d := 2)
      (cycShift_ne_self hn1 v (by decide) (by omega)).symm
      (cycleGraph_edist_cycShift_two_le hn2 v)
  · rintro ⟨hcard, hself, hadj, hd2⟩
    refine isMultiRadioLabeling_iff.mpr ⟨hcard, fun x y cx hx cy hy hne ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy
      have hcne : cx ≠ cy := fun h ↦ hne (Prod.ext rfl h)
      have hsep := Nat.isIntSeparated_iff.mp
        ((Nat.isFinsetSeparated_iff.mp (hself x)) cx hx cy hy hcne)
      exact le_add_of_le_right (Nat.cast_le.mpr hsep)
    · by_cases h3 : (3 : ℕ∞) ≤ (cycleGraph n).edist x y
      · exact h3.trans le_self_add
      · obtain ⟨p, hp⟩ := (preconnected_cycleGraph (n := n) x y).exists_walk_length_eq_edist
        have hlen : p.length < 3 := by
          by_contra hge
          apply h3
          rw [← hp]
          exact Nat.cast_le.mpr (Nat.le_of_not_lt hge)
        match p with
        | .nil => exact False.elim (hxy rfl)
        | .cons hstep .nil =>
          have hed : (cycleGraph n).edist x y = 1 := by rw [← hp]; rfl
          rw [hed]
          rcases (cycleGraph_adj_iff_cycShift hn2 x y).mp hstep with rfl | rfl
          · have hsep := Nat.isIntSeparated_iff.mp
              ((Nat.isFinsetPairSeparated_iff.mp (hadj x)) cx hx cy hy)
            exact_mod_cast Nat.add_le_add_left hsep 1
          · have hsep := Nat.isIntSeparated_iff.mp
              ((Nat.isFinsetPairSeparated_iff.mp (hadj y).symm) cx hx cy hy)
            exact_mod_cast Nat.add_le_add_left hsep 1
        | .cons hstep1 (.cons hstep2 .nil) =>
          have hed : (cycleGraph n).edist x y = 2 := by rw [← hp]; rfl
          rw [hed]
          rcases (cycleGraph_adj_iff_cycShift hn2 x _).mp hstep1 with hz | hx_eq <;>
            rcases (cycleGraph_adj_iff_cycShift hn2 _ y).mp hstep2 with hy_eq | hz'
          · rw [hz, cycShift_add] at hy_eq
            subst hy_eq
            have hsep := Nat.isIntSeparated_iff.mp
              ((Nat.isFinsetPairSeparated_iff.mp (hd2 x)) cx hx cy hy)
            exact_mod_cast Nat.add_le_add_left hsep 2
          · rw [hz] at hz'
            exact False.elim (hxy (cycShift_injective hn1 1 hz'))
          · rw [hx_eq, hy_eq] at hxy
            exact False.elim (hxy rfl)
          · rw [hz', cycShift_add] at hx_eq
            subst hx_eq
            have hsep := Nat.isIntSeparated_iff.mp
              ((Nat.isFinsetPairSeparated_iff.mp (hd2 y).symm) cx hx cy hy)
            exact_mod_cast Nat.add_le_add_left hsep 2
        | .cons _ (.cons _ (.cons _ q)) =>
          simp only [Walk.length_cons] at hlen
          omega

/-! ### 2. Boundary-Free Cyclic Block Bounds and Universal Cycle Lower Bound -/

private lemma sep3_block_card_le_two {b : ℕ} {X : Finset ℕ} (hself : Nat.IsFinsetSeparated 3 X) :
    (X ∩ Finset.Icc b (b + 4)).card ≤ 2 := by
  set S := X ∩ Finset.Icc b (b + 4)
  by_cases hne : S.Nonempty
  · have hsep := (hself.subset Finset.inter_subset_left).mul_card_sub_one_le hne
    have hmin : b ≤ S.min' hne :=
      (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.min'_mem S hne)).2).1
    have hmax : S.max' hne ≤ b + 4 :=
      (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.max'_mem S hne)).2).2
    change (S.card - 1) * 3 ≤ S.max' hne - S.min' hne at hsep
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

private lemma sep2_block_of_card_two {b : ℕ} {X Y : Finset ℕ}
    (hself : Nat.IsFinsetSeparated 3 X) (hpair : Nat.IsFinsetPairSeparated 2 X Y)
    (hcard : (X ∩ Finset.Icc b (b + 4)).card = 2) :
    (Y ∩ Finset.Icc b (b + 4)).card ≤ 1 ∧
      (∀ z ∈ Y ∩ Finset.Icc b (b + 4),
        z = b + 2 ∧ b ∈ X ∩ Finset.Icc b (b + 4) ∧ b + 4 ∈ X ∩ Finset.Icc b (b + 4)) := by
  set SX := X ∩ Finset.Icc b (b + 4); set SY := Y ∩ Finset.Icc b (b + 4)
  have hne : SX.Nonempty := Finset.card_pos.mp (by omega)
  let x := SX.min' hne; let y := SX.max' hne
  have hx_mem : x ∈ SX := Finset.min'_mem SX hne
  have hy_mem : y ∈ SX := Finset.max'_mem SX hne
  have hx_lt : x < y := lt_of_le_of_ne (Finset.min'_le SX y hy_mem) fun hEq ↦ by
    have hsub : SX ⊆ {x} := fun z hz ↦ Finset.mem_singleton.mpr (by
      have := Finset.min'_le SX z hz; have := Finset.le_max' SX z hz; omega)
    have := (Finset.card_le_card hsub).trans (Finset.card_singleton x).le; omega
  have hsep_xy := Nat.isIntSeparated_iff.mp ((Nat.isFinsetSeparated_iff.mp hself) x
    (Finset.mem_inter.mp hx_mem).1 y (Finset.mem_inter.mp hy_mem).1 hx_lt.ne)
  have hxb : b ≤ x := (Finset.mem_Icc.mp (Finset.mem_inter.mp hx_mem).2).1
  have hyb : y ≤ b + 4 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hy_mem).2).2
  have hp := Nat.isFinsetPairSeparated_iff.mp hpair
  have hz_eq : ∀ z ∈ SY, z = b + 2 ∧ b ∈ SX ∧ b + 4 ∈ SX := fun z hz ↦ by
    have hzb := Finset.mem_Icc.mp (Finset.mem_inter.mp hz).2
    have hzx := Nat.isIntSeparated_iff.mp (hp x (Finset.mem_inter.mp hx_mem).1
      z (Finset.mem_inter.mp hz).1)
    have hzy := Nat.isIntSeparated_iff.mp (hp y (Finset.mem_inter.mp hy_mem).1
      z (Finset.mem_inter.mp hz).1)
    have hxyz : z = b + 2 ∧ x = b ∧ y = b + 4 := by omega
    exact ⟨hxyz.1, hxyz.2.1 ▸ hx_mem, hxyz.2.2 ▸ hy_mem⟩
  have hSY_sub : SY ⊆ {b + 2} := fun z hz ↦ Finset.mem_singleton.mpr (hz_eq z hz).1
  exact ⟨(Finset.card_le_card hSY_sub).trans (Finset.card_singleton _).le, hz_eq⟩

private lemma sep_block_dist2_empty {b : ℕ} {X Y Z : Finset ℕ}
    (hself : Nat.IsFinsetSeparated 3 X) (hXY : Nat.IsFinsetPairSeparated 2 X Y)
    (hYZ : Nat.IsFinsetPairSeparated 2 Y Z) (hXZ : Nat.IsFinsetPairSeparated 1 X Z)
    (hcard : (X ∩ Finset.Icc b (b + 4)).card = 2)
    (hYne : (Y ∩ Finset.Icc b (b + 4)).card ≠ 0) :
    (Z ∩ Finset.Icc b (b + 4)).card = 0 := by
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hYne)
  obtain ⟨rfl, hb0, hb4⟩ := (sep2_block_of_card_two hself hXY hcard).2 z hz
  have hpYZ := Nat.isFinsetPairSeparated_iff.mp hYZ
  have hpXZ := Nat.isFinsetPairSeparated_iff.mp hXZ
  suffices Z ∩ Finset.Icc b (b + 4) = ∅ by simp [this]
  refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
  have hwb := Finset.mem_Icc.mp (Finset.mem_inter.mp hw).2
  have h1 := Nat.isIntSeparated_iff.mp
    (hpYZ (b + 2) (Finset.mem_inter.mp hz).1 w (Finset.mem_inter.mp hw).1)
  have h2 := Nat.isIntSeparated_iff.mp
    (hpXZ b (Finset.mem_inter.mp hb0).1 w (Finset.mem_inter.mp hw).1)
  have h3 := Nat.isIntSeparated_iff.mp
    (hpXZ (b + 4) (Finset.mem_inter.mp hb4).1 w (Finset.mem_inter.mp hw).1)
  omega

/-- Boundary-free cyclic 5-integer block bound: for any `n ≥ 5`, any `(m, 2)`-radio labeling `ℓ`
of `cycleGraph n`, and any block `[b, b + 4]`, the total number of labels in `[b, b + 4]` across
all `n` vertices is at most `n`. -/
theorem cycleGraph_block_card_sum_le {n m b : ℕ} (hn : 5 ≤ n) {ℓ : Fin n → Finset ℕ}
    (hℓ : (cycleGraph n).IsMultiRadioLabeling m 2 ℓ) :
    ∑ i : Fin n, (ℓ i ∩ Finset.Icc b (b + 4)).card ≤ n := by
  classical
  have hn1 : 1 ≤ n := by omega
  obtain ⟨_, hself, hadj, hd2⟩ := (isMultiRadioLabeling_cycleGraph_two_iff (by omega)).mp hℓ
  let a : Fin n → ℕ := fun i ↦ (ℓ i ∩ Finset.Icc b (b + 4)).card
  let A₀ := Finset.univ.filter (fun i : Fin n ↦ a i = 0)
  let A₂ := Finset.univ.filter (fun i : Fin n ↦ a i = 2)
  let uMap : Fin n → Fin n := fun i ↦
    if a (cycShift hn1 i 1) = 0 then cycShift hn1 i 1 else cycShift hn1 i 2
  have huMap_mem : ∀ i ∈ A₂, uMap i ∈ A₀ := fun i hi ↦ by
    have ha2 : a i = 2 := (Finset.mem_filter.mp hi).2
    dsimp only [uMap]; split_ifs with h1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · have h2_eq := cycShift_add hn1 i 1 1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        sep_block_dist2_empty (hself i) (hadj i) (h2_eq ▸ hadj (cycShift hn1 i 1)) (hd2 i) ha2 h1⟩
  have huMap_inj : Set.InjOn uMap (A₂ : Set (Fin n)) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    by_contra hne
    have ha2_1 : a i₁ = 2 := (Finset.mem_filter.mp hi₁).2
    have ha2_2 : a i₂ = 2 := (Finset.mem_filter.mp hi₂).2
    dsimp only [uMap] at heq; split_ifs at heq with hc1 hc2 hc2
    · exact hne (cycShift_injective hn1 1 heq)
    · rw [← cycShift_add hn1 i₂ 1 1] at heq
      have hle1 := (sep2_block_of_card_two (hself i₂) (hadj i₂) ha2_2).1
      rw [← cycShift_injective hn1 1 heq] at hle1; change a i₁ ≤ 1 at hle1; omega
    · rw [← cycShift_add hn1 i₁ 1 1] at heq
      have hle1 := (sep2_block_of_card_two (hself i₁) (hadj i₁) ha2_1).1
      rw [cycShift_injective hn1 1 heq] at hle1; change a i₂ ≤ 1 at hle1; omega
    · exact hne (cycShift_injective hn1 2 heq)
  have hA2_le : A₂.card ≤ A₀.card := Finset.card_le_card_of_injOn uMap huMap_mem huMap_inj
  have hpt : ∀ i : Fin n, a i + (if a i = 0 then 1 else 0) = 1 + (if a i = 2 then 1 else 0) :=
    fun i ↦ by have : a i ≤ 2 := sep3_block_card_le_two (hself i); split_ifs <;> omega
  have hsum_eq : (∑ i : Fin n, a i) + A₀.card = n + A₂.card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _ : Fin n, 1 + ∑ i : Fin n, (if a i = 2 then 1 else 0)
    · rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hpt i
    · simp
  change (∑ i : Fin n, a i) ≤ n; omega

/-- Cyclic 7-window averaging bound on `{0, 1, 2, 3}`: for any `n ≥ 5` and any `(m, 2)`-radio
labeling `ℓ` of `cycleGraph n`, `7 * ∑ i : Fin n, (ℓ i ∩ Finset.range 4).card ≤ 6 * n`. -/
theorem cycleGraph_blockZero_card_sum_le {n m : ℕ} (hn : 5 ≤ n) {ℓ : Fin n → Finset ℕ}
    (hℓ : (cycleGraph n).IsMultiRadioLabeling m 2 ℓ) :
    7 * (∑ i : Fin n, (ℓ i ∩ Finset.range 4).card) ≤ 6 * n := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨_, hself, hadj, hd2⟩ := (isMultiRadioLabeling_cycleGraph_two_iff (by omega)).mp hℓ
  let f : Fin n → ℕ := fun i ↦ (ℓ i ∩ Finset.range 4).card
  have hwin : ∀ i : Fin n, ∑ t : Fin 7, f (cycShift hn1 i t.val) ≤ 6 := by
    intro i
    let S : Fin 7 → Finset ℕ := fun t ↦ ℓ (cycShift hn1 i t.val) ∩ Finset.range 4
    refine blockZero_seven_window_sum_le S (fun _ ↦ Finset.inter_subset_right) ?_ ?_ ?_
    · exact fun t ↦ (hself _).subset Finset.inter_subset_left
    · intro t
      have hstep : cycShift hn1 i t.succ.val = cycShift hn1 (cycShift hn1 i t.castSucc.val) 1 := by
        rw [cycShift_add]; rfl
      have hp := Nat.isFinsetPairSeparated_iff.mp (hadj (cycShift hn1 i t.castSucc.val))
      refine Nat.isFinsetPairSeparated_iff.mpr fun x hx y hy ↦ ?_
      have hy' : y ∈ ℓ (cycShift hn1 (cycShift hn1 i t.castSucc.val) 1) := by
        rw [← hstep]; exact (Finset.mem_inter.mp hy).1
      exact hp x (Finset.mem_inter.mp hx).1 y hy'
    · intro t
      have hstep : cycShift hn1 i t.succ.succ.val =
          cycShift hn1 (cycShift hn1 i t.castSucc.castSucc.val) 2 := by
        rw [cycShift_add]; rfl
      have hp := Nat.isFinsetPairSeparated_iff.mp (hd2 (cycShift hn1 i t.castSucc.castSucc.val))
      refine Nat.isFinsetPairSeparated_iff.mpr fun x hx y hy ↦ ?_
      have hy' : y ∈ ℓ (cycShift hn1 (cycShift hn1 i t.castSucc.castSucc.val) 2) := by
        rw [← hstep]; exact (Finset.mem_inter.mp hy).1
      exact hp x (Finset.mem_inter.mp hx).1 y hy'
  have hdouble : ∑ i : Fin n, ∑ t : Fin 7, f (cycShift hn1 i t.val) = 7 * ∑ i : Fin n, f i := by
    rw [Finset.sum_comm]
    calc ∑ t : Fin 7, ∑ i : Fin n, f (cycShift hn1 i t.val)
        = ∑ _ : Fin 7, ∑ i : Fin n, f i :=
          Finset.sum_congr rfl fun t _ ↦ sum_cycShift hn1 t.val f
      _ = 7 * ∑ i : Fin n, f i := by simp
  calc 7 * ∑ i : Fin n, f i
      = ∑ i : Fin n, ∑ t : Fin 7, f (cycShift hn1 i t.val) := hdouble.symm
    _ ≤ ∑ _ : Fin n, 6 := Finset.sum_le_sum fun i _ ↦ hwin i
    _ = 6 * n := by simp [Nat.mul_comm]

/-- Universal lower bound for the `(m, 2)`-radio number of cycles: for all `n ≥ 5` and `m ≥ 1`,
`5 * m - 1 ≤ (cycleGraph n).multiRadioNumber m 2`. -/
theorem cycleGraph_multiRadioNumber_two_ge {n m : ℕ} (hn : 5 ≤ n) (hm : 1 ≤ m) :
    5 * m - 1 ≤ (cycleGraph n).multiRadioNumber m 2 := by
  by_contra hlt
  obtain ⟨ℓ, hℓ, hbound⟩ := multiRadioNumber_le_iff.mp (by omega :
    (cycleGraph n).multiRadioNumber m 2 ≤ 5 * m - 2)
  have hpart : ∀ i : Fin n, (ℓ i).card = (ℓ i ∩ Finset.range 4).card +
      ∑ j ∈ Finset.range (m - 1), (ℓ i ∩ Finset.Icc (5 * j + 4) (5 * j + 8)).card := by
    intro i
    have hcov : ℓ i = (ℓ i ∩ Finset.range 4) ∪
        (Finset.range (m - 1)).biUnion (fun j ↦ ℓ i ∩ Finset.Icc (5 * j + 4) (5 * j + 8)) := by
      ext c
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_Icc]
      refine ⟨fun hc ↦ ?_, fun h ↦ h.elim And.left fun ⟨_, _, hc, _, _⟩ ↦ hc⟩
      have hclt : c < 5 * m - 1 := by have := hbound i c hc; omega
      exact if hc4 : c < 4 then Or.inl ⟨hc, hc4⟩
        else Or.inr ⟨(c - 4) / 5, by omega, hc, by omega, by omega⟩
    have hdisj0 : Disjoint (ℓ i ∩ Finset.range 4)
        ((Finset.range (m - 1)).biUnion (fun j ↦ ℓ i ∩ Finset.Icc (5 * j + 4) (5 * j + 8))) :=
      Finset.disjoint_left.mpr fun c hc1 hc2 ↦ by
        simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Icc]
          at hc1 hc2
        rcases hc2 with ⟨_, _, _, hc_lo, _⟩; omega
    have hpw : ((Finset.range (m - 1)) : Set ℕ).PairwiseDisjoint
        (fun j ↦ ℓ i ∩ Finset.Icc (5 * j + 4) (5 * j + 8)) :=
      fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun c hc1 hc2 ↦ by
        have h1 := Finset.mem_Icc.mp (Finset.mem_inter.mp hc1).2
        have h2 := Finset.mem_Icc.mp (Finset.mem_inter.mp hc2).2; omega
    conv_lhs => rw [hcov]
    rw [Finset.card_union_of_disjoint hdisj0, Finset.card_biUnion hpw]
  have hsum_all : m * n = (∑ i : Fin n, (ℓ i ∩ Finset.range 4).card) +
      ∑ j ∈ Finset.range (m - 1),
        (∑ i : Fin n, (ℓ i ∩ Finset.Icc (5 * j + 4) (5 * j + 8)).card) := by
    calc m * n = ∑ _ : Fin n, m := by simp [Nat.mul_comm]
      _ = ∑ i : Fin n, (ℓ i).card := Finset.sum_congr rfl fun i _ ↦ (hℓ.card_eq i).symm
      _ = (∑ i : Fin n, (ℓ i ∩ Finset.range 4).card) +
            ∑ i : Fin n, ∑ j ∈ Finset.range (m - 1),
              (ℓ i ∩ Finset.Icc (5 * j + 4) (5 * j + 8)).card := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hpart i
      _ = _ := by rw [Finset.sum_comm]
  have hB0 : ∑ i : Fin n, (ℓ i ∩ Finset.range 4).card ≤ n - 1 := by
    have := cycleGraph_blockZero_card_sum_le hn hℓ; omega
  have hBj : ∑ j ∈ Finset.range (m - 1),
      (∑ i : Fin n, (ℓ i ∩ Finset.Icc (5 * j + 4) (5 * j + 8)).card) ≤ (m - 1) * n := by
    calc _ ≤ ∑ _ ∈ Finset.range (m - 1), n := Finset.sum_le_sum fun j _ ↦ by
            have heq : 5 * j + 4 + 4 = 5 * j + 8 := by omega
            simpa only [heq] using cycleGraph_block_card_sum_le (b := 5 * j + 4) hn hℓ
      _ = (m - 1) * n := by simp
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hmul : (m' + 1) * n = m' * n + n := by ring
  have hmul' : (m' + 1 - 1) * n = m' * n := by simp
  omega

/-! ### 3. Modular Upper Bound and Exact `(m, 2)`-Radio Number of `C_{5p}` -/

private def cycleFiveModLabeling (m : ℕ) {n : ℕ} (v : Fin n) : Finset ℕ :=
  (Finset.range m).image (fun i ↦ 5 * i + (2 * v.val) % 5)

private lemma two_mul_cycShift_mod_five {p : ℕ} (hp : 1 ≤ p) (v : Fin (5 * p))
    {d : ℕ} (hd : d ≤ 2) :
    (2 * (cycShift (by omega) v d).val) % 5 = (2 * v.val + 2 * d) % 5 := by
  simp only [cycShift_val]
  by_cases hlt : v.val + d < 5 * p
  · rw [Nat.mod_eq_of_lt hlt, Nat.mul_add]
  · have hlt2 : v.val + d - 5 * p < 5 * p := by have := v.isLt; omega
    have hmod : (v.val + d) % (5 * p) = v.val + d - 5 * p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
    rw [hmod]
    have hsplit : 2 * v.val + 2 * d = 2 * (v.val + d - 5 * p) + 5 * (2 * p) := by omega
    rw [hsplit, Nat.add_mul_mod_self_left]

/-- Upper bound on `cycleGraph (5 * p)`: for all `m ≥ 1` and `p ≥ 1`,
`(cycleGraph (5 * p)).multiRadioNumber m 2 ≤ 5 * m - 1`. -/
theorem cycleGraph_mul_five_multiRadioNumber_two_le {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    (cycleGraph (5 * p)).multiRadioNumber m 2 ≤ 5 * m - 1 := by
  refine multiRadioNumber_le_iff.mpr ⟨cycleFiveModLabeling m, ?_, ?_⟩
  · refine (isMultiRadioLabeling_cycleGraph_two_iff (by omega)).mpr ⟨?_, ?_, ?_, ?_⟩
    · intro v
      dsimp only [cycleFiveModLabeling]
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
    · intro v
      refine Nat.isFinsetSeparated_iff.mpr fun a ha b hb hab ↦ ?_
      dsimp only [cycleFiveModLabeling] at ha hb
      obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hb
      rw [Nat.isIntSeparated_iff]; omega
    · intro v
      refine Nat.isFinsetPairSeparated_iff.mpr fun a ha b hb ↦ ?_
      dsimp only [cycleFiveModLabeling] at ha hb
      obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hb
      rw [two_mul_cycShift_mod_five hp v (by decide), Nat.isIntSeparated_iff]; omega
    · intro v
      refine Nat.isFinsetPairSeparated_iff.mpr fun a ha b hb ↦ ?_
      dsimp only [cycleFiveModLabeling] at ha hb
      obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hb
      rw [two_mul_cycShift_mod_five hp v (by decide), Nat.isIntSeparated_iff]; omega
  · intro v c hc
    dsimp only [cycleFiveModLabeling] at hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_range] at hi
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hmul : 5 * i ≤ 5 * m' := Nat.mul_le_mul_left 5 (by omega)
    omega

/-- Exact `(m, 2)`-radio number of cycles of order divisible by `5`: for all `m ≥ 1` and `p ≥ 1`,
`(cycleGraph (5 * p)).multiRadioNumber m 2 = 5 * m - 1`. -/
theorem cycleGraph_mul_five_multiRadioNumber_two {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    (cycleGraph (5 * p)).multiRadioNumber m 2 = 5 * m - 1 :=
  le_antisymm (cycleGraph_mul_five_multiRadioNumber_two_le hm hp)
    (cycleGraph_multiRadioNumber_two_ge (by omega) hm)

/-- Right-multiplied variant of `cycleGraph_mul_five_multiRadioNumber_two`: for all `m ≥ 1` and
`p ≥ 1`, `(cycleGraph (p * 5)).multiRadioNumber m 2 = 5 * m - 1`. -/
theorem cycleGraph_mul_five_right_multiRadioNumber_two {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    (cycleGraph (p * 5)).multiRadioNumber m 2 = 5 * m - 1 := by
  rw [Nat.mul_comm p 5]
  exact cycleGraph_mul_five_multiRadioNumber_two hm hp

/-! ### 4. Length-5 and Length-8 Sequences (Table `tbm2`) and Block Concatenation -/

/-- Length-5 sequence of `m`-element subsets of `{0, ..., 5 * m}` for `2 ≤ m ≤ 4` defining an
`(m, 2)`-radio labeling of `cycleGraph 5`. -/
def tableTwoSeqFive : ℕ → Fin 5 → Finset ℕ
  | 2 => ![{0, 5}, {2, 7}, {4, 9}, {1, 6}, {3, 8}]
  | 3 => ![{0, 5, 10}, {2, 7, 12}, {4, 9, 14}, {1, 6, 11}, {3, 8, 13}]
  | 4 => ![{0, 5, 10, 16}, {2, 7, 13, 18}, {4, 9, 15, 20}, {1, 6, 12, 17}, {3, 8, 14, 19}]
  | _ => fun _ ↦ ∅

/-- Explicit formula for `tableTwoSeqFive 2`. -/
theorem tableTwoSeqFive_two_def :
    tableTwoSeqFive 2 = ![{0, 5}, {2, 7}, {4, 9}, {1, 6}, {3, 8}] := by rfl

/-- Explicit formula for `tableTwoSeqFive 3`. -/
theorem tableTwoSeqFive_three_def :
    tableTwoSeqFive 3 = ![{0, 5, 10}, {2, 7, 12}, {4, 9, 14}, {1, 6, 11}, {3, 8, 13}] := by rfl

/-- Explicit formula for `tableTwoSeqFive 4`. -/
theorem tableTwoSeqFive_four_def :
    tableTwoSeqFive 4 =
      ![{0, 5, 10, 16}, {2, 7, 13, 18}, {4, 9, 15, 20}, {1, 6, 12, 17}, {3, 8, 14, 19}] := by rfl

/-- Length-8 sequence of `m`-element subsets of `{0, ..., 5 * m}` for `2 ≤ m ≤ 4` defining an
`(m, 2)`-radio labeling of `cycleGraph 8`. -/
def tableTwoSeqEight : ℕ → Fin 8 → Finset ℕ
  | 2 => ![{0, 5}, {2, 7}, {4, 10}, {0, 6}, {2, 9}, {4, 7}, {1, 10}, {3, 8}]
  | 3 => ![{0, 5, 10}, {2, 7, 12}, {4, 9, 14}, {0, 6, 11}, {2, 8, 13}, {4, 10, 15},
      {1, 6, 12}, {3, 8, 14}]
  | 4 => ![{0, 5, 10, 16}, {2, 7, 12, 18}, {4, 9, 14, 20}, {0, 6, 11, 16}, {2, 8, 13, 18},
      {4, 10, 15, 20}, {1, 6, 12, 17}, {3, 8, 14, 19}]
  | _ => fun _ ↦ ∅

/-- Explicit formula for `tableTwoSeqEight 2`. -/
theorem tableTwoSeqEight_two_def :
    tableTwoSeqEight 2 =
      ![{0, 5}, {2, 7}, {4, 10}, {0, 6}, {2, 9}, {4, 7}, {1, 10}, {3, 8}] := by rfl

/-- Explicit formula for `tableTwoSeqEight 3`. -/
theorem tableTwoSeqEight_three_def :
    tableTwoSeqEight 3 = ![{0, 5, 10}, {2, 7, 12}, {4, 9, 14}, {0, 6, 11}, {2, 8, 13},
      {4, 10, 15}, {1, 6, 12}, {3, 8, 14}] := by rfl

/-- Explicit formula for `tableTwoSeqEight 4`. -/
theorem tableTwoSeqEight_four_def :
    tableTwoSeqEight 4 = ![{0, 5, 10, 16}, {2, 7, 12, 18}, {4, 9, 14, 20}, {0, 6, 11, 16},
      {2, 8, 13, 18}, {4, 10, 15, 20}, {1, 6, 12, 17}, {3, 8, 14, 19}] := by rfl

/-- For every `m` with `2 ≤ m ≤ 4`, `tableTwoSeqFive m` is a valid `(m, 2)`-radio labeling of
`cycleGraph 5` with all labels at most `5 * m`. -/
theorem isMultiRadioLabeling_tableTwoSeqFive {m : ℕ} (hm2 : 2 ≤ m) (hm4 : m ≤ 4) :
    (cycleGraph 5).IsMultiRadioLabeling m 2 (tableTwoSeqFive m) ∧
      ∀ v : Fin 5, ∀ c ∈ tableTwoSeqFive m v, c ≤ 5 * m := by
  rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl <;>
    refine ⟨(isMultiRadioLabeling_cycleGraph_two_iff (by decide)).mpr ⟨by decide, ?_, ?_, ?_⟩,
      by decide⟩ <;>
    simp only [Nat.isFinsetSeparated_iff, Nat.isFinsetPairSeparated_iff,
      Nat.isIntSeparated_iff, cycShift] <;>
    decide

/-- For every `m` with `2 ≤ m ≤ 4`, `tableTwoSeqEight m` is a valid `(m, 2)`-radio labeling of
`cycleGraph 8` with all labels at most `5 * m`. -/
theorem isMultiRadioLabeling_tableTwoSeqEight {m : ℕ} (hm2 : 2 ≤ m) (hm4 : m ≤ 4) :
    (cycleGraph 8).IsMultiRadioLabeling m 2 (tableTwoSeqEight m) ∧
      ∀ v : Fin 8, ∀ c ∈ tableTwoSeqEight m v, c ≤ 5 * m := by
  rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl <;>
    refine ⟨(isMultiRadioLabeling_cycleGraph_two_iff (by decide)).mpr ⟨by decide, ?_, ?_, ?_⟩,
      by decide⟩ <;>
    simp only [Nat.isFinsetSeparated_iff, Nat.isFinsetPairSeparated_iff,
      Nat.isIntSeparated_iff, cycShift] <;>
    decide

/-- Matching boundary prefixes (`m = 2, 3`) and suffixes (`m = 4`) between `tableTwoSeqFive m`
and `tableTwoSeqEight m`, enabling arbitrary cyclic concatenation of length-5 and length-8
blocks. -/
theorem tableTwoSeq_boundary_match {m : ℕ} (hm2 : 2 ≤ m) (hm4 : m ≤ 4) :
    (tableTwoSeqFive m 0 = tableTwoSeqEight m 0 ∧
        tableTwoSeqFive m 1 = tableTwoSeqEight m 1) ∨
      (tableTwoSeqFive m 3 = tableTwoSeqEight m 6 ∧
        tableTwoSeqFive m 4 = tableTwoSeqEight m 7) := by
  rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl
  · exact Or.inl ⟨by decide, by decide⟩
  · exact Or.inl ⟨by decide, by decide⟩
  · exact Or.inr ⟨by decide, by decide⟩

/-- Concatenation of `a` copies of a length-5 sequence `seq5` followed by `b` copies of a length-8
sequence `seq8` on `Fin (5 * a + 8 * b)`. -/
def cycleBlockConcat (seq5 : Fin 5 → Finset ℕ) (seq8 : Fin 8 → Finset ℕ) (a b : ℕ)
    (v : Fin (5 * a + 8 * b)) : Finset ℕ :=
  if v.val < 5 * a then
    seq5 ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩
  else
    seq8 ⟨(v.val - 5 * a) % 8, Nat.mod_lt _ (by decide)⟩

/-- Unapplied definitional equation for `cycleBlockConcat`. -/
theorem cycleBlockConcat_def (seq5 : Fin 5 → Finset ℕ) (seq8 : Fin 8 → Finset ℕ) (a b : ℕ) :
    cycleBlockConcat seq5 seq8 a b = fun v ↦
      if v.val < 5 * a then seq5 ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩
      else seq8 ⟨(v.val - 5 * a) % 8, Nat.mod_lt _ (by decide)⟩ := by rfl

/-- Pointwise evaluation of `cycleBlockConcat`. -/
@[simp]
theorem cycleBlockConcat_apply (seq5 : Fin 5 → Finset ℕ) (seq8 : Fin 8 → Finset ℕ) (a b : ℕ)
    (v : Fin (5 * a + 8 * b)) :
    cycleBlockConcat seq5 seq8 a b v =
      if v.val < 5 * a then seq5 ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩
      else seq8 ⟨(v.val - 5 * a) % 8, Nat.mod_lt _ (by decide)⟩ := by rfl

private lemma concat_lt {seq5 : Fin 5 → Finset ℕ} {seq8 : Fin 8 → Finset ℕ}
    {a b : ℕ} {v : Fin (5 * a + 8 * b)} (hv : v.val < 5 * a) (r : Fin 5)
    (hr : v.val % 5 = r.val) : cycleBlockConcat seq5 seq8 a b v = seq5 r := by
  rw [cycleBlockConcat_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hv)]
  exact congrArg seq5 (Fin.ext hr)

private lemma concat_ge {seq5 : Fin 5 → Finset ℕ} {seq8 : Fin 8 → Finset ℕ}
    {a b : ℕ} {v : Fin (5 * a + 8 * b)} (hv : 5 * a ≤ v.val) (s : Fin 8)
    (hs : (v.val - 5 * a) % 8 = s.val) : cycleBlockConcat seq5 seq8 a b v = seq8 s := by
  rw [cycleBlockConcat_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]
  exact congrArg seq8 (Fin.ext hs)

private lemma isMultiRadioLabeling_cycleBlockConcat {m a b : ℕ} (hab : 1 ≤ a + b)
    {seq5 : Fin 5 → Finset ℕ} {seq8 : Fin 8 → Finset ℕ}
    (h5 : (cycleGraph 5).IsMultiRadioLabeling m 2 seq5)
    (h8 : (cycleGraph 8).IsMultiRadioLabeling m 2 seq8)
    (hmatch : (seq5 0 = seq8 0 ∧ seq5 1 = seq8 1) ∨ (seq5 3 = seq8 6 ∧ seq5 4 = seq8 7)) :
    (cycleGraph (5 * a + 8 * b)).IsMultiRadioLabeling m 2
      (cycleBlockConcat seq5 seq8 a b) := by
  obtain ⟨h5_card, h5_self, h5_adj, h5_d2⟩ :=
    (isMultiRadioLabeling_cycleGraph_two_iff (by decide)).mp h5
  obtain ⟨h8_card, h8_self, h8_adj, h8_d2⟩ :=
    (isMultiRadioLabeling_cycleGraph_two_iff (by decide)).mp h8
  have h58_adj : Nat.IsFinsetPairSeparated 2 (seq5 4) (seq8 0) := by
    rcases hmatch with ⟨h0, _⟩ | ⟨_, h4⟩; · rw [← h0]; exact h5_adj 4
    · rw [h4]; exact h8_adj 7
  have h85_adj : Nat.IsFinsetPairSeparated 2 (seq8 7) (seq5 0) := by
    rcases hmatch with ⟨h0, _⟩ | ⟨_, h4⟩; · rw [h0]; exact h8_adj 7
    · rw [← h4]; exact h5_adj 4
  have h58_d2_3 : Nat.IsFinsetPairSeparated 1 (seq5 3) (seq8 0) := by
    rcases hmatch with ⟨h0, _⟩ | ⟨h3, _⟩; · rw [← h0]; exact h5_d2 3
    · rw [h3]; exact h8_d2 6
  have h58_d2_4 : Nat.IsFinsetPairSeparated 1 (seq5 4) (seq8 1) := by
    rcases hmatch with ⟨_, h1⟩ | ⟨_, h4⟩; · rw [← h1]; exact h5_d2 4
    · rw [h4]; exact h8_d2 7
  have h85_d2_6 : Nat.IsFinsetPairSeparated 1 (seq8 6) (seq5 0) := by
    rcases hmatch with ⟨h0, _⟩ | ⟨h3, _⟩; · rw [h0]; exact h8_d2 6
    · rw [← h3]; exact h5_d2 3
  have h85_d2_7 : Nat.IsFinsetPairSeparated 1 (seq8 7) (seq5 1) := by
    rcases hmatch with ⟨_, h1⟩ | ⟨_, h4⟩; · rw [h1]; exact h8_d2 7
    · rw [← h4]; exact h5_d2 4
  refine (isMultiRadioLabeling_cycleGraph_two_iff (by omega)).mpr ⟨?_, ?_, ?_, ?_⟩
  · intro v; simp only [cycleBlockConcat_apply]; split_ifs
    · exact h5_card _
    · exact h8_card _
  · intro v; simp only [cycleBlockConcat_apply]; split_ifs
    · exact h5_self _
    · exact h8_self _
  · intro v
    by_cases hk5 : v.val < 5 * a
    · by_cases hk1 : v.val + 1 < 5 * a
      · let r : Fin 5 := ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩
        have hw : (cycShift (by omega) v 1).val = v.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [concat_lt hk5 r rfl,
          concat_lt (by rw [hw]; exact hk1) (cycShift (by decide) r 1) (by rw [hw]; simp [r])]
        exact h5_adj r
      · have heq : v.val + 1 = 5 * a := by omega
        rw [concat_lt hk5 4 (by dsimp; omega)]
        by_cases hb0 : b = 0
        · subst hb0
          have hw : (cycShift (by omega) v 1).val = 0 := by simp [cycShift_val, heq]
          rw [concat_lt (by rw [hw]; omega) 0 (by rw [hw]; rfl)]; exact h5_adj 4
        · have hw : (cycShift (by omega) v 1).val = 5 * a := by
            simp only [cycShift_val, heq]; exact Nat.mod_eq_of_lt (by omega)
          rw [concat_ge (by rw [hw]) 0 (by rw [hw]; simp)]; exact h58_adj
    · have hge5 : 5 * a ≤ v.val := by omega
      by_cases hk1 : v.val + 1 < 5 * a + 8 * b
      · let s : Fin 8 := ⟨(v.val - 5 * a) % 8, Nat.mod_lt _ (by decide)⟩
        have hw : (cycShift (by omega) v 1).val = v.val + 1 := Nat.mod_eq_of_lt hk1
        rw [concat_ge hge5 s rfl,
          concat_ge (by rw [hw]; omega) (cycShift (by decide) s 1) (by rw [hw]; simp [s]; omega)]
        exact h8_adj s
      · have heq : v.val + 1 = 5 * a + 8 * b := by have := v.isLt; omega
        have hw : (cycShift (by omega) v 1).val = 0 := by simp [cycShift_val, heq]
        rw [concat_ge hge5 7 (by dsimp; omega)]
        by_cases ha0 : a = 0
        · subst ha0; rw [concat_ge (by rw [hw]) 0 (by rw [hw]; rfl)]; exact h8_adj 7
        · rw [concat_lt (by rw [hw]; omega) 0 (by rw [hw]; rfl)]; exact h85_adj
  · intro v
    by_cases hk5 : v.val < 5 * a
    · by_cases hk2 : v.val + 2 < 5 * a
      · let r : Fin 5 := ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩
        have hw : (cycShift (by omega) v 2).val = v.val + 2 := Nat.mod_eq_of_lt (by omega)
        rw [concat_lt hk5 r rfl,
          concat_lt (by rw [hw]; exact hk2) (cycShift (by decide) r 2) (by rw [hw]; simp [r])]
        exact h5_d2 r
      · rcases (by omega : v.val + 2 = 5 * a ∨ v.val + 1 = 5 * a) with heq2 | heq1
        · rw [concat_lt hk5 3 (by dsimp; omega)]
          by_cases hb0 : b = 0
          · subst hb0
            have hw : (cycShift (by omega) v 2).val = 0 := by simp [cycShift_val, heq2]
            rw [concat_lt (by rw [hw]; omega) 0 (by rw [hw]; rfl)]; exact h5_d2 3
          · have hw : (cycShift (by omega) v 2).val = 5 * a := by
              simp only [cycShift_val, heq2]; exact Nat.mod_eq_of_lt (by omega)
            rw [concat_ge (by rw [hw]) 0 (by rw [hw]; simp)]; exact h58_d2_3
        · rw [concat_lt hk5 4 (by dsimp; omega)]
          have hv2 : v.val + 2 = 5 * a + 1 := by omega
          by_cases hb0 : b = 0
          · subst hb0
            have hw : (cycShift (by omega) v 2).val = 1 := by
              simp only [cycShift_val, hv2, Nat.mul_zero, Nat.add_zero]
              rw [Nat.mod_eq_sub_mod (by omega), Nat.add_sub_cancel_left,
                Nat.mod_eq_of_lt (by omega)]
            rw [concat_lt (by rw [hw]; omega) 1 (by rw [hw]; rfl)]; exact h5_d2 4
          · have hw : (cycShift (by omega) v 2).val = 5 * a + 1 := by
              simp only [cycShift_val, hv2]; exact Nat.mod_eq_of_lt (by omega)
            rw [concat_ge (by rw [hw]; omega) 1 (by rw [hw]; dsimp; omega)]; exact h58_d2_4
    · have hge5 : 5 * a ≤ v.val := by omega
      by_cases hk2 : v.val + 2 < 5 * a + 8 * b
      · let s : Fin 8 := ⟨(v.val - 5 * a) % 8, Nat.mod_lt _ (by decide)⟩
        have hw : (cycShift (by omega) v 2).val = v.val + 2 := Nat.mod_eq_of_lt hk2
        rw [concat_ge hge5 s rfl,
          concat_ge (by rw [hw]; omega) (cycShift (by decide) s 2) (by rw [hw]; simp [s]; omega)]
        exact h8_d2 s
      · rcases (by have := v.isLt; omega :
            v.val + 2 = 5 * a + 8 * b ∨ v.val + 1 = 5 * a + 8 * b) with heq2 | heq1
        · have hw : (cycShift (by omega) v 2).val = 0 := by simp [cycShift_val, heq2]
          rw [concat_ge hge5 6 (by dsimp; omega)]
          by_cases ha0 : a = 0
          · subst ha0; rw [concat_ge (by rw [hw]) 0 (by rw [hw]; rfl)]; exact h8_d2 6
          · rw [concat_lt (by rw [hw]; omega) 0 (by rw [hw]; rfl)]; exact h85_d2_6
        · have hv2 : v.val + 2 = (5 * a + 8 * b) + 1 := by omega
          have hw : (cycShift (by omega) v 2).val = 1 := by
            simp only [cycShift_val, hv2]
            rw [Nat.mod_eq_sub_mod (by omega), Nat.add_sub_cancel_left,
              Nat.mod_eq_of_lt (by omega)]
          rw [concat_ge hge5 7 (by dsimp; omega)]
          by_cases ha0 : a = 0
          · subst ha0; rw [concat_ge (by rw [hw]; omega) 1 (by rw [hw]; rfl)]; exact h8_d2 7
          · rw [concat_lt (by rw [hw]; omega) 1 (by rw [hw]; rfl)]; exact h85_d2_7

/-! ### 5. Frobenius Decomposition and `λ_2^m(C_n) ≤ 5m` for `2 ≤ m ≤ 4`, `n ≥ 28` -/

/-- Frobenius coin decomposition for `(5, 8)`: every natural number `n ≥ 28` can be written as
`n = 5 * a + 8 * b` for some `a, b : ℕ`. -/
theorem exists_eq_five_mul_add_eight_mul {n : ℕ} (hn : 28 ≤ n) :
    ∃ a b : ℕ, n = 5 * a + 8 * b :=
  ⟨(n - 8 * ((2 * n) % 5)) / 5, (2 * n) % 5, by omega⟩

/-- Sharpness of the threshold `28` in `exists_eq_five_mul_add_eight_mul`: `27` is not of the form
`5 * a + 8 * b` for any `a, b : ℕ`. -/
theorem not_exists_twenty_seven_eq_five_mul_add_eight_mul :
    ¬ ∃ a b : ℕ, 27 = 5 * a + 8 * b := by
  rintro ⟨a, b, h⟩; omega

/-- Upper bound on the `(m, 2)`-radio number of cycles for `2 ≤ m ≤ 4` and `n ≥ 28`:
`(cycleGraph n).multiRadioNumber m 2 ≤ 5 * m`. -/
theorem cycleGraph_multiRadioNumber_two_le_five_mul {n m : ℕ}
    (hm2 : 2 ≤ m) (hm4 : m ≤ 4) (hn : 28 ≤ n) :
    (cycleGraph n).multiRadioNumber m 2 ≤ 5 * m := by
  obtain ⟨a, b, rfl⟩ := exists_eq_five_mul_add_eight_mul hn
  obtain ⟨h5, h5_le⟩ := isMultiRadioLabeling_tableTwoSeqFive hm2 hm4
  obtain ⟨h8, h8_le⟩ := isMultiRadioLabeling_tableTwoSeqEight hm2 hm4
  have hmatch := tableTwoSeq_boundary_match hm2 hm4
  refine multiRadioNumber_le_iff.mpr
    ⟨cycleBlockConcat (tableTwoSeqFive m) (tableTwoSeqEight m) a b,
      isMultiRadioLabeling_cycleBlockConcat (by omega) h5 h8 hmatch, fun v c hc ↦ ?_⟩
  simp only [cycleBlockConcat_apply] at hc
  split_ifs at hc
  · exact h5_le _ c hc
  · exact h8_le _ c hc

/-- Two-sided sandwich for the `(m, 2)`-radio number of cycles with `2 ≤ m ≤ 4` and `n ≥ 28`:
`5 * m - 1 ≤ (cycleGraph n).multiRadioNumber m 2 ∧ (cycleGraph n).multiRadioNumber m 2 ≤ 5 * m`. -/
theorem cycleGraph_multiRadioNumber_two_bounds {n m : ℕ}
    (hm2 : 2 ≤ m) (hm4 : m ≤ 4) (hn : 28 ≤ n) :
    5 * m - 1 ≤ (cycleGraph n).multiRadioNumber m 2 ∧
      (cycleGraph n).multiRadioNumber m 2 ≤ 5 * m :=
  ⟨cycleGraph_multiRadioNumber_two_ge (by omega) (by omega),
    cycleGraph_multiRadioNumber_two_le_five_mul hm2 hm4 hn⟩

/-- Concrete evaluation and bounds on `cycleGraph 5`, `cycleGraph 8`, and `cycleGraph 28` at
`m = 2`: `(cycleGraph 5).multiRadioNumber 2 2 = 9`,
`9 ≤ (cycleGraph 8).multiRadioNumber 2 2 ≤ 10`, and
`9 ≤ (cycleGraph 28).multiRadioNumber 2 2 ≤ 10`. -/
theorem cycleGraph_multiRadioNumber_two_two_examples :
    (cycleGraph 5).multiRadioNumber 2 2 = 9 ∧
      (9 ≤ (cycleGraph 8).multiRadioNumber 2 2 ∧ (cycleGraph 8).multiRadioNumber 2 2 ≤ 10) ∧
      (9 ≤ (cycleGraph 28).multiRadioNumber 2 2 ∧ (cycleGraph 28).multiRadioNumber 2 2 ≤ 10) := by
  refine ⟨cycleGraph_mul_five_multiRadioNumber_two (m := 2) (p := 1) (by decide) (by decide),
    ⟨cycleGraph_multiRadioNumber_two_ge (n := 8) (m := 2) (by decide) (by decide), ?_⟩,
    cycleGraph_multiRadioNumber_two_bounds (n := 28) (m := 2) (by decide) (by decide) (by decide)⟩
  obtain ⟨h8, h8_le⟩ := isMultiRadioLabeling_tableTwoSeqEight (m := 2) (by decide) (by decide)
  exact multiRadioNumber_le_iff.mpr ⟨tableTwoSeqEight 2, h8, h8_le⟩

end Papers.arxiv_2610_25863
