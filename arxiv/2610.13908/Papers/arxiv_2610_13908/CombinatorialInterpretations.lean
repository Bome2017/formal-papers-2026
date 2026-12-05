module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "Counting with Hiccup
   Sequences", arXiv:2610.13908, https://arxiv.org/abs/2610.13908v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.HararyHarborth
public import Papers.arxiv_2610_13908.Basic

/-!
# Combinatorial Interpretations of Hiccup Sequences

This module formalizes Section 6 (*Combinatorial interpretations*) of Benoît Cloitre,
*Counting with Hiccup Sequences* (`arXiv:2610.13908v1`), covering all three combinatorial models of
the standard $(0, q + 2, 1, 2)$-hiccup family $a_q$ and its missing-integer sequence $c_q$:

1. **Consecutive row labelings** (`HiccupSequence.rowPositionLabel`): taking $q$ rows of length
   $1$, then $q$ rows of length $2$, and so on, and labeling all positions consecutively from $1$
   produces a bijection between row triples $(m, r, t)$ ($m \ge 1$, $1 \le r \le q$, $0 \le t < m$)
   and positive integers. The initial position $t = 0$ of the $r$-th row of length $m$ has label
   $1 + q \binom{m}{2} + (r - 1) m = c_q(q (m - 1) + r)$, so deleting the first position of every
   row leaves precisely the values of $a_q$ in strictly increasing order.
2. **Vertices of polyominoes** (`Combinatorics.Grid.polyominoVertices`): for any nonempty finite
   cell configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ (connected or disconnected, with
   or without holes), the number of corner lattice vertices satisfies the universal projection
   bound $|V(P)| \ge |P| + 1 + |\pi_X(P)| + |\pi_Y(P)| \ge |P| + 1 + \lceil 2\sqrt{|P|} \rceil_+$.
   Attainment by `Combinatorics.Grid.basicPolyomino` together with the closed identity
   $a_2(n) = n + 1 + \lceil 2\sqrt{n} \rceil_+ = \lceil (1 + \sqrt{n})^2 \rceil_+$ establishes that
   the minimum number of vertices of an $n$-omino ($n \ge 1$) is $a_2(n)$.
3. **Monochromatic pairs in vertex colorings of $K_N$** (`SimpleGraph.monochromaticEdgeFinset`,
   `SimpleGraph.monochromaticEdgeCount`, `SimpleGraph.minMonochromaticEdges`): for a vertex
   $q$-coloring $f : \mathrm{Fin}\,N \to \mathrm{Fin}\,q$ of $K_N$, the number of monochromatic
   edges equals $\sum_c \binom{|f^{-1}(c)|}{2}$ and is minimized precisely when all color-class
   sizes differ by at most $1$. The minimum $E_q(N)$ satisfies $E_q(j + q - 1) = c_q(j) - 1$ for
   $q, j \ge 1$, and the least $N$ guaranteeing at least $n$ monochromatic edges in every
   $q$-coloring of $K_N$ ($q, n \ge 1$) is $a_q(n) - n$.

## Main declarations

* `HiccupSequence.rowPositionLabel`, `HiccupSequence.rowPositionEquiv`,
  `HiccupSequence.bijective_rowPositionLabel`: consecutive row-position labeling and its bijection
  onto $\{k \in \mathbb{N} \mid 1 \le k\}$.
* `HiccupSequence.rowPositionLabel_zero_eq_hiccupCompl`,
  `HiccupSequence.rowPositionLabel_zero_eq_hiccupMissingSet`,
  `HiccupSequence.rowPositionLabel_pos_eq_hiccupRange`,
  `HiccupSequence.rowPositionLabel_eq_stdHiccupSeq`: identification of row-start labels with $c_q$
  and non-initial row labels with $a_q$ in increasing order.
* `HiccupSequence.hiccupCompl_two_eq`, `HiccupSequence.hiccupComplCount_two_add_one`,
  `HiccupSequence.stdHiccupSeq_two_eq`, `HiccupSequence.stdHiccupSeq_two_eq_ceil_sq`: closed
  square-root formulas for $c_2$, $C_2$, and $a_2$.
* `Combinatorics.Grid.polyominoVertices`,
  `Combinatorics.Grid.card_add_one_add_card_proj_le_card_polyominoVertices`,
  `Combinatorics.Grid.card_add_one_add_ceil_two_mul_sqrt_le_card_polyominoVertices`,
  `Combinatorics.Grid.card_polyominoVertices_basicPolyomino`: corner vertex set of a lattice cell
  configuration, universal projection and square-root lower bounds, and attainment on
  `Combinatorics.Grid.basicPolyomino`.
* `Combinatorics.Grid.isLeast_card_polyominoVertices_isNOmino`,
  `Combinatorics.Grid.isLeast_card_polyominoVertices_eq_stdHiccupSeq_two`,
  `Combinatorics.Grid.sInf_card_polyominoVertices_isNOmino`,
  `Combinatorics.Grid.sInf_card_polyominoVertices_isNOmino_eq_stdHiccupSeq_two`: extremal vertex
  count of $n$-ominoes and equality with $a_2(n)$.
* `SimpleGraph.monochromaticEdgeFinset`, `SimpleGraph.monochromaticEdgeCount`,
  `SimpleGraph.monochromaticEdgeCount_eq_sum_choose_two`, `SimpleGraph.minMonochromaticEdges`,
  `SimpleGraph.isLeast_minMonochromaticEdges`, `SimpleGraph.sum_choose_two_ge_of_sum_eq`,
  `SimpleGraph.sum_choose_two_eq_minMonochromaticEdges_iff`,
  `SimpleGraph.monotone_minMonochromaticEdges`: monochromatic edges of vertex $q$-colorings of
  $K_N$, fiber binomial sum, balanced-partition characterization, and monotonicity of $E_q(N)$.
* `SimpleGraph.minMonochromaticEdges_eq_hiccupCompl_sub_one`,
  `SimpleGraph.isLeast_minMonochromaticEdges_ge`,
  `SimpleGraph.sInf_minMonochromaticEdges_ge`,
  `SimpleGraph.isLeast_forall_coloring_monochromaticEdgeCount_ge`: exact formulas
  $E_q(j + q - 1) = c_q(j) - 1$ and $\min \{N \mid E_q(N) \ge n\} = a_q(n) - n$.

## Source correspondence

* Section 6.1 (`\label{sec:counting}`, *Rows*):
  `HiccupSequence.rowPositionLabel`, `HiccupSequence.bijective_rowPositionLabel`,
  `HiccupSequence.rowPositionEquiv`, `HiccupSequence.rowPositionLabel_zero_eq_hiccupCompl`,
  `HiccupSequence.rowPositionLabel_zero_eq_hiccupMissingSet`,
  `HiccupSequence.rowPositionLabel_pos_eq_hiccupRange`,
  `HiccupSequence.rowPositionLabel_eq_stdHiccupSeq`.
* Section 6.2 (*Polyominoes*):
  `Combinatorics.Grid.polyominoVertices`,
  `Combinatorics.Grid.card_add_one_add_card_proj_le_card_polyominoVertices`,
  `Combinatorics.Grid.card_add_one_add_ceil_two_mul_sqrt_le_card_polyominoVertices`,
  `Combinatorics.Grid.card_polyominoVertices_basicPolyomino`,
  `HiccupSequence.stdHiccupSeq_two_eq`, `HiccupSequence.stdHiccupSeq_two_eq_ceil_sq`,
  `Combinatorics.Grid.isLeast_card_polyominoVertices_isNOmino`,
  `Combinatorics.Grid.isLeast_card_polyominoVertices_eq_stdHiccupSeq_two`,
  `Combinatorics.Grid.sInf_card_polyominoVertices_isNOmino`,
  `Combinatorics.Grid.sInf_card_polyominoVertices_isNOmino_eq_stdHiccupSeq_two`.
* Section 6.3 (`\label{prop:monochromatic}`, *Monochromatic pairs*):
  `SimpleGraph.monochromaticEdgeFinset`, `SimpleGraph.monochromaticEdgeCount`,
  `SimpleGraph.monochromaticEdgeCount_eq_sum_choose_two`, `SimpleGraph.minMonochromaticEdges`,
  `SimpleGraph.isLeast_minMonochromaticEdges`, `SimpleGraph.sum_choose_two_ge_of_sum_eq`,
  `SimpleGraph.sum_choose_two_eq_minMonochromaticEdges_iff`,
  `SimpleGraph.monochromaticEdgeCount_eq_minMonochromaticEdges_iff`,
  `SimpleGraph.monotone_minMonochromaticEdges`,
  `SimpleGraph.minMonochromaticEdges_eq_hiccupCompl_sub_one`,
  `SimpleGraph.isLeast_minMonochromaticEdges_ge`, `SimpleGraph.sInf_minMonochromaticEdges_ge`,
  `SimpleGraph.isLeast_forall_coloring_monochromaticEdgeCount_ge`,
  `SimpleGraph.minMonochromaticEdges_three_nine`,
  `SimpleGraph.minMonochromaticEdges_three_eight`,
  `SimpleGraph.sInf_minMonochromaticEdges_three_ge_eight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace HiccupSequence

/-! ### Section 6.1: Consecutive row-position labelings -/

/-- Consecutive $1$-indexed position label in the arrangement of $q$ rows of length $1$, $q$ rows
of length $2$, and so on: for row length $m \ge 1$, repetition index $1 \le r \le q$, and offset
$0 \le t < m$, the label is $1 + q \binom{m}{2} + (r - 1) m + t$. -/
def rowPositionLabel (q m r t : ℕ) : ℕ :=
  1 + q * m.choose 2 + (r - 1) * m + t

/-- Definitional unfolding of `HiccupSequence.rowPositionLabel`. -/
theorem rowPositionLabel_def (q m r t : ℕ) :
    rowPositionLabel q m r t = 1 + q * m.choose 2 + (r - 1) * m + t := rfl

/-- Expression of `HiccupSequence.rowPositionLabel` via `HiccupSequence.hiccupBlockStart`. -/
theorem rowPositionLabel_eq_hiccupBlockStart_add (q m r t : ℕ) :
    rowPositionLabel q m r t = hiccupBlockStart q m + (r - 1) * m + t := by
  rw [rowPositionLabel_def, hiccupBlockStart_def, Nat.choose_two_right]

@[simp, grind =]
theorem rowPositionLabel_one_one_zero (q : ℕ) : rowPositionLabel q 1 1 0 = 1 := by
  simp [rowPositionLabel]

/-- Every row-position label is at least $1$. -/
theorem one_le_rowPositionLabel (q m r t : ℕ) : 1 ≤ rowPositionLabel q m r t := by
  rw [rowPositionLabel_def]
  omega

private lemma rowPositionLabel_lt_next_block {q m r t : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (hrq : r ≤ q) (ht : t < m) :
    rowPositionLabel q m r t < hiccupBlockStart q (m + 1) := by
  rw [rowPositionLabel_eq_hiccupBlockStart_add, hiccupBlockStart_succ hm]
  have hrm : (r - 1) * m + m ≤ q * m := by
    have hle : r - 1 + 1 ≤ q := by omega
    calc
      (r - 1) * m + m = (r - 1 + 1) * m := by ring
      _ ≤ q * m := Nat.mul_le_mul_right m hle
  omega

private lemma hiccupBlockIndex_rowPositionLabel {q m r t : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (hrq : r ≤ q) (ht : t < m) :
    hiccupBlockIndex q (rowPositionLabel q m r t) = m := by
  set k := rowPositionLabel q m r t
  have hk1 : 1 ≤ k := one_le_rowPositionLabel q m r t
  have hlo : hiccupBlockStart q m ≤ k := by
    dsimp [k]
    rw [rowPositionLabel_eq_hiccupBlockStart_add]
    omega
  have hhi : k < hiccupBlockStart q (m + 1) := rowPositionLabel_lt_next_block hq hm hrq ht
  have hm_le : m ≤ hiccupBlockIndex q k :=
    (hiccupBlockStart_le_iff_le_hiccupBlockIndex hq hk1 hm).mp hlo
  have hlt_succ : ¬ m + 1 ≤ hiccupBlockIndex q k := by
    rw [← hiccupBlockStart_le_iff_le_hiccupBlockIndex hq hk1 (by omega)]
    omega
  omega

/-- Explicit equivalence between valid row-position triples $(m, r, t)$ ($1 \le m$, $1 \le r \le q$,
$t < m$) and positive integer labels $\{k \in \mathbb{N} \mid 1 \le k\}$ for $q \ge 1$. -/
noncomputable def rowPositionEquiv {q : ℕ} (hq : 1 ≤ q) :
    {x : ℕ × ℕ × ℕ // 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ x.2.1 ≤ q ∧ x.2.2 < x.1} ≃ {k : ℕ // 1 ≤ k} where
  toFun x := ⟨rowPositionLabel q x.1.1 x.1.2.1 x.1.2.2,
    one_le_rowPositionLabel q x.1.1 x.1.2.1 x.1.2.2⟩
  invFun k :=
    let m := hiccupBlockIndex q k.1
    let d := k.1 - hiccupBlockStart q m
    ⟨(m, d / m + 1, d % m), by
      have hm1 : 1 ≤ m := one_le_hiccupBlockIndex hq k.2
      have hB_le : hiccupBlockStart q m ≤ k.1 := hiccupBlockStart_hiccupBlockIndex_le hq k.2
      have hk_lt : k.1 < hiccupBlockStart q m + q * m := by
        rw [← hiccupBlockStart_succ hm1]
        exact lt_hiccupBlockStart_hiccupBlockIndex_succ hq k.2
      have hd_lt : d < m * q := by
        dsimp [d]
        rw [Nat.mul_comm]
        omega
      have hdiv_lt : d / m < q :=
        (Nat.div_lt_iff_lt_mul hm1).mpr (by rw [Nat.mul_comm]; exact hd_lt)
      exact ⟨hm1, Nat.le_add_left 1 (d / m), Nat.succ_le_of_lt hdiv_lt, Nat.mod_lt d hm1⟩⟩
  left_inv := by
    rintro ⟨⟨m, r, t⟩, hm, hr1, hrq, ht⟩
    apply Subtype.ext
    have hM : hiccupBlockIndex q (rowPositionLabel q m r t) = m :=
      hiccupBlockIndex_rowPositionLabel hq hm hrq ht
    have hsub : rowPositionLabel q m r t - hiccupBlockStart q m = t + m * (r - 1) := by
      rw [rowPositionLabel_eq_hiccupBlockStart_add]
      have hmul : (r - 1) * m = m * (r - 1) := Nat.mul_comm _ _
      omega
    dsimp only
    rw [hM, hsub, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ht, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht, Nat.sub_add_cancel hr1]
  right_inv := by
    rintro ⟨k, hk⟩
    apply Subtype.ext
    dsimp only
    set m := hiccupBlockIndex q k
    set d := k - hiccupBlockStart q m
    have hB_le : hiccupBlockStart q m ≤ k := hiccupBlockStart_hiccupBlockIndex_le hq hk
    rw [rowPositionLabel_eq_hiccupBlockStart_add, Nat.add_sub_cancel]
    have hdiv_mod : (d / m) * m + d % m = d := by
      simpa [Nat.mul_comm] using Nat.div_add_mod d m
    omega

@[simp, grind =]
theorem rowPositionEquiv_apply {q : ℕ} (hq : 1 ≤ q)
    (x : {x : ℕ × ℕ × ℕ // 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ x.2.1 ≤ q ∧ x.2.2 < x.1}) :
    (rowPositionEquiv hq x).1 = rowPositionLabel q x.1.1 x.1.2.1 x.1.2.2 := rfl

@[simp, grind =]
theorem rowPositionEquiv_symm_apply {q : ℕ} (hq : 1 ≤ q) (k : {k : ℕ // 1 ≤ k}) :
    ((rowPositionEquiv hq).symm k).1 =
      (hiccupBlockIndex q k.1,
        (k.1 - hiccupBlockStart q (hiccupBlockIndex q k.1)) / hiccupBlockIndex q k.1 + 1,
        (k.1 - hiccupBlockStart q (hiccupBlockIndex q k.1)) % hiccupBlockIndex q k.1) := rfl

/-- For $q \ge 1$, consecutive row-position labeling defines a bijection from valid row triples
$(m, r, t)$ ($1 \le m$, $1 \le r \le q$, $t < m$) onto $\{k \in \mathbb{N} \mid 1 \le k\}$. -/
theorem bijective_rowPositionLabel {q : ℕ} (hq : 1 ≤ q) :
    Function.Bijective
      (fun x : {x : ℕ × ℕ × ℕ // 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ x.2.1 ≤ q ∧ x.2.2 < x.1} ↦
        (⟨rowPositionLabel q x.1.1 x.1.2.1 x.1.2.2,
          one_le_rowPositionLabel q x.1.1 x.1.2.1 x.1.2.2⟩ : {k : ℕ // 1 ≤ k})) :=
  (rowPositionEquiv hq).bijective

/-- The initial label ($t = 0$) of the $r$-th row of length $m$ ($q, m \ge 1$, $1 \le r \le q$)
equals the $(q (m - 1) + r)$-th missing positive integer $c_q(q (m - 1) + r)$ of $a_q$. -/
theorem rowPositionLabel_zero_eq_hiccupCompl {q m r : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (hr1 : 1 ≤ r) (hrq : r ≤ q) :
    rowPositionLabel q m r 0 = hiccupCompl q (q * (m - 1) + r) := by
  have hblk := hiccupCompl_block hq hm (r := r - 1) (by omega)
  rw [show q * (m - 1) + (r - 1) + 1 = q * (m - 1) + r by omega] at hblk
  rw [rowPositionLabel_eq_hiccupBlockStart_add, add_zero, hblk]

/-- For $q \ge 1$, the initial labels ($t = 0$) across all rows form precisely the missing set
`hiccupMissingSet 0 (q + 2) 1 2` of $a_q$. -/
theorem rowPositionLabel_zero_eq_hiccupMissingSet {q : ℕ} (hq : 1 ≤ q) :
    {k : ℕ | ∃ m r, 1 ≤ m ∧ 1 ≤ r ∧ r ≤ q ∧ rowPositionLabel q m r 0 = k} =
      hiccupMissingSet 0 (q + 2) 1 2 := by
  rw [← image_hiccupCompl_Ici_one hq]
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ici]
  constructor
  · rintro ⟨m, r, hm, hr1, hrq, rfl⟩
    exact ⟨q * (m - 1) + r, by omega,
      (rowPositionLabel_zero_eq_hiccupCompl hq hm hr1 hrq).symm⟩
  · rintro ⟨j, hj, rfl⟩
    let m := (j - 1) / q + 1
    let r := (j - 1) % q + 1
    have hm1 : 1 ≤ m := Nat.le_add_left 1 _
    have hr1 : 1 ≤ r := Nat.le_add_left 1 _
    have hrq : r ≤ q := Nat.succ_le_of_lt (Nat.mod_lt _ hq)
    have hj_eq : q * (m - 1) + r = j := by
      have hdm := Nat.div_add_mod (j - 1) q
      dsimp [m, r]
      omega
    exact ⟨m, r, hm1, hr1, hrq, by
      rw [rowPositionLabel_zero_eq_hiccupCompl hq hm1 hr1 hrq, hj_eq]⟩

/-- Deleting the initial position ($t = 0$) of every row for $q \ge 1$ leaves precisely the value
set `hiccupRange 0 (q + 2) 1 2` of the standard $(0, q + 2, 1, 2)$-hiccup sequence $a_q$. -/
theorem rowPositionLabel_pos_eq_hiccupRange {q : ℕ} (hq : 1 ≤ q) :
    {k : ℕ | ∃ m r t, 1 ≤ m ∧ 1 ≤ r ∧ r ≤ q ∧ 1 ≤ t ∧ t < m ∧ rowPositionLabel q m r t = k} =
      hiccupRange 0 (q + 2) 1 2 := by
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, r, t, hm, hr1, hrq, ht1, htm, rfl⟩
    set k₀ := rowPositionLabel q m r t
    have hk1 : 1 ≤ k₀ := one_le_rowPositionLabel q m r t
    by_contra hnot
    have hmiss : k₀ ∈ hiccupMissingSet 0 (q + 2) 1 2 :=
      mem_hiccupMissingSet_iff.mpr ⟨hk1, hnot⟩
    rw [← rowPositionLabel_zero_eq_hiccupMissingSet hq] at hmiss
    rcases hmiss with ⟨m', r', hm', hr1', hrq', heq⟩
    have hinj := (rowPositionEquiv hq).injective
    have hx : (⟨(m', r', 0), hm', hr1', hrq', hm'⟩ :
        {x : ℕ × ℕ × ℕ // 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ x.2.1 ≤ q ∧ x.2.2 < x.1}) =
        ⟨(m, r, t), hm, hr1, hrq, htm⟩ :=
      hinj (Subtype.ext heq)
    have ht0 : 0 = t := by simpa using congrArg (fun z ↦ z.1.2.2) hx
    omega
  · intro hk
    have hk_pos : 1 ≤ k := by
      rcases mem_hiccupRange_iff.mp hk with ⟨n, hn, rfl⟩
      rw [← stdHiccupSeq_def]
      exact one_le_stdHiccupSeq hn
    obtain ⟨⟨⟨m, r, t⟩, hm, hr1, hrq, htm⟩, hkeq⟩ :=
      (rowPositionEquiv hq).surjective ⟨k, hk_pos⟩
    have hlabel : rowPositionLabel q m r t = k := congrArg Subtype.val hkeq
    rcases eq_or_ne t 0 with rfl | ht0
    · exfalso
      have hmiss : k ∈ hiccupMissingSet 0 (q + 2) 1 2 := by
        rw [← rowPositionLabel_zero_eq_hiccupMissingSet hq]
        exact ⟨m, r, hm, hr1, hrq, hlabel⟩
      exact (mem_hiccupMissingSet_iff.mp hmiss).2 hk
    · exact ⟨m, r, t, hm, hr1, hrq, by omega, htm, hlabel⟩

/-- Explicit order-preserving index formula: for $q \ge 1$, $m \ge 1$, $1 \le r \le q$, and
$1 \le t < m$, the kept position $(m, r, t)$ is the $(q \binom{m - 1}{2} + (r - 1)(m - 1) + t)$-th
term of $a_q$. -/
theorem rowPositionLabel_eq_stdHiccupSeq {q m r t : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (hr1 : 1 ≤ r) (hrq : r ≤ q) (ht1 : 1 ≤ t) (htm : t < m) :
    rowPositionLabel q m r t =
      stdHiccupSeq q (q * (m - 1).choose 2 + (r - 1) * (m - 1) + t) := by
  set k := rowPositionLabel q m r t
  have hk_range : k ∈ hiccupRange 0 (q + 2) 1 2 := by
    rw [← rowPositionLabel_pos_eq_hiccupRange hq]
    exact ⟨m, r, t, hm, hr1, hrq, ht1, htm, rfl⟩
  rcases mem_hiccupRange_iff.mp hk_range with ⟨n, hn1, hnk⟩
  rw [← stdHiccupSeq_def] at hnk
  set j := q * (m - 1) + r
  have hj1 : 1 ≤ j := by omega
  have hcj_le : hiccupCompl q j ≤ k := by
    rw [← rowPositionLabel_zero_eq_hiccupCompl hq hm hr1 hrq]
    dsimp [k]
    rw [rowPositionLabel_def, rowPositionLabel_def]
    omega
  have hk_lt_cj1 : k < hiccupCompl q (j + 1) := by
    rw [hiccupCompl_succ_eq hq hj1, ← rowPositionLabel_zero_eq_hiccupCompl hq hm hr1 hrq]
    have hquot : (j + q - 1) / q = m := by
      have heq : j + q - 1 = (r - 1) + q * m := by
        have hqm : q * (m - 1) + q = q * m := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hm]
        dsimp [j]
        omega
      rw [heq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hquot]
    dsimp [k]
    rw [rowPositionLabel_def, rowPositionLabel_def]
    omega
  have hCk : hiccupComplCount q k = j := by
    have h1 : j ≤ hiccupComplCount q k := (le_hiccupComplCount_iff hq hj1).mpr hcj_le
    have h2 : hiccupComplCount q k < j + 1 :=
      (hiccupComplCount_lt_iff hq (by omega)).mpr hk_lt_cj1
    omega
  have hpart := hiccupSeq_eq_add_hiccupMissingCount_hiccupSeq
    (j := 0) (x := q + 2) (y := 1) (z := 2) (by omega) le_rfl (by omega) hn1
  rw [← stdHiccupSeq_def, ← hiccupComplCount_eq_missingCount hq, hnk, hCk] at hpart
  have hchoose : (m - 1).choose 2 + (m - 1) = m.choose 2 := by
    obtain ⟨u, rfl⟩ : ∃ u, m = u + 1 := ⟨m - 1, by omega⟩
    simpa [add_comm] using (Nat.choose_succ_succ u 1).symm
  have hk_sum : k = (q * (m - 1).choose 2 + (r - 1) * (m - 1) + t) + j := by
    dsimp [k, j]
    rw [rowPositionLabel_def, ← hchoose]
    obtain ⟨u, rfl⟩ : ∃ u, m = u + 1 := ⟨m - 1, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, r = v + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have hn_eq : n = q * (m - 1).choose 2 + (r - 1) * (m - 1) + t := by omega
  rw [← hn_eq, hnk]

/-! ### Closed square-root formulas for `q = 2` -/

/-- Exact quarter-square formula for the missing positive integers of $a_2$: for every $j \ge 1$,
$c_2(j) = \lfloor j^2 / 4 \rfloor + 1$. -/
theorem hiccupCompl_two_eq {j : ℕ} (hj : 1 ≤ j) :
    hiccupCompl 2 j = j ^ 2 / 4 + 1 := by
  let m := (j - 1) / 2
  let r := (j - 1) % 2
  have hr : r < 2 := Nat.mod_lt _ (by decide)
  have hdiv : j - 1 = 2 * m + r := (Nat.div_add_mod (j - 1) 2).symm
  rw [hiccupCompl_eq_closed (by decide) hj hdiv hr]
  have htri : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [hu, show (u + u) * (u + u + 1) = 2 * (u * (2 * u + 1)) by ring,
        Nat.mul_div_right _ (by decide)]
    · rw [hu, show (2 * u + 1) * (2 * u + 1 + 1) = 2 * ((2 * u + 1) * (u + 1)) by ring,
        Nat.mul_div_right _ (by decide)]
  rw [htri]
  rcases (show r = 0 ∨ r = 1 by omega) with hr0 | hr1
  · have hj_eq : j = 2 * m + 1 := by omega
    rw [hr0, hj_eq, show (2 * m + 1) ^ 2 = 1 + 4 * (m * (m + 1)) by ring,
      Nat.add_mul_div_left _ _ (by decide), show 1 / 4 = 0 by decide]
    omega
  · have hj_eq : j = 2 * m + 2 := by omega
    rw [hr1, hj_eq, show (2 * m + 2) ^ 2 = 4 * ((m + 1) ^ 2) by ring,
      Nat.mul_div_right _ (by decide)]
    ring

/-- For every $n \ge 1$, the missing-integer count $C_2(n)$ satisfies
$C_2(n) + 1 = \lceil 2\sqrt{n} \rceil_+$. -/
theorem hiccupComplCount_two_add_one {n : ℕ} (hn : 1 ≤ n) :
    hiccupComplCount 2 n + 1 = ⌈(2 : ℝ) * Real.sqrt n⌉₊ := by
  have hiff : ∀ j : ℕ, 1 ≤ j → (j ≤ hiccupComplCount 2 n ↔ j < ⌈(2 : ℝ) * Real.sqrt n⌉₊) := by
    intro j hj
    rw [le_hiccupComplCount_iff (by decide) hj, hiccupCompl_two_eq hj, Nat.lt_ceil]
    have hnat : j ^ 2 / 4 + 1 ≤ n ↔ j ^ 2 < 4 * n := by
      rw [show (j ^ 2 / 4 + 1 ≤ n) ↔ j ^ 2 / 4 < n by omega,
        Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm n 4]
    rw [hnat]
    have hsq_rhs : ((2 : ℝ) * Real.sqrt n) ^ 2 = 4 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    have hrhs_pos : 0 ≤ (2 : ℝ) * Real.sqrt n := by positivity
    have hj_pos : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    constructor
    · intro hlt
      have hlt_r : (j : ℝ) ^ 2 < ((2 : ℝ) * Real.sqrt n) ^ 2 := by
        rw [hsq_rhs]
        exact_mod_cast hlt
      nlinarith
    · intro hlt_r
      have hsq_lt : (j : ℝ) ^ 2 < 4 * (n : ℝ) := by nlinarith
      exact_mod_cast hsq_lt
  have hC1 : 1 ≤ hiccupComplCount 2 n := one_le_hiccupComplCount (by decide) hn
  have hle : hiccupComplCount 2 n < ⌈(2 : ℝ) * Real.sqrt n⌉₊ :=
    (hiff _ hC1).mp le_rfl
  have hc2 : 2 ≤ ⌈(2 : ℝ) * Real.sqrt n⌉₊ := by omega
  have hge : ⌈(2 : ℝ) * Real.sqrt n⌉₊ - 1 ≤ hiccupComplCount 2 n :=
    (hiff _ (by omega)).mpr (by omega)
  omega

/-- Closed square-root formula for the $(0, 4, 1, 2)$-hiccup sequence: for every $n \ge 1$,
$a_2(n) = n + 1 + \lceil 2\sqrt{n} \rceil_+$. -/
theorem stdHiccupSeq_two_eq {n : ℕ} (hn : 1 ≤ n) :
    stdHiccupSeq 2 n = n + 1 + ⌈(2 : ℝ) * Real.sqrt n⌉₊ := by
  have ha := stdHiccupSeq_eq_add_hiccupComplCount (q := 2) (by decide) hn
  have hC := hiccupComplCount_two_add_one hn
  omega

/-- Radical ceiling form for $a_2(n)$ ($n \ge 1$): $a_2(n) = \lceil (1 + \sqrt{n})^2 \rceil_+$. -/
theorem stdHiccupSeq_two_eq_ceil_sq {n : ℕ} (hn : 1 ≤ n) :
    stdHiccupSeq 2 n = ⌈(1 + Real.sqrt n) ^ 2⌉₊ := by
  rw [stdHiccupSeq_two_eq hn]
  have hsq : (1 + Real.sqrt n) ^ 2 = (2 : ℝ) * Real.sqrt n + (n : ℝ) + 1 := by
    have hs : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    ring_nf
    linarith
  rw [hsq]
  apply le_antisymm
  · by_contra! hlt
    have hle_c : (⌈(2 : ℝ) * Real.sqrt n + (n : ℝ) + 1⌉₊ : ℝ) ≤
        ((n + 1 + ⌈(2 : ℝ) * Real.sqrt n⌉₊ - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt hlt
    have hge_r : (2 : ℝ) * Real.sqrt n + (n : ℝ) + 1 ≤
        (⌈(2 : ℝ) * Real.sqrt n + (n : ℝ) + 1⌉₊ : ℝ) := Nat.le_ceil _
    have hc_pos : 1 ≤ n + 1 + ⌈(2 : ℝ) * Real.sqrt n⌉₊ := by omega
    rw [Nat.cast_sub hc_pos, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hle_c
    have hlt_ceil : ((⌈(2 : ℝ) * Real.sqrt n⌉₊ : ℝ) - 1) < (2 : ℝ) * Real.sqrt n := by
      rcases eq_or_ne ⌈(2 : ℝ) * Real.sqrt n⌉₊ 0 with hc0 | hc0
      · rw [hc0, Nat.cast_zero]
        have : 0 ≤ (2 : ℝ) * Real.sqrt n := by positivity
        linarith
      · have hc1 : 1 ≤ ⌈(2 : ℝ) * Real.sqrt n⌉₊ := Nat.one_le_iff_ne_zero.mpr hc0
        have hlt_n : ((⌈(2 : ℝ) * Real.sqrt n⌉₊ - 1 : ℕ) : ℝ) < (2 : ℝ) * Real.sqrt n :=
          Nat.lt_ceil.mp (by omega)
        rwa [Nat.cast_sub hc1, Nat.cast_one] at hlt_n
    linarith
  · refine Nat.ceil_le.mpr ?_
    push_cast
    have hle := Nat.le_ceil ((2 : ℝ) * Real.sqrt n)
    linarith

end HiccupSequence

namespace Combinatorics.Grid

/-! ### Section 6.2: Extremal vertex counts of polyominoes -/

/-- The `Finset` of corner lattice points of a finite cell configuration
$P \subseteq \mathbb{Z} \times \mathbb{Z}$, where each unit square $[x, x + 1] \times [y, y + 1]$
represented by $(x, y) \in P$ contributes its four corners
$(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)$. -/
def polyominoVertices (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  P.biUnion fun c ↦ {(c.1, c.2), (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)}

/-- Definitional unfolding of `Combinatorics.Grid.polyominoVertices`. -/
theorem polyominoVertices_def (P : Finset (ℤ × ℤ)) :
    polyominoVertices P =
      P.biUnion fun c ↦ {(c.1, c.2), (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)} := rfl

/-- Coordinate membership characterization for `Combinatorics.Grid.polyominoVertices`: a lattice
point $v = (x, y)$ is a corner vertex of $P$ if and only if at least one of the four unit squares
incident to $(x, y)$ belongs to $P$. -/
@[simp, grind =]
theorem mem_polyominoVertices_iff {P : Finset (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ polyominoVertices P ↔
      v ∈ P ∨ (v.1 - 1, v.2) ∈ P ∨ (v.1, v.2 - 1) ∈ P ∨ (v.1 - 1, v.2 - 1) ∈ P := by
  rcases v with ⟨x, y⟩
  simp only [polyominoVertices_def, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hab
    · exact Or.inr (Or.inl (by simpa using hab))
    · exact Or.inr (Or.inr (Or.inl (by simpa using hab)))
    · exact Or.inr (Or.inr (Or.inr (by simpa using hab)))
  · rintro (h | h | h | h)
    · exact ⟨x, y, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨x - 1, y, h, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
    · exact ⟨x, y - 1, h, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
    · exact ⟨x - 1, y - 1, h, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩

@[simp, grind =]
theorem polyominoVertices_empty : polyominoVertices ∅ = ∅ := by
  simp [polyominoVertices_def]

/-- Every cell $(x, y) \in P$ appears in `Combinatorics.Grid.polyominoVertices` $P$ as its own
bottom-left corner. -/
theorem subset_polyominoVertices (P : Finset (ℤ × ℤ)) : P ⊆ polyominoVertices P :=
  fun _ hv ↦ mem_polyominoVertices_iff.mpr (Or.inl hv)

/-- Lattice translation commutes with `Combinatorics.Grid.polyominoVertices`. -/
theorem polyominoVertices_translate (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    polyominoVertices (P.map (gridTranslateIso t).toEquiv.toEmbedding) =
      (polyominoVertices P).map (gridTranslateIso t).toEquiv.toEmbedding := by
  ext ⟨x, y⟩
  simp only [mem_polyominoVertices_iff, Finset.mem_map, Equiv.toEmbedding_apply, Prod.exists]
  constructor
  · rintro (⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩)
    all_goals
      change (a + t.1, b + t.2) = _ at heq
      obtain ⟨hx, hy⟩ := Prod.mk.inj heq
    · exact ⟨a, b, Or.inl hab, Prod.ext hx hy⟩
    · exact ⟨a + 1, b, Or.inr (Or.inl (by simpa using hab)),
        Prod.ext (show a + 1 + t.1 = x by omega) hy⟩
    · exact ⟨a, b + 1, Or.inr (Or.inr (Or.inl (by simpa using hab))),
        Prod.ext hx (show b + 1 + t.2 = y by omega)⟩
    · exact ⟨a + 1, b + 1, Or.inr (Or.inr (Or.inr (by simpa using hab))),
        Prod.ext (show a + 1 + t.1 = x by omega) (show b + 1 + t.2 = y by omega)⟩
  · rintro ⟨a, b, hab | hab | hab | hab, heq⟩
    all_goals
      change (a + t.1, b + t.2) = (x, y) at heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · exact Or.inl ⟨a, b, hab, rfl⟩
    · exact Or.inr (Or.inl ⟨a - 1, b, hab,
        Prod.ext (show a - 1 + t.1 = a + t.1 - 1 by omega) rfl⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨a, b - 1, hab, Prod.ext rfl (show b - 1 + t.2 = b + t.2 - 1 by omega)⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨a - 1, b - 1, hab, Prod.ext (show a - 1 + t.1 = a + t.1 - 1 by omega)
          (show b - 1 + t.2 = b + t.2 - 1 by omega)⟩))

/-- Lattice translation preserves vertex cardinality. -/
@[simp, grind =]
theorem card_polyominoVertices_translate (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    (polyominoVertices (P.map (gridTranslateIso t).toEquiv.toEmbedding)).card =
      (polyominoVertices P).card := by
  rw [polyominoVertices_translate, Finset.card_map]

/-- Coordinate swap commutes with `Combinatorics.Grid.polyominoVertices`. -/
theorem polyominoVertices_swap (P : Finset (ℤ × ℤ)) :
    polyominoVertices (P.map gridSwapIso.toEquiv.toEmbedding) =
      (polyominoVertices P).map gridSwapIso.toEquiv.toEmbedding := by
  ext ⟨x, y⟩
  simp only [mem_polyominoVertices_iff, Finset.mem_map, Equiv.toEmbedding_apply, Prod.exists]
  constructor
  · rintro (⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩)
    all_goals
      change (b, a) = _ at heq
      obtain ⟨hx, hy⟩ := Prod.mk.inj heq
    · exact ⟨a, b, Or.inl hab, Prod.ext hx hy⟩
    · exact ⟨a, b + 1, Or.inr (Or.inr (Or.inl (by simpa using hab))),
        Prod.ext (show b + 1 = x by omega) hy⟩
    · exact ⟨a + 1, b, Or.inr (Or.inl (by simpa using hab)),
        Prod.ext hx (show a + 1 = y by omega)⟩
    · exact ⟨a + 1, b + 1, Or.inr (Or.inr (Or.inr (by simpa using hab))),
        Prod.ext (show b + 1 = x by omega) (show a + 1 = y by omega)⟩
  · rintro ⟨a, b, hab | hab | hab | hab, heq⟩
    all_goals
      change (b, a) = (x, y) at heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · exact Or.inl ⟨a, b, hab, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨a - 1, b, hab, rfl⟩))
    · exact Or.inr (Or.inl ⟨a, b - 1, hab, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨a - 1, b - 1, hab, rfl⟩))

/-- Coordinate swap preserves vertex cardinality. -/
@[simp, grind =]
theorem card_polyominoVertices_swap (P : Finset (ℤ × ℤ)) :
    (polyominoVertices (P.map gridSwapIso.toEquiv.toEmbedding)).card =
      (polyominoVertices P).card := by
  rw [polyominoVertices_swap, Finset.card_map]

/-- Horizontal cell reflection preserves vertex cardinality via $(x, y) \mapsto (1 - x, y)$. -/
@[simp, grind =]
theorem card_polyominoVertices_reflectX (P : Finset (ℤ × ℤ)) :
    (polyominoVertices (P.map gridReflectXIso.toEquiv.toEmbedding)).card =
      (polyominoVertices P).card := by
  let emb : (ℤ × ℤ) ↪ (ℤ × ℤ) :=
    ⟨fun v ↦ (1 - v.1, v.2), fun u v h ↦ Prod.ext (by have := (Prod.mk.inj h).1; omega)
      (Prod.mk.inj h).2⟩
  have himg : (polyominoVertices (P.map gridReflectXIso.toEquiv.toEmbedding)).map emb =
      polyominoVertices P := by
    ext ⟨x, y⟩
    simp only [Finset.mem_map, emb, mem_polyominoVertices_iff, Equiv.toEmbedding_apply,
      Prod.exists]
    constructor
    · rintro ⟨u, v, (⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩),
        huv⟩
      all_goals
        change (-a, b) = _ at heq
        change (1 - u, v) = (x, y) at huv
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        obtain ⟨hx, hy⟩ := Prod.mk.inj huv
      · exact Or.inr (Or.inl (by
          have ha : x - 1 = a := by omega
          have hb : y = b := by omega
          rwa [ha, hb]))
      · exact Or.inl (by
          have ha : x = a := by omega
          have hb : y = b := by omega
          rwa [← Prod.eta (x, y), ha, hb])
      · exact Or.inr (Or.inr (Or.inr (by
          have ha : x - 1 = a := by omega
          have hb : y - 1 = b := by omega
          rwa [ha, hb])))
      · exact Or.inr (Or.inr (Or.inl (by
          have ha : x = a := by omega
          have hb : y - 1 = b := by omega
          rwa [ha, hb])))
    · rintro (h | h | h | h)
      · exact ⟨1 - x, y, Or.inr (Or.inl ⟨x, y, h,
          Prod.ext (show -x = 1 - x - 1 by omega) rfl⟩),
          Prod.ext (show 1 - (1 - x) = x by omega) rfl⟩
      · exact ⟨1 - x, y, Or.inl ⟨x - 1, y, h,
          Prod.ext (show -(x - 1) = 1 - x by omega) rfl⟩,
          Prod.ext (show 1 - (1 - x) = x by omega) rfl⟩
      · exact ⟨1 - x, y, Or.inr (Or.inr (Or.inr ⟨x, y - 1, h,
          Prod.ext (show -x = 1 - x - 1 by omega) rfl⟩)),
          Prod.ext (show 1 - (1 - x) = x by omega) rfl⟩
      · exact ⟨1 - x, y, Or.inr (Or.inr (Or.inl ⟨x - 1, y - 1, h,
          Prod.ext (show -(x - 1) = 1 - x by omega) rfl⟩)),
          Prod.ext (show 1 - (1 - x) = x by omega) rfl⟩
  rw [← himg, Finset.card_map]

/-- Vertical cell reflection preserves vertex cardinality. -/
@[simp, grind =]
theorem card_polyominoVertices_reflectY (P : Finset (ℤ × ℤ)) :
    (polyominoVertices (P.map gridReflectYIso.toEquiv.toEmbedding)).card =
      (polyominoVertices P).card := by
  have heq : P.map gridReflectYIso.toEquiv.toEmbedding =
      ((P.map gridSwapIso.toEquiv.toEmbedding).map gridReflectXIso.toEquiv.toEmbedding).map
        gridSwapIso.toEquiv.toEmbedding := by
    ext ⟨x, y⟩
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Prod.exists]
    constructor
    · rintro ⟨a, b, hab, h⟩
      change (a, -b) = (x, y) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨-b, a, ⟨b, a, ⟨a, b, hab, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨u₁, v₁, ⟨u₂, v₂, ⟨a, b, hab, h1⟩, h2⟩, h3⟩
      change (b, a) = (u₂, v₂) at h1
      change (-u₂, v₂) = (u₁, v₁) at h2
      change (v₁, u₁) = (x, y) at h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      exact ⟨a, b, hab, rfl⟩
  rw [heq, card_polyominoVertices_swap, card_polyominoVertices_reflectX,
    card_polyominoVertices_swap]

/-- Counterclockwise $90^\circ$ cell rotation preserves vertex cardinality. -/
@[simp, grind =]
theorem card_polyominoVertices_rotate90 (P : Finset (ℤ × ℤ)) :
    (polyominoVertices (P.map gridRotate90Iso.toEquiv.toEmbedding)).card =
      (polyominoVertices P).card := by
  have heq : P.map gridRotate90Iso.toEquiv.toEmbedding =
      (P.map gridSwapIso.toEquiv.toEmbedding).map gridReflectXIso.toEquiv.toEmbedding := by
    ext ⟨x, y⟩
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Prod.exists]
    constructor
    · rintro ⟨a, b, hab, h⟩
      change (-b, a) = (x, y) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨b, a, ⟨a, b, hab, rfl⟩, rfl⟩
    · rintro ⟨u, v, ⟨a, b, hab, h1⟩, h2⟩
      change (b, a) = (u, v) at h1
      change (-u, v) = (x, y) at h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact ⟨a, b, hab, rfl⟩
  rw [heq, card_polyominoVertices_reflectX, card_polyominoVertices_swap]

/-- **Universal Projection Lower Bound on Lattice Cell Vertices**: for every nonempty finite cell
configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ (connected or disconnected, with or without
holes), the number of corner vertices satisfies
$|V(P)| \ge |P| + 1 + |\pi_X(P)| + |\pi_Y(P)|$. -/
theorem card_add_one_add_card_proj_le_card_polyominoVertices {P : Finset (ℤ × ℤ)}
    (hP : P.Nonempty) :
    P.card + 1 + (projX P).card + (projY P).card ≤ (polyominoVertices P).card := by
  let V := polyominoVertices P
  have hYx : ∀ x : {x // x ∈ projX P}, ((P.filter fun c ↦ c.1 = x.1).image Prod.snd).Nonempty := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hxy⟩ := mem_projX.mp hx
    exact ⟨y, Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hxy, rfl⟩, rfl⟩⟩
  let ymax : {x // x ∈ projX P} → ℤ :=
    fun x ↦ ((P.filter fun c ↦ c.1 = x.1).image Prod.snd).max' (hYx x)
  have hymax_mem : ∀ x : {x // x ∈ projX P}, (x.1, ymax x) ∈ P := by
    intro x
    obtain ⟨c, hc, hcy⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hYx x))
    obtain ⟨hcP, hcx⟩ := Finset.mem_filter.mp hc
    have hc_eq : c = (x.1, ymax x) := Prod.ext hcx hcy
    rwa [← hc_eq]
  have hXv : ∀ v : {v // v ∈ projY V}, ((V.filter fun p ↦ p.2 = v.1).image Prod.fst).Nonempty := by
    rintro ⟨v, hv⟩
    obtain ⟨u, huv⟩ := mem_projY.mp hv
    exact ⟨u, Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨huv, rfl⟩, rfl⟩⟩
  let umax : {v // v ∈ projY V} → ℤ :=
    fun v ↦ ((V.filter fun p ↦ p.2 = v.1).image Prod.fst).max' (hXv v)
  have humax_mem : ∀ v : {v // v ∈ projY V}, (umax v, v.1) ∈ V := by
    intro v
    obtain ⟨p, hp, hpu⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hXv v))
    obtain ⟨hpV, hpv⟩ := Finset.mem_filter.mp hp
    have hp_eq : p = (umax v, v.1) := Prod.ext hpu hpv
    rwa [← hp_eq]
  let A : Finset (ℤ × ℤ) := P
  let B : Finset (ℤ × ℤ) := (projX P).attach.image fun x ↦ (x.1, ymax x + 1)
  let C : Finset (ℤ × ℤ) := (projY V).attach.image fun v ↦ (umax v, v.1)
  have hA_sub : A ⊆ V := subset_polyominoVertices P
  have hB_sub : B ⊆ V := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨x, _, rfl⟩
    exact mem_polyominoVertices_iff.mpr (Or.inr (Or.inr (Or.inl (by simpa using hymax_mem x))))
  have hC_sub : C ⊆ V := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩
    exact humax_mem v
  have hcardB : B.card = (projX P).card := by
    rw [Finset.card_image_of_injective _ fun x₁ x₂ h ↦ Subtype.ext (Prod.mk.inj h).1,
      Finset.card_attach]
  have hcardC : C.card = (projY V).card := by
    rw [Finset.card_image_of_injective _ fun v₁ v₂ h ↦ Subtype.ext (Prod.mk.inj h).2,
      Finset.card_attach]
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    rcases Finset.mem_image.mp hwB with ⟨x, _, rfl⟩
    have hmem : ymax x + 1 ∈ (P.filter fun c ↦ c.1 = x.1).image Prod.snd :=
      Finset.mem_image.mpr ⟨(x.1, ymax x + 1), Finset.mem_filter.mpr ⟨hwA, rfl⟩, rfl⟩
    have hle : ymax x + 1 ≤ ymax x := Finset.le_max' _ _ hmem
    omega
  have hdisjAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro w hwA hwC
    rcases Finset.mem_image.mp hwC with ⟨v, _, rfl⟩
    have hplus : (umax v + 1, v.1) ∈ V :=
      mem_polyominoVertices_iff.mpr (Or.inr (Or.inl (by simpa using hwA)))
    have hmem : umax v + 1 ∈ (V.filter fun p ↦ p.2 = v.1).image Prod.fst :=
      Finset.mem_image.mpr ⟨(umax v + 1, v.1), Finset.mem_filter.mpr ⟨hplus, rfl⟩, rfl⟩
    have hle : umax v + 1 ≤ umax v := Finset.le_max' _ _ hmem
    omega
  have hdisjBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro w hwB hwC
    rcases Finset.mem_image.mp hwB with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hwC with ⟨v, _, heq⟩
    obtain ⟨hxv, hyv⟩ := Prod.mk.inj heq
    have htr : (umax v + 1, v.1) ∈ V := by
      refine mem_polyominoVertices_iff.mpr (Or.inr (Or.inr (Or.inr ?_)))
      have hx_eq : umax v + 1 - 1 = x.1 := by omega
      have hy_eq : v.1 - 1 = ymax x := by omega
      rw [hx_eq, hy_eq]
      exact hymax_mem x
    have hmem : umax v + 1 ∈ (V.filter fun p ↦ p.2 = v.1).image Prod.fst :=
      Finset.mem_image.mpr ⟨(umax v + 1, v.1), Finset.mem_filter.mpr ⟨htr, rfl⟩, rfl⟩
    have hle : umax v + 1 ≤ umax v := Finset.le_max' _ _ hmem
    omega
  have hprojY_nonempty : (projY P).Nonempty := by
    obtain ⟨⟨x₀, y₀⟩, h₀⟩ := hP
    exact ⟨y₀, mem_projY.mpr ⟨x₀, h₀⟩⟩
  let ytop := (projY P).max' hprojY_nonempty
  have hytop_notMem : ytop + 1 ∉ projY P := fun hm ↦ by
    have hle := Finset.le_max' (projY P) (ytop + 1) hm
    omega
  have hins_sub : insert (ytop + 1) (projY P) ⊆ projY V := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyP
    · obtain ⟨x₀, hx₀⟩ := mem_projY.mp (Finset.max'_mem (projY P) hprojY_nonempty)
      exact mem_projY.mpr ⟨x₀,
        mem_polyominoVertices_iff.mpr (Or.inr (Or.inr (Or.inl (by simpa using hx₀))))⟩
    · obtain ⟨x₀, hx₀⟩ := mem_projY.mp hyP
      exact mem_projY.mpr ⟨x₀, subset_polyominoVertices P hx₀⟩
  have hcardY : (projY P).card + 1 ≤ (projY V).card := by
    have hle := Finset.card_le_card hins_sub
    rw [Finset.card_insert_of_notMem hytop_notMem] at hle
    exact hle
  have hunion_sub : A ∪ B ∪ C ⊆ V :=
    Finset.union_subset (Finset.union_subset hA_sub hB_sub) hC_sub
  have hdisjABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hdisjAC, hdisjBC⟩
  have hsum_le : A.card + B.card + C.card ≤ V.card := by
    calc
      A.card + B.card + C.card = (A ∪ B ∪ C).card := by
        rw [Finset.card_union_of_disjoint hdisjABC, Finset.card_union_of_disjoint hdisjAB]
      _ ≤ V.card := Finset.card_le_card hunion_sub
  rw [hcardB, hcardC] at hsum_le
  dsimp [A, V] at hsum_le hcardY
  omega

/-- **Universal Square-Root Lower Bound on Lattice Cell Vertices**: for every nonempty finite cell
configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ (connected or disconnected, with or without
holes), $|V(P)| \ge |P| + 1 + \lceil 2\sqrt{|P|} \rceil_+$. -/
theorem card_add_one_add_ceil_two_mul_sqrt_le_card_polyominoVertices {P : Finset (ℤ × ℤ)}
    (hP : P.Nonempty) :
    P.card + 1 + ⌈(2 : ℝ) * Real.sqrt P.card⌉₊ ≤ (polyominoVertices P).card := by
  have h1 := card_add_one_add_card_proj_le_card_polyominoVertices hP
  have h2 := ceil_two_mul_sqrt_card_le_card_proj_add P
  omega

private lemma polyominoVertices_rectStripPolyomino_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    polyominoVertices (rectStripPolyomino a b 0) =
      Finset.Icc (0 : ℤ) (a : ℤ) ×ˢ Finset.Icc (0 : ℤ) (b : ℤ) := by
  ext ⟨x, y⟩
  simp only [mem_polyominoVertices_iff, mem_rectStripPolyomino, Nat.cast_zero, Finset.mem_product,
    Finset.mem_Icc]
  omega

private lemma polyominoVertices_rectStripPolyomino_pos {a b k : ℕ} (hb : 1 ≤ b) (hk1 : 1 ≤ k)
    (hka : k ≤ a) :
    polyominoVertices (rectStripPolyomino a b k) =
      Finset.Icc (0 : ℤ) (a : ℤ) ×ˢ Finset.Icc (0 : ℤ) (b : ℤ) ∪
        Finset.Icc (0 : ℤ) (k : ℤ) ×ˢ {(b : ℤ) + 1} := by
  ext ⟨x, y⟩
  simp only [mem_polyominoVertices_iff, mem_rectStripPolyomino, Finset.mem_union,
    Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
  omega

private lemma two_mul_card_polyominoVertices_rectStripPolyomino {a b k : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hka : k ≤ a) :
    2 * (polyominoVertices (rectStripPolyomino a b k)).card =
      2 * (rectStripPolyomino a b k).card + 2 +
        polyominoPerimeter (rectStripPolyomino a b k) := by
  have hhand := two_mul_internalEdges_add_polyominoPerimeter (rectStripPolyomino a b k)
  rw [card_rectStripPolyomino] at hhand ⊢
  have htoNat : ∀ z : ℕ, ((z : ℤ) + 1 - 0).toNat = z + 1 := fun _ ↦ by omega
  have hmul : 2 * a * b = 2 * (a * b) := Nat.mul_assoc 2 a b
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [polyominoVertices_rectStripPolyomino_zero ha hb, Finset.card_product, Int.card_Icc,
      Int.card_Icc, htoNat, htoNat]
    rw [internalEdges_rectStripPolyomino_zero ha hb, hmul] at hhand
    have hab : a + b ≤ 2 * (a * b) := by nlinarith
    have hexp : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
    omega
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    rw [polyominoVertices_rectStripPolyomino_pos hb hk1 hka]
    have hdisj : Disjoint (Finset.Icc (0 : ℤ) (a : ℤ) ×ˢ Finset.Icc (0 : ℤ) (b : ℤ))
        (Finset.Icc (0 : ℤ) (k : ℤ) ×ˢ {(b : ℤ) + 1}) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton] at h1 h2
      omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      Int.card_Icc, Int.card_Icc, Int.card_Icc, Finset.card_singleton, htoNat, htoNat, htoNat,
      mul_one]
    rw [internalEdges_rectStripPolyomino_pos hb hk1 hka, hmul] at hhand
    have hab : a + b ≤ 2 * (a * b) := by nlinarith
    have hexp : (a + 1) * (b + 1) + (k + 1) = a * b + k + a + b + 2 := by ring
    omega

/-- For every $n \ge 1$, `Combinatorics.Grid.basicPolyomino` attains the minimum vertex count
$n + 1 + \lceil 2\sqrt{n} \rceil_+$. -/
theorem card_polyominoVertices_basicPolyomino {n : ℕ} (hn : 1 ≤ n) :
    (polyominoVertices (basicPolyomino n)).card = n + 1 + ⌈(2 : ℝ) * Real.sqrt n⌉₊ := by
  have hl : 1 ≤ decompSide n := decompSide_pos hn
  have hklt : decompRem n < decompSide n + decompEps n := decompRem_lt n
  have h2 := two_mul_card_polyominoVertices_rectStripPolyomino
    (a := decompSide n + decompEps n) (b := decompSide n) (k := decompRem n)
    (by omega) hl (by omega)
  rw [← basicPolyomino_def, card_basicPolyomino, polyominoPerimeter_basicPolyomino] at h2
  omega

/-- Over all $n$-ominoes ($n \ge 1$), the least number of corner vertices is
$n + 1 + \lceil 2\sqrt{n} \rceil_+$. -/
theorem isLeast_card_polyominoVertices_isNOmino {n : ℕ} (hn : 1 ≤ n) :
    IsLeast ((fun P ↦ (polyominoVertices P).card) '' {P : Finset (ℤ × ℤ) | IsNOmino n P})
      (n + 1 + ⌈(2 : ℝ) * Real.sqrt n⌉₊) := by
  refine ⟨⟨basicPolyomino n, isNOmino_basicPolyomino hn, card_polyominoVertices_basicPolyomino hn⟩,
    ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [← hP.card_eq]
  exact card_add_one_add_ceil_two_mul_sqrt_le_card_polyominoVertices hP.isPolyomino.nonempty

/-- Over all $n$-ominoes ($n \ge 1$), the least number of corner vertices equals the
$(0, 4, 1, 2)$-hiccup term $a_2(n)$. -/
theorem isLeast_card_polyominoVertices_eq_stdHiccupSeq_two {n : ℕ} (hn : 1 ≤ n) :
    IsLeast ((fun P ↦ (polyominoVertices P).card) '' {P : Finset (ℤ × ℤ) | IsNOmino n P})
      (HiccupSequence.stdHiccupSeq 2 n) := by
  rw [HiccupSequence.stdHiccupSeq_two_eq hn]
  exact isLeast_card_polyominoVertices_isNOmino hn

/-- Infimum form of the minimum vertex count of $n$-ominoes ($n \ge 1$):
$\inf \{ |V(P)| \mid P \text{ is an } n\text{-omino} \} = n + 1 + \lceil 2\sqrt{n} \rceil_+$. -/
theorem sInf_card_polyominoVertices_isNOmino {n : ℕ} (hn : 1 ≤ n) :
    sInf ((fun P ↦ (polyominoVertices P).card) '' {P : Finset (ℤ × ℤ) | IsNOmino n P}) =
      n + 1 + ⌈(2 : ℝ) * Real.sqrt n⌉₊ :=
  (isLeast_card_polyominoVertices_isNOmino hn).csInf_eq

/-- Infimum form identifying the minimum vertex count of $n$-ominoes ($n \ge 1$) with $a_2(n)$. -/
theorem sInf_card_polyominoVertices_isNOmino_eq_stdHiccupSeq_two {n : ℕ} (hn : 1 ≤ n) :
    sInf ((fun P ↦ (polyominoVertices P).card) '' {P : Finset (ℤ × ℤ) | IsNOmino n P}) =
      HiccupSequence.stdHiccupSeq 2 n :=
  (isLeast_card_polyominoVertices_eq_stdHiccupSeq_two hn).csInf_eq

/-- Over all $n$-cell subsets $P \subseteq \mathbb{Z} \times \mathbb{Z}$ ($n \ge 1$, connected or
disconnected), the least number of corner vertices is $n + 1 + \lceil 2\sqrt{n} \rceil_+$. -/
theorem isLeast_card_polyominoVertices_card_eq {n : ℕ} (hn : 1 ≤ n) :
    IsLeast ((fun P ↦ (polyominoVertices P).card) '' {P : Finset (ℤ × ℤ) | P.card = n})
      (n + 1 + ⌈(2 : ℝ) * Real.sqrt n⌉₊) := by
  refine ⟨⟨basicPolyomino n, card_basicPolyomino n, card_polyominoVertices_basicPolyomino hn⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  change P.card = n at hP
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  rw [← hP]
  exact card_add_one_add_ceil_two_mul_sqrt_le_card_polyominoVertices hne

end Combinatorics.Grid

namespace SimpleGraph

/-! ### Section 6.3: Monochromatic pairs in vertex colorings of `K_N` -/

/-- Computable decidability for `Sym2.lift` of a decidable symmetric relation. -/
instance instDecidablePredSym2Lift {α : Type*} (r : {r : α → α → Prop // ∀ u v, r u v = r v u})
    [DecidableRel r.1] : DecidablePred (Sym2.lift r) :=
  fun z ↦ z.recOnSubsingleton fun u v ↦ inferInstanceAs (Decidable (r.1 u v))

/-- The `Finset` of monochromatic edges of $K_N$ (`⊤ : SimpleGraph (Fin N)`) under a vertex
$q$-coloring $f : \mathrm{Fin}\,N \to \mathrm{Fin}\,q$. -/
def monochromaticEdgeFinset {N q : ℕ} (f : Fin N → Fin q) : Finset (Sym2 (Fin N)) :=
  (⊤ : SimpleGraph (Fin N)).edgeFinset.filter
    (Sym2.lift ⟨fun u v ↦ f u = f v, fun _ _ ↦ propext eq_comm⟩)

/-- Definitional unfolding of `SimpleGraph.monochromaticEdgeFinset`. -/
theorem monochromaticEdgeFinset_def {N q : ℕ} (f : Fin N → Fin q) :
    monochromaticEdgeFinset f =
      (⊤ : SimpleGraph (Fin N)).edgeFinset.filter
        (Sym2.lift ⟨fun u v ↦ f u = f v, fun _ _ ↦ propext eq_comm⟩) := rfl

@[simp, grind =]
theorem mk_mem_monochromaticEdgeFinset_iff {N q : ℕ} {f : Fin N → Fin q} {u v : Fin N} :
    s(u, v) ∈ monochromaticEdgeFinset f ↔ u ≠ v ∧ f u = f v := by
  simp [monochromaticEdgeFinset_def]

/-- The number of monochromatic edges of $K_N$ under a vertex $q$-coloring
$f : \mathrm{Fin}\,N \to \mathrm{Fin}\,q$. -/
def monochromaticEdgeCount {N q : ℕ} (f : Fin N → Fin q) : ℕ :=
  (monochromaticEdgeFinset f).card

/-- Definitional unfolding of `SimpleGraph.monochromaticEdgeCount`. -/
theorem monochromaticEdgeCount_def {N q : ℕ} (f : Fin N → Fin q) :
    monochromaticEdgeCount f = (monochromaticEdgeFinset f).card := rfl

private lemma card_offDiag_image_sym2 {α : Type*} [DecidableEq α] (S : Finset α) :
    (S.offDiag.image fun p ↦ s(p.1, p.2)).card = S.card.choose 2 := by
  let E := S.offDiag.image fun p ↦ s(p.1, p.2)
  have hfib : ∀ e ∈ E, (S.offDiag.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    obtain ⟨hu, hv, hne⟩ := Finset.mem_offDiag.mp huv
    have hfilt : (S.offDiag.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
        Prod.swap_prod_mk, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hu, hv, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hv, hu, hne.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    have hp_ne : (u, v) ≠ (v, u) := fun h ↦ hne (Prod.mk.inj h).1
    rw [hfilt, Finset.card_pair hp_ne]
  have hsum := Finset.card_eq_sum_card_image (fun p ↦ s(p.1, p.2)) S.offDiag
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.offDiag_card] at hsum
  have hchoose : 2 * S.card.choose 2 = S.card * S.card - S.card := by
    rw [Nat.choose_two_right]
    rcases S.card with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      have h2 : 2 * ((k + 1) * k / 2) = (k + 1) * k := by
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · rw [show (t + t + 1) * (t + t) = 2 * ((2 * t + 1) * t) by ring,
            Nat.mul_div_right _ (by decide)]
        · rw [show (2 * t + 1 + 1) * (2 * t + 1) = 2 * ((t + 1) * (2 * t + 1)) by ring,
            Nat.mul_div_right _ (by decide)]
      have hsq : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      omega
  dsimp [E] at hsum
  omega

/-- Fiber-size binomial formula: for any coloring $f : \mathrm{Fin}\,N \to \mathrm{Fin}\,q$, the
number of monochromatic edges of $K_N$ is $\sum_{c \in \mathrm{Fin}\,q} \binom{|f^{-1}(c)|}{2}$. -/
theorem monochromaticEdgeCount_eq_sum_choose_two {N q : ℕ} (f : Fin N → Fin q) :
    monochromaticEdgeCount f =
      ∑ c : Fin q, ((Finset.univ.filter fun v ↦ f v = c).card).choose 2 := by
  let S : Fin q → Finset (Fin N) := fun c ↦ Finset.univ.filter fun v ↦ f v = c
  let E : Fin q → Finset (Sym2 (Fin N)) := fun c ↦ (S c).offDiag.image fun p ↦ s(p.1, p.2)
  have hpart : monochromaticEdgeFinset f = Finset.univ.biUnion E := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mk_mem_monochromaticEdgeFinset_iff, Finset.mem_biUnion, Finset.mem_univ,
        true_and, E, S, Finset.mem_image, Finset.mem_offDiag, Finset.mem_filter, Sym2.eq,
        Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.exists]
      constructor
      · rintro ⟨hne, hf⟩
        exact ⟨f u, u, v, ⟨rfl, hf.symm, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
      · rintro ⟨c, a, b, ⟨ha, hb, hne⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨hne, ha.trans hb.symm⟩
        · exact ⟨hne.symm, hb.trans ha.symm⟩
  have hdisj : (((Finset.univ : Finset (Fin q)) : Set (Fin q))).PairwiseDisjoint E := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    rcases Finset.mem_image.mp he₁ with ⟨⟨u₁, v₁⟩, hu₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨⟨u₂, v₂⟩, hu₂, heq⟩
    have hc₁ : f u₁ = c₁ := (Finset.mem_filter.mp (Finset.mem_offDiag.mp hu₁).1).2
    have hc₂_u : f u₂ = c₂ := (Finset.mem_filter.mp (Finset.mem_offDiag.mp hu₂).1).2
    have hc₂_v : f v₂ = c₂ := (Finset.mem_filter.mp (Finset.mem_offDiag.mp hu₂).2.1).2
    dsimp only at heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hne (hc₁.symm.trans hc₂_u)
    · exact hne (hc₁.symm.trans hc₂_v)
  rw [monochromaticEdgeCount_def, hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun c _ ↦ card_offDiag_image_sym2 (S c)

private lemma sum_fiber_card {N q : ℕ} (f : Fin N → Fin q) :
    (∑ c : Fin q, (Finset.univ.filter fun u : Fin N ↦ f u = c).card) = N := by
  have hpart : (Finset.univ : Finset (Fin N)) =
      Finset.univ.biUnion fun c : Fin q ↦ Finset.univ.filter fun u ↦ f u = c := by
    ext u
    simp
  have hdisj : (((Finset.univ : Finset (Fin q)) : Set (Fin q))).PairwiseDisjoint
      (fun c : Fin q ↦ Finset.univ.filter fun u : Fin N ↦ f u = c) := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  have htot := congrArg Finset.card hpart
  rw [Finset.card_fin, Finset.card_biUnion hdisj] at htot
  exact htot.symm

/-- The minimum number $E_q(N)$ of monochromatic edges of $K_N$ over all vertex colorings
$f : \mathrm{Fin}\,N \to \mathrm{Fin}\,q$. -/
noncomputable def minMonochromaticEdges (q N : ℕ) : ℕ :=
  sInf (monochromaticEdgeCount '' (Set.univ : Set (Fin N → Fin q)))

/-- Definitional unfolding of `SimpleGraph.minMonochromaticEdges`. -/
theorem minMonochromaticEdges_def (q N : ℕ) :
    minMonochromaticEdges q N =
      sInf (monochromaticEdgeCount '' (Set.univ : Set (Fin N → Fin q))) := rfl

@[simp, grind =]
theorem minMonochromaticEdges_zero_right (q : ℕ) : minMonochromaticEdges q 0 = 0 := by
  rw [minMonochromaticEdges_def]
  have hmem : (0 : ℕ) ∈ monochromaticEdgeCount '' (Set.univ : Set (Fin 0 → Fin q)) := by
    refine ⟨Fin.elim0, Set.mem_univ _, ?_⟩
    simp [monochromaticEdgeCount_def, monochromaticEdgeFinset_def]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le hmem)

/-- For every coloring $f : \mathrm{Fin}\,N \to \mathrm{Fin}\,q$,
`minMonochromaticEdges q N ≤ monochromaticEdgeCount f`. -/
theorem minMonochromaticEdges_le_monochromaticEdgeCount {q N : ℕ} (f : Fin N → Fin q) :
    minMonochromaticEdges q N ≤ monochromaticEdgeCount f := by
  rw [minMonochromaticEdges_def]
  exact Nat.sInf_le ⟨f, Set.mem_univ f, rfl⟩

/-- For $q \ge 1$ and every $N \in \mathbb{N}$, `minMonochromaticEdges q N` is the least element of
the set of monochromatic edge counts of $q$-colorings of $K_N$. -/
theorem isLeast_minMonochromaticEdges {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    IsLeast (monochromaticEdgeCount '' (Set.univ : Set (Fin N → Fin q)))
      (minMonochromaticEdges q N) := by
  have hne : (monochromaticEdgeCount '' (Set.univ : Set (Fin N → Fin q))).Nonempty :=
    ⟨monochromaticEdgeCount (fun _ ↦ ⟨0, hq⟩), ⟨fun _ ↦ ⟨0, hq⟩, Set.mem_univ _, rfl⟩⟩
  rw [minMonochromaticEdges_def]
  exact ⟨Nat.sInf_mem hne, fun _ hm ↦ Nat.sInf_le hm⟩

private lemma exists_coloring_with_fiber_card {q : ℕ} (v : Fin q → ℕ) :
    ∃ f : Fin (∑ i, v i) → Fin q,
      ∀ c : Fin q, (Finset.univ.filter fun u ↦ f u = c).card = v c := by
  let e : Fin (∑ i, v i) ≃ Σ i : Fin q, Fin (v i) :=
    (Fintype.equivOfCardEq (by simp)).symm
  refine ⟨fun u ↦ (e u).1, fun c ↦ ?_⟩
  let emb : Fin (v c) ↪ Fin (∑ i, v i) :=
    ⟨fun j ↦ e.symm ⟨c, j⟩, fun j₁ j₂ h ↦ eq_of_heq (Sigma.ext_iff.mp (e.symm.injective h)).2⟩
  have hfilt : (Finset.univ.filter fun u ↦ (e u).1 = c) = Finset.univ.map emb := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro huc
      rcases he : e u with ⟨c', j⟩
      have hc : c' = c := by rw [← huc, he]
      subst hc
      exact ⟨j, by change e.symm ⟨c', j⟩ = u; rw [← he, e.symm_apply_apply]⟩
    · rintro ⟨j, rfl⟩
      change (e (e.symm ⟨c, j⟩)).1 = c
      rw [e.apply_symm_apply]
  rw [hfilt, Finset.card_map, Finset.card_fin]

private lemma sum_fin_ite_lt {q r : ℕ} (hr : r ≤ q) (a b : ℕ) :
    (∑ i : Fin q, if i.1 < r then a else b) = r * a + (q - r) * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hlt_card : (Finset.univ.filter fun i : Fin q ↦ i.1 < r).card = r := by
    let emb : Fin r ↪ Fin q := ⟨fun j ↦ ⟨j.1, j.2.trans_le hr⟩,
      fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
    have heq : (Finset.univ.filter fun i : Fin q ↦ i.1 < r) = Finset.univ.map emb := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun hkr ↦ ⟨⟨k, hkr⟩, rfl⟩, ?_⟩
      rintro ⟨j, hj⟩
      have hkj : j.1 = k := congrArg Fin.val hj
      exact hkj ▸ j.2
    rw [heq, Finset.card_map, Finset.card_fin]
  have hge_card : (Finset.univ.filter fun i : Fin q ↦ ¬ i.1 < r).card = q - r := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
      (p := fun i : Fin q ↦ i.1 < r)
    rw [hlt_card, Finset.card_fin] at htot
    omega
  rw [hlt_card, hge_card]

private lemma two_mul_intCast_choose_two (x : ℕ) :
    (2 : ℤ) * (x.choose 2 : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := by
  rw [Nat.choose_two_right]
  rcases x with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    have h2 : 2 * ((k + 1) * k / 2) = (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [show (t + t + 1) * (t + t) = 2 * ((2 * t + 1) * t) by ring,
          Nat.mul_div_right _ (by decide)]
      · rw [show (2 * t + 1 + 1) * (2 * t + 1) = 2 * ((t + 1) * (2 * t + 1)) by ring,
          Nat.mul_div_right _ (by decide)]
    have hcast : ((2 * ((k + 1) * k / 2) : ℕ) : ℤ) = (((k + 1) * k : ℕ) : ℤ) :=
      congrArg Nat.cast h2
    push_cast at hcast ⊢
    linarith

private lemma sum_sq_excess_eq {q : ℕ} (v : Fin q → ℕ) {m r : ℕ} (hrq : r ≤ q)
    (hN : ∑ i : Fin q, v i = q * m + r) :
    (∑ i : Fin q, ((v i : ℤ) - m) * ((v i : ℤ) - m - 1)) =
      2 * (∑ i : Fin q, ((v i).choose 2 : ℤ)) -
        2 * (((q - r : ℕ) : ℤ) * (m.choose 2 : ℤ) + (r : ℤ) * ((m + 1).choose 2 : ℤ)) := by
  have hterm : ∀ i : Fin q,
      ((v i : ℤ) - m) * ((v i : ℤ) - m - 1) =
        2 * ((v i).choose 2 : ℤ) - 2 * (m : ℤ) * (v i : ℤ) + (m : ℤ) * ((m : ℤ) + 1) := by
    intro i
    have h2 := two_mul_intCast_choose_two (v i)
    linarith
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsum_cast : (∑ i : Fin q, (v i : ℤ)) = (q : ℤ) * m + r := by
    rw [← Nat.cast_sum, hN]
    push_cast
    rfl
  have hm2 := two_mul_intCast_choose_two m
  have hm12 := two_mul_intCast_choose_two (m + 1)
  push_cast at hm12
  have hrhs :
      (2 : ℤ) * (((q - r : ℕ) : ℤ) * (m.choose 2 : ℤ) + (r : ℤ) * ((m + 1).choose 2 : ℤ)) =
        ((q : ℤ) - r) * ((2 : ℤ) * (m.choose 2 : ℤ)) +
          (r : ℤ) * ((2 : ℤ) * ((m + 1).choose 2 : ℤ)) := by
    rw [Int.ofNat_sub hrq]
    ring
  rw [hsum_cast, hrhs, hm2, hm12]
  ring

private lemma prod_sub_succ_nonneg (x m : ℤ) : 0 ≤ (x - m) * (x - m - 1) := by
  rcases le_or_gt x m with h | h
  · have h1 : x - m ≤ 0 := by omega
    have h2 : x - m - 1 ≤ 0 := by omega
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  · have h1 : 0 ≤ x - m := by omega
    have h2 : 0 ≤ x - m - 1 := by omega
    exact mul_nonneg h1 h2

private lemma prod_sub_succ_eq_zero_iff (x m : ℤ) :
    (x - m) * (x - m - 1) = 0 ↔ x = m ∨ x = m + 1 := by
  rw [mul_eq_zero]
  omega

/-- Closed division-remainder formula for `SimpleGraph.minMonochromaticEdges` ($q \ge 1$): writing
$N = q m + r$ with $m = \lfloor N / q \rfloor$ and $r = N \bmod q$,
$E_q(N) = (q - r) \binom{m}{2} + r \binom{m + 1}{2}$. -/
theorem minMonochromaticEdges_eq_div_mod {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    minMonochromaticEdges q N =
      (q - N % q) * (N / q).choose 2 + (N % q) * (N / q + 1).choose 2 := by
  let m := N / q
  let r := N % q
  have hr : r < q := Nat.mod_lt N hq
  have hN : q * m + r = N := Nat.div_add_mod N q
  apply le_antisymm
  · let v : Fin q → ℕ := fun i ↦ if i.1 < r then m + 1 else m
    have hv_sum : ∑ i : Fin q, v i = N := by
      dsimp [v]
      rw [sum_fin_ite_lt hr.le, Nat.mul_add_one, add_right_comm, ← Nat.add_mul, add_comm r,
        Nat.sub_add_cancel hr.le]
      exact hN
    obtain ⟨f₀, hf₀⟩ := exists_coloring_with_fiber_card v
    let f : Fin N → Fin q := f₀ ∘ Fin.cast hv_sum.symm
    have hf_cnt : monochromaticEdgeCount f = (q - r) * m.choose 2 + r * (m + 1).choose 2 := by
      rw [monochromaticEdgeCount_eq_sum_choose_two]
      have hcard : ∀ c : Fin q, (Finset.univ.filter fun u : Fin N ↦ f u = c).card = v c := by
        intro c
        rw [← hf₀ c]
        refine Finset.card_bij (fun u _ ↦ Fin.cast hv_sum.symm u)
          (fun u hu ↦ by simpa [f] using hu)
          (fun u₁ _ u₂ _ h ↦ (Fin.castOrderIso hv_sum.symm).injective h)
          (fun w hw ↦ ⟨Fin.cast hv_sum w, by simpa [f] using hw, by simp⟩)
      simp_rw [hcard, v, apply_ite (Nat.choose · 2)]
      rw [sum_fin_ite_lt hr.le, add_comm]
    exact (minMonochromaticEdges_le_monochromaticEdgeCount f).trans_eq hf_cnt
  · obtain ⟨⟨f, _, hf_eq⟩, _⟩ := isLeast_minMonochromaticEdges hq N
    rw [← hf_eq, monochromaticEdgeCount_eq_sum_choose_two]
    let v : Fin q → ℕ := fun c ↦ (Finset.univ.filter fun u : Fin N ↦ f u = c).card
    have hv_sum : ∑ c : Fin q, v c = q * m + r := (sum_fiber_card f).trans hN.symm
    have hexcess := sum_sq_excess_eq v hr.le hv_sum
    have hnonneg : 0 ≤ ∑ i : Fin q, ((v i : ℤ) - m) * ((v i : ℤ) - m - 1) :=
      Finset.sum_nonneg fun i _ ↦ prod_sub_succ_nonneg (v i) m
    rw [hexcess] at hnonneg
    have hle_z : (((q - r) * m.choose 2 + r * (m + 1).choose 2 : ℕ) : ℤ) ≤
        ((∑ c : Fin q, (v c).choose 2 : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hle_z

/-- When $N \le q$ ($q \ge 1$), there exists a proper vertex coloring with no monochromatic edges,
so $E_q(N) = 0$. -/
theorem minMonochromaticEdges_eq_zero_of_le {q N : ℕ} (hq : 1 ≤ q) (hNq : N ≤ q) :
    minMonochromaticEdges q N = 0 := by
  rcases lt_or_eq_of_le hNq with hlt | h_eq
  · rw [minMonochromaticEdges_eq_div_mod hq N, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    simp
  · subst h_eq
    rw [minMonochromaticEdges_eq_div_mod hq N, Nat.div_self hq, Nat.mod_self]
    simp

/-- For any $q \ge 1$ and any tuple of class sizes $v : \mathrm{Fin}\,q \to \mathbb{N}$, the sum of
binomial coefficients $\sum_i \binom{v_i}{2}$ is at least `minMonochromaticEdges q (∑ i, v i)`. -/
theorem sum_choose_two_ge_of_sum_eq {q : ℕ} (hq : 1 ≤ q) (v : Fin q → ℕ) :
    minMonochromaticEdges q (∑ i, v i) ≤ ∑ i, (v i).choose 2 := by
  set N := ∑ i, v i
  let m := N / q
  let r := N % q
  have hr : r < q := Nat.mod_lt N hq
  have hN : ∑ i, v i = q * m + r := (Nat.div_add_mod N q).symm
  rw [minMonochromaticEdges_eq_div_mod hq N]
  have hexcess := sum_sq_excess_eq v hr.le hN
  have hnonneg : 0 ≤ ∑ i : Fin q, ((v i : ℤ) - m) * ((v i : ℤ) - m - 1) :=
    Finset.sum_nonneg fun i _ ↦ prod_sub_succ_nonneg (v i) m
  rw [hexcess] at hnonneg
  have hle_z : (((q - r) * m.choose 2 + r * (m + 1).choose 2 : ℕ) : ℤ) ≤
      ((∑ i : Fin q, (v i).choose 2 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hle_z

/-- Balanced-partition characterization of `SimpleGraph.minMonochromaticEdges` ($q \ge 1$): a size
tuple $v : \mathrm{Fin}\,q \to \mathbb{N}$ achieves $\sum_i \binom{v_i}{2} = E_q(\sum_i v_i)$ if and
only if all class sizes differ by at most $1$ ($\forall i\,j,\; v_i \le v_j + 1$). -/
theorem sum_choose_two_eq_minMonochromaticEdges_iff {q : ℕ} (hq : 1 ≤ q) (v : Fin q → ℕ) :
    ∑ i, (v i).choose 2 = minMonochromaticEdges q (∑ i, v i) ↔
      ∀ i j : Fin q, v i ≤ v j + 1 := by
  set N := ∑ i, v i
  let m := N / q
  let r := N % q
  have hr : r < q := Nat.mod_lt N hq
  have hN : ∑ i, v i = q * m + r := (Nat.div_add_mod N q).symm
  rw [minMonochromaticEdges_eq_div_mod hq N]
  have hexcess := sum_sq_excess_eq v hr.le hN
  have hzero_iff :
      ∑ i, (v i).choose 2 = (q - r) * m.choose 2 + r * (m + 1).choose 2 ↔
        ∀ i : Fin q, v i = m ∨ v i = m + 1 := by
    have hsum_zero :
        ∑ i, (v i).choose 2 = (q - r) * m.choose 2 + r * (m + 1).choose 2 ↔
          (∑ i : Fin q, ((v i : ℤ) - m) * ((v i : ℤ) - m - 1)) = 0 := by
      rw [hexcess]
      constructor
      · intro h
        have hz : ((∑ i, (v i).choose 2 : ℕ) : ℤ) =
            (((q - r) * m.choose 2 + r * (m + 1).choose 2 : ℕ) : ℤ) := congrArg Nat.cast h
        push_cast at hz
        linarith
      · intro h
        have hz : ((∑ i, (v i).choose 2 : ℕ) : ℤ) =
            (((q - r) * m.choose 2 + r * (m + 1).choose 2 : ℕ) : ℤ) := by
          push_cast
          linarith
        exact_mod_cast hz
    rw [hsum_zero, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ prod_sub_succ_nonneg (v i) m]
    simp only [Finset.mem_univ, true_implies, prod_sub_succ_eq_zero_iff]
    exact ⟨fun h i ↦ by have hi := h i; omega, fun h i ↦ by have hi := h i; omega⟩
  rw [hzero_iff]
  constructor
  · intro h i j
    have hi := h i
    have hj := h j
    omega
  · intro hbal i₀
    by_contra hbad
    rcases (show v i₀ < m ∨ m + 1 < v i₀ by omega) with hlt | hgt
    · have hle_all : ∀ j ∈ (Finset.univ : Finset (Fin q)), v j ≤ m := fun j _ ↦ by
        have := hbal j i₀
        omega
      have hsum_lt : ∑ j : Fin q, v j < ∑ _ : Fin q, m :=
        Finset.sum_lt_sum hle_all ⟨i₀, Finset.mem_univ i₀, hlt⟩
      rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, hN] at hsum_lt
      omega
    · have hge_all : ∀ j ∈ (Finset.univ : Finset (Fin q)), m + 1 ≤ v j := fun j _ ↦ by
        have := hbal i₀ j
        omega
      have hsum_gt : ∑ _ : Fin q, (m + 1) < ∑ j : Fin q, v j :=
        Finset.sum_lt_sum hge_all ⟨i₀, Finset.mem_univ i₀, hgt⟩
      rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, hN, Nat.mul_add_one] at hsum_gt
      omega

/-- Coloring-level balanced characterization ($q \ge 1$): a coloring
$f : \mathrm{Fin}\,N \to \mathrm{Fin}\,q$ achieves `minMonochromaticEdges q N` if and only if all
color-class cardinalities differ by at most $1$. -/
theorem monochromaticEdgeCount_eq_minMonochromaticEdges_iff {q N : ℕ} (hq : 1 ≤ q)
    (f : Fin N → Fin q) :
    monochromaticEdgeCount f = minMonochromaticEdges q N ↔
      ∀ c₁ c₂ : Fin q,
        (Finset.univ.filter fun u ↦ f u = c₁).card ≤
          (Finset.univ.filter fun u ↦ f u = c₂).card + 1 := by
  rw [monochromaticEdgeCount_eq_sum_choose_two,
    show minMonochromaticEdges q N =
      minMonochromaticEdges q (∑ c : Fin q, (Finset.univ.filter fun u ↦ f u = c).card) by
      rw [sum_fiber_card]]
  exact sum_choose_two_eq_minMonochromaticEdges_iff hq _

/-- For $q \ge 1$, the minimum monochromatic edge function $E_q(N)$ is monotone in $N$. -/
theorem monotone_minMonochromaticEdges {q : ℕ} (hq : 1 ≤ q) :
    Monotone (minMonochromaticEdges q) := by
  intro N₁ N₂ hle
  obtain ⟨⟨f, _, hf_eq⟩, _⟩ := isLeast_minMonochromaticEdges hq N₂
  let emb : Fin N₁ ↪ Fin N₂ :=
    ⟨fun u ↦ ⟨u.1, u.2.trans_le hle⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let f' : Fin N₁ → Fin q := f ∘ emb
  have hcnt : monochromaticEdgeCount f' ≤ monochromaticEdgeCount f := by
    rw [monochromaticEdgeCount_def, monochromaticEdgeCount_def]
    refine Finset.card_le_card_of_injOn (Sym2.map emb) (fun e he ↦ ?_) ?_
    · induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨hne, hf⟩ := mk_mem_monochromaticEdgeFinset_iff.mp (Finset.mem_coe.mp he)
        rw [Sym2.map_mk, Finset.mem_coe, mk_mem_monochromaticEdgeFinset_iff]
        exact ⟨fun h ↦ hne (emb.injective h), hf⟩
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective emb.injective h
  exact (minMonochromaticEdges_le_monochromaticEdgeCount f').trans (hcnt.trans_eq hf_eq)

/-- Exact complement formula for minimum monochromatic edges: for $q, j \ge 1$,
$E_q(j + q - 1) = c_q(j) - 1$. -/
theorem minMonochromaticEdges_eq_hiccupCompl_sub_one {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    minMonochromaticEdges q (j + q - 1) = HiccupSequence.hiccupCompl q j - 1 := by
  let m := (j - 1) / q
  let r := (j - 1) % q
  have hr : r < q := Nat.mod_lt _ hq
  have hj_dm : q * m + r = j - 1 := Nat.div_add_mod (j - 1) q
  have hN_eq : j + q - 1 = r + q * (m + 1) := by
    have : q * (m + 1) = q * m + q := by ring
    omega
  have hdiv : (j + q - 1) / q = m + 1 := by
    rw [hN_eq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr, zero_add]
  have hmod : (j + q - 1) % q = r := by
    rw [hN_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [minMonochromaticEdges_eq_div_mod hq (j + q - 1), hdiv, hmod,
    HiccupSequence.hiccupCompl_eq_div_mod hq hj]
  change (q - r) * (m + 1).choose 2 + r * (m + 1 + 1).choose 2 =
    1 + q * (m * (m + 1) / 2) + r * (m + 1) - 1
  have hch_succ : (m + 1 + 1).choose 2 = (m + 1).choose 2 + (m + 1) := by
    simpa [add_comm] using Nat.choose_succ_succ (m + 1) 1
  have hch_m : (m + 1).choose 2 = m * (m + 1) / 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  rw [hch_succ, Nat.mul_add, ← add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hr.le, hch_m]
  omega

/-- Extremal threshold characterization: for $q, n \ge 1$, the least number of vertices $N$ for
which $E_q(N) \ge n$ is $a_q(n) - n$. -/
theorem isLeast_minMonochromaticEdges_ge {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    IsLeast {N : ℕ | n ≤ minMonochromaticEdges q N} (HiccupSequence.stdHiccupSeq q n - n) := by
  let j := HiccupSequence.hiccupComplCount q n
  have hj1 : 1 ≤ j := HiccupSequence.one_le_hiccupComplCount hq hn
  have ha_sub : HiccupSequence.stdHiccupSeq q n - n = j + q := by
    have ha := HiccupSequence.stdHiccupSeq_eq_add_hiccupComplCount hq hn
    dsimp [j]
    omega
  rw [ha_sub]
  have hcj_le : HiccupSequence.hiccupCompl q j ≤ n :=
    (HiccupSequence.le_hiccupComplCount_iff hq hj1).mp le_rfl
  have hn_lt_cj1 : n < HiccupSequence.hiccupCompl q (j + 1) :=
    (HiccupSequence.hiccupComplCount_lt_iff hq (by omega)).mp (by omega)
  refine ⟨?_, ?_⟩
  · change n ≤ minMonochromaticEdges q (j + q)
    rw [show j + q = (j + 1) + q - 1 by omega,
      minMonochromaticEdges_eq_hiccupCompl_sub_one hq (by omega)]
    omega
  · intro N hN
    change n ≤ minMonochromaticEdges q N at hN
    by_contra! hlt
    have hle : minMonochromaticEdges q N ≤ minMonochromaticEdges q (j + q - 1) :=
      monotone_minMonochromaticEdges hq (by omega)
    rw [minMonochromaticEdges_eq_hiccupCompl_sub_one hq hj1] at hle
    have hc_pos : 1 ≤ HiccupSequence.hiccupCompl q j :=
      HiccupSequence.one_le_hiccupCompl hq hj1
    omega

/-- Infimum form of the extremal vertex threshold: for $q, n \ge 1$,
$\inf \{N \in \mathbb{N} \mid E_q(N) \ge n\} = a_q(n) - n$. -/
theorem sInf_minMonochromaticEdges_ge {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    sInf {N : ℕ | n ≤ minMonochromaticEdges q N} = HiccupSequence.stdHiccupSeq q n - n :=
  (isLeast_minMonochromaticEdges_ge hq hn).csInf_eq

/-- Universal coloring threshold formulation: for $q, n \ge 1$, $a_q(n) - n$ is the least number of
vertices $N$ such that every $q$-coloring of $K_N$ has at least $n$ monochromatic edges. -/
theorem isLeast_forall_coloring_monochromaticEdgeCount_ge {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    IsLeast {N : ℕ | ∀ f : Fin N → Fin q, n ≤ monochromaticEdgeCount f}
      (HiccupSequence.stdHiccupSeq q n - n) := by
  have hset : {N : ℕ | ∀ f : Fin N → Fin q, n ≤ monochromaticEdgeCount f} =
      {N : ℕ | n ≤ minMonochromaticEdges q N} := by
    ext N
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hall
      obtain ⟨⟨f, _, hf_eq⟩, _⟩ := isLeast_minMonochromaticEdges hq N
      exact hf_eq ▸ hall f
    · intro hle f
      exact hle.trans (minMonochromaticEdges_le_monochromaticEdgeCount f)
  rw [hset]
  exact isLeast_minMonochromaticEdges_ge hq hn

/-- Concrete benchmark ($q = 3$, $N = 9$): three balanced classes of size $3$ yield
$E_3(9) = 9$ monochromatic edges. -/
theorem minMonochromaticEdges_three_nine : minMonochromaticEdges 3 9 = 9 := by
  rw [minMonochromaticEdges_eq_div_mod (by decide) 9]
  decide

/-- Concrete benchmark ($q = 3$, $N = 8$): balanced classes of sizes $3, 3, 2$ yield only
$E_3(8) = 7$ monochromatic edges. -/
theorem minMonochromaticEdges_three_eight : minMonochromaticEdges 3 8 = 7 := by
  rw [minMonochromaticEdges_eq_div_mod (by decide) 8]
  decide

/-- Concrete benchmark ($q = 3$, $n = 8$): $9 = a_3(8) - 8$ is the least number of vertices
guaranteeing at least $8$ monochromatic pairs in every $3$-coloring. -/
theorem sInf_minMonochromaticEdges_three_ge_eight :
    sInf {N : ℕ | 8 ≤ minMonochromaticEdges 3 N} = 9 := by
  rw [sInf_minMonochromaticEdges_ge (by decide) (by decide)]
  have h8 : HiccupSequence.stdHiccupSeq 3 8 = 17 := by
    have hm := HiccupSequence.map_stdHiccupSeq_three_eight
    simp only [List.map_cons, List.cons.injEq] at hm
    exact hm.2.2.2.2.2.2.2.1
  omega

end SimpleGraph
