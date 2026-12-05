module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Aubian, Luis Kuffner,
   "(Claw, C_3)-free Digraphs with Unbounded Dichromatic Number", arXiv:2602.08736 (v1),
   https://arxiv.org/abs/2602.08736v1. Original paper copyright (c) 2026 Guillaume Aubian,
   Luis Kuffner, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Chessboard.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity
public import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# Binary-Bit Orientation of Rook Graphs (`arXiv:2602.08736v1`)

This module formalizes the binary-bit orientation $D_N$ of the $N \times N$ rook graph $R_N$ on
`squareBoard N` constructed by Aubian and Kuffner (`arXiv:2602.08736v1`), together with its least
differing bit arithmetic, 2-adic valuation characterization, orientation and $\vec C_3$-freeness
properties, row and column transitivity and acyclicity, and the induced directed $4$-cycle property
on axis-parallel squares and dyadic-equidistant rectangles.

## Main declarations

- **Binary bits and least differing bit**:
  `Papers.arxiv_2602_08736.intBit`, `Papers.arxiv_2602_08736.intBit_def`,
  `Papers.arxiv_2602_08736.intBit_natCast`, `Papers.arxiv_2602_08736.intBit_zero`,
  `Papers.arxiv_2602_08736.eq_iff_forall_intBit_eq`, `Papers.arxiv_2602_08736.minDiffBit`,
  `Papers.arxiv_2602_08736.minDiffBit_def`, `Papers.arxiv_2602_08736.minDiffBit_self`,
  `Papers.arxiv_2602_08736.minDiffBit_symm`, `Papers.arxiv_2602_08736.intBit_minDiffBit_ne`,
  `Papers.arxiv_2602_08736.intBit_eq_of_lt_minDiffBit`,
  `Papers.arxiv_2602_08736.minDiffBit_eq_iff`,
  `Papers.arxiv_2602_08736.minDiffBit_eq_minDiffBit_abs_sub_zero`,
  `Papers.arxiv_2602_08736.minDiffBit_eq_padicValNat`,
  `Papers.arxiv_2602_08736.minDiffBit_eq_of_abs_sub_eq`.
- **The oriented rook digraph $D_N$**:
  `Papers.arxiv_2602_08736.rookOrientationDigraph`,
  `Papers.arxiv_2602_08736.rookOrientationDigraph_def`,
  `Papers.arxiv_2602_08736.rookOrientationDigraph_adj`,
  `Papers.arxiv_2602_08736.rookOrientationDigraph_adj_of_fst_eq`,
  `Papers.arxiv_2602_08736.rookOrientationDigraph_adj_of_snd_eq`,
  `Papers.arxiv_2602_08736.isOriented_rookOrientationDigraph`,
  `Papers.arxiv_2602_08736.isLoopless_rookOrientationDigraph`,
  `Papers.arxiv_2602_08736.isOrientationOf_rookOrientationDigraph`,
  `Papers.arxiv_2602_08736.toSimpleGraphInclusive_rookOrientationDigraph`.
- **Row and column transitivity, $\vec C_3$-freeness, and acyclicity**:
  `Papers.arxiv_2602_08736.adj_trans_of_same_fst`,
  `Papers.arxiv_2602_08736.adj_trans_of_same_snd`,
  `Papers.arxiv_2602_08736.not_directed_triangle_of_same_fst`,
  `Papers.arxiv_2602_08736.not_directed_triangle_of_same_snd`,
  `Papers.arxiv_2602_08736.not_directed_triangle_rookOrientationDigraph`,
  `Papers.arxiv_2602_08736.isAcyclic_induce_fst_eq`,
  `Papers.arxiv_2602_08736.isAcyclic_induce_snd_eq`.
- **Induced directed $4$-cycles**:
  `Papers.arxiv_2602_08736.induce_four_corners_iso_directedCycle_four_of_minDiffBit_eq`,
  `Papers.arxiv_2602_08736.induce_four_corners_iso_directedCycle_four_of_padicNorm_eq`,
  `Papers.arxiv_2602_08736.induce_four_corners_iso_directedCycle_four`,
  `Papers.arxiv_2602_08736.not_isAcyclic_induce_four_corners`.

## Source correspondence

- `arXiv:2602.08736v1` (`main.tex`):
  - Section 1, binary bit notation $n_i$ (line 44) and Section 2, least differing bit
    $\min\{j \mid a_j \ne c_j\}$ (lines 48, 61, 67): `intBit`, `minDiffBit`,
    `minDiffBit_eq_minDiffBit_abs_sub_zero`, `minDiffBit_eq_padicValNat`,
    `minDiffBit_eq_of_abs_sub_eq`.
  - Section 2, construction of the oriented rook digraph $D_N$ from $R_N$ (line 48):
    `rookOrientationDigraph`, `isOrientationOf_rookOrientationDigraph`.
  - Proposition 1 (lines 50–55, $D_N$ contains no $\vec C_3$):
    `adj_trans_of_same_fst`, `adj_trans_of_same_snd`, `not_directed_triangle_of_same_fst`,
    `not_directed_triangle_of_same_snd`, `not_directed_triangle_rookOrientationDigraph`,
    `isAcyclic_induce_fst_eq`, `isAcyclic_induce_snd_eq`.
  - Lemma 1 (lines 57–65) and dyadic-distance remark (line 67):
    `induce_four_corners_iso_directedCycle_four_of_minDiffBit_eq`,
    `induce_four_corners_iso_directedCycle_four_of_padicNorm_eq`,
    `induce_four_corners_iso_directedCycle_four`, `not_isAcyclic_induce_four_corners`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_08736

open Combinatorics.Chessboard

/-! ### Binary bits and least differing bit -/

section BinaryBits

/-- The $i$-th least significant binary bit of an integer $n$ (indexed from $i = 0$), defined via
`n.toNat.testBit i` for nonnegative integers. -/
def intBit (n : ℤ) (i : ℕ) : Bool :=
  n.toNat.testBit i

/-- Definitional unfolding of `Papers.arxiv_2602_08736.intBit`. -/
lemma intBit_def (n : ℤ) (i : ℕ) : intBit n i = n.toNat.testBit i := by
  unfold intBit
  rfl

/-- On natural-number casts, `Papers.arxiv_2602_08736.intBit` agrees with `Nat.testBit`. -/
@[simp, grind =]
theorem intBit_natCast (n i : ℕ) : intBit (n : ℤ) i = n.testBit i := by
  simp [intBit_def]

/-- Every binary bit of `0 : ℤ` is `false`. -/
@[simp]
theorem intBit_zero (i : ℕ) : intBit 0 i = false := by
  simp [intBit_def]

/-- Two nonnegative integers are equal if and only if all of their binary bits agree. -/
theorem eq_iff_forall_intBit_eq {a c : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a = c ↔ ∀ i : ℕ, intBit a i = intBit c i := by
  refine ⟨by rintro rfl _; rfl, fun h ↦ ?_⟩
  have hnat : a.toNat = c.toNat := Nat.eq_of_testBit_eq h
  omega

/-- The least bit index $j \in \mathbb{N}$ at which `intBit a j ≠ intBit c j`, defaulting to `0`
when all bits agree. -/
noncomputable def minDiffBit (a c : ℤ) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, intBit a j ≠ intBit c j then Nat.find h else 0

/-- Definitional characterization of `Papers.arxiv_2602_08736.minDiffBit`. -/
lemma minDiffBit_def (a c : ℤ) [Decidable (∃ j : ℕ, intBit a j ≠ intBit c j)] :
    minDiffBit a c = if h : ∃ j : ℕ, intBit a j ≠ intBit c j then Nat.find h else 0 := by
  unfold minDiffBit
  split_ifs <;> rfl

/-- `minDiffBit a a` evaluates to `0`. -/
@[simp]
theorem minDiffBit_self (a : ℤ) : minDiffBit a a = 0 := by
  classical
  rw [minDiffBit_def]
  simp

/-- Symmetry of `Papers.arxiv_2602_08736.minDiffBit`: `minDiffBit a c = minDiffBit c a`. -/
theorem minDiffBit_symm (a c : ℤ) : minDiffBit a c = minDiffBit c a := by
  classical
  rw [minDiffBit_def, minDiffBit_def]
  split_ifs with h₁ h₂ h₂
  · exact le_antisymm
      (Nat.find_min' h₁ (Nat.find_spec h₂).symm)
      (Nat.find_min' h₂ (Nat.find_spec h₁).symm)
  · obtain ⟨j, hj⟩ := h₁
    exact (h₂ ⟨j, hj.symm⟩).elim
  · obtain ⟨j, hj⟩ := h₂
    exact (h₁ ⟨j, hj.symm⟩).elim
  · rfl

private lemma exists_intBit_ne_of_ne {a c : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a ≠ c) :
    ∃ j : ℕ, intBit a j ≠ intBit c j := by
  by_contra hall
  push Not at hall
  exact hac ((eq_iff_forall_intBit_eq ha hc).mpr hall)

/-- For distinct nonnegative integers `a ≠ c`, their bits at `minDiffBit a c` are distinct. -/
theorem intBit_minDiffBit_ne {a c : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a ≠ c) :
    intBit a (minDiffBit a c) ≠ intBit c (minDiffBit a c) := by
  classical
  rw [minDiffBit_def]
  split_ifs with hex
  · exact Nat.find_spec hex
  · exact (hex (exists_intBit_ne_of_ne ha hc hac)).elim

/-- Below `minDiffBit a c`, all binary bits of distinct nonnegative integers `a` and `c` agree. -/
theorem intBit_eq_of_lt_minDiffBit {a c : ℤ} {j : ℕ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a ≠ c)
    (hj : j < minDiffBit a c) : intBit a j = intBit c j := by
  classical
  rw [minDiffBit_def] at hj
  split_ifs at hj with hex
  · exact Classical.not_not.mp (Nat.find_min hex hj)
  · exact (hex (exists_intBit_ne_of_ne ha hc hac)).elim

/-- Characterization of `minDiffBit a c = i` for distinct nonnegative integers `a ≠ c` as the
unique bit index where `a` and `c` differ while agreeing at all smaller indices. -/
theorem minDiffBit_eq_iff {a c : ℤ} {i : ℕ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a ≠ c) :
    minDiffBit a c = i ↔ intBit a i ≠ intBit c i ∧ ∀ j < i, intBit a j = intBit c j := by
  refine ⟨?_, fun ⟨hne, hlt⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨intBit_minDiffBit_ne ha hc hac, fun _ hj ↦ intBit_eq_of_lt_minDiffBit ha hc hac hj⟩
  · rcases lt_trichotomy (minDiffBit a c) i with h1 | h1 | h1
    · exact (intBit_minDiffBit_ne ha hc hac (hlt _ h1)).elim
    · exact h1
    · exact (hne (intBit_eq_of_lt_minDiffBit ha hc hac h1)).elim

private lemma bool_eq_of_ne_of_ne {x y z : Bool} (hxy : x ≠ y) (hzy : z ≠ y) : x = z := by
  cases x <;> cases y <;> cases z <;> first | rfl | contradiction

private lemma ne_of_ne_of_abs_sub_eq {a c b d : ℤ} (hac : a ≠ c) (habs : |a - c| = |b - d|) :
    b ≠ d :=
  fun h ↦ hac (sub_eq_zero.mp (abs_eq_zero.mp (habs.trans (by rw [h, sub_self, abs_zero]))))

private lemma sub_testBit_zero_of_le_of_testBit_zero_ne {q₂ q₁ : ℕ} (hle : q₂ ≤ q₁)
    (hne : q₁.testBit 0 ≠ q₂.testBit 0) : (q₁ - q₂).testBit 0 = true := by
  simp only [Nat.testBit_zero, ne_eq, decide_eq_decide, decide_eq_true_eq] at hne ⊢
  omega

private lemma minDiffBit_eq_minDiffBit_sub_zero_of_lt {a c : ℤ} (hc : 0 ≤ c) (hca : c < a) :
    minDiffBit a c = minDiffBit (a - c) 0 := by
  have ha : 0 ≤ a := by omega
  have hac : a ≠ c := by omega
  have hsub0 : 0 ≤ a - c := by omega
  have hsub_ne : a - c ≠ 0 := by omega
  let n : ℕ := a.toNat
  let m : ℕ := c.toNat
  set i : ℕ := minDiffBit a c
  have hmn : m < n := by omega
  have hsub_cast : ((n - m : ℕ) : ℤ) = a - c := by omega
  have hni : n.testBit i ≠ m.testBit i := intBit_minDiffBit_ne ha hc hac
  have hlt : ∀ j < i, n.testBit j = m.testBit j :=
    fun _ hj ↦ intBit_eq_of_lt_minDiffBit ha hc hac hj
  have hmod : n % 2 ^ i = m % 2 ^ i := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hr : r < i
    · simp [hr, hlt r hr]
    · simp [hr]
  let q₁ : ℕ := n / 2 ^ i
  let q₂ : ℕ := m / 2 ^ i
  have hnm : n - m = (q₁ - q₂) <<< i := by
    rw [Nat.shiftLeft_eq]
    have hn_eq : 2 ^ i * q₁ + n % 2 ^ i = n := Nat.div_add_mod n (2 ^ i)
    have hm_eq : 2 ^ i * q₂ + m % 2 ^ i = m := Nat.div_add_mod m (2 ^ i)
    rw [hmod] at hn_eq
    calc
      n - m = (2 ^ i * q₁ + m % 2 ^ i) - (2 ^ i * q₂ + m % 2 ^ i) := by rw [hn_eq, hm_eq]
      _ = 2 ^ i * q₁ - 2 ^ i * q₂ := Nat.add_sub_add_right _ _ _
      _ = 2 ^ i * (q₁ - q₂) := (Nat.mul_sub_left_distrib _ _ _).symm
      _ = (q₁ - q₂) * 2 ^ i := Nat.mul_comm _ _
  have hdiv_le : q₂ ≤ q₁ := Nat.div_le_div_right hmn.le
  have hbit0_ne : q₁.testBit 0 ≠ q₂.testBit 0 := by
    simpa only [q₁, q₂, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, add_zero] using hni
  have hk_odd : (q₁ - q₂).testBit 0 = true :=
    sub_testBit_zero_of_le_of_testBit_zero_ne hdiv_le hbit0_ne
  symm
  rw [minDiffBit_eq_iff hsub0 le_rfl hsub_ne, ← hsub_cast]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [intBit_natCast, intBit_zero, hnm, Nat.testBit_shiftLeft]
    simp [hk_odd]
  · have hnot : ¬ i ≤ j := Nat.not_le.mpr hj
    rw [intBit_natCast, intBit_zero, hnm, Nat.testBit_shiftLeft]
    simp [hnot]

/-- For distinct nonnegative integers `a ≠ c`, the least differing bit `minDiffBit a c` equals the
2-adic valuation (least `1`-bit) `minDiffBit |a - c| 0` of `|a - c|`. -/
theorem minDiffBit_eq_minDiffBit_abs_sub_zero {a c : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a ≠ c) :
    minDiffBit a c = minDiffBit |a - c| 0 := by
  rcases lt_or_gt_of_ne hac with hlt | hgt
  · rw [minDiffBit_symm a c, abs_sub_comm a c, abs_of_pos (sub_pos.mpr hlt)]
    exact minDiffBit_eq_minDiffBit_sub_zero_of_lt ha hlt
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact minDiffBit_eq_minDiffBit_sub_zero_of_lt hc hgt

private lemma minDiffBit_natCast_zero_eq_padicValNat {m : ℕ} (hm : m ≠ 0) :
    minDiffBit (m : ℤ) 0 = padicValNat 2 m := by
  set k : ℕ := padicValNat 2 m
  set d : ℕ := m.divMaxPow 2
  have hm_eq : m = d <<< k := by
    rw [Nat.shiftLeft_eq]
    exact (Nat.divMaxPow_mul_pow_padicValNat 2 m).symm
  have hd_not_dvd : ¬ 2 ∣ d := Nat.not_dvd_divMaxPow (by decide) hm
  have hd_bit0 : d.testBit 0 = true := by
    rw [Nat.testBit_zero, decide_eq_true_eq]
    omega
  rw [minDiffBit_eq_iff (Nat.cast_nonneg m) le_rfl (Nat.cast_ne_zero.mpr hm)]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [intBit_natCast, intBit_zero, hm_eq, Nat.testBit_shiftLeft]
    simp [hd_bit0]
  · have hnot : ¬ k ≤ j := Nat.not_le.mpr hj
    rw [intBit_natCast, intBit_zero, hm_eq, Nat.testBit_shiftLeft]
    simp [hnot]

/-- For distinct nonnegative integers `a ≠ c`, the least differing bit `minDiffBit a c` equals the
2-adic valuation `padicValNat 2 (a - c).natAbs`. -/
theorem minDiffBit_eq_padicValNat {a c : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a ≠ c) :
    minDiffBit a c = padicValNat 2 (a - c).natAbs := by
  rw [minDiffBit_eq_minDiffBit_abs_sub_zero ha hc hac, ← Int.natCast_natAbs (a - c)]
  exact minDiffBit_natCast_zero_eq_padicValNat (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hac))

/-- Nonnegative pairs `(a, c)` and `(b, d)` with `a ≠ c` and `|a - c| = |b - d|` have the same
least differing bit index `minDiffBit a c = minDiffBit b d`. -/
theorem minDiffBit_eq_of_abs_sub_eq {a c b d : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hac : a ≠ c) (habs : |a - c| = |b - d|) :
    minDiffBit a c = minDiffBit b d := by
  have hbd : b ≠ d := ne_of_ne_of_abs_sub_eq hac habs
  rw [minDiffBit_eq_minDiffBit_abs_sub_zero ha hc hac,
    minDiffBit_eq_minDiffBit_abs_sub_zero hb hd hbd, habs]

end BinaryBits

/-! ### The oriented rook digraph $D_N$ -/

section RookOrientationDigraph

/-- The binary-bit orientation $D_N$ of the $N \times N$ rook graph on `squareBoard N`:
an edge sharing first coordinate $a$ from $(a, b)$ to $(a, d)$ ($b \ne d$) is present iff
$b_i = a_i$ for $i = \mathrm{minDiffBit}(b, d)$, and an edge sharing second coordinate $b$ from
$(a, b)$ to $(c, b)$ ($a \ne c$) is present iff $b_i \ne a_i$ for $i = \mathrm{minDiffBit}(a, c)$.
-/
noncomputable def rookOrientationDigraph (N : ℕ) : Digraph (squareBoard N) where
  Adj u v :=
    (u.1.1 = v.1.1 ∧ u.1.2 ≠ v.1.2 ∧
      intBit u.1.2 (minDiffBit u.1.2 v.1.2) = intBit u.1.1 (minDiffBit u.1.2 v.1.2)) ∨
    (u.1.2 = v.1.2 ∧ u.1.1 ≠ v.1.1 ∧
      intBit u.1.2 (minDiffBit u.1.1 v.1.1) ≠ intBit u.1.1 (minDiffBit u.1.1 v.1.1))

/-- Definitional unfolding of `Papers.arxiv_2602_08736.rookOrientationDigraph`. -/
lemma rookOrientationDigraph_def (N : ℕ) :
    rookOrientationDigraph N =
      ⟨fun u v ↦
        (u.1.1 = v.1.1 ∧ u.1.2 ≠ v.1.2 ∧
          intBit u.1.2 (minDiffBit u.1.2 v.1.2) = intBit u.1.1 (minDiffBit u.1.2 v.1.2)) ∨
        (u.1.2 = v.1.2 ∧ u.1.1 ≠ v.1.1 ∧
          intBit u.1.2 (minDiffBit u.1.1 v.1.1) ≠ intBit u.1.1 (minDiffBit u.1.1 v.1.1))⟩ := by
  unfold rookOrientationDigraph
  rfl

/-- Adjacency characterization in `Papers.arxiv_2602_08736.rookOrientationDigraph`. -/
@[simp, grind =]
theorem rookOrientationDigraph_adj {N : ℕ} {u v : squareBoard N} :
    (rookOrientationDigraph N).Adj u v ↔
      (u.1.1 = v.1.1 ∧ u.1.2 ≠ v.1.2 ∧
        intBit u.1.2 (minDiffBit u.1.2 v.1.2) = intBit u.1.1 (minDiffBit u.1.2 v.1.2)) ∨
      (u.1.2 = v.1.2 ∧ u.1.1 ≠ v.1.1 ∧
        intBit u.1.2 (minDiffBit u.1.1 v.1.1) ≠ intBit u.1.1 (minDiffBit u.1.1 v.1.1)) :=
  Iff.rfl

/-- Adjacency in `rookOrientationDigraph N` between vertices sharing their first coordinate. -/
theorem rookOrientationDigraph_adj_of_fst_eq {N : ℕ} {u v : squareBoard N} (h : u.1.1 = v.1.1) :
    (rookOrientationDigraph N).Adj u v ↔
      u.1.2 ≠ v.1.2 ∧
        intBit u.1.2 (minDiffBit u.1.2 v.1.2) = intBit u.1.1 (minDiffBit u.1.2 v.1.2) := by
  rw [rookOrientationDigraph_adj]
  exact ⟨fun hadj ↦ hadj.elim (fun h1 ↦ h1.2) (fun h2 ↦ (h2.2.1 h).elim),
    fun ⟨hne, hbit⟩ ↦ Or.inl ⟨h, hne, hbit⟩⟩

/-- Adjacency in `rookOrientationDigraph N` between vertices sharing their second coordinate. -/
theorem rookOrientationDigraph_adj_of_snd_eq {N : ℕ} {u v : squareBoard N} (h : u.1.2 = v.1.2) :
    (rookOrientationDigraph N).Adj u v ↔
      u.1.1 ≠ v.1.1 ∧
        intBit u.1.2 (minDiffBit u.1.1 v.1.1) ≠ intBit u.1.1 (minDiffBit u.1.1 v.1.1) := by
  rw [rookOrientationDigraph_adj]
  exact ⟨fun hadj ↦ hadj.elim (fun h1 ↦ (h1.2.1 h).elim) (fun h2 ↦ h2.2),
    fun ⟨hne, hbit⟩ ↦ Or.inr ⟨h, hne, hbit⟩⟩

private lemma coords_nonneg_of_squareBoard {N : ℕ} (u : squareBoard N) :
    0 ≤ u.1.1 ∧ 0 ≤ u.1.2 := by
  have hu := mem_squareBoard_iff.mp u.2
  omega

/-- The digraph `rookOrientationDigraph N` is asymmetric (`Digraph.IsOriented`). -/
theorem isOriented_rookOrientationDigraph (N : ℕ) : (rookOrientationDigraph N).IsOriented := by
  rw [Digraph.isOriented_iff]
  intro u v huv hvu
  obtain ⟨hu1, hu2⟩ := coords_nonneg_of_squareBoard u
  obtain ⟨hv1, hv2⟩ := coords_nonneg_of_squareBoard v
  rcases rookOrientationDigraph_adj.mp huv with ⟨hfst, hsnd_ne, hbit⟩ | ⟨hsnd, hfst_ne, hbit⟩
  · obtain ⟨_, hbit'⟩ := (rookOrientationDigraph_adj_of_fst_eq hfst.symm).mp hvu
    rw [minDiffBit_symm v.1.2 u.1.2, ← hfst] at hbit'
    exact intBit_minDiffBit_ne hu2 hv2 hsnd_ne (hbit.trans hbit'.symm)
  · obtain ⟨_, hbit'⟩ := (rookOrientationDigraph_adj_of_snd_eq hsnd.symm).mp hvu
    rw [minDiffBit_symm v.1.1 u.1.1, ← hsnd] at hbit'
    exact intBit_minDiffBit_ne hu1 hv1 hfst_ne (bool_eq_of_ne_of_ne hbit.symm hbit'.symm)

/-- The digraph `rookOrientationDigraph N` has no self-loops (`Digraph.IsLoopless`). -/
theorem isLoopless_rookOrientationDigraph (N : ℕ) : (rookOrientationDigraph N).IsLoopless :=
  (isOriented_rookOrientationDigraph N).isLoopless

/-- `rookOrientationDigraph N` is an orientation of `rookGraph (squareBoard N)`. -/
theorem isOrientationOf_rookOrientationDigraph (N : ℕ) :
    (rookOrientationDigraph N).IsOrientationOf (rookGraph (squareBoard N)) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨Digraph.isOriented_iff_inf_reverse_eq_bot.mp (isOriented_rookOrientationDigraph N), ?_⟩
  ext u v
  simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj, rookGraph_adj,
    rookAdj_def]
  constructor
  · rintro (huv | hvu)
    · rcases rookOrientationDigraph_adj.mp huv with ⟨h1, h2, -⟩ | ⟨h2, h1, -⟩
      · exact ⟨fun heq ↦ h2 (congrArg Prod.snd heq), Or.inl h1⟩
      · exact ⟨fun heq ↦ h1 (congrArg Prod.fst heq), Or.inr h2⟩
    · rcases rookOrientationDigraph_adj.mp hvu with ⟨h1, h2, -⟩ | ⟨h2, h1, -⟩
      · exact ⟨fun heq ↦ h2 (congrArg Prod.snd heq).symm, Or.inl h1.symm⟩
      · exact ⟨fun heq ↦ h1 (congrArg Prod.fst heq).symm, Or.inr h2.symm⟩
  · rintro ⟨hne, h1 | h2⟩
    · have h2 : u.1.2 ≠ v.1.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      obtain ⟨_, hu2⟩ := coords_nonneg_of_squareBoard u
      obtain ⟨_, hv2⟩ := coords_nonneg_of_squareBoard v
      let i := minDiffBit u.1.2 v.1.2
      by_cases hbit : intBit u.1.2 i = intBit u.1.1 i
      · exact Or.inl ((rookOrientationDigraph_adj_of_fst_eq h1).mpr ⟨h2, hbit⟩)
      · right
        rw [rookOrientationDigraph_adj_of_fst_eq h1.symm, minDiffBit_symm v.1.2 u.1.2, ← h1]
        exact ⟨h2.symm, bool_eq_of_ne_of_ne (intBit_minDiffBit_ne hu2 hv2 h2).symm (Ne.symm hbit)⟩
    · have h1 : u.1.1 ≠ v.1.1 := fun h1 ↦ hne (Prod.ext h1 h2)
      obtain ⟨hu1, _⟩ := coords_nonneg_of_squareBoard u
      obtain ⟨hv1, _⟩ := coords_nonneg_of_squareBoard v
      let i := minDiffBit u.1.1 v.1.1
      by_cases hbit : intBit u.1.2 i ≠ intBit u.1.1 i
      · exact Or.inl ((rookOrientationDigraph_adj_of_snd_eq h2).mpr ⟨h1, hbit⟩)
      · push Not at hbit
        right
        rw [rookOrientationDigraph_adj_of_snd_eq h2.symm, minDiffBit_symm v.1.1 u.1.1, ← h2]
        exact ⟨h1.symm, fun hv_eq ↦ intBit_minDiffBit_ne hu1 hv1 h1 (hbit.symm.trans hv_eq)⟩

/-- The inclusive underlying simple graph of `rookOrientationDigraph N` is
`rookGraph (squareBoard N)`. -/
@[simp]
theorem toSimpleGraphInclusive_rookOrientationDigraph (N : ℕ) :
    (rookOrientationDigraph N).toSimpleGraphInclusive = rookGraph (squareBoard N) :=
  (isOrientationOf_rookOrientationDigraph N).toSimpleGraphInclusive_eq

end RookOrientationDigraph

/-! ### Row and column transitivity, $\vec C_3$-freeness, and acyclicity -/

section RowColAcyclicAndTriangleFree

/-- Along any single first-coordinate line $u_{1,1} = v_{1,1} = w_{1,1}$, directed adjacency in
`rookOrientationDigraph N` is transitive. -/
theorem adj_trans_of_same_fst {N : ℕ} {u v w : squareBoard N}
    (h12 : u.1.1 = v.1.1) (h23 : v.1.1 = w.1.1)
    (huv : (rookOrientationDigraph N).Adj u v)
    (hvw : (rookOrientationDigraph N).Adj v w) :
    (rookOrientationDigraph N).Adj u w := by
  have h13 : u.1.1 = w.1.1 := h12.trans h23
  have huw_ne : u.1.2 ≠ w.1.2 := fun heq ↦
    (isOriented_rookOrientationDigraph N).not_adj_symm huv
      ((Subtype.ext (Prod.ext h13.symm heq.symm)) ▸ hvw)
  obtain ⟨_, hu2⟩ := coords_nonneg_of_squareBoard u
  obtain ⟨_, hv2⟩ := coords_nonneg_of_squareBoard v
  obtain ⟨_, hw2⟩ := coords_nonneg_of_squareBoard w
  obtain ⟨huv_ne, huv_bit⟩ := (rookOrientationDigraph_adj_of_fst_eq h12).mp huv
  obtain ⟨hvw_ne, hvw_bit⟩ := (rookOrientationDigraph_adj_of_fst_eq h23).mp hvw
  rw [← h12] at hvw_bit
  let i := minDiffBit u.1.2 v.1.2
  let j := minDiffBit v.1.2 w.1.2
  have huv_diff : intBit u.1.2 i ≠ intBit v.1.2 i := intBit_minDiffBit_ne hu2 hv2 huv_ne
  have hvw_diff : intBit v.1.2 j ≠ intBit w.1.2 j := intBit_minDiffBit_ne hv2 hw2 hvw_ne
  rw [rookOrientationDigraph_adj_of_fst_eq h13]
  refine ⟨huw_ne, ?_⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · have hmin : minDiffBit u.1.2 w.1.2 = i := by
      rw [minDiffBit_eq_iff hu2 hw2 huw_ne]
      refine ⟨?_, fun r hr ↦ (intBit_eq_of_lt_minDiffBit hu2 hv2 huv_ne hr).trans
        (intBit_eq_of_lt_minDiffBit hv2 hw2 hvw_ne (hr.trans hij))⟩
      rwa [← intBit_eq_of_lt_minDiffBit hv2 hw2 hvw_ne hij]
    rw [hmin]
    exact huv_bit
  · exfalso
    have hvi : intBit v.1.2 i = intBit u.1.1 i := hij ▸ hvw_bit
    exact huv_diff (huv_bit.trans hvi.symm)
  · have hmin : minDiffBit u.1.2 w.1.2 = j := by
      rw [minDiffBit_eq_iff hu2 hw2 huw_ne]
      refine ⟨?_, fun r hr ↦ (intBit_eq_of_lt_minDiffBit hu2 hv2 huv_ne (hr.trans hij)).trans
        (intBit_eq_of_lt_minDiffBit hv2 hw2 hvw_ne hr)⟩
      rwa [intBit_eq_of_lt_minDiffBit hu2 hv2 huv_ne hij]
    rw [hmin, intBit_eq_of_lt_minDiffBit hu2 hv2 huv_ne hij]
    exact hvw_bit

/-- Along any single second-coordinate line $u_{1,2} = v_{1,2} = w_{1,2}$, directed adjacency in
`rookOrientationDigraph N` is transitive. -/
theorem adj_trans_of_same_snd {N : ℕ} {u v w : squareBoard N}
    (h12 : u.1.2 = v.1.2) (h23 : v.1.2 = w.1.2)
    (huv : (rookOrientationDigraph N).Adj u v)
    (hvw : (rookOrientationDigraph N).Adj v w) :
    (rookOrientationDigraph N).Adj u w := by
  have h13 : u.1.2 = w.1.2 := h12.trans h23
  have huw_ne : u.1.1 ≠ w.1.1 := fun heq ↦
    (isOriented_rookOrientationDigraph N).not_adj_symm huv
      ((Subtype.ext (Prod.ext heq.symm h13.symm)) ▸ hvw)
  obtain ⟨hu1, _⟩ := coords_nonneg_of_squareBoard u
  obtain ⟨hv1, _⟩ := coords_nonneg_of_squareBoard v
  obtain ⟨hw1, _⟩ := coords_nonneg_of_squareBoard w
  obtain ⟨huv_ne, huv_bit⟩ := (rookOrientationDigraph_adj_of_snd_eq h12).mp huv
  obtain ⟨hvw_ne, hvw_bit⟩ := (rookOrientationDigraph_adj_of_snd_eq h23).mp hvw
  rw [← h12] at hvw_bit
  let i := minDiffBit u.1.1 v.1.1
  let j := minDiffBit v.1.1 w.1.1
  have huv_diff : intBit u.1.1 i ≠ intBit v.1.1 i := intBit_minDiffBit_ne hu1 hv1 huv_ne
  have hvw_diff : intBit v.1.1 j ≠ intBit w.1.1 j := intBit_minDiffBit_ne hv1 hw1 hvw_ne
  rw [rookOrientationDigraph_adj_of_snd_eq h13]
  refine ⟨huw_ne, ?_⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · have hmin : minDiffBit u.1.1 w.1.1 = i := by
      rw [minDiffBit_eq_iff hu1 hw1 huw_ne]
      refine ⟨?_, fun r hr ↦ (intBit_eq_of_lt_minDiffBit hu1 hv1 huv_ne hr).trans
        (intBit_eq_of_lt_minDiffBit hv1 hw1 hvw_ne (hr.trans hij))⟩
      rwa [← intBit_eq_of_lt_minDiffBit hv1 hw1 hvw_ne hij]
    rw [hmin]
    exact huv_bit
  · exfalso
    have hvi : intBit u.1.2 j = intBit v.1.1 j := hij ▸ bool_eq_of_ne_of_ne huv_bit huv_diff.symm
    exact hvw_bit hvi
  · have hmin : minDiffBit u.1.1 w.1.1 = j := by
      rw [minDiffBit_eq_iff hu1 hw1 huw_ne]
      refine ⟨?_, fun r hr ↦ (intBit_eq_of_lt_minDiffBit hu1 hv1 huv_ne (hr.trans hij)).trans
        (intBit_eq_of_lt_minDiffBit hv1 hw1 hvw_ne hr)⟩
      rwa [intBit_eq_of_lt_minDiffBit hu1 hv1 huv_ne hij]
    rw [hmin, intBit_eq_of_lt_minDiffBit hu1 hv1 huv_ne hij]
    exact hvw_bit

/-- Three vertices of `rookOrientationDigraph N` sharing their first coordinate cannot form a
directed triangle. -/
theorem not_directed_triangle_of_same_fst {N : ℕ} {u v w : squareBoard N}
    (h12 : u.1.1 = v.1.1) (h23 : v.1.1 = w.1.1)
    (huv : (rookOrientationDigraph N).Adj u v)
    (hvw : (rookOrientationDigraph N).Adj v w) :
    ¬ (rookOrientationDigraph N).Adj w u :=
  (isOriented_rookOrientationDigraph N).not_adj_symm (adj_trans_of_same_fst h12 h23 huv hvw)

/-- Three vertices of `rookOrientationDigraph N` sharing their second coordinate cannot form a
directed triangle. -/
theorem not_directed_triangle_of_same_snd {N : ℕ} {u v w : squareBoard N}
    (h12 : u.1.2 = v.1.2) (h23 : v.1.2 = w.1.2)
    (huv : (rookOrientationDigraph N).Adj u v)
    (hvw : (rookOrientationDigraph N).Adj v w) :
    ¬ (rookOrientationDigraph N).Adj w u :=
  (isOriented_rookOrientationDigraph N).not_adj_symm (adj_trans_of_same_snd h12 h23 huv hvw)

private lemma fst_eq_or_snd_eq_of_adj {N : ℕ} {u v : squareBoard N}
    (h : (rookOrientationDigraph N).Adj u v) : u.1.1 = v.1.1 ∨ u.1.2 = v.1.2 := by
  rcases rookOrientationDigraph_adj.mp h with ⟨h1, -⟩ | ⟨h2, -⟩
  exacts [Or.inl h1, Or.inr h2]

/-- The oriented rook digraph `rookOrientationDigraph N` contains no directed triangle $\vec C_3$.
-/
theorem not_directed_triangle_rookOrientationDigraph {N : ℕ} {u v w : squareBoard N}
    (huv : (rookOrientationDigraph N).Adj u v)
    (hvw : (rookOrientationDigraph N).Adj v w) :
    ¬ (rookOrientationDigraph N).Adj w u := by
  intro hwu
  rcases fst_eq_or_snd_eq_of_adj huv with h12 | h12 <;>
    rcases fst_eq_or_snd_eq_of_adj hvw with h23 | h23 <;>
    rcases fst_eq_or_snd_eq_of_adj hwu with h31 | h31
  · exact not_directed_triangle_of_same_fst h12 h23 huv hvw hwu
  · exact not_directed_triangle_of_same_fst h12 h23 huv hvw hwu
  · exact not_directed_triangle_of_same_fst h12 (h12.symm.trans h31.symm) huv hvw hwu
  · exact not_directed_triangle_of_same_snd (h23.trans h31).symm h23 huv hvw hwu
  · exact not_directed_triangle_of_same_fst (h23.trans h31).symm h23 huv hvw hwu
  · exact not_directed_triangle_of_same_snd h12 (h12.symm.trans h31.symm) huv hvw hwu
  · exact not_directed_triangle_of_same_snd h12 h23 huv hvw hwu
  · exact not_directed_triangle_of_same_snd h12 h23 huv hvw hwu

/-- For every `a : ℤ`, the subdigraph of `rookOrientationDigraph N` induced on the slice
`{u | u.1.1 = a}` is acyclic. -/
theorem isAcyclic_induce_fst_eq (N : ℕ) (a : ℤ) :
    ((rookOrientationDigraph N).induce {u : squareBoard N | u.1.1 = a}).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  have htrans : ∀ {x y : {u : squareBoard N | u.1.1 = a}},
      Relation.TransGen ((rookOrientationDigraph N).induce {u | u.1.1 = a}).Adj x y →
        (rookOrientationDigraph N).Adj x.1 y.1 := by
    intro x y hxy
    induction hxy with
    | single hadj => exact Digraph.induce_adj.mp hadj
    | @tail z y _ hadj ih =>
      exact adj_trans_of_same_fst (x.2.trans z.2.symm) (z.2.trans y.2.symm) ih
        (Digraph.induce_adj.mp hadj)
  exact fun v hv ↦ (isLoopless_rookOrientationDigraph N).not_adj_self v.1 (htrans hv)

/-- For every `b : ℤ`, the subdigraph of `rookOrientationDigraph N` induced on the slice
`{u | u.1.2 = b}` is acyclic. -/
theorem isAcyclic_induce_snd_eq (N : ℕ) (b : ℤ) :
    ((rookOrientationDigraph N).induce {u : squareBoard N | u.1.2 = b}).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  have htrans : ∀ {x y : {u : squareBoard N | u.1.2 = b}},
      Relation.TransGen ((rookOrientationDigraph N).induce {u | u.1.2 = b}).Adj x y →
        (rookOrientationDigraph N).Adj x.1 y.1 := by
    intro x y hxy
    induction hxy with
    | single hadj => exact Digraph.induce_adj.mp hadj
    | @tail z y _ hadj ih =>
      exact adj_trans_of_same_snd (x.2.trans z.2.symm) (z.2.trans y.2.symm) ih
        (Digraph.induce_adj.mp hadj)
  exact fun v hv ↦ (isLoopless_rookOrientationDigraph N).not_adj_self v.1 (htrans hv)

end RowColAcyclicAndTriangleFree

/-! ### Induced directed $4$-cycles on four corners -/

section InducedFourCycle

private noncomputable def directedCycleFourIsoOfFourCycle {V : Type*} {D : Digraph V}
    (hor : D.IsOriented) {u₀ u₁ u₂ u₃ : V} {S : Set V}
    (hS : ∀ x : V, x ∈ S ↔ x = u₀ ∨ x = u₁ ∨ x = u₂ ∨ x = u₃)
    (h02 : ¬ D.Adj u₀ u₂ ∧ ¬ D.Adj u₂ u₀)
    (h13 : ¬ D.Adj u₁ u₃ ∧ ¬ D.Adj u₃ u₁)
    (h01 : D.Adj u₀ u₁) (h12 : D.Adj u₁ u₂) (h23 : D.Adj u₂ u₃) (h30 : D.Adj u₃ u₀) :
    (Digraph.directedCycle 4).Iso (D.induce S) := by
  classical
  have hloop : D.IsLoopless := hor.isLoopless
  have hne01 : u₀ ≠ u₁ := hloop.ne_of_adj h01
  have hne12 : u₁ ≠ u₂ := hloop.ne_of_adj h12
  have hne23 : u₂ ≠ u₃ := hloop.ne_of_adj h23
  have hne30 : u₃ ≠ u₀ := hloop.ne_of_adj h30
  have hne02 : u₀ ≠ u₂ := fun h ↦ hor.not_adj_symm h01 (h ▸ h12)
  have hne13 : u₁ ≠ u₃ := fun h ↦ hor.not_adj_symm h12 (h ▸ h23)
  let f : Fin 4 → S := fun
    | 0 => ⟨u₀, (hS u₀).mpr (Or.inl rfl)⟩
    | 1 => ⟨u₁, (hS u₁).mpr (Or.inr (Or.inl rfl))⟩
    | 2 => ⟨u₂, (hS u₂).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    | 3 => ⟨u₃, (hS u₃).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hval : (f i).1 = (f j).1 := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hval ⊢
    all_goals first | exact (hne01 hval).elim | exact (hne01 hval.symm).elim |
      exact (hne12 hval).elim | exact (hne12 hval.symm).elim |
      exact (hne23 hval).elim | exact (hne23 hval.symm).elim |
      exact (hne30 hval).elim | exact (hne30 hval.symm).elim |
      exact (hne02 hval).elim | exact (hne02 hval.symm).elim |
      exact (hne13 hval).elim | exact (hne13 hval.symm).elim
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rcases (hS x).mp hx with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  refine
    { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
      map_rel_iff' := ?_ }
  intro i j
  rw [Digraph.induce_adj, Digraph.directedCycle_adj]
  fin_cases i <;> fin_cases j <;> dsimp only [Equiv.ofBijective_apply, f]
  · exact iff_of_false (hloop.not_adj_self u₀) (by decide)
  · exact iff_of_true h01 (by decide)
  · exact iff_of_false h02.1 (by decide)
  · exact iff_of_false (hor.not_adj_symm h30) (by decide)
  · exact iff_of_false (hor.not_adj_symm h01) (by decide)
  · exact iff_of_false (hloop.not_adj_self u₁) (by decide)
  · exact iff_of_true h12 (by decide)
  · exact iff_of_false h13.1 (by decide)
  · exact iff_of_false h02.2 (by decide)
  · exact iff_of_false (hor.not_adj_symm h12) (by decide)
  · exact iff_of_false (hloop.not_adj_self u₂) (by decide)
  · exact iff_of_true h23 (by decide)
  · exact iff_of_true h30 (by decide)
  · exact iff_of_false h13.2 (by decide)
  · exact iff_of_false (hor.not_adj_symm h23) (by decide)
  · exact iff_of_false (hloop.not_adj_self u₃) (by decide)

private lemma not_adj_of_fst_ne_of_snd_ne {N : ℕ} {u v : squareBoard N}
    (h1 : u.1.1 ≠ v.1.1) (h2 : u.1.2 ≠ v.1.2) : ¬ (rookOrientationDigraph N).Adj u v := by
  rw [rookOrientationDigraph_adj]
  rintro (⟨h, -⟩ | ⟨h, -⟩)
  · exact h1 h
  · exact h2 h

/-- When `a ≠ c`, `b ≠ d`, and `minDiffBit a c = minDiffBit b d` (equivalently, `a, c` and `b, d`
lie at equal 2-adic distance), the four corners `(a, b), (a, d), (c, d), (c, b)` in `squareBoard N`
induce a subdigraph of `rookOrientationDigraph N` isomorphic to the directed $4$-cycle
`Digraph.directedCycle 4`. -/
theorem induce_four_corners_iso_directedCycle_four_of_minDiffBit_eq {N : ℕ} {a b c d : ℤ}
    (ha : a ∈ Set.Icc (1 : ℤ) N) (hb : b ∈ Set.Icc (1 : ℤ) N)
    (hc : c ∈ Set.Icc (1 : ℤ) N) (hd : d ∈ Set.Icc (1 : ℤ) N)
    (hac : a ≠ c) (hbd : b ≠ d) (hbit : minDiffBit a c = minDiffBit b d) :
    Nonempty ((Digraph.directedCycle 4).Iso
      ((rookOrientationDigraph N).induce
        {⟨(a, b), ⟨ha, hb⟩⟩, ⟨(a, d), ⟨ha, hd⟩⟩, ⟨(c, d), ⟨hc, hd⟩⟩, ⟨(c, b), ⟨hc, hb⟩⟩})) := by
  have ha0 : 0 ≤ a := by have := ha.1; omega
  have hb0 : 0 ≤ b := by have := hb.1; omega
  have hc0 : 0 ≤ c := by have := hc.1; omega
  have hd0 : 0 ≤ d := by have := hd.1; omega
  let v₀ : squareBoard N := ⟨(a, b), ⟨ha, hb⟩⟩
  let v₁ : squareBoard N := ⟨(a, d), ⟨ha, hd⟩⟩
  let v₂ : squareBoard N := ⟨(c, d), ⟨hc, hd⟩⟩
  let v₃ : squareBoard N := ⟨(c, b), ⟨hc, hb⟩⟩
  let i : ℕ := minDiffBit a c
  have hbd_i : minDiffBit b d = i := hbit.symm
  have hca_i : minDiffBit c a = i := (minDiffBit_symm c a).trans rfl
  have hdb_i : minDiffBit d b = i := (minDiffBit_symm d b).trans hbd_i
  have hac_ne : intBit a i ≠ intBit c i := intBit_minDiffBit_ne ha0 hc0 hac
  have hbd_ne : intBit b i ≠ intBit d i := hbd_i ▸ intBit_minDiffBit_ne hb0 hd0 hbd
  have hdiag02 : ¬ (rookOrientationDigraph N).Adj v₀ v₂ ∧
      ¬ (rookOrientationDigraph N).Adj v₂ v₀ :=
    ⟨not_adj_of_fst_ne_of_snd_ne hac hbd, not_adj_of_fst_ne_of_snd_ne hac.symm hbd.symm⟩
  have hdiag13 : ¬ (rookOrientationDigraph N).Adj v₁ v₃ ∧
      ¬ (rookOrientationDigraph N).Adj v₃ v₁ :=
    ⟨not_adj_of_fst_ne_of_snd_ne hac hbd.symm, not_adj_of_fst_ne_of_snd_ne hac.symm hbd⟩
  by_cases hba : intBit b i = intBit a i
  · have hda : intBit d i ≠ intBit a i := fun h ↦ hbd_ne (hba.trans h.symm)
    have hdc : intBit d i = intBit c i := bool_eq_of_ne_of_ne hda hac_ne.symm
    have hbc : intBit b i ≠ intBit c i := hba ▸ hac_ne
    have h01 : (rookOrientationDigraph N).Adj v₀ v₁ :=
      (rookOrientationDigraph_adj_of_fst_eq (u := v₀) (v := v₁) rfl).mpr
        ⟨hbd, by simpa only [v₀, v₁, hbd_i] using hba⟩
    have h12 : (rookOrientationDigraph N).Adj v₁ v₂ :=
      (rookOrientationDigraph_adj_of_snd_eq (u := v₁) (v := v₂) rfl).mpr
        ⟨hac, by simpa only [v₁, v₂] using hda⟩
    have h23 : (rookOrientationDigraph N).Adj v₂ v₃ :=
      (rookOrientationDigraph_adj_of_fst_eq (u := v₂) (v := v₃) rfl).mpr
        ⟨hbd.symm, by simpa only [v₂, v₃, hdb_i] using hdc⟩
    have h30 : (rookOrientationDigraph N).Adj v₃ v₀ :=
      (rookOrientationDigraph_adj_of_snd_eq (u := v₃) (v := v₀) rfl).mpr
        ⟨hac.symm, by simpa only [v₃, v₀, hca_i] using hbc⟩
    refine ⟨directedCycleFourIsoOfFourCycle (isOriented_rookOrientationDigraph N)
      (fun x ↦ ?_) hdiag02 hdiag13 h01 h12 h23 h30⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact Iff.rfl
  · have hbc : intBit b i = intBit c i := bool_eq_of_ne_of_ne hba hac_ne.symm
    have hda : intBit d i = intBit a i := bool_eq_of_ne_of_ne hbd_ne.symm (Ne.symm hba)
    have hdc : intBit d i ≠ intBit c i := hda ▸ hac_ne
    have h03 : (rookOrientationDigraph N).Adj v₀ v₃ :=
      (rookOrientationDigraph_adj_of_snd_eq (u := v₀) (v := v₃) rfl).mpr
        ⟨hac, by simpa only [v₀, v₃] using hba⟩
    have h32 : (rookOrientationDigraph N).Adj v₃ v₂ :=
      (rookOrientationDigraph_adj_of_fst_eq (u := v₃) (v := v₂) rfl).mpr
        ⟨hbd, by simpa only [v₃, v₂, hbd_i] using hbc⟩
    have h21 : (rookOrientationDigraph N).Adj v₂ v₁ :=
      (rookOrientationDigraph_adj_of_snd_eq (u := v₂) (v := v₁) rfl).mpr
        ⟨hac.symm, by simpa only [v₂, v₁, hca_i] using hdc⟩
    have h10 : (rookOrientationDigraph N).Adj v₁ v₀ :=
      (rookOrientationDigraph_adj_of_fst_eq (u := v₁) (v := v₀) rfl).mpr
        ⟨hbd.symm, by simpa only [v₁, v₀, hdb_i] using hda⟩
    refine ⟨directedCycleFourIsoOfFourCycle (isOriented_rookOrientationDigraph N)
      (fun x ↦ ?_) hdiag02 ⟨hdiag13.2, hdiag13.1⟩ h03 h32 h21 h10⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- When `a ≠ c`, `b ≠ d`, and `padicNorm 2 ((a - c : ℤ) : ℚ) = padicNorm 2 ((b - d : ℤ) : ℚ)`
(i.e. equal dyadic distance $d_2(a, c) = d_2(b, d)$), the four corners
`(a, b), (a, d), (c, d), (c, b)` in `squareBoard N` induce a subdigraph of
`rookOrientationDigraph N` isomorphic to the directed $4$-cycle `Digraph.directedCycle 4`. -/
theorem induce_four_corners_iso_directedCycle_four_of_padicNorm_eq {N : ℕ} {a b c d : ℤ}
    (ha : a ∈ Set.Icc (1 : ℤ) N) (hb : b ∈ Set.Icc (1 : ℤ) N)
    (hc : c ∈ Set.Icc (1 : ℤ) N) (hd : d ∈ Set.Icc (1 : ℤ) N)
    (hac : a ≠ c) (hbd : b ≠ d)
    (hnorm : padicNorm 2 ((a - c : ℤ) : ℚ) = padicNorm 2 ((b - d : ℤ) : ℚ)) :
    Nonempty ((Digraph.directedCycle 4).Iso
      ((rookOrientationDigraph N).induce
        {⟨(a, b), ⟨ha, hb⟩⟩, ⟨(a, d), ⟨ha, hd⟩⟩, ⟨(c, d), ⟨hc, hd⟩⟩, ⟨(c, b), ⟨hc, hb⟩⟩})) := by
  have ha0 : 0 ≤ a := by have := ha.1; omega
  have hb0 : 0 ≤ b := by have := hb.1; omega
  have hc0 : 0 ≤ c := by have := hc.1; omega
  have hd0 : 0 ≤ d := by have := hd.1; omega
  have hac' : ((a - c : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hac)
  have hbd' : ((b - d : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hbd)
  rw [padicNorm.eq_zpow_of_ne_zero hac', padicNorm.eq_zpow_of_ne_zero hbd'] at hnorm
  have hval : padicValRat 2 ((a - c : ℤ) : ℚ) = padicValRat 2 ((b - d : ℤ) : ℚ) :=
    neg_inj.mp ((zpow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective hnorm)
  simp only [padicValRat.of_int, Nat.cast_inj, padicValInt, ← Nat.padicValNat_def] at hval
  exact induce_four_corners_iso_directedCycle_four_of_minDiffBit_eq ha hb hc hd hac hbd
    (by rw [minDiffBit_eq_padicValNat ha0 hc0 hac, minDiffBit_eq_padicValNat hb0 hd0 hbd, hval])

/-- When `a ≠ c` and `|a - c| = |b - d|`, the four corners `(a, b), (a, d), (c, d), (c, b)` of an
axis-parallel square in `squareBoard N` induce a subdigraph of `rookOrientationDigraph N`
isomorphic to the directed $4$-cycle `Digraph.directedCycle 4`. -/
theorem induce_four_corners_iso_directedCycle_four {N : ℕ} {a b c d : ℤ}
    (ha : a ∈ Set.Icc (1 : ℤ) N) (hb : b ∈ Set.Icc (1 : ℤ) N)
    (hc : c ∈ Set.Icc (1 : ℤ) N) (hd : d ∈ Set.Icc (1 : ℤ) N)
    (hac : a ≠ c) (habs : |a - c| = |b - d|) :
    Nonempty ((Digraph.directedCycle 4).Iso
      ((rookOrientationDigraph N).induce
        {⟨(a, b), ⟨ha, hb⟩⟩, ⟨(a, d), ⟨ha, hd⟩⟩, ⟨(c, d), ⟨hc, hd⟩⟩, ⟨(c, b), ⟨hc, hb⟩⟩})) := by
  have ha0 : 0 ≤ a := by have := ha.1; omega
  have hb0 : 0 ≤ b := by have := hb.1; omega
  have hc0 : 0 ≤ c := by have := hc.1; omega
  have hd0 : 0 ≤ d := by have := hd.1; omega
  have hbd : b ≠ d := ne_of_ne_of_abs_sub_eq hac habs
  exact induce_four_corners_iso_directedCycle_four_of_minDiffBit_eq ha hb hc hd hac hbd
    (minDiffBit_eq_of_abs_sub_eq ha0 hc0 hb0 hd0 hac habs)

private lemma not_isAcyclic_directedCycle_four : ¬ (Digraph.directedCycle 4).IsAcyclic := by
  intro h
  have h01 : (Digraph.directedCycle 4).Adj 0 1 := by simp
  have h12 : (Digraph.directedCycle 4).Adj 1 2 := by simp
  have h23 : (Digraph.directedCycle 4).Adj 2 3 := by simp
  have h30 : (Digraph.directedCycle 4).Adj 3 0 := by simp
  exact h.not_transGen_self 0 ((((Relation.TransGen.single h01).tail h12).tail h23).tail h30)

/-- When `a ≠ c` and `|a - c| = |b - d|`, the subdigraph of `rookOrientationDigraph N` induced by
the four corners `(a, b), (a, d), (c, d), (c, b)` in `squareBoard N` is not acyclic. -/
theorem not_isAcyclic_induce_four_corners {N : ℕ} {a b c d : ℤ}
    (ha : a ∈ Set.Icc (1 : ℤ) N) (hb : b ∈ Set.Icc (1 : ℤ) N)
    (hc : c ∈ Set.Icc (1 : ℤ) N) (hd : d ∈ Set.Icc (1 : ℤ) N)
    (hac : a ≠ c) (habs : |a - c| = |b - d|) :
    ¬ ((rookOrientationDigraph N).induce
        {⟨(a, b), ⟨ha, hb⟩⟩, ⟨(a, d), ⟨ha, hd⟩⟩,
          ⟨(c, d), ⟨hc, hd⟩⟩, ⟨(c, b), ⟨hc, hb⟩⟩}).IsAcyclic := by
  obtain ⟨φ⟩ := induce_four_corners_iso_directedCycle_four ha hb hc hd hac habs
  exact fun h ↦ not_isAcyclic_directedCycle_four (φ.isAcyclic_iff.mpr h)

end InducedFourCycle

end Papers.arxiv_2602_08736
