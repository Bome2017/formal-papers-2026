module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Li and Jing Zhang, "Sensitivity and
   Block Sensitivity of Elementary Symmetric Boolean Functions of Arbitrary Degree",
   arXiv:2609.23781, https://arxiv.org/abs/2609.23781. Dedicated to the public domain (2026)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.StirlingCongruence
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Binary Containment, Dyadic Decomposition, and Binary Block Structure (`arXiv:2609.23781`)

This module formalizes the binary-containment and Lucas modulo-$2$ foundations from Section 2,
together with all of Section 3 (`Binary block structure`) of Yuan Li and Jing Zhang,
*Sensitivity and Block Sensitivity of Elementary Symmetric Boolean Functions of Arbitrary Degree*
(`arXiv:2609.23781`, `Sensitivity-Li-Zhang-Sept20_2026.tex`).

Writing an arbitrary degree $d \ge 1$ as $d = 2^c D$ with $D$ odd and $h = 2^c$, the binary
block lemma shows that $\binom{ht + v}{d} \equiv 1 \pmod 2 \iff D \preceq_2 t$ uniformly for
$0 \le v < h$, partitioning the infinite sequence $\binom{j}{d} \bmod 2$ into constant blocks
of length $h$. Because $D$ is odd, every $1$-block is isolated, so transitions between adjacent
blocks occur at $t \in \mathcal{T}_D(q)$ precisely when $D \preceq_2 t$ or $D \preceq_2 (t - 1)$.

## Main declarations

- `BooleanFunction.ElemSymm.preceqTwo` (infix `⪯₂`), `BooleanFunction.ElemSymm.preceqTwo_def`,
  `BooleanFunction.ElemSymm.preceqTwo_iff`, `BooleanFunction.ElemSymm.preceqTwo_iff_land_eq`,
  `BooleanFunction.ElemSymm.instDecidableRelPreceqTwo`, `BooleanFunction.ElemSymm.preceqTwo_refl`,
  `BooleanFunction.ElemSymm.preceqTwo_trans`, `BooleanFunction.ElemSymm.preceqTwo_antisymm`,
  `BooleanFunction.ElemSymm.preceqTwo_le`, `BooleanFunction.ElemSymm.preceqTwo_zero_left`,
  `BooleanFunction.ElemSymm.preceqTwo_zero_right_iff`,
  `BooleanFunction.ElemSymm.preceqTwo_one_left_iff`,
  `BooleanFunction.ElemSymm.odd_choose_iff_preceqTwo`,
  `BooleanFunction.ElemSymm.choose_mod_two_eq_one_iff_preceqTwo`,
  `BooleanFunction.ElemSymm.preceqTwo_two_pow_mul_iff`,
  `BooleanFunction.ElemSymm.preceqTwo_mul_add_iff`,
  `BooleanFunction.ElemSymm.preceqTwo_two_pow_mul_right_iff`: binary bit-containment order,
  bitwise-`&&&` decidability, Lucas modulo-$2$ characterization, and binary shift invariance.
- `BooleanFunction.ElemSymm.dyadicPow`, `BooleanFunction.ElemSymm.oddPart`,
  `BooleanFunction.ElemSymm.dyadicPow_def`, `BooleanFunction.ElemSymm.oddPart_def`,
  `BooleanFunction.ElemSymm.oddPart_eq_div_dyadicPow`, `BooleanFunction.ElemSymm.dyadicPow_pos`,
  `BooleanFunction.ElemSymm.dyadicPow_mul_oddPart_eq`,
  `BooleanFunction.ElemSymm.dyadicPow_dvd`, `BooleanFunction.ElemSymm.oddPart_dvd`,
  `BooleanFunction.ElemSymm.odd_oddPart`, `BooleanFunction.ElemSymm.oddPart_pos`,
  `BooleanFunction.ElemSymm.two_le_dyadicPow_of_even`,
  `BooleanFunction.ElemSymm.dyadicPow_eq_one_of_odd`,
  `BooleanFunction.ElemSymm.oddPart_eq_self_of_odd`, `BooleanFunction.ElemSymm.dyadicPow_two_pow`,
  `BooleanFunction.ElemSymm.oddPart_two_pow`, `BooleanFunction.ElemSymm.dyadicPow_eq_of_eq_mul_odd`,
  `BooleanFunction.ElemSymm.oddPart_eq_of_eq_mul_odd`: canonical $2$-adic decomposition
  $d = \mathrm{dyadicPow}(d) \cdot \mathrm{oddPart}(d)$ and uniqueness.
- `BooleanFunction.ElemSymm.odd_choose_mul_add_iff`,
  `BooleanFunction.ElemSymm.decide_odd_choose_mul_add_eq`,
  `BooleanFunction.ElemSymm.odd_choose_dyadicPow_mul_add_iff`,
  `BooleanFunction.ElemSymm.odd_choose_iff_preceqTwo_div`,
  `BooleanFunction.ElemSymm.odd_choose_eq_of_div_eq`,
  `BooleanFunction.ElemSymm.odd_of_preceqTwo`,
  `BooleanFunction.ElemSymm.not_preceqTwo_sub_one_of_preceqTwo`,
  `BooleanFunction.ElemSymm.not_preceqTwo_add_one_of_preceqTwo`,
  `BooleanFunction.ElemSymm.not_preceqTwo_pred_and_succ`: the Binary Block Lemma and isolation of
  $1$-blocks.
- `BooleanFunction.ElemSymm.chiMask`, `BooleanFunction.ElemSymm.chiMask_def`,
  `BooleanFunction.ElemSymm.chiMask_eq_true_iff`, `BooleanFunction.ElemSymm.chiMask_eq_false_iff`,
  `BooleanFunction.ElemSymm.chiMask_zero_of_odd`, `BooleanFunction.ElemSymm.transitionSet`,
  `BooleanFunction.ElemSymm.transitionSet_def`, `BooleanFunction.ElemSymm.mem_transitionSet_iff`,
  `BooleanFunction.ElemSymm.mem_transitionSet_iff_or`,
  `BooleanFunction.ElemSymm.mem_transitionSet_self`,
  `BooleanFunction.ElemSymm.lt_of_mem_transitionSet`,
  `BooleanFunction.ElemSymm.transitionSet_nonempty_of_le`,
  `BooleanFunction.ElemSymm.transitionSet_eq_empty_of_lt`: block indicator $\chi_D$ and
  transition set $\mathcal{T}_D(q)$.
- `BooleanFunction.ElemSymm.preceqTwo_three_seven_witness`,
  `BooleanFunction.ElemSymm.dyadicPow_oddPart_witness`,
  `BooleanFunction.ElemSymm.odd_choose_six_witness`,
  `BooleanFunction.ElemSymm.transitionSet_three_six_witness`: concrete positive and negative check
  witnesses.

## Source correspondence

- Section 2, Equation `\label{eq:lucas}`:
  `BooleanFunction.ElemSymm.preceqTwo`, `BooleanFunction.ElemSymm.odd_choose_iff_preceqTwo`,
  `BooleanFunction.ElemSymm.choose_mod_two_eq_one_iff_preceqTwo`.
- Section 3, Lemma `\label{lem:block}` and Equation `\label{eq:blockcriterion}`:
  `BooleanFunction.ElemSymm.preceqTwo_two_pow_mul_iff`,
  `BooleanFunction.ElemSymm.preceqTwo_mul_add_iff`,
  `BooleanFunction.ElemSymm.odd_choose_mul_add_iff`,
  `BooleanFunction.ElemSymm.decide_odd_choose_mul_add_eq`,
  `BooleanFunction.ElemSymm.odd_choose_dyadicPow_mul_add_iff`,
  `BooleanFunction.ElemSymm.odd_choose_iff_preceqTwo_div`,
  `BooleanFunction.ElemSymm.odd_choose_eq_of_div_eq`.
- Section 3, Lemma `\label{lem:isolated}`:
  `BooleanFunction.ElemSymm.odd_of_preceqTwo`,
  `BooleanFunction.ElemSymm.not_preceqTwo_sub_one_of_preceqTwo`,
  `BooleanFunction.ElemSymm.not_preceqTwo_add_one_of_preceqTwo`,
  `BooleanFunction.ElemSymm.not_preceqTwo_pred_and_succ`.
- Section 3, Equations `\label{eq:transition-set}` and `\label{eq:transition-equivalent}`:
  `BooleanFunction.ElemSymm.chiMask`, `BooleanFunction.ElemSymm.transitionSet`,
  `BooleanFunction.ElemSymm.mem_transitionSet_iff`,
  `BooleanFunction.ElemSymm.mem_transitionSet_iff_or`,
  `BooleanFunction.ElemSymm.mem_transitionSet_self`,
  `BooleanFunction.ElemSymm.lt_of_mem_transitionSet`,
  `BooleanFunction.ElemSymm.transitionSet_nonempty_of_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace BooleanFunction.ElemSymm

/-! ### Binary Containment (`a ⪯₂ b`) and Lucas Modulo 2 -/

/-- Binary containment `a ⪯₂ b`: every `1`-bit in the binary expansion of `a` is also a `1`-bit
in `b`. -/
def preceqTwo (a b : ℕ) : Prop :=
  ∀ i : ℕ, a.testBit i = true → b.testBit i = true

@[inherit_doc] scoped infix:50 " ⪯₂ " => preceqTwo

/-- Definitional expansion of `BooleanFunction.ElemSymm.preceqTwo`. -/
theorem preceqTwo_def (a b : ℕ) :
    (a ⪯₂ b) = (∀ i : ℕ, a.testBit i = true → b.testBit i = true) :=
  rfl

/-- Logical equivalence characterizing `BooleanFunction.ElemSymm.preceqTwo`. -/
@[simp, grind =]
theorem preceqTwo_iff {a b : ℕ} :
    a ⪯₂ b ↔ ∀ i : ℕ, a.testBit i = true → b.testBit i = true :=
  Iff.rfl

/-- Bitwise-conjunction characterization of binary containment: `a ⪯₂ b ↔ a &&& b = a`. -/
theorem preceqTwo_iff_land_eq {a b : ℕ} : a ⪯₂ b ↔ a &&& b = a := by
  constructor
  · intro h
    rw [Nat.eq_iff_testBit_eq]
    intro i
    rw [Nat.testBit_and]
    cases ha : a.testBit i
    · simp
    · simp [h i ha]
  · intro h i ha
    have hbit := congrArg (fun x : ℕ ↦ x.testBit i) h
    rw [Nat.testBit_and, ha, Bool.true_and] at hbit
    exact hbit

/-- Decidability of binary containment `a ⪯₂ b` via bitwise conjunction `a &&& b == a`. -/
instance instDecidableRelPreceqTwo : DecidableRel preceqTwo :=
  fun a b ↦ decidable_of_bool (a &&& b == a) (beq_iff_eq.trans preceqTwo_iff_land_eq.symm)

/-- Binary containment is reflexive. -/
theorem preceqTwo_refl (a : ℕ) : a ⪯₂ a :=
  fun _ h ↦ h

/-- Binary containment is transitive. -/
theorem preceqTwo_trans {a b c : ℕ} (hab : a ⪯₂ b) (hbc : b ⪯₂ c) : a ⪯₂ c :=
  fun i ha ↦ hbc i (hab i ha)

/-- Binary containment is antisymmetric. -/
theorem preceqTwo_antisymm {a b : ℕ} (hab : a ⪯₂ b) (hba : b ⪯₂ a) : a = b :=
  Nat.eq_of_testBit_eq fun i ↦ Bool.eq_iff_iff.mpr ⟨hab i, hba i⟩

/-- Binary containment `a ⪯₂ b` implies `a ≤ b`. -/
theorem preceqTwo_le {a b : ℕ} (h : a ⪯₂ b) : a ≤ b := by
  by_contra hlt
  have hodd : Odd (b.choose a) := Nat.odd_choose_iff_testBit_le.mpr h
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)] at hodd
  exact Nat.not_odd_zero hodd

/-- Zero is binary-contained in every natural number. -/
theorem preceqTwo_zero_left (b : ℕ) : 0 ⪯₂ b := by
  intro i hi
  simp at hi

/-- Only `0` is binary-contained in `0`. -/
theorem preceqTwo_zero_right_iff {a : ℕ} : a ⪯₂ 0 ↔ a = 0 :=
  ⟨fun h ↦ Nat.eq_zero_of_le_zero (preceqTwo_le h), fun h ↦ h ▸ preceqTwo_refl 0⟩

/-- Binary containment of `1` in `t` holds if and only if `t` is odd. -/
theorem preceqTwo_one_left_iff {t : ℕ} : 1 ⪯₂ t ↔ Odd t := by
  constructor
  · intro h
    have ht0 : t.testBit 0 = true := h 0 (by decide)
    rw [Nat.testBit_zero, decide_eq_true_iff] at ht0
    exact Nat.odd_iff.mpr ht0
  · intro ht i hi
    have hi0 : i = 0 := by
      by_contra hne
      have h1lt : 1 < 2 ^ i := Nat.one_lt_pow hne (by omega)
      rw [Nat.testBit_lt_two_pow h1lt] at hi
      exact Bool.false_ne_true hi
    subst hi0
    rw [Nat.testBit_zero, decide_eq_true_iff]
    exact Nat.odd_iff.mp ht

/-- Lucas's modulo-$2$ theorem: `b.choose a` is odd if and only if `a ⪯₂ b`. -/
theorem odd_choose_iff_preceqTwo {a b : ℕ} : Odd (b.choose a) ↔ a ⪯₂ b :=
  Nat.odd_choose_iff_testBit_le

/-- Modulo-$2$ congruence form of Lucas's theorem: `b.choose a % 2 = 1` if and only if `a ⪯₂ b`. -/
theorem choose_mod_two_eq_one_iff_preceqTwo {a b : ℕ} : b.choose a % 2 = 1 ↔ a ⪯₂ b := by
  rw [← Nat.odd_iff, odd_choose_iff_preceqTwo]

private lemma testBit_two_pow_mul_add {c t v i : ℕ} (hv : v < 2 ^ c) :
    (2 ^ c * t + v).testBit i = if i < c then v.testBit i else t.testBit (i - c) := by
  have hmul : (2 ^ c * t).testBit i = if i < c then false else t.testBit (i - c) := by
    rw [Nat.mul_comm (2 ^ c) t, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    by_cases hi : i < c
    · simp [hi, Nat.not_le.mpr hi]
    · simp [hi, Nat.le_of_not_gt hi]
  have hland : (2 ^ c * t) &&& v = 0 := by
    rw [Nat.eq_iff_testBit_eq]
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hj : j < c
    · have h0 : (2 ^ c * t).testBit j = false := by
        rw [Nat.mul_comm (2 ^ c) t, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp [Nat.not_le.mpr hj]
      simp [h0]
    · have hvj : v < 2 ^ j :=
        lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_gt hj))
      rw [Nat.testBit_lt_two_pow hvj]
      simp
  have hor : 2 ^ c * t + v = (2 ^ c * t) ||| v := Nat.add_eq_lor_iff.mpr hland
  rw [hor, Nat.testBit_lor, hmul]
  by_cases hi : i < c
  · simp [hi]
  · have hvi : v < 2 ^ i :=
      lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_gt hi))
    simp [hi, Nat.testBit_lt_two_pow hvi]

/-- Binary shift invariance for binary containment: when `v < 2 ^ c`, `2 ^ c * a ⪯₂ 2 ^ c * t + v`
holds if and only if `a ⪯₂ t`. -/
theorem preceqTwo_two_pow_mul_iff {c a t v : ℕ} (hv : v < 2 ^ c) :
    2 ^ c * a ⪯₂ 2 ^ c * t + v ↔ a ⪯₂ t := by
  have h0 : 0 < 2 ^ c := Nat.two_pow_pos c
  constructor
  · intro h j hj
    have h1 := h (j + c) (by
      rw [← Nat.add_zero (2 ^ c * a), testBit_two_pow_mul_add h0]
      simp [hj])
    rw [testBit_two_pow_mul_add hv] at h1
    simpa using h1
  · intro h i hi
    rw [← Nat.add_zero (2 ^ c * a), testBit_two_pow_mul_add h0] at hi
    rw [testBit_two_pow_mul_add hv]
    by_cases hic : i < c
    · simp [hic] at hi
    · simp only [hic, ↓reduceIte] at hi ⊢
      exact h (i - c) hi

/-- Parameterized shift invariance for binary containment: if `h = 2 ^ c` and `v < h`, then
`h * a ⪯₂ h * t + v` holds if and only if `a ⪯₂ t`. -/
theorem preceqTwo_mul_add_iff {c h a t v : ℕ} (hh : h = 2 ^ c) (hv : v < h) :
    h * a ⪯₂ h * t + v ↔ a ⪯₂ t := by
  subst hh
  exact preceqTwo_two_pow_mul_iff hv

/-- Unshifted binary scaling invariance for binary containment:
`2 ^ c * a ⪯₂ 2 ^ c * t` holds if and only if `a ⪯₂ t`. -/
theorem preceqTwo_two_pow_mul_right_iff {c a t : ℕ} :
    2 ^ c * a ⪯₂ 2 ^ c * t ↔ a ⪯₂ t := by
  simpa using preceqTwo_two_pow_mul_iff (a := a) (t := t) (v := 0) (Nat.two_pow_pos c)

/-! ### Dyadic Decomposition `d = h * D` -/

/-- The largest power of `2` dividing `d`, namely `2 ^ d.factorization 2` (`Nat.ordProj[2] d`).
Note that `dyadicPow 0 = 1`. -/
def dyadicPow (d : ℕ) : ℕ :=
  2 ^ d.factorization 2

/-- Definitional expansion of `BooleanFunction.ElemSymm.dyadicPow`. -/
theorem dyadicPow_def (d : ℕ) : dyadicPow d = 2 ^ d.factorization 2 :=
  rfl

/-- The odd part of `d`, namely `d / 2 ^ d.factorization 2` (Mathlib's `ordCompl[2] d`).
Note that `oddPart 0 = 0`. -/
def oddPart (d : ℕ) : ℕ :=
  d / 2 ^ d.factorization 2

/-- Definitional expansion of `BooleanFunction.ElemSymm.oddPart`. -/
theorem oddPart_def (d : ℕ) : oddPart d = d / 2 ^ d.factorization 2 :=
  rfl

/-- `oddPart d` equals `d / dyadicPow d`. -/
theorem oddPart_eq_div_dyadicPow (d : ℕ) : oddPart d = d / dyadicPow d :=
  rfl

/-- For every `d : ℕ`, `dyadicPow d` is strictly positive. -/
theorem dyadicPow_pos (d : ℕ) : 0 < dyadicPow d :=
  Nat.two_pow_pos _

/-- Dyadic decomposition identity: `dyadicPow d * oddPart d = d` for every `d : ℕ`. -/
theorem dyadicPow_mul_oddPart_eq (d : ℕ) : dyadicPow d * oddPart d = d :=
  Nat.ordProj_mul_ordCompl_eq_self d 2

/-- `dyadicPow d` divides `d`. -/
theorem dyadicPow_dvd (d : ℕ) : dyadicPow d ∣ d :=
  Nat.ordProj_dvd d 2

/-- `oddPart d` divides `d`. -/
theorem oddPart_dvd (d : ℕ) : oddPart d ∣ d :=
  Nat.ordCompl_dvd d 2

/-- For every nonzero `d`, `oddPart d` is odd. -/
theorem odd_oddPart {d : ℕ} (hd : d ≠ 0) : Odd (oddPart d) := by
  rw [oddPart_def, ← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two hd

/-- For every nonzero `d`, `oddPart d` is strictly positive. -/
theorem oddPart_pos {d : ℕ} (hd : d ≠ 0) : 0 < oddPart d :=
  Nat.ordCompl_pos 2 hd

/-- For every nonzero even `d`, `2 ≤ dyadicPow d`. -/
theorem two_le_dyadicPow_of_even {d : ℕ} (hd : d ≠ 0) (he : Even d) : 2 ≤ dyadicPow d := by
  have hpos : 0 < d.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hd he.two_dvd
  rw [dyadicPow_def]
  calc
    2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ d.factorization 2 := Nat.pow_le_pow_right (by omega) hpos

/-- For every odd `d`, `dyadicPow d = 1`. -/
theorem dyadicPow_eq_one_of_odd {d : ℕ} (hd : Odd d) : dyadicPow d = 1 := by
  have hndvd : ¬ 2 ∣ d := fun h ↦ Nat.not_even_iff_odd.mpr hd (even_iff_two_dvd.mpr h)
  rw [dyadicPow_def, Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]

/-- For every odd `d`, `oddPart d = d`. -/
theorem oddPart_eq_self_of_odd {d : ℕ} (hd : Odd d) : oddPart d = d := by
  have h := dyadicPow_mul_oddPart_eq d
  rw [dyadicPow_eq_one_of_odd hd, one_mul] at h
  exact h

/-- For every `k : ℕ`, `dyadicPow (2 ^ k) = 2 ^ k`. -/
theorem dyadicPow_two_pow (k : ℕ) : dyadicPow (2 ^ k) = 2 ^ k :=
  Nat.ordProj_self_pow Nat.prime_two

/-- For every `k : ℕ`, `oddPart (2 ^ k) = 1`. -/
theorem oddPart_two_pow (k : ℕ) : oddPart (2 ^ k) = 1 :=
  Nat.ordCompl_self_pow Nat.prime_two

/-- Uniqueness of the odd part: if `d = 2 ^ c * D` with `Odd D`, then `oddPart d = D`. -/
theorem oddPart_eq_of_eq_mul_odd {d c D : ℕ} (hd : d = 2 ^ c * D) (hD : Odd D) :
    oddPart d = D := by
  have hndvd : ¬ 2 ∣ D := fun h ↦ Nat.not_even_iff_odd.mpr hD (even_iff_two_dvd.mpr h)
  rw [oddPart_def, hd]
  exact Nat.ordCompl_pow_mul_of_not_dvd c Nat.prime_two hndvd

/-- Uniqueness of the dyadic power: if `d = 2 ^ c * D` with `Odd D`, then `dyadicPow d = 2 ^ c`. -/
theorem dyadicPow_eq_of_eq_mul_odd {d c D : ℕ} (hd : d = 2 ^ c * D) (hD : Odd D) :
    dyadicPow d = 2 ^ c := by
  have hmul : dyadicPow d * D = 2 ^ c * D := by
    calc
      dyadicPow d * D = dyadicPow d * oddPart d := by rw [oddPart_eq_of_eq_mul_odd hd hD]
      _ = d := dyadicPow_mul_oddPart_eq d
      _ = 2 ^ c * D := hd
  exact Nat.eq_of_mul_eq_mul_right hD.pos hmul

/-! ### Binary Block Lemma and Isolated `1`-Blocks -/

/-- **Binary block lemma**: if `d = 2 ^ c * D`, `h = 2 ^ c`, and `v < h`, then
`(h * t + v).choose d` is odd if and only if `D ⪯₂ t`. -/
theorem odd_choose_mul_add_iff {d c D h t v : ℕ} (hd : d = 2 ^ c * D) (hh : h = 2 ^ c)
    (hv : v < h) : Odd ((h * t + v).choose d) ↔ D ⪯₂ t := by
  subst hh
  rw [hd, odd_choose_iff_preceqTwo, preceqTwo_two_pow_mul_iff hv]

/-- Boolean form of the binary block lemma: if `d = 2 ^ c * D`, `h = 2 ^ c`, and `v < h`, then
`decide (Odd ((h * t + v).choose d)) = decide (D ⪯₂ t)`. -/
theorem decide_odd_choose_mul_add_eq {d c D h t v : ℕ} (hd : d = 2 ^ c * D) (hh : h = 2 ^ c)
    (hv : v < h) : decide (Odd ((h * t + v).choose d)) = decide (D ⪯₂ t) := by
  simp [odd_choose_mul_add_iff hd hh hv]

/-- Canonical dyadic-decomposition form of the binary block lemma: whenever `v < dyadicPow d`,
`(dyadicPow d * t + v).choose d` is odd if and only if `oddPart d ⪯₂ t`. -/
theorem odd_choose_dyadicPow_mul_add_iff {d t v : ℕ} (hv : v < dyadicPow d) :
    Odd ((dyadicPow d * t + v).choose d) ↔ oddPart d ⪯₂ t :=
  odd_choose_mul_add_iff (dyadicPow_mul_oddPart_eq d).symm rfl hv

/-- Arbitrary-weight block-index criterion: for every `d, j : ℕ`, `j.choose d` is odd if and
only if `oddPart d ⪯₂ j / dyadicPow d`. -/
theorem odd_choose_iff_preceqTwo_div {d j : ℕ} :
    Odd (j.choose d) ↔ oddPart d ⪯₂ j / dyadicPow d := by
  have hmod : j % dyadicPow d < dyadicPow d := Nat.mod_lt j (dyadicPow_pos d)
  have hsplit : dyadicPow d * (j / dyadicPow d) + j % dyadicPow d = j :=
    Nat.div_add_mod j (dyadicPow d)
  simpa only [hsplit] using odd_choose_dyadicPow_mul_add_iff (d := d) (t := j / dyadicPow d) hmod

/-- Block constancy of `j ↦ Odd (j.choose d)`: any two weights `j₁, j₂` in the same
`dyadicPow d`-block (`j₁ / dyadicPow d = j₂ / dyadicPow d`) have the same parity of `j.choose d`. -/
theorem odd_choose_eq_of_div_eq {d j₁ j₂ : ℕ} (hj : j₁ / dyadicPow d = j₂ / dyadicPow d) :
    Odd (j₁.choose d) ↔ Odd (j₂.choose d) := by
  rw [odd_choose_iff_preceqTwo_div, odd_choose_iff_preceqTwo_div, hj]

/-- If `D` is odd and `D ⪯₂ t`, then `t` is odd. -/
theorem odd_of_preceqTwo {D t : ℕ} (hD : Odd D) (ht : D ⪯₂ t) : Odd t :=
  preceqTwo_one_left_iff.mp (preceqTwo_trans (preceqTwo_one_left_iff.mpr hD) ht)

/-- Isolation of `1`-blocks on the left: if `D` is odd and `D ⪯₂ t`, then `¬ D ⪯₂ (t - 1)`. -/
theorem not_preceqTwo_sub_one_of_preceqTwo {D t : ℕ} (hD : Odd D) (ht : D ⪯₂ t) :
    ¬ D ⪯₂ (t - 1) := by
  intro hsub
  have ht_odd : Odd t := odd_of_preceqTwo hD ht
  have hsub_odd : Odd (t - 1) := odd_of_preceqTwo hD hsub
  obtain ⟨k, rfl⟩ := ht_odd
  simp only [Nat.add_sub_cancel] at hsub_odd
  exact Nat.not_odd_iff_even.mpr (even_two_mul k) hsub_odd

/-- Isolation of `1`-blocks on the right: if `D` is odd and `D ⪯₂ t`, then `¬ D ⪯₂ (t + 1)`. -/
theorem not_preceqTwo_add_one_of_preceqTwo {D t : ℕ} (hD : Odd D) (ht : D ⪯₂ t) :
    ¬ D ⪯₂ (t + 1) := by
  intro hadd
  have ht_odd : Odd t := odd_of_preceqTwo hD ht
  have hadd_odd : Odd (t + 1) := odd_of_preceqTwo hD hadd
  exact Nat.not_odd_iff_even.mpr (ht_odd.add_odd odd_one) hadd_odd

/-- Isolation of `1`-blocks: if `D` is odd and `D ⪯₂ t`, then `1 ≤ t`, `¬ D ⪯₂ (t - 1)`, and
`¬ D ⪯₂ (t + 1)`. -/
theorem not_preceqTwo_pred_and_succ {D t : ℕ} (hD : Odd D) (ht : D ⪯₂ t) :
    1 ≤ t ∧ ¬ D ⪯₂ (t - 1) ∧ ¬ D ⪯₂ (t + 1) :=
  ⟨(odd_of_preceqTwo hD ht).pos,
    not_preceqTwo_sub_one_of_preceqTwo hD ht,
    not_preceqTwo_add_one_of_preceqTwo hD ht⟩

/-! ### Block Indicator `χ_D` and Transition Set `T_D(q)` -/

/-- Boolean block-value indicator `χ_D(t)`: `true` if `D ⪯₂ t`, and `false` otherwise. -/
def chiMask (D t : ℕ) : Bool :=
  decide (D ⪯₂ t)

/-- Definitional expansion of `BooleanFunction.ElemSymm.chiMask`. -/
theorem chiMask_def (D t : ℕ) : chiMask D t = decide (D ⪯₂ t) :=
  rfl

/-- Characterization of `chiMask D t = true`. -/
@[simp, grind =]
theorem chiMask_eq_true_iff {D t : ℕ} : chiMask D t = true ↔ D ⪯₂ t :=
  decide_eq_true_iff

/-- Characterization of `chiMask D t = false`. -/
theorem chiMask_eq_false_iff {D t : ℕ} : chiMask D t = false ↔ ¬ D ⪯₂ t :=
  decide_eq_false_iff_not

/-- For every odd `D`, the `0`-th block indicator `chiMask D 0` is `false`. -/
theorem chiMask_zero_of_odd {D : ℕ} (hD : Odd D) : chiMask D 0 = false := by
  rw [chiMask_eq_false_iff, preceqTwo_zero_right_iff]
  exact hD.pos.ne'

/-- Transition set `T_D(q)`: block indices `t` with `1 ≤ t ≤ q` at which `chiMask D t` differs
from `chiMask D (t - 1)`. -/
def transitionSet (D q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 q).filter (fun t ↦ chiMask D t ≠ chiMask D (t - 1))

/-- Definitional expansion of `BooleanFunction.ElemSymm.transitionSet`. -/
theorem transitionSet_def (D q : ℕ) :
    transitionSet D q = (Finset.Icc 1 q).filter (fun t ↦ chiMask D t ≠ chiMask D (t - 1)) :=
  rfl

/-- Membership characterization for `BooleanFunction.ElemSymm.transitionSet`. -/
@[simp, grind =]
theorem mem_transitionSet_iff {D q t : ℕ} :
    t ∈ transitionSet D q ↔ 1 ≤ t ∧ t ≤ q ∧ chiMask D t ≠ chiMask D (t - 1) := by
  simp [transitionSet_def, and_assoc]

/-- Disjunctive transition equivalence: when `D` is odd, `t ∈ transitionSet D q` if and only if
`1 ≤ t ≤ q` and either `D ⪯₂ t` or `D ⪯₂ (t - 1)`. -/
theorem mem_transitionSet_iff_or {D q t : ℕ} (hD : Odd D) :
    t ∈ transitionSet D q ↔ 1 ≤ t ∧ t ≤ q ∧ (D ⪯₂ t ∨ D ⪯₂ (t - 1)) := by
  rw [mem_transitionSet_iff]
  refine and_congr_right fun ht1 ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hne
    by_cases hct : chiMask D t = true
    · exact Or.inl (chiMask_eq_true_iff.mp hct)
    · have hcf : chiMask D t = false := Bool.eq_false_iff.mpr hct
      rw [hcf] at hne
      have hct1 : chiMask D (t - 1) = true := by
        cases h : chiMask D (t - 1)
        · exact absurd h hne.symm
        · rfl
      exact Or.inr (chiMask_eq_true_iff.mp hct1)
  · rintro (ht | ht1')
    · have hnot : ¬ D ⪯₂ (t - 1) := not_preceqTwo_sub_one_of_preceqTwo hD ht
      rw [chiMask_eq_true_iff.mpr ht, chiMask_eq_false_iff.mpr hnot]
      decide
    · have hnot : ¬ D ⪯₂ t := by
        have hadd : ¬ D ⪯₂ ((t - 1) + 1) := not_preceqTwo_add_one_of_preceqTwo hD ht1'
        rwa [Nat.sub_add_cancel ht1] at hadd
      rw [chiMask_eq_false_iff.mpr hnot, chiMask_eq_true_iff.mpr ht1']
      decide

/-- When `D` is odd and `D ≤ q`, `D` itself belongs to `transitionSet D q`. -/
theorem mem_transitionSet_self {D q : ℕ} (hD : Odd D) (hDq : D ≤ q) :
    D ∈ transitionSet D q :=
  (mem_transitionSet_iff_or hD).mpr ⟨hD.pos, hDq, Or.inl (preceqTwo_refl D)⟩

/-- Lower bound for transition indices: when `D` is odd, every `t ∈ transitionSet D q` satisfies
`D ≤ t`. -/
theorem lt_of_mem_transitionSet {D q t : ℕ} (hD : Odd D) (ht : t ∈ transitionSet D q) :
    D ≤ t := by
  obtain ⟨_, _, h | h⟩ := (mem_transitionSet_iff_or hD).mp ht
  · exact preceqTwo_le h
  · exact (preceqTwo_le h).trans (Nat.sub_le t 1)

/-- When `D` is odd and `D ≤ q`, `transitionSet D q` is nonempty. -/
theorem transitionSet_nonempty_of_le {D q : ℕ} (hD : Odd D) (hDq : D ≤ q) :
    (transitionSet D q).Nonempty :=
  ⟨D, mem_transitionSet_self hD hDq⟩

/-- When `D` is odd and `q < D`, `transitionSet D q` is empty. -/
theorem transitionSet_eq_empty_of_lt {D q : ℕ} (hD : Odd D) (hq : q < D) :
    transitionSet D q = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  have hDt : D ≤ t := lt_of_mem_transitionSet hD ht
  have htq : t ≤ q := (mem_transitionSet_iff.mp ht).2.1
  omega

/-! ### Concrete Positive and Negative Check Witnesses -/

/-- Concrete binary-containment witnesses: `3 ⪯₂ 7` and `¬ (3 ⪯₂ 4)`. -/
theorem preceqTwo_three_seven_witness : 3 ⪯₂ 7 ∧ ¬ (3 ⪯₂ 4) := by
  decide

/-- Concrete dyadic-decomposition witness for `d = 6 = 2 ^ 1 * 3` and `d = 12 = 2 ^ 2 * 3`. -/
theorem dyadicPow_oddPart_witness :
    (dyadicPow 6 = 2 ∧ oddPart 6 = 3) ∧ (dyadicPow 12 = 4 ∧ oddPart 12 = 3) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact dyadicPow_eq_of_eq_mul_odd (c := 1) (D := 3) (by decide) (by decide)
  · exact oddPart_eq_of_eq_mul_odd (c := 1) (D := 3) (by decide) (by decide)
  · exact dyadicPow_eq_of_eq_mul_odd (c := 2) (D := 3) (by decide) (by decide)
  · exact oddPart_eq_of_eq_mul_odd (c := 2) (D := 3) (by decide) (by decide)

/-- Concrete block-lemma parity witness at `d = 6 = 2 * 3` (`h = 2, D = 3`): block `t = 3` is odd
while block `t = 4` is even. -/
theorem odd_choose_six_witness :
    Odd ((2 * 3 + 1).choose 6) ∧ ¬ Odd ((2 * 4 + 0).choose 6) := by
  have h1 := (odd_choose_mul_add_iff (d := 6) (c := 1) (D := 3) (h := 2) (t := 3) (v := 1)
    rfl rfl (by decide)).mpr (by decide)
  have h2 := mt (odd_choose_mul_add_iff (d := 6) (c := 1) (D := 3) (h := 2) (t := 4) (v := 0)
    rfl rfl (by decide)).mp (by decide)
  exact ⟨h1, h2⟩

/-- Concrete transition-set witnesses for `D = 3` and `q = 6`: `3, 4 ∈ transitionSet 3 6`,
`2, 5 ∉ transitionSet 3 6`, and `transitionSet 3 6 = {3, 4}`. -/
theorem transitionSet_three_six_witness :
    3 ∈ transitionSet 3 6 ∧
      4 ∈ transitionSet 3 6 ∧
      2 ∉ transitionSet 3 6 ∧
      5 ∉ transitionSet 3 6 ∧
      transitionSet 3 6 = {3, 4} := by
  decide

end BooleanFunction.ElemSymm
