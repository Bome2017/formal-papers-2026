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

public import Papers.arxiv_2609_23781.Prelims

/-!
# General Symmetric Inequality, Trichotomy, and Certificate Complexity (`arXiv:2609.23781`)

This module formalizes two foundational components of Yuan Li and Jing Zhang, *Sensitivity and
Block Sensitivity of Elementary Symmetric Boolean Functions of Arbitrary Degree*
(`arXiv:2609.23781`, `Sensitivity-Li-Zhang-Sept20_2026.tex`):

1. **General symmetric-function inequality and three-pattern trichotomy (Subsection 6.1)**: every
   non-constant symmetric function $f : (\iota \to \mathrm{Bool}) \to \alpha$ satisfies
   $\mathrm{bs}(f) \le \max\{s(f), C(f) - 1\}$. Consequently $\mathrm{bs}(f) = C(f)$ forces
   $s(f) = \mathrm{bs}(f) = C(f)$, ruling out the pattern $s(f) < \mathrm{bs}(f) = C(f)$ and
   leaving exactly three mutually exclusive patterns: $s = \bs = C$, $s = \bs < C$, and
   $s < \bs < C$.
2. **Maximal constant intervals and certificate complexity of $\sigma_{n,d}$**: an exhaustive
   classification of the maximal constant intervals of `BooleanFunction.ElemSymm.elemSymmSeq` on
   $[0, n]$ into initial $0$-runs, complete $1$-runs, final $1$-runs, final $0$-runs, and internal
   $0$-runs, together with proofs under standard Lean axioms of the exact certificate complexity
   formulas for $\sigma_{n,d}$ across odd and even degrees (cited in Subsection 6.2).

## Main declarations

- `BooleanFunction.blockSensitivity_le_max_booleanSensitivity_certificateComplexity_sub_one`:
  general inequality $\mathrm{bs}(f) \le \max\{s(f), C(f) - 1\}$ for non-constant symmetric
  functions.
- `BooleanFunction.booleanSensitivity_eq_certificateComplexity_of_blockSensitivity_eq`,
  `BooleanFunction.not_booleanSensitivity_lt_and_blockSensitivity_eq_certificateComplexity`:
  upper-end collapse $\mathrm{bs}(f) = C(f) \implies s(f) = \mathrm{bs}(f) = C(f)$ and
  impossibility of $s(f) < \mathrm{bs}(f) = C(f)$.
- `BooleanFunction.three_patterns_of_isSymmetric`,
  `BooleanFunction.three_patterns_mutually_exclusive`: exhaustive and mutually exclusive
  three-pattern trichotomy for non-constant symmetric functions.
- `BooleanFunction.ElemSymm.isMaxConstInterval_elemSymmSeq_initial`,
  `BooleanFunction.ElemSymm.isMaxConstInterval_elemSymmSeq_complete_one`,
  `BooleanFunction.ElemSymm.isMaxConstInterval_elemSymmSeq_final_one`,
  `BooleanFunction.ElemSymm.isMaxConstInterval_elemSymmSeq_final_zero`,
  `BooleanFunction.ElemSymm.isMaxConstInterval_elemSymmSeq_internal_zero`,
  `BooleanFunction.ElemSymm.isMaxConstInterval_elemSymmSeq_iff`: complete classification of the
  maximal constant intervals of `elemSymmSeq d` on $[0, n]$.
- `BooleanFunction.ElemSymm.certificateComplexity_elemSymmBool_odd`,
  `BooleanFunction.ElemSymm.minConstIntervalLen_elemSymmSeq_even_of_decomp`,
  `BooleanFunction.ElemSymm.minConstIntervalLen_elemSymmSeq_even`,
  `BooleanFunction.ElemSymm.certificateComplexity_elemSymmBool_even_of_decomp`,
  `BooleanFunction.ElemSymm.certificateComplexity_elemSymmBool_even_of_decomp_eq_sub`,
  `BooleanFunction.ElemSymm.certificateComplexity_elemSymmBool_even`: exact minimum constant
  interval length and certificate complexity formulas for $\sigma_{n,d}$.
- `BooleanFunction.ElemSymm.symmetric_bs_c_fin4_witness`,
  `BooleanFunction.ElemSymm.certificateComplexity_elemSymmBool_fin6_witness`,
  `BooleanFunction.ElemSymm.symmetric_bs_c_strict_fin12_witness`: concrete `Fin 4`, `Fin 6`,
  `Fin 10`, and `Fin 12` non-vacuity and strict-hierarchy check witnesses.

## Source correspondence

- Subsection 6.1, Theorem `\label{thm:symmetric-bs-c}`:
  `BooleanFunction.blockSensitivity_le_max_booleanSensitivity_certificateComplexity_sub_one`,
  `BooleanFunction.booleanSensitivity_eq_certificateComplexity_of_blockSensitivity_eq`,
  `BooleanFunction.not_booleanSensitivity_lt_and_blockSensitivity_eq_certificateComplexity`.
- Subsection 6.1, Corollary `\label{cor:three-patterns-symmetric}`:
  `BooleanFunction.three_patterns_of_isSymmetric`,
  `BooleanFunction.three_patterns_mutually_exclusive`.
- Subsection 6.2, certificate complexity formulas of `[ZhangLi2026]` (Theorem 3.1 and Corollary
  3.2) cited in Corollary `\label{cor:bs-certificate}` and Corollary
  `\label{cor:full-separation-family}`:
  `BooleanFunction.ElemSymm.isMaxConstInterval_elemSymmSeq_initial`,
  `BooleanFunction.ElemSymm.isMaxConstInterval_elemSymmSeq_complete_one`,
  `BooleanFunction.ElemSymm.isMaxConstInterval_elemSymmSeq_final_one`,
  `BooleanFunction.ElemSymm.isMaxConstInterval_elemSymmSeq_final_zero`,
  `BooleanFunction.ElemSymm.isMaxConstInterval_elemSymmSeq_internal_zero`,
  `BooleanFunction.ElemSymm.isMaxConstInterval_elemSymmSeq_iff`,
  `BooleanFunction.ElemSymm.certificateComplexity_elemSymmBool_odd`,
  `BooleanFunction.ElemSymm.minConstIntervalLen_elemSymmSeq_even_of_decomp`,
  `BooleanFunction.ElemSymm.minConstIntervalLen_elemSymmSeq_even`,
  `BooleanFunction.ElemSymm.certificateComplexity_elemSymmBool_even_of_decomp`,
  `BooleanFunction.ElemSymm.certificateComplexity_elemSymmBool_even_of_decomp_eq_sub`,
  `BooleanFunction.ElemSymm.certificateComplexity_elemSymmBool_even`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib.BooleanFunction

namespace BooleanFunction

/-! ### General Symmetric Inequality and Three-Pattern Trichotomy -/

section SymmetricInequality

private lemma runBsContrib_zero_left {n b : ℕ} (hbn : b < n) :
    runBsContrib n 0 b = n - b := by
  simp only [runBsContrib_def, Nat.sub_zero, Nat.zero_add]
  rw [Nat.div_eq_of_lt (Nat.lt_succ_self b), add_zero]
  have hsplit : n = (n - b - 1) + (b + 1) := by omega
  have hdiv : n / (b + 1) ≤ n - b := by
    conv_lhs => arg 1; rw [hsplit]
    rw [Nat.add_div_right _ (by omega : 0 < b + 1)]
    have hle : (n - b - 1) / (b + 1) ≤ n - b - 1 := Nat.div_le_self _ _
    omega
  exact max_eq_right hdiv

private lemma runBsContrib_right_card {n a : ℕ} (ha : 0 < a) (han : a ≤ n) :
    runBsContrib n a n = a := by
  rw [runBsContrib_def, Nat.sub_self, Nat.zero_add,
    Nat.div_eq_of_lt (Nat.lt_succ_self (n - a)), add_zero]
  have hsplit : n = (a - 1) + (n - a + 1) := by omega
  have hdiv : n / (n - a + 1) ≤ a := by
    conv_lhs => arg 1; rw [hsplit]
    rw [Nat.add_div_right _ (by omega : 0 < n - a + 1)]
    have hle : (a - 1) / (n - a + 1) ≤ a - 1 := Nat.div_le_self _ _
    omega
  exact max_eq_left hdiv

private lemma runBsContrib_interior_le {n a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hbn : b ≤ n - 2) :
    runBsContrib n a b ≤ n - (b - a + 1) := by
  rw [runBsContrib_def]
  refine max_le ?_ ?_
  · have hsplit : n - a = (n - b - 1) + (b - a + 1) := by omega
    rw [hsplit, Nat.add_div_right _ (by omega : 0 < b - a + 1)]
    have hdiv : (n - b - 1) / (b - a + 1) ≤ (n - b - 1) - 1 :=
      Nat.le_sub_one_of_lt (Nat.div_lt_self (by omega) (by omega))
    omega
  · have hsplit : b = (a - 1) + (b - a + 1) := by omega
    conv_lhs => arg 2; arg 1; rw [hsplit]
    rw [Nat.add_div_right _ (by omega : 0 < b - a + 1)]
    have hdiv : (a - 1) / (b - a + 1) ≤ (a - 1) - 1 :=
      Nat.le_sub_one_of_lt (Nat.div_lt_self (by omega) (by omega))
    omega

private lemma weight_le_booleanSensitivity_of_ne_pred {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α} (hf : IsWeightSeq f v)
    {w : ℕ} (hw : w ≤ Fintype.card ι) (hw0 : 0 < w) (hne : v (w - 1) ≠ v w) :
    w ≤ booleanSensitivity f := by
  obtain ⟨x, hx⟩ := exists_card_boolSupport_eq (ι := ι) hw
  have hs := pointwiseSensitivity_of_isWeightSeq hf x
  rw [hx, ite_eq_left ⟨hw0, hne.symm⟩] at hs
  exact (Nat.le_add_right w _).trans (hs ▸ pointwiseSensitivity_le_booleanSensitivity f x)

private lemma sub_weight_le_booleanSensitivity_of_ne_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α} (hf : IsWeightSeq f v)
    {w : ℕ} (hwn : w < Fintype.card ι) (hne : v (w + 1) ≠ v w) :
    Fintype.card ι - w ≤ booleanSensitivity f := by
  obtain ⟨x, hx⟩ := exists_card_boolSupport_eq (ι := ι) hwn.le
  have hs := pointwiseSensitivity_of_isWeightSeq hf x
  rw [hx] at hs
  have h2 : (if w < Fintype.card ι ∧ v w ≠ v (w + 1) then Fintype.card ι - w else 0) =
      Fintype.card ι - w := ite_eq_left ⟨hwn, hne.symm⟩
  rw [h2] at hs
  exact (Nat.le_add_left (Fintype.card ι - w) _).trans
    (hs ▸ pointwiseSensitivity_le_booleanSensitivity f x)

private lemma card_le_booleanSensitivity_of_ne_both {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] {f : (ι → Bool) → α} {v : ℕ → α} (hf : IsWeightSeq f v)
    {w : ℕ} (hw0 : 0 < w) (hwn : w < Fintype.card ι) (hne1 : v (w - 1) ≠ v w)
    (hne2 : v (w + 1) ≠ v w) :
    Fintype.card ι ≤ booleanSensitivity f := by
  obtain ⟨x, hx⟩ := exists_card_boolSupport_eq (ι := ι) hwn.le
  have hs := pointwiseSensitivity_of_isWeightSeq hf x
  rw [hx, ite_eq_left ⟨hw0, hne1.symm⟩, ite_eq_left ⟨hwn, hne2.symm⟩] at hs
  have hsum : w + (Fintype.card ι - w) = Fintype.card ι := by omega
  rw [hsum] at hs
  exact hs ▸ pointwiseSensitivity_le_booleanSensitivity f x

/-- **General Symmetric-Function Inequality**: every non-constant symmetric function
$f : (\iota \to \mathrm{Bool}) \to \alpha$ satisfies
$\mathrm{bs}(f) \le \max\{s(f), C(f) - 1\}$. -/
theorem blockSensitivity_le_max_booleanSensitivity_certificateComplexity_sub_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]
    {f : (ι → Bool) → α} (hsym : IsSymmetric f) (hne : ∃ x y : ι → Bool, f x ≠ f y) :
    blockSensitivity f ≤ max (booleanSensitivity f) (certificateComplexity f - 1) := by
  obtain ⟨v, hv⟩ := exists_isWeightSeq_of_isSymmetric hsym
  obtain ⟨a, b, hab, hrun⟩ := exists_isMaxConstInterval_runBsContrib_eq_blockSensitivity hv
  have hcert : certificateComplexity f =
      Fintype.card ι - minConstIntervalLen v (Fintype.card ι) + 1 :=
    certificateComplexity_of_isWeightSeq_of_ne hv hne
  have hmin : minConstIntervalLen v (Fintype.card ι) ≤ b - a + 1 :=
    minConstIntervalLen_le_of_isMaxConstInterval hab
  have hsub_cert : Fintype.card ι - (b - a + 1) ≤ certificateComplexity f - 1 := by
    rw [hcert, Nat.add_sub_cancel]
    exact Nat.sub_le_sub_left hmin _
  have hnot_full : ¬ (a = 0 ∧ b = Fintype.card ι) := by
    rintro ⟨rfl, rfl⟩
    obtain ⟨x, y, hxy⟩ := hne
    apply hxy
    rw [hv x, hv y]
    exact hab.eq_of_mem (Nat.zero_le _) (Finset.card_le_univ _)
      (Nat.zero_le _) (Finset.card_le_univ _)
  have ha_le : a ≤ b := hab.1
  have hb_le : b ≤ Fintype.card ι := hab.2.1
  by_cases ha0 : a = 0
  · subst ha0
    have hbn : b < Fintype.card ι := lt_of_le_of_ne hb_le fun h ↦ hnot_full ⟨rfl, h⟩
    have hbs : blockSensitivity f ≤ booleanSensitivity f := by
      rw [← hrun, runBsContrib_zero_left hbn]
      exact sub_weight_le_booleanSensitivity_of_ne_succ hv hbn (hab.2.2.2.2 hbn)
    exact hbs.trans (le_max_left _ _)
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
    by_cases hbn_eq : b = Fintype.card ι
    · have han_le : a ≤ Fintype.card ι := ha_le.trans hb_le
      subst hbn_eq
      have hbs : blockSensitivity f ≤ booleanSensitivity f := by
        rw [← hrun, runBsContrib_right_card ha_pos han_le]
        exact weight_le_booleanSensitivity_of_ne_pred hv han_le ha_pos (hab.2.2.2.1 ha_pos)
      exact hbs.trans (le_max_left _ _)
    · have hbn : b < Fintype.card ι := lt_of_le_of_ne hb_le hbn_eq
      by_cases hab_eq : a = b
      · subst hab_eq
        have hbs : blockSensitivity f ≤ booleanSensitivity f := by
          refine (blockSensitivity_le_card f).trans ?_
          exact card_le_booleanSensitivity_of_ne_both hv ha_pos hbn
            (hab.2.2.2.1 ha_pos) (hab.2.2.2.2 hbn)
        exact hbs.trans (le_max_left _ _)
      · have hab_lt : a < b := lt_of_le_of_ne ha_le hab_eq
        by_cases ha1 : a = 1
        · subst ha1
          have hbs : blockSensitivity f ≤ booleanSensitivity f := by
            refine (blockSensitivity_le_card f).trans ?_
            have h0 : Fintype.card ι - 0 = Fintype.card ι := Nat.sub_zero _
            rw [← h0]
            exact sub_weight_le_booleanSensitivity_of_ne_succ hv (by omega)
              (hab.2.2.2.1 ha_pos).symm
          exact hbs.trans (le_max_left _ _)
        · by_cases hbn1 : b = Fintype.card ι - 1
          · subst hbn1
            have hbs : blockSensitivity f ≤ booleanSensitivity f := by
              refine (blockSensitivity_le_card f).trans ?_
              have hne_top : v (Fintype.card ι - 1) ≠ v (Fintype.card ι) := by
                have hlt : Fintype.card ι - 1 < Fintype.card ι := hbn
                have h := hab.2.2.2.2 hlt
                rw [Nat.sub_add_cancel (by omega)] at h
                exact h.symm
              exact weight_le_booleanSensitivity_of_ne_pred hv le_rfl (by omega) hne_top
            exact hbs.trans (le_max_left _ _)
          · have hbs : blockSensitivity f ≤ certificateComplexity f - 1 := by
              rw [← hrun]
              exact (runBsContrib_interior_le (by omega) hab_lt (by omega)).trans hsub_cert
            exact hbs.trans (le_max_right _ _)

/-- For a non-constant symmetric function $f : (\iota \to \mathrm{Bool}) \to \alpha$, equality
$\mathrm{bs}(f) = C(f)$ forces $s(f) = \mathrm{bs}(f) = C(f)$. -/
theorem booleanSensitivity_eq_certificateComplexity_of_blockSensitivity_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]
    {f : (ι → Bool) → α} (hsym : IsSymmetric f) (hne : ∃ x y : ι → Bool, f x ≠ f y)
    (heq : blockSensitivity f = certificateComplexity f) :
    booleanSensitivity f = blockSensitivity f ∧ blockSensitivity f = certificateComplexity f := by
  have hcert_pos : 0 < certificateComplexity f := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    obtain ⟨x, y, hxy⟩ := hne
    exact hxy (certificateComplexity_eq_zero_iff.mp h0 x y)
  have hbound := blockSensitivity_le_max_booleanSensitivity_certificateComplexity_sub_one hsym hne
  rw [heq] at hbound
  have hle : certificateComplexity f ≤ booleanSensitivity f := by
    rcases le_max_iff.mp hbound with hs | hc
    · exact hs
    · omega
  have hsb := booleanSensitivity_le_blockSensitivity f
  have hbc := blockSensitivity_le_certificateComplexity f
  omega

/-- For a non-constant symmetric function $f : (\iota \to \mathrm{Bool}) \to \alpha$, the pattern
$s(f) < \mathrm{bs}(f) = C(f)$ cannot occur. -/
theorem not_booleanSensitivity_lt_and_blockSensitivity_eq_certificateComplexity
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]
    {f : (ι → Bool) → α} (hsym : IsSymmetric f) (hne : ∃ x y : ι → Bool, f x ≠ f y) :
    ¬ (booleanSensitivity f < blockSensitivity f ∧
      blockSensitivity f = certificateComplexity f) := by
  rintro ⟨hlt, heq⟩
  have h := (booleanSensitivity_eq_certificateComplexity_of_blockSensitivity_eq hsym hne heq).1
  omega

/-- **Three-Pattern Trichotomy for Symmetric Functions**: every non-constant symmetric function
$f : (\iota \to \mathrm{Bool}) \to \alpha$ satisfies one of the three patterns
$s(f) = \mathrm{bs}(f) = C(f)$, $s(f) = \mathrm{bs}(f) < C(f)$, or
$s(f) < \mathrm{bs}(f) < C(f)$. -/
theorem three_patterns_of_isSymmetric
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]
    {f : (ι → Bool) → α} (hsym : IsSymmetric f) (hne : ∃ x y : ι → Bool, f x ≠ f y) :
    (booleanSensitivity f = blockSensitivity f ∧
        blockSensitivity f = certificateComplexity f) ∨
      (booleanSensitivity f = blockSensitivity f ∧
        blockSensitivity f < certificateComplexity f) ∨
      (booleanSensitivity f < blockSensitivity f ∧
        blockSensitivity f < certificateComplexity f) := by
  have hsb := booleanSensitivity_le_blockSensitivity f
  have hbc := blockSensitivity_le_certificateComplexity f
  rcases eq_or_lt_of_le hbc with heq | hlt
  · exact Or.inl (booleanSensitivity_eq_certificateComplexity_of_blockSensitivity_eq hsym hne heq)
  · rcases eq_or_lt_of_le hsb with hs_eq | hs_lt
    · exact Or.inr (Or.inl ⟨hs_eq, hlt⟩)
    · exact Or.inr (Or.inr ⟨hs_lt, hlt⟩)

/-- Pairwise mutual exclusivity of the three equality/strictness patterns $s = \mathrm{bs} = C$,
$s = \mathrm{bs} < C$, and $s < \mathrm{bs} < C$. -/
theorem three_patterns_mutually_exclusive
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]
    (f : (ι → Bool) → α) :
    ¬ ((booleanSensitivity f = blockSensitivity f ∧
          blockSensitivity f = certificateComplexity f) ∧
        (booleanSensitivity f = blockSensitivity f ∧
          blockSensitivity f < certificateComplexity f)) ∧
    ¬ ((booleanSensitivity f = blockSensitivity f ∧
          blockSensitivity f = certificateComplexity f) ∧
        (booleanSensitivity f < blockSensitivity f ∧
          blockSensitivity f < certificateComplexity f)) ∧
    ¬ ((booleanSensitivity f = blockSensitivity f ∧
          blockSensitivity f < certificateComplexity f) ∧
        (booleanSensitivity f < blockSensitivity f ∧
          blockSensitivity f < certificateComplexity f)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> omega

end SymmetricInequality

end BooleanFunction

namespace BooleanFunction.ElemSymm

/-! ### Maximal Constant Intervals of `elemSymmSeq d` on `[0, n]` -/

section ElemSymmIntervals

/-- For $1 \le d \le n$, `[0, d - 1]` is the initial maximal constant $0$-interval of
`elemSymmSeq d` on $[0, n]$. -/
theorem isMaxConstInterval_elemSymmSeq_initial {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    IsMaxConstInterval (elemSymmSeq d) n 0 (d - 1) := by
  refine isMaxConstInterval_iff.mpr ⟨Nat.zero_le _, by omega, fun j _ hj ↦ ?_,
    fun h0 ↦ absurd h0 (Nat.lt_irrefl 0), fun hlt ↦ ?_⟩
  · rw [elemSymmSeq_eq_false_of_lt (by omega), elemSymmSeq_eq_false_of_lt hd]
  · rw [Nat.sub_add_cancel hd, elemSymmSeq_self, elemSymmSeq_eq_false_of_lt (by omega)]
    decide

/-- For $d = h D$ ($h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$), every $r < q$ with
$D \preceq_2 r$ produces a complete maximal constant $1$-interval `[h * r, h * (r + 1) - 1]` of
length $h$. -/
theorem isMaxConstInterval_elemSymmSeq_complete_one {n d c D h q u r : ℕ}
    (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u) (hu : u < h)
    (hr : r < q) (hDr : D ⪯₂ r) :
    IsMaxConstInterval (elemSymmSeq d) n (h * r) (h * (r + 1) - 1) := by
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hr1 : 1 ≤ r := (odd_of_preceqTwo hD hDr).pos
  have hmul_le : h * (r + 1) ≤ h * q := Nat.mul_le_mul_left h hr
  have hle_b : h * r ≤ h * (r + 1) - 1 := by
    have h1 : h * r + 1 ≤ h * r + h := Nat.add_le_add_left hpos (h * r)
    rw [Nat.mul_add, mul_one]
    omega
  refine isMaxConstInterval_iff.mpr ⟨hle_b, by omega,
    fun j hj_lo hj_hi ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hsplit_j : j = h * r + (j - h * r) := by omega
    have hv_j : j - h * r < h := by rw [Nat.mul_add, mul_one] at hj_hi; omega
    have hsplit_a : h * r = h * r + 0 := (Nat.add_zero _).symm
    rw [hsplit_j, elemSymmSeq_mul_add_of_eq hd hh hv_j]
    conv_rhs => rw [hsplit_a, elemSymmSeq_mul_add_of_eq hd hh hpos]
  · have hsplit_prev : h * r - 1 = h * (r - 1) + (h - 1) := by
      calc
        h * r - 1 = h * ((r - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hr1]
        _ = h * (r - 1) + h - 1 := by rw [Nat.mul_add, mul_one]
        _ = h * (r - 1) + (h - 1) := by omega
    have hsplit_a : h * r = h * r + 0 := (Nat.add_zero _).symm
    rw [hsplit_prev, elemSymmSeq_mul_add_of_eq hd hh (Nat.sub_lt hpos Nat.zero_lt_one)]
    conv_rhs => rw [hsplit_a, elemSymmSeq_mul_add_of_eq hd hh hpos]
    rw [chiMask_eq_false_iff.mpr (not_preceqTwo_sub_one_of_preceqTwo hD hDr),
      chiMask_eq_true_iff.mpr hDr]
    decide
  · have hsucc_eq : h * (r + 1) - 1 + 1 = h * (r + 1) + 0 := by
      have h1 : 1 ≤ h * (r + 1) := Nat.mul_pos hpos (Nat.succ_pos r)
      omega
    have hsplit_b : h * (r + 1) - 1 = h * r + (h - 1) := by rw [Nat.mul_add, mul_one]; omega
    rw [hsucc_eq, elemSymmSeq_mul_add_of_eq hd hh hpos,
      hsplit_b, elemSymmSeq_mul_add_of_eq hd hh (Nat.sub_lt hpos Nat.zero_lt_one)]
    rw [chiMask_eq_false_iff.mpr (not_preceqTwo_add_one_of_preceqTwo hD hDr),
      chiMask_eq_true_iff.mpr hDr]
    decide

/-- For $d = h D$ ($h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$), if $D \preceq_2 q$, then
`[h * q, n]` is the final maximal constant $1$-interval of `elemSymmSeq d` on $[0, n]$, of
length $u + 1$. -/
theorem isMaxConstInterval_elemSymmSeq_final_one {n d c D h q u : ℕ}
    (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u) (hu : u < h)
    (hDq : D ⪯₂ q) :
    IsMaxConstInterval (elemSymmSeq d) n (h * q) n := by
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hq1 : 1 ≤ q := (odd_of_preceqTwo hD hDq).pos
  refine isMaxConstInterval_iff.mpr ⟨by omega, le_rfl, fun j hj_lo hj_hi ↦ ?_,
    fun _ ↦ ?_, fun hlt ↦ absurd hlt (Nat.lt_irrefl n)⟩
  · have hsplit_j : j = h * q + (j - h * q) := by omega
    have hsplit_a : h * q = h * q + 0 := (Nat.add_zero _).symm
    rw [hsplit_j, elemSymmSeq_mul_add_of_eq hd hh (by omega)]
    conv_rhs => rw [hsplit_a, elemSymmSeq_mul_add_of_eq hd hh hpos]
  · have hsplit_prev : h * q - 1 = h * (q - 1) + (h - 1) := by
      calc
        h * q - 1 = h * ((q - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hq1]
        _ = h * (q - 1) + h - 1 := by rw [Nat.mul_add, mul_one]
        _ = h * (q - 1) + (h - 1) := by omega
    have hsplit_a : h * q = h * q + 0 := (Nat.add_zero _).symm
    rw [hsplit_prev, elemSymmSeq_mul_add_of_eq hd hh (Nat.sub_lt hpos Nat.zero_lt_one)]
    conv_rhs => rw [hsplit_a, elemSymmSeq_mul_add_of_eq hd hh hpos]
    rw [chiMask_eq_false_iff.mpr (not_preceqTwo_sub_one_of_preceqTwo hD hDq),
      chiMask_eq_true_iff.mpr hDq]
    decide

/-- For $d = h D$ ($h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$), if $D \not\preceq_2 q$ and $r$
is the last block index $\le q$ with $D \preceq_2 r$, then `[h * (r + 1), n]` is the final maximal
constant $0$-interval of `elemSymmSeq d` on $[0, n]$. -/
theorem isMaxConstInterval_elemSymmSeq_final_zero {n d c D h q u r : ℕ}
    (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u) (hu : u < h)
    (hDq : ¬ D ⪯₂ q) (hrq : r ≤ q) (hDr : D ⪯₂ r)
    (hmax : ∀ t, r < t → t ≤ q → ¬ D ⪯₂ t) :
    IsMaxConstInterval (elemSymmSeq d) n (h * (r + 1)) n := by
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hr_lt : r < q := lt_of_le_of_ne hrq fun heq ↦ hDq (heq ▸ hDr)
  have han : h * (r + 1) ≤ n := by
    have hmul : h * (r + 1) ≤ h * q := Nat.mul_le_mul_left h hr_lt
    omega
  refine isMaxConstInterval_iff.mpr ⟨han, le_rfl, fun j hj_lo hj_hi ↦ ?_,
    fun _ ↦ ?_, fun hlt ↦ absurd hlt (Nat.lt_irrefl n)⟩
  · have hsplit_j : j = h * (j / h) + j % h := (Nat.div_add_mod j h).symm
    have hj_div_lo : r + 1 ≤ j / h := by
      have hdiv := Nat.div_le_div_right (c := h) hj_lo
      rwa [Nat.mul_div_right (r + 1) hpos] at hdiv
    have hj_div_hi : j / h ≤ q := by
      have hdiv := Nat.div_le_div_right (c := h) hj_hi
      rwa [hn, Nat.mul_add_div hpos, Nat.div_eq_of_lt hu, add_zero] at hdiv
    have hj_not : ¬ D ⪯₂ (j / h) := hmax (j / h) (by omega) hj_div_hi
    have ha_not : ¬ D ⪯₂ (r + 1) := hmax (r + 1) (Nat.lt_succ_self r) hr_lt
    have hsplit_a : h * (r + 1) = h * (r + 1) + 0 := (Nat.add_zero _).symm
    conv_lhs => rw [hsplit_j, elemSymmSeq_mul_add_of_eq hd hh (Nat.mod_lt j hpos)]
    conv_rhs => rw [hsplit_a, elemSymmSeq_mul_add_of_eq hd hh hpos]
    rw [chiMask_eq_false_iff.mpr hj_not, chiMask_eq_false_iff.mpr ha_not]
  · have hsplit_prev : h * (r + 1) - 1 = h * r + (h - 1) := by rw [Nat.mul_add, mul_one]; omega
    have hsplit_a : h * (r + 1) = h * (r + 1) + 0 := (Nat.add_zero _).symm
    rw [hsplit_prev, elemSymmSeq_mul_add_of_eq hd hh (Nat.sub_lt hpos Nat.zero_lt_one)]
    conv_rhs => rw [hsplit_a, elemSymmSeq_mul_add_of_eq hd hh hpos]
    rw [chiMask_eq_true_iff.mpr hDr,
      chiMask_eq_false_iff.mpr (not_preceqTwo_add_one_of_preceqTwo hD hDr)]
    decide

/-- For $d = h D$ ($h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$), consecutive $1$-block indices
$r < s \le q$ with $D \preceq_2 r$, $D \preceq_2 s$, and no $1$-block strictly between them produce
an internal maximal constant $0$-interval `[h * (r + 1), h * s - 1]`. -/
theorem isMaxConstInterval_elemSymmSeq_internal_zero {n d c D h q u r s : ℕ}
    (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u) (hu : u < h)
    (hrs : r < s) (hsq : s ≤ q) (hDr : D ⪯₂ r) (hDs : D ⪯₂ s)
    (hgap : ∀ t, r < t → t < s → ¬ D ⪯₂ t) :
    IsMaxConstInterval (elemSymmSeq d) n (h * (r + 1)) (h * s - 1) := by
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hrs2 : r + 1 < s := lt_of_le_of_ne hrs fun heq ↦
    not_preceqTwo_add_one_of_preceqTwo hD hDr (heq ▸ hDs)
  have hab_le : h * (r + 1) ≤ h * s - 1 := by
    have hmul : h * (r + 1) + h ≤ h * s := by
      calc
        h * (r + 1) + h = h * (r + 2) := by rw [Nat.mul_add, mul_one]; ring
        _ ≤ h * s := Nat.mul_le_mul_left h hrs2
    omega
  have hbn : h * s - 1 ≤ n := by
    have hmul : h * s ≤ h * q := Nat.mul_le_mul_left h hsq
    omega
  refine isMaxConstInterval_iff.mpr ⟨hab_le, hbn, fun j hj_lo hj_hi ↦ ?_,
    fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hsplit_j : j = h * (j / h) + j % h := (Nat.div_add_mod j h).symm
    have hj_div_lo : r + 1 ≤ j / h := by
      have hdiv := Nat.div_le_div_right (c := h) hj_lo
      rwa [Nat.mul_div_right (r + 1) hpos] at hdiv
    have hj_div_hi : j / h < s := by
      have h1 : 1 ≤ h * s := Nat.mul_pos hpos (Nat.zero_lt_of_lt hrs)
      have hlt_mul : h * (j / h) < h * s := lt_of_le_of_lt (Nat.mul_div_le j h) (by omega)
      exact Nat.lt_of_mul_lt_mul_left hlt_mul
    have hj_not : ¬ D ⪯₂ (j / h) := hgap (j / h) (by omega) hj_div_hi
    have ha_not : ¬ D ⪯₂ (r + 1) := hgap (r + 1) (Nat.lt_succ_self r) hrs2
    have hsplit_a : h * (r + 1) = h * (r + 1) + 0 := (Nat.add_zero _).symm
    conv_lhs => rw [hsplit_j, elemSymmSeq_mul_add_of_eq hd hh (Nat.mod_lt j hpos)]
    conv_rhs => rw [hsplit_a, elemSymmSeq_mul_add_of_eq hd hh hpos]
    rw [chiMask_eq_false_iff.mpr hj_not, chiMask_eq_false_iff.mpr ha_not]
  · have hsplit_prev : h * (r + 1) - 1 = h * r + (h - 1) := by rw [Nat.mul_add, mul_one]; omega
    have hsplit_a : h * (r + 1) = h * (r + 1) + 0 := (Nat.add_zero _).symm
    rw [hsplit_prev, elemSymmSeq_mul_add_of_eq hd hh (Nat.sub_lt hpos Nat.zero_lt_one)]
    conv_rhs => rw [hsplit_a, elemSymmSeq_mul_add_of_eq hd hh hpos]
    rw [chiMask_eq_true_iff.mpr hDr,
      chiMask_eq_false_iff.mpr (not_preceqTwo_add_one_of_preceqTwo hD hDr)]
    decide
  · have hs1 : 1 ≤ s := Nat.zero_lt_of_lt hrs
    have hsucc_eq : h * s - 1 + 1 = h * s + 0 := by
      have h1 : 1 ≤ h * s := Nat.mul_pos hpos hs1
      omega
    have hsplit_b : h * s - 1 = h * (s - 1) + (h - 1) := by
      calc
        h * s - 1 = h * ((s - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hs1]
        _ = h * (s - 1) + h - 1 := by rw [Nat.mul_add, mul_one]
        _ = h * (s - 1) + (h - 1) := by omega
    rw [hsucc_eq, elemSymmSeq_mul_add_of_eq hd hh hpos,
      hsplit_b, elemSymmSeq_mul_add_of_eq hd hh (Nat.sub_lt hpos Nat.zero_lt_one)]
    rw [chiMask_eq_true_iff.mpr hDs,
      chiMask_eq_false_iff.mpr (not_preceqTwo_sub_one_of_preceqTwo hD hDs)]
    decide

/-- **Exhaustive Classification of Maximal Constant Intervals of $\sigma_{n,d}$**: for $1 \le d \le
n$ with $d = h D$ ($h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$), `[a, b]` is a maximal constant
interval of `elemSymmSeq d` on $[0, n]$ if and only if it is the initial $0$-run, a complete
$1$-run, the final $1$-run, the final $0$-run, or an internal $0$-run. -/
theorem isMaxConstInterval_elemSymmSeq_iff {n d c D h q u a b : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D)
    (hn : n = h * q + u) (hu : u < h) :
    IsMaxConstInterval (elemSymmSeq d) n a b ↔
      (a = 0 ∧ b = d - 1) ∨
      (∃ r : ℕ, r < q ∧ D ⪯₂ r ∧ a = h * r ∧ b = h * (r + 1) - 1) ∨
      (D ⪯₂ q ∧ a = h * q ∧ b = n) ∨
      (∃ r : ℕ, ¬ D ⪯₂ q ∧ r ≤ q ∧ D ⪯₂ r ∧ (∀ t, r < t → t ≤ q → ¬ D ⪯₂ t) ∧
        a = h * (r + 1) ∧ b = n) ∨
      (∃ r s : ℕ, r < s ∧ s ≤ q ∧ D ⪯₂ r ∧ D ⪯₂ s ∧ (∀ t, r < t → t < s → ¬ D ⪯₂ t) ∧
        a = h * (r + 1) ∧ b = h * s - 1) := by
  refine ⟨fun hab ↦ ?_, ?_⟩
  · have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
    have ha_le_n : a ≤ n := hab.1.trans hab.2.1
    have hsplit_a : a = h * (a / h) + a % h := (Nat.div_add_mod a h).symm
    have hval_a : elemSymmSeq d a = chiMask D (a / h) := by
      conv_lhs => rw [hsplit_a, elemSymmSeq_mul_add_of_eq hd hh (Nat.mod_lt a hpos)]
    have ha_div_le : a / h ≤ q := by
      have hdiv := Nat.div_le_div_right (c := h) ha_le_n
      rwa [hn, Nat.mul_add_div hpos, Nat.div_eq_of_lt hu, add_zero] at hdiv
    cases hca : elemSymmSeq d a
    · by_cases had : a < d
      · have h0 := isMaxConstInterval_elemSymmSeq_initial hd1 hdn
        obtain ⟨ha_eq, hb_eq⟩ := hab.unique_of_mem h0 le_rfl hab.1 (Nat.zero_le a) (by omega)
        exact Or.inl ⟨ha_eq, hb_eq⟩
      · have hda : d ≤ a := Nat.le_of_not_gt had
        have hDt : D ≤ a / h := by
          have hdiv := Nat.div_le_div_right (c := h) hda
          rwa [hd, Nat.mul_div_right D hpos] at hdiv
        have hnot_t : ¬ D ⪯₂ (a / h) := by
          rw [hval_a] at hca
          exact chiMask_eq_false_iff.mp hca
        let S_lo : Finset ℕ := (Finset.Iic (a / h)).filter (fun r ↦ D ⪯₂ r)
        have hS_lo : S_lo.Nonempty :=
          ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hDt, preceqTwo_refl D⟩⟩
        let r := S_lo.max' hS_lo
        have hr_mem := Finset.mem_filter.mp (Finset.max'_mem S_lo hS_lo)
        have hr_le : r ≤ a / h := Finset.mem_Iic.mp hr_mem.1
        have hDr : D ⪯₂ r := hr_mem.2
        have hr_lt : r < a / h := lt_of_le_of_ne hr_le fun heq ↦ hnot_t (heq ▸ hDr)
        have hmax_lo : ∀ t, r < t → t ≤ a / h → ¬ D ⪯₂ t := fun t hrt ht_le htD ↦ by
          have hle_r : t ≤ r := Finset.le_max' S_lo t
            (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ht_le, htD⟩)
          omega
        have ha_eq : a = h * (r + 1) := by
          have hge : h * (r + 1) ≤ a :=
            (Nat.mul_le_mul_left h hr_lt).trans (Nat.mul_div_le a h)
          by_contra hne
          have hlt : h * (r + 1) < a := lt_of_le_of_ne hge (Ne.symm hne)
          have hprev_lo : r + 1 ≤ (a - 1) / h := by
            have hdiv := Nat.div_le_div_right (c := h) (Nat.le_sub_one_of_lt hlt)
            rwa [Nat.mul_div_right (r + 1) hpos] at hdiv
          have hprev_hi : (a - 1) / h ≤ a / h := Nat.div_le_div_right (Nat.sub_le a 1)
          have hprev_not : ¬ D ⪯₂ ((a - 1) / h) := hmax_lo ((a - 1) / h) (by omega) hprev_hi
          have hprev_val : elemSymmSeq d (a - 1) = false := by
            have hsp : a - 1 = h * ((a - 1) / h) + (a - 1) % h := (Nat.div_add_mod _ h).symm
            conv_lhs => rw [hsp, elemSymmSeq_mul_add_of_eq hd hh (Nat.mod_lt _ hpos)]
            exact chiMask_eq_false_iff.mpr hprev_not
          exact hab.2.2.2.1 (by omega) (hprev_val.trans hca.symm)
        let S_hi : Finset ℕ := (Finset.Icc (r + 1) q).filter (fun s ↦ D ⪯₂ s)
        by_cases hS_hi : S_hi.Nonempty
        · let s := S_hi.min' hS_hi
          have hs_mem := Finset.mem_filter.mp (Finset.min'_mem S_hi hS_hi)
          have hs_icc := Finset.mem_Icc.mp hs_mem.1
          have hrs : r < s := by omega
          have hsq : s ≤ q := hs_icc.2
          have hDs : D ⪯₂ s := hs_mem.2
          have hgap : ∀ t, r < t → t < s → ¬ D ⪯₂ t := fun t hrt hts htD ↦ by
            have hle_s : s ≤ t := Finset.min'_le S_hi t
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hts.le.trans hsq⟩, htD⟩)
            omega
          have h0 := isMaxConstInterval_elemSymmSeq_internal_zero hd hh hD hn hu hrs hsq hDr hDs
            hgap
          obtain ⟨ha', hb'⟩ := hab.unique_of_mem h0 le_rfl hab.1 (ha_eq ▸ le_rfl) (ha_eq ▸ h0.1)
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, s, hrs, hsq, hDr, hDs, hgap, ha', hb'⟩)))
        · have hmax : ∀ t, r < t → t ≤ q → ¬ D ⪯₂ t := fun t hrt htq htD ↦
            hS_hi ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, htq⟩, htD⟩⟩
          have hr_lt_q : r < q := lt_of_lt_of_le hr_lt ha_div_le
          have hDq : ¬ D ⪯₂ q := hmax q hr_lt_q le_rfl
          have h0 := isMaxConstInterval_elemSymmSeq_final_zero hd hh hD hn hu hDq hr_lt_q.le hDr
            hmax
          obtain ⟨ha', hb'⟩ := hab.unique_of_mem h0 le_rfl hab.1 (ha_eq ▸ le_rfl) (ha_eq ▸ h0.1)
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hDq, hr_lt_q.le, hDr, hmax, ha', hb'⟩)))
    · have hca_seq : elemSymmSeq d a = true := hca
      rw [hval_a] at hca
      have hDt : D ⪯₂ (a / h) := chiMask_eq_true_iff.mp hca
      have hmod0 : a % h = 0 := by
        by_contra hmod_ne
        have hmod_lt : a % h < h := Nat.mod_lt a hpos
        have ha_pos : 0 < a := by omega
        have hprev_div : (a - 1) / h = a / h := by
          have hsp : a - 1 = h * (a / h) + (a % h - 1) := by omega
          have hrem_lt : a % h - 1 < h := by omega
          rw [hsp, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem_lt, add_zero]
        have hprev_val : elemSymmSeq d (a - 1) = true := by
          have hsp : a - 1 = h * ((a - 1) / h) + (a - 1) % h := (Nat.div_add_mod _ h).symm
          conv_lhs => rw [hsp, elemSymmSeq_mul_add_of_eq hd hh (Nat.mod_lt _ hpos)]
          rw [hprev_div]
          exact chiMask_eq_true_iff.mpr hDt
        exact hab.2.2.2.1 ha_pos (hprev_val.trans hca_seq.symm)
      have ha_eq : a = h * (a / h) := by omega
      rcases lt_or_eq_of_le ha_div_le with hlt | heq
      · have h0 := isMaxConstInterval_elemSymmSeq_complete_one hd hh hD hn hu hlt hDt
        have hmem_a : h * (a / h) ≤ a ∧ a ≤ h * (a / h + 1) - 1 := by
          rw [Nat.mul_add, mul_one]; omega
        obtain ⟨ha', hb'⟩ := hab.unique_of_mem h0 le_rfl hab.1 hmem_a.1 hmem_a.2
        exact Or.inr (Or.inl ⟨a / h, hlt, hDt, ha', hb'⟩)
      · have hDq : D ⪯₂ q := heq ▸ hDt
        have h0 := isMaxConstInterval_elemSymmSeq_final_one hd hh hD hn hu hDq
        have ha_q : a = h * q := by rw [ha_eq, heq]
        obtain ⟨ha', hb'⟩ := hab.unique_of_mem h0 le_rfl hab.1 (ha_q ▸ le_rfl) (ha_q ▸ h0.1)
        exact Or.inr (Or.inr (Or.inl ⟨hDq, ha', hb'⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨r, hr, hDr, rfl, rfl⟩ | ⟨hDq, rfl, rfl⟩ |
      ⟨r, hDq, hrq, hDr, hmax, rfl, rfl⟩ | ⟨r, s, hrs, hsq, hDr, hDs, hgap, rfl, rfl⟩)
    · exact isMaxConstInterval_elemSymmSeq_initial hd1 hdn
    · exact isMaxConstInterval_elemSymmSeq_complete_one hd hh hD hn hu hr hDr
    · exact isMaxConstInterval_elemSymmSeq_final_one hd hh hD hn hu hDq
    · exact isMaxConstInterval_elemSymmSeq_final_zero hd hh hD hn hu hDq hrq hDr hmax
    · exact isMaxConstInterval_elemSymmSeq_internal_zero hd hh hD hn hu hrs hsq hDr hDs hgap

end ElemSymmIntervals

/-! ### Exact Certificate Complexity Formulas for $\sigma_{n,d}$ -/

section ElemSymmCertificates

/-- **Odd-Degree Certificate Complexity**: for odd $d$ with $1 \le d \le n$,
$C(\sigma_{n,d}) = n$. -/
theorem certificateComplexity_elemSymmBool_odd {n d : ℕ} (hd : Odd d) (hd1 : 1 ≤ d)
    (hdn : d ≤ n) :
    certificateComplexity (elemSymmBool n d) = n := by
  have hmax : IsMaxConstInterval (elemSymmSeq d) n d d := by
    refine isMaxConstInterval_iff.mpr ⟨le_rfl, hdn, fun j hj1 hj2 ↦ ?_, fun _ ↦ ?_,
      fun hlt ↦ ?_⟩
    · rw [le_antisymm hj2 hj1]
    · rw [elemSymmSeq_self, elemSymmSeq_eq_false_of_lt (Nat.sub_lt hd1 Nat.zero_lt_one)]
      decide
    · have hnot : ¬ Odd ((d + 1).choose d) := by
        rw [Nat.choose_succ_self_right d, Nat.not_odd_iff_even]
        exact hd.add_odd odd_one
      rw [elemSymmSeq_self, elemSymmSeq_eq_false_iff.mpr hnot]
      decide
  have hlen_le : minConstIntervalLen (elemSymmSeq d) n ≤ 1 := by
    simpa using minConstIntervalLen_le_of_isMaxConstInterval hmax
  have hlen_eq : minConstIntervalLen (elemSymmSeq d) n = 1 :=
    le_antisymm hlen_le (minConstIntervalLen_pos _ _)
  rw [certificateComplexity_of_isWeightSeq_of_ne (isWeightSeq_elemSymmBool n d)
    (not_const_elemSymmBool hd1 hdn), Fintype.card_fin, hlen_eq]
  omega

/-- **Minimum Constant Interval Length for Even Degree (Parameterized)**: for even $d = h D$
($2 \le d \le n$, $h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$), the minimum maximal constant
interval length of `elemSymmSeq d` on $[0, n]$ equals $u + 1$ when $D \preceq_2 q$ or
$D \preceq_2 (q - 1)$, and $h$ otherwise. -/
theorem minConstIntervalLen_elemSymmSeq_even_of_decomp {n d c D h q u : ℕ}
    (he : Even d) (hd2 : 2 ≤ d) (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D)
    (hn : n = h * q + u) (hu : u < h) :
    minConstIntervalLen (elemSymmSeq d) n =
      if D ⪯₂ q ∨ D ⪯₂ (q - 1) then u + 1 else h := by
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hd1 : 1 ≤ d := by omega
  have hDq_le : D ≤ q := by
    have hmul : h * D < h * (q + 1) := by
      rw [← hd, Nat.mul_add, mul_one]
      omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hmul)
  have hc_pos : 1 ≤ c := by
    by_contra hc0
    have hc_eq : c = 0 := by omega
    have hh1 : h = 1 := by rw [hh, hc_eq, pow_zero]
    have hdD : d = D := by rw [hd, hh1, one_mul]
    exact Nat.not_odd_iff_even.mpr he (hdD ▸ hD)
  have hh2 : 2 ≤ h := by
    have hpow : 2 ^ 1 ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) hc_pos
    omega
  by_cases hcond : D ⪯₂ q ∨ D ⪯₂ (q - 1)
  · rw [ite_eq_left hcond]
    have hex : IsMaxConstInterval (elemSymmSeq d) n (h * q) n := by
      rcases hcond with hDq | hDq1
      · exact isMaxConstInterval_elemSymmSeq_final_one hd hh hD hn hu hDq
      · have hq1 : 1 ≤ q := lt_of_lt_of_le hD.pos hDq_le
        have hnotq : ¬ D ⪯₂ q := by
          have hadd := not_preceqTwo_add_one_of_preceqTwo hD hDq1
          rwa [Nat.sub_add_cancel hq1] at hadd
        have hmax : ∀ t, q - 1 < t → t ≤ q → ¬ D ⪯₂ t := fun t ht1 ht2 ↦ by
          have hteq : t = q := by omega
          exact hteq ▸ hnotq
        have h0 := isMaxConstInterval_elemSymmSeq_final_zero hd hh hD hn hu hnotq (Nat.sub_le q 1)
          hDq1 hmax
        rwa [Nat.sub_add_cancel hq1] at h0
    have hle : minConstIntervalLen (elemSymmSeq d) n ≤ u + 1 := by
      have hlen := minConstIntervalLen_le_of_isMaxConstInterval hex
      omega
    have hge : u + 1 ≤ minConstIntervalLen (elemSymmSeq d) n := by
      obtain ⟨a, b, hab, hlen⟩ := exists_isMaxConstInterval_len_eq_minConstIntervalLen
        (elemSymmSeq d) n
      rw [← hlen]
      have hcases := (isMaxConstInterval_elemSymmSeq_iff hd1 hdn hd hh hD hn hu).mp hab
      rcases hcases with ⟨rfl, rfl⟩ | ⟨r, _, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
          ⟨r, hDq_not, hrq, hDr, _, rfl, rfl⟩ | ⟨r, s, hrs, _, hDr, hDs, _, rfl, rfl⟩
      · have hhd : h ≤ d := hd ▸ Nat.le_mul_of_pos_right h hD.pos
        omega
      · rw [Nat.mul_add, mul_one]
        omega
      · omega
      · have hr_lt : r < q := lt_of_le_of_ne hrq fun heq ↦ hDq_not (heq ▸ hDr)
        have hmul : h * (r + 1) ≤ h * q := Nat.mul_le_mul_left h hr_lt
        omega
      · have hrs2 : r + 1 < s := lt_of_le_of_ne hrs fun heq ↦
          not_preceqTwo_add_one_of_preceqTwo hD hDr (heq ▸ hDs)
        have hmul : h * (r + 1) + h ≤ h * s := by
          calc
            h * (r + 1) + h = h * (r + 2) := by rw [Nat.mul_add, mul_one]; ring
            _ ≤ h * s := Nat.mul_le_mul_left h hrs2
        omega
    exact le_antisymm hle hge
  · rw [ite_eq_right hcond]
    have hnotq : ¬ D ⪯₂ q := fun h ↦ hcond (Or.inl h)
    have hnotq1 : ¬ D ⪯₂ (q - 1) := fun h ↦ hcond (Or.inr h)
    have hDq_lt : D < q := by
      have hne1 : q ≠ D := fun heq ↦ hnotq (heq ▸ preceqTwo_refl D)
      exact lt_of_le_of_ne hDq_le hne1.symm
    have hcomplete := isMaxConstInterval_elemSymmSeq_complete_one hd hh hD hn hu hDq_lt
      (preceqTwo_refl D)
    have hle : minConstIntervalLen (elemSymmSeq d) n ≤ h := by
      have hlen := minConstIntervalLen_le_of_isMaxConstInterval hcomplete
      rw [Nat.mul_add, mul_one] at hlen
      omega
    have hge : h ≤ minConstIntervalLen (elemSymmSeq d) n := by
      obtain ⟨a, b, hab, hlen⟩ := exists_isMaxConstInterval_len_eq_minConstIntervalLen
        (elemSymmSeq d) n
      rw [← hlen]
      have hcases := (isMaxConstInterval_elemSymmSeq_iff hd1 hdn hd hh hD hn hu).mp hab
      rcases hcases with ⟨rfl, rfl⟩ | ⟨r, _, _, rfl, rfl⟩ | ⟨hDq, _, _⟩ |
          ⟨r, _, hrq, hDr, _, rfl, rfl⟩ | ⟨r, s, hrs, _, hDr, hDs, _, rfl, rfl⟩
      · have hhd : h ≤ d := hd ▸ Nat.le_mul_of_pos_right h hD.pos
        omega
      · rw [Nat.mul_add, mul_one]
        omega
      · exact absurd hDq hnotq
      · have hr1_le : r + 1 ≤ q - 1 := by
          have h1 : r ≠ q := fun heq ↦ hnotq (heq ▸ hDr)
          have h2 : r ≠ q - 1 := fun heq ↦ hnotq1 (heq ▸ hDr)
          omega
        have hmul : h * (r + 1) + h ≤ h * q := by
          calc
            h * (r + 1) + h = h * (r + 2) := by rw [Nat.mul_add, mul_one]; ring
            _ ≤ h * q := Nat.mul_le_mul_left h (by omega)
        omega
      · have hrs2 : r + 1 < s := lt_of_le_of_ne hrs fun heq ↦
          not_preceqTwo_add_one_of_preceqTwo hD hDr (heq ▸ hDs)
        have hmul : h * (r + 1) + h ≤ h * s := by
          calc
            h * (r + 1) + h = h * (r + 2) := by rw [Nat.mul_add, mul_one]; ring
            _ ≤ h * s := Nat.mul_le_mul_left h hrs2
        omega
    exact le_antisymm hle hge

/-- **Minimum Constant Interval Length for Even Degree**: canonical `dyadicPow`/`oddPart`
form of `BooleanFunction.ElemSymm.minConstIntervalLen_elemSymmSeq_even_of_decomp`. -/
theorem minConstIntervalLen_elemSymmSeq_even {n d : ℕ} (he : Even d) (hd2 : 2 ≤ d) (hdn : d ≤ n) :
    minConstIntervalLen (elemSymmSeq d) n =
      if oddPart d ⪯₂ n / dyadicPow d ∨ oddPart d ⪯₂ (n / dyadicPow d - 1)
        then n % dyadicPow d + 1
        else dyadicPow d :=
  minConstIntervalLen_elemSymmSeq_even_of_decomp he hd2 hdn
    (dyadicPow_mul_oddPart_eq d).symm rfl (odd_oddPart (by omega))
    (Nat.div_add_mod n (dyadicPow d)).symm (Nat.mod_lt n (dyadicPow_pos d))

/-- **Even-Degree Certificate Complexity (Parameterized)**: for even $d = h D$ ($2 \le d \le n$,
$h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$), $C(\sigma_{n,d}) = h q$ if $D \preceq_2 q$ or
$D \preceq_2 (q - 1)$, and $C(\sigma_{n,d}) = n - h + 1$ otherwise. -/
theorem certificateComplexity_elemSymmBool_even_of_decomp {n d c D h q u : ℕ}
    (he : Even d) (hd2 : 2 ≤ d) (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D)
    (hn : n = h * q + u) (hu : u < h) :
    certificateComplexity (elemSymmBool n d) =
      if D ⪯₂ q ∨ D ⪯₂ (q - 1) then h * q else n - h + 1 := by
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hd1 : 1 ≤ d := by omega
  have hq1 : 1 ≤ q := by
    have hmul : h * D < h * (q + 1) := by
      rw [← hd, Nat.mul_add, mul_one]
      omega
    exact lt_of_lt_of_le hD.pos (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hmul))
  have hhq : h ≤ h * q := Nat.le_mul_of_pos_right h hq1
  have hlen := minConstIntervalLen_elemSymmSeq_even_of_decomp he hd2 hdn hd hh hD hn hu
  rw [certificateComplexity_of_isWeightSeq_of_ne (isWeightSeq_elemSymmBool n d)
    (not_const_elemSymmBool hd1 hdn), Fintype.card_fin, hlen]
  split_ifs
  · omega
  · rfl

/-- Remainder form of `BooleanFunction.ElemSymm.certificateComplexity_elemSymmBool_even_of_decomp`:
$C(\sigma_{n,d}) = n - u$ when $D \preceq_2 q$ or $D \preceq_2 (q - 1)$, and $n - h + 1$ otherwise.
-/
theorem certificateComplexity_elemSymmBool_even_of_decomp_eq_sub {n d c D h q u : ℕ}
    (he : Even d) (hd2 : 2 ≤ d) (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D)
    (hn : n = h * q + u) (hu : u < h) :
    certificateComplexity (elemSymmBool n d) =
      if D ⪯₂ q ∨ D ⪯₂ (q - 1) then n - u else n - h + 1 := by
  rw [certificateComplexity_elemSymmBool_even_of_decomp he hd2 hdn hd hh hD hn hu]
  split_ifs
  · omega
  · rfl

/-- **Even-Degree Certificate Complexity**: canonical `dyadicPow`/`oddPart` form of
`BooleanFunction.ElemSymm.certificateComplexity_elemSymmBool_even_of_decomp`. -/
theorem certificateComplexity_elemSymmBool_even {n d : ℕ} (he : Even d) (hd2 : 2 ≤ d)
    (hdn : d ≤ n) :
    certificateComplexity (elemSymmBool n d) =
      if oddPart d ⪯₂ n / dyadicPow d ∨ oddPart d ⪯₂ (n / dyadicPow d - 1)
        then dyadicPow d * (n / dyadicPow d)
        else n - dyadicPow d + 1 :=
  certificateComplexity_elemSymmBool_even_of_decomp he hd2 hdn
    (dyadicPow_mul_oddPart_eq d).symm rfl (odd_oddPart (by omega))
    (Nat.div_add_mod n (dyadicPow d)).symm (Nat.mod_lt n (dyadicPow_pos d))

end ElemSymmCertificates

/-! ### Concrete Non-Vacuity Check Witnesses -/

section Witnesses

/-- Concrete `Fin 4` non-vacuity witness for
`BooleanFunction.blockSensitivity_le_max_booleanSensitivity_certificateComplexity_sub_one`,
`BooleanFunction.three_patterns_of_isSymmetric`, and
`BooleanFunction.ElemSymm.certificateComplexity_elemSymmBool_even` on $\sigma_{4,2}$. -/
theorem symmetric_bs_c_fin4_witness :
    blockSensitivity (elemSymmBool 4 2) ≤
        max (booleanSensitivity (elemSymmBool 4 2))
          (certificateComplexity (elemSymmBool 4 2) - 1) ∧
      certificateComplexity (elemSymmBool 4 2) = 4 ∧
      booleanSensitivity (elemSymmBool 4 2) = 4 ∧
      blockSensitivity (elemSymmBool 4 2) = 4 := by
  have hsym := isSymmetric_elemSymmBool 4 2
  have hne := not_const_elemSymmBool (n := 4) (d := 2) (by omega) (by omega)
  have hcert : certificateComplexity (elemSymmBool 4 2) = 4 := by
    have hyes : (1 : ℕ) ⪯₂ 2 ∨ (1 : ℕ) ⪯₂ (2 - 1) := by decide
    have hc := certificateComplexity_elemSymmBool_even_of_decomp (n := 4) (d := 2)
      (c := 1) (D := 1) (h := 2) (q := 2) (u := 0) (by decide) (by omega) (by omega)
      rfl rfl (by decide) rfl (by omega)
    rw [ite_eq_left hyes] at hc
    exact hc
  have hs_ge : 4 ≤ booleanSensitivity (elemSymmBool 4 2) := by
    have hpt := pointwiseSensitivity_elemSymmBool 4 2 (weightVec 4 4)
    have hw : (boolSupport (weightVec 4 4)).card = 4 := card_boolSupport_weightVec_of_le le_rfl
    have hne43 : elemSymmSeq 2 4 ≠ elemSymmSeq 2 3 := by decide
    rw [hw] at hpt
    rw [ite_eq_left ⟨by omega, hne43⟩] at hpt
    have hle := pointwiseSensitivity_le_booleanSensitivity (elemSymmBool 4 2) (weightVec 4 4)
    omega
  have hs_le : booleanSensitivity (elemSymmBool 4 2) ≤ 4 := by
    simpa using booleanSensitivity_le (elemSymmBool 4 2)
  have hs_eq : booleanSensitivity (elemSymmBool 4 2) = 4 := le_antisymm hs_le hs_ge
  have hbs_eq : blockSensitivity (elemSymmBool 4 2) = 4 := by
    have h1 := booleanSensitivity_le_blockSensitivity (elemSymmBool 4 2)
    have h2 := blockSensitivity_le_certificateComplexity (elemSymmBool 4 2)
    omega
  exact ⟨blockSensitivity_le_max_booleanSensitivity_certificateComplexity_sub_one hsym hne,
    hcert, hs_eq, hbs_eq⟩

/-- Concrete `Fin 6` and `Fin 10` non-vacuity check witnesses for odd- and even-degree certificate
complexity formulas: $C(\sigma_{6,3}) = 6$, $C(\sigma_{6,2}) = 6$, $C(\sigma_{6,4}) = 4$
(nonzero remainder $u = 2$ with $D \preceq_2 q$), and $C(\sigma_{10,6}) = 9$ (neither
$D \preceq_2 q$ nor $D \preceq_2 (q - 1)$ holds). -/
theorem certificateComplexity_elemSymmBool_fin6_witness :
    certificateComplexity (elemSymmBool 6 3) = 6 ∧
      certificateComplexity (elemSymmBool 6 2) = 6 ∧
      certificateComplexity (elemSymmBool 6 4) = 4 ∧
      certificateComplexity (elemSymmBool 10 6) = 9 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact certificateComplexity_elemSymmBool_odd (by decide) (by omega) (by omega)
  · have hyes : (1 : ℕ) ⪯₂ 3 ∨ (1 : ℕ) ⪯₂ (3 - 1) := by decide
    have hc := certificateComplexity_elemSymmBool_even_of_decomp (n := 6) (d := 2)
      (c := 1) (D := 1) (h := 2) (q := 3) (u := 0) (by decide) (by omega) (by omega)
      rfl rfl (by decide) rfl (by omega)
    rw [ite_eq_left hyes] at hc
    exact hc
  · have hyes : (1 : ℕ) ⪯₂ 1 ∨ (1 : ℕ) ⪯₂ (1 - 1) := by decide
    have hc := certificateComplexity_elemSymmBool_even_of_decomp (n := 6) (d := 4)
      (c := 2) (D := 1) (h := 4) (q := 1) (u := 2) (by decide) (by omega) (by omega)
      rfl rfl (by decide) rfl (by omega)
    rw [ite_eq_left hyes] at hc
    exact hc
  · have hnot : ¬ (3 ⪯₂ 5 ∨ 3 ⪯₂ (5 - 1)) := by decide
    have hc := certificateComplexity_elemSymmBool_even_of_decomp (n := 10) (d := 6)
      (c := 1) (D := 3) (h := 2) (q := 5) (u := 0) (by decide) (by omega) (by omega)
      rfl rfl (by decide) rfl (by omega)
    rw [ite_eq_right hnot] at hc
    exact hc

/-- Concrete `Fin 12` strict-hierarchy non-vacuity witness on $\sigma_{12,6}$:
$s(\sigma_{12,6}) = 8 < \mathrm{bs}(\sigma_{12,6}) = 9 < C(\sigma_{12,6}) = 11$, realizing the
strict pattern $s < \mathrm{bs} < C$ and illustrating $\mathrm{bs} \le \max\{s, C - 1\}$ with
$\mathrm{bs} > s$. -/
theorem symmetric_bs_c_strict_fin12_witness :
    booleanSensitivity (elemSymmBool 12 6) = 8 ∧
      blockSensitivity (elemSymmBool 12 6) = 9 ∧
      certificateComplexity (elemSymmBool 12 6) = 11 := by
  have hcert : certificateComplexity (elemSymmBool 12 6) = 11 := by
    have hnot : ¬ (3 ⪯₂ 6 ∨ 3 ⪯₂ (6 - 1)) := by decide
    have hc := certificateComplexity_elemSymmBool_even_of_decomp (n := 12) (d := 6)
      (c := 1) (D := 3) (h := 2) (q := 6) (u := 0) (by decide) (by omega) (by omega)
      rfl rfl (by decide) rfl (by omega)
    rw [ite_eq_right hnot] at hc
    exact hc
  have hs_le : booleanSensitivity (elemSymmBool 12 6) ≤ 8 := by
    rw [booleanSensitivity_def]
    refine Finset.sup_le fun x _ ↦ ?_
    have hw : (boolSupport x).card ≤ 12 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (boolSupport x)
    rw [pointwiseSensitivity_elemSymmBool]
    have hseq : ∀ w ≤ 12, elemSymmSeq 6 w = decide (w = 6 ∨ w = 7) := fun w hw' ↦ by
      interval_cases w <;> decide
    interval_cases hwv : (boolSupport x).card
    all_goals
      simp only [hseq _ (by omega), Nat.sub_self]
      decide
  have hs_ge : 8 ≤ booleanSensitivity (elemSymmBool 12 6) := by
    have hpt := pointwiseSensitivity_elemSymmBool 12 6 (weightVec 12 8)
    have hw : (boolSupport (weightVec 12 8)).card = 8 :=
      card_boolSupport_weightVec_of_le (by omega)
    have hne87 : elemSymmSeq 6 8 ≠ elemSymmSeq 6 7 := by decide
    rw [hw, ite_eq_left ⟨by omega, hne87⟩] at hpt
    exact (Nat.le_add_right 8 _).trans
      (hpt ▸ pointwiseSensitivity_le_booleanSensitivity (elemSymmBool 12 6) (weightVec 12 8))
  have hbs_ge : 9 ≤ blockSensitivity (elemSymmBool 12 6) := by
    have hmax := isMaxConstInterval_elemSymmSeq_complete_one (n := 12) (d := 6)
      (c := 1) (D := 3) (h := 2) (q := 6) (u := 0) (r := 3)
      rfl rfl (by decide) rfl (by decide) (by omega) (by decide)
    obtain ⟨x, _, _, hx⟩ :=
      exists_pointwiseBlockSensitivity_eq_runBsContrib (isWeightSeq_elemSymmBool 12 6) hmax
    have hrun : runBsContrib (Fintype.card (Fin 12)) (2 * 3) (2 * (3 + 1) - 1) = 9 := by
      rw [Fintype.card_fin, runBsContrib_def]
      decide
    rw [hrun] at hx
    exact hx ▸ pointwiseBlockSensitivity_le_blockSensitivity (elemSymmBool 12 6) x
  have hbs_le : blockSensitivity (elemSymmBool 12 6) ≤ 9 := by
    refine (blockSensitivity_le_iff_forall_isMaxConstInterval
      (isWeightSeq_elemSymmBool 12 6)).mpr fun a b hab ↦ ?_
    rw [Fintype.card_fin] at hab ⊢
    have hcases := (isMaxConstInterval_elemSymmSeq_iff (n := 12) (d := 6) (c := 1) (D := 3)
      (h := 2) (q := 6) (u := 0) (by omega) (by omega) rfl rfl (by decide) rfl
      (by decide)).mp hab
    rcases hcases with ⟨rfl, rfl⟩ | ⟨r, hr, hDr, rfl, rfl⟩ | ⟨hDq, _, _⟩ |
        ⟨r, _, hrq, hDr, _, rfl, rfl⟩ | ⟨r, s, hrs, hsq, hDr, hDs, _, rfl, rfl⟩
    · decide
    · have hr3 : r = 3 := by
        interval_cases r <;> first | rfl | exact absurd hDr (by decide)
      subst hr3
      decide
    · exact absurd hDq (by decide)
    · have hr3 : r = 3 := by
        interval_cases r <;> first | rfl | exact absurd hDr (by decide)
      subst hr3
      decide
    · have hr6 : r < 6 := lt_of_lt_of_le hrs hsq
      have hr3 : r = 3 := by
        interval_cases r <;> first | rfl | exact absurd hDr (by decide)
      subst hr3
      interval_cases s <;> exact absurd hDs (by decide)
  exact ⟨le_antisymm hs_le hs_ge, le_antisymm hbs_le hbs_ge, hcert⟩

end Witnesses

end BooleanFunction.ElemSymm
