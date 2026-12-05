module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lebedev, "Quaternary Legendre Pairs
   of Lengths 42, 46, 52, 58, 66, 72, and 80", arXiv:2609.04589,
   https://arxiv.org/abs/2609.04589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04589.TreeCheck
public import Papers.arxiv_2609_04589.Reduction

/-!
# Executable `List ℤ` Bridge for Reversible Gray-Row Structural Audits

Verified `List ℤ` checkers and soundness theorems connecting `StringTree` quaternary digit strings
and their `ZMod.grayRowPos`/`ZMod.grayRowNeg` rows (together with divisor compressions
`ZMod.halfIntCompress`) to full-period, ordered affine stabilizer, pairwise affine+complement
non-equivalence, prime-quotient multiplier stabilizer, nonzero value multiplicity, and
non-one-character exclusions for Nikita Lebedev, *Quaternary Legendre Pairs of Lengths 42, 46, 52,
58, 66, 72, and 80* (`arXiv:2609.04589`, Section `\ref{sec:structure}`).

## Main declarations

* `Papers.arxiv_2609_04589.posRowList`, `Papers.arxiv_2609_04589.negRowList`,
  `Papers.arxiv_2609_04589.compRowList`
* `Papers.arxiv_2609_04589.full_period_of_checkFullPeriodList`,
  `Papers.arxiv_2609_04589.ordered_affine_stab_of_check`,
  `Papers.arxiv_2609_04589.affine_or_compl_blocks_iff`,
  `Papers.arxiv_2609_04589.not_affine_or_compl_blocks_of_no_affine_comp`,
  `Papers.arxiv_2609_04589.no_affine_comp_pairwise_of_checks`,
  `Papers.arxiv_2609_04589.no_affine_or_compl_blocks_pairwise_of_checks`
* `Papers.arxiv_2609_04589.halfIntCompress_eq_compRowList_getD`,
  `Papers.arxiv_2609_04589.mul_stab_of_check`,
  `Papers.arxiv_2609_04589.multiset_nonzero_counts_of_list`,
  `Papers.arxiv_2609_04589.not_one_char_four_rows`

## Source correspondence

* `main.tex` (Section `\label{sec:structure}`, lines 495–507):
  verified algorithmic bridge for row periods, affine stabilizers, pairwise affine+complement
  non-equivalence, and quotient audits.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04589

open scoped BigOperators Finset ZMod

private lemma digitTree_toList_node (l r : DigitTree) :
    (DigitTree.node l r).toList = l.toList ++ r.toList := by rfl

private lemma digitTree_length_node (l r : DigitTree) :
    (DigitTree.node l r).length = l.length + r.length := by rfl

private lemma digitTree_toList_length (t : DigitTree) : t.toList.length = t.length := by
  induction t with
  | leaf _ => rfl
  | node _ _ ihl ihr =>
    rw [digitTree_toList_node, digitTree_length_node, List.length_append, ihl, ihr]

/-- Inverse Gray `+`-sign integer value `1, 1, -1, -1` of a base-4 digit `0, 1, 2, 3`. -/
@[expose] def posOfDigit : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | _ => 1

/-- Inverse Gray `-`-sign integer value `1, -1, -1, 1` of a base-4 digit `0, 1, 2, 3`. -/
@[expose] def negOfDigit : ℕ → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => 1
  | _ => 1

/-- List of `ZMod.grayRowPos` integer entries extracted from a `StringTree`. -/
@[expose] def posRowList (st : StringTree) : List ℤ :=
  st.toDigitTree.toList.map posOfDigit

/-- List of `ZMod.grayRowNeg` integer entries extracted from a `StringTree`. -/
@[expose] def negRowList (st : StringTree) : List ℤ :=
  st.toDigitTree.toList.map negOfDigit

private lemma graySignPos_quatOfDigitNat (d : ℕ) :
    GaussianInt.graySignPos (quatOfDigitNat d) = posOfDigit d := by
  rcases d with _ | _ | _ | _ | d <;> rfl

private lemma graySignNeg_quatOfDigitNat (d : ℕ) :
    GaussianInt.graySignNeg (quatOfDigitNat d) = negOfDigit d := by
  rcases d with _ | _ | _ | _ | d <;> rfl

private lemma posOfDigit_eq_one_or_neg_one (d : ℕ) : posOfDigit d = 1 ∨ posOfDigit d = -1 := by
  rcases d with _ | _ | _ | _ | d <;> simp [posOfDigit]

private lemma negOfDigit_eq_one_or_neg_one (d : ℕ) : negOfDigit d = 1 ∨ negOfDigit d = -1 := by
  rcases d with _ | _ | _ | _ | d <;> simp [negOfDigit]

private lemma getD_map_of_lt {α β : Type*} (f : α → β) (l : List α) {a₀ : α} {b₀ : β}
    {i : ℕ} (hi : i < l.length) :
    (l.map f).getD i b₀ = f (l.getD i a₀) := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma getD_eq_getElem_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Length of `posRowList st` given `st.toDigitTree.length = ℓ`. -/
theorem posRowList_length {ℓ : ℕ} (st : StringTree) (hlen : st.toDigitTree.length = ℓ) :
    (posRowList st).length = ℓ := by
  rw [posRowList, List.length_map, digitTree_toList_length, hlen]

/-- Length of `negRowList st` given `st.toDigitTree.length = ℓ`. -/
theorem negRowList_length {ℓ : ℕ} (st : StringTree) (hlen : st.toDigitTree.length = ℓ) :
    (negRowList st).length = ℓ := by
  rw [negRowList, List.length_map, digitTree_toList_length, hlen]

/-- Pointwise agreement between `ZMod.grayRowPos (seqOfDigits ℓ st.toString)` and `posRowList st`.
-/
theorem grayRowPos_seqOfDigits_eq_getD {ℓ : ℕ} [NeZero ℓ] (st : StringTree)
    (hlen : st.toDigitTree.length = ℓ) (j : ZMod ℓ) :
    ZMod.grayRowPos (seqOfDigits ℓ st.toString) j = (posRowList st).getD j.val 0 := by
  have hj : j.val < st.toDigitTree.toList.length := by
    rw [digitTree_toList_length, hlen]
    exact j.val_lt
  rw [ZMod.grayRowPos_apply, seqOfDigits_apply, digitsOfString_toString,
    graySignPos_quatOfDigitNat, posRowList, getD_map_of_lt posOfDigit _ hj]

/-- Pointwise agreement between `ZMod.grayRowNeg (seqOfDigits ℓ st.toString)` and `negRowList st`.
-/
theorem grayRowNeg_seqOfDigits_eq_getD {ℓ : ℕ} [NeZero ℓ] (st : StringTree)
    (hlen : st.toDigitTree.length = ℓ) (j : ZMod ℓ) :
    ZMod.grayRowNeg (seqOfDigits ℓ st.toString) j = (negRowList st).getD j.val 0 := by
  have hj : j.val < st.toDigitTree.toList.length := by
    rw [digitTree_toList_length, hlen]
    exact j.val_lt
  rw [ZMod.grayRowNeg_apply, seqOfDigits_apply, digitsOfString_toString,
    graySignNeg_quatOfDigitNat, negRowList, getD_map_of_lt negOfDigit _ hj]

/-- Every entry of `ZMod.grayRowPos (seqOfDigits ℓ st.toString)` is `1` or `-1`. -/
theorem grayRowPos_seqOfDigits_eq_one_or_neg_one {ℓ : ℕ} (st : StringTree)
    (j : ZMod ℓ) :
    ZMod.grayRowPos (seqOfDigits ℓ st.toString) j = 1 ∨
      ZMod.grayRowPos (seqOfDigits ℓ st.toString) j = -1 := by
  rw [ZMod.grayRowPos_apply, seqOfDigits_apply, graySignPos_quatOfDigitNat]
  exact posOfDigit_eq_one_or_neg_one _

/-- Every entry of `ZMod.grayRowNeg (seqOfDigits ℓ st.toString)` is `1` or `-1`. -/
theorem grayRowNeg_seqOfDigits_eq_one_or_neg_one {ℓ : ℕ} (st : StringTree)
    (j : ZMod ℓ) :
    ZMod.grayRowNeg (seqOfDigits ℓ st.toString) j = 1 ∨
      ZMod.grayRowNeg (seqOfDigits ℓ st.toString) j = -1 := by
  rw [ZMod.grayRowNeg_apply, seqOfDigits_apply, graySignNeg_quatOfDigitNat]
  exact negOfDigit_eq_one_or_neg_one _

/-- Executable Boolean check that `r : List ℤ` has no nontrivial cyclic translation period. -/
@[expose] def checkFullPeriodList (r : List ℤ) : Bool :=
  (List.range (r.length - 1)).all fun k ↦
    (List.range r.length).any fun j ↦ r.getD ((j + (k + 1)) % r.length) 0 != r.getD j 0

/-- Soundness of `checkFullPeriodList`: `row` has trivial translation stabilizer `{0}` in
`ZMod ℓ`. -/
theorem full_period_of_checkFullPeriodList {ℓ : ℕ} [NeZero ℓ] {row : ZMod ℓ → ℤ}
    {rl : List ℤ} (hlen : rl.length = ℓ) (hrow : ∀ j : ZMod ℓ, row j = rl.getD j.val 0)
    (hchk : checkFullPeriodList rl = true) :
    ∀ t : ZMod ℓ, (∀ j : ZMod ℓ, row (j + t) = row j) → t = 0 := by
  intro t ht
  by_contra ht0
  have htpos : 0 < t.val := Nat.pos_of_ne_zero fun hv ↦ ht0 ((ZMod.val_eq_zero t).mp hv)
  have htlt : t.val < ℓ := t.val_lt
  have hklt : t.val - 1 < rl.length - 1 := by omega
  simp only [checkFullPeriodList, List.all_eq_true, List.mem_range, List.any_eq_true,
    bne_iff_ne] at hchk
  obtain ⟨j, hjlt, hjne⟩ := hchk (t.val - 1) hklt
  rw [hlen] at hjlt hjne
  have hsub : t.val - 1 + 1 = t.val := by omega
  rw [hsub] at hjne
  have hper := ht (j : ZMod ℓ)
  rw [hrow ((j : ZMod ℓ) + t), hrow (j : ZMod ℓ), ZMod.val_add,
    ZMod.val_natCast_of_lt hjlt] at hper
  exact hjne hper

/-- Pointwise equality check across four integer lists at indices `i` and `j`. -/
@[expose] def rowTupleEqAt (p q r s : List ℤ) (i j : ℕ) : Bool :=
  p.getD i 0 == p.getD j 0 && q.getD i 0 == q.getD j 0 &&
    r.getD i 0 == r.getD j 0 && s.getD i 0 == s.getD j 0

/-- Executable Boolean check that the ordered affine stabilizer of `(p, q, r, s)` in
`(ZMod ℓ)ˣ × ZMod ℓ` is contained in `{(1, 0), (-1, 0)}`. -/
@[expose] def checkOrderedAffineStabList (p q r s : List ℤ) : Bool :=
  let ℓ := p.length
  let units := (List.range ℓ).filter fun a ↦ Nat.gcd a ℓ == 1
  (List.range ℓ).all fun b ↦
    if rowTupleEqAt p q r s b 0 then
      units.all fun a ↦
        ((a == 1 && b == 0) || (a == ℓ - 1 && b == 0)) ||
          (List.range ℓ).any fun j ↦ !rowTupleEqAt p q r s ((a * j + b) % ℓ) j
    else true

private lemma zmod_natCast_neg_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ((ℓ - 1 : ℕ) : ZMod ℓ) = -1 := by
  rw [eq_neg_iff_add_eq_zero]
  have h : ((ℓ - 1 + 1 : ℕ) : ZMod ℓ) = 0 := by
    rw [Nat.sub_add_cancel (by omega), ZMod.natCast_self]
  simpa using h

/-- Soundness of `checkOrderedAffineStabList`: exact characterization of the ordered affine
stabilizer of four `Function.Even` rows as `{(1, 0), (-1, 0)}`. -/
theorem ordered_affine_stab_of_check {ℓ : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ)
    {p q r s : ZMod ℓ → ℤ} {pl ql rl sl : List ℤ}
    (hlenp : pl.length = ℓ)
    (hp : ∀ j : ZMod ℓ, p j = pl.getD j.val 0) (hq : ∀ j : ZMod ℓ, q j = ql.getD j.val 0)
    (hr : ∀ j : ZMod ℓ, r j = rl.getD j.val 0) (hs : ∀ j : ZMod ℓ, s j = sl.getD j.val 0)
    (hep : Function.Even p) (heq : Function.Even q)
    (her : Function.Even r) (hes : Function.Even s)
    (hchk : checkOrderedAffineStabList pl ql rl sl = true) :
    ∀ (a : (ZMod ℓ)ˣ) (b : ZMod ℓ),
      ((∀ j : ZMod ℓ, p ((a : ZMod ℓ) * j + b) = p j) ∧
        (∀ j : ZMod ℓ, q ((a : ZMod ℓ) * j + b) = q j) ∧
        (∀ j : ZMod ℓ, r ((a : ZMod ℓ) * j + b) = r j) ∧
        (∀ j : ZMod ℓ, s ((a : ZMod ℓ) * j + b) = s j)) ↔
        (((a : ZMod ℓ) = 1 ∧ b = 0) ∨ ((a : ZMod ℓ) = -1 ∧ b = 0)) := by
  intro a b
  constructor
  · rintro ⟨hpa, hqa, hra, hsa⟩
    by_contra hnot
    let a₀ := (a : ZMod ℓ).val
    let b₀ := b.val
    have ha₀_lt : a₀ < ℓ := (a : ZMod ℓ).val_lt
    have hb₀_lt : b₀ < ℓ := b.val_lt
    have hgcd : Nat.gcd a₀ ℓ = 1 := (ZMod.val_coe_unit_coprime a).gcd_eq_one
    have h0 : rowTupleEqAt pl ql rl sl b₀ 0 = true := by
      have hp0 := hpa 0
      have hq0 := hqa 0
      have hr0 := hra 0
      have hs0 := hsa 0
      simp only [mul_zero, zero_add] at hp0 hq0 hr0 hs0
      rw [hp b, hp 0, ZMod.val_zero] at hp0
      rw [hq b, hq 0, ZMod.val_zero] at hq0
      rw [hr b, hr 0, ZMod.val_zero] at hr0
      rw [hs b, hs 0, ZMod.val_zero] at hs0
      simp only [rowTupleEqAt, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨hp0, hq0⟩, hr0⟩, hs0⟩
    have hnot_ab : ¬ ((a₀ = 1 ∧ b₀ = 0) ∨ (a₀ = ℓ - 1 ∧ b₀ = 0)) := by
      rintro (⟨ha1, hb0⟩ | ⟨ha1, hb0⟩)
      · apply hnot; left
        refine ⟨?_, ?_⟩
        · rw [← ZMod.natCast_zmod_val (a : ZMod ℓ)]; change (a₀ : ZMod ℓ) = 1; rw [ha1]; simp
        · rw [← ZMod.natCast_zmod_val b]; change (b₀ : ZMod ℓ) = 0; rw [hb0]; simp
      · apply hnot; right
        refine ⟨?_, ?_⟩
        · rw [← ZMod.natCast_zmod_val (a : ZMod ℓ)]; change (a₀ : ZMod ℓ) = -1
          rw [ha1]; exact zmod_natCast_neg_one hℓ
        · rw [← ZMod.natCast_zmod_val b]; change (b₀ : ZMod ℓ) = 0; rw [hb0]; simp
    simp only [checkOrderedAffineStabList, hlenp, List.all_eq_true, List.mem_range] at hchk
    have hb_chk := hchk b₀ hb₀_lt
    rw [h0] at hb_chk
    simp only [↓reduceIte, List.all_eq_true, List.mem_filter, List.mem_range, beq_iff_eq,
      Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at hb_chk
    rcases hb_chk a₀ ⟨ha₀_lt, hgcd⟩ with (⟨ha1, hb0⟩ | ⟨ha1, hb0⟩) | ⟨j, hjlt, hjne⟩
    · exact hnot_ab (Or.inl ⟨ha1, hb0⟩)
    · exact hnot_ab (Or.inr ⟨ha1, hb0⟩)
    · have hval : ((a : ZMod ℓ) * (j : ZMod ℓ) + b).val = (a₀ * j + b₀) % ℓ := by
        rw [ZMod.val_add, ZMod.val_mul, ZMod.val_natCast_of_lt hjlt, Nat.mod_add_mod]
      have hpj := hpa (j : ZMod ℓ)
      have hqj := hqa (j : ZMod ℓ)
      have hrj := hra (j : ZMod ℓ)
      have hsj := hsa (j : ZMod ℓ)
      rw [hp, hp, hval, ZMod.val_natCast_of_lt hjlt] at hpj
      rw [hq, hq, hval, ZMod.val_natCast_of_lt hjlt] at hqj
      rw [hr, hr, hval, ZMod.val_natCast_of_lt hjlt] at hrj
      rw [hs, hs, hval, ZMod.val_natCast_of_lt hjlt] at hsj
      have htrue : rowTupleEqAt pl ql rl sl ((a₀ * j + b₀) % ℓ) j = true := by
        simp only [rowTupleEqAt, Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨⟨hpj, hqj⟩, hrj⟩, hsj⟩
      rw [htrue] at hjne
      cases hjne
  · rintro (⟨ha1, hb0⟩ | ⟨ha1, hb0⟩)
    · rw [ha1, hb0]
      refine ⟨fun j ↦ by simp, fun j ↦ by simp, fun j ↦ by simp, fun j ↦ by simp⟩
    · rw [ha1, hb0]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
        simp only [neg_one_mul, add_zero]
      · exact hep j
      · exact heq j
      · exact her j
      · exact hes j

/-- Executable Boolean check that no affine map `j ↦ a * j + b` and sign `sgn ∈ {1, -1}` maps
`y` onto `x`. -/
@[expose] def checkNoAffineCompPair (x y : List ℤ) : Bool :=
  let ℓ := x.length
  let units := (List.range ℓ).filter fun a ↦ Nat.gcd a ℓ == 1
  (List.range ℓ).all fun b ↦
    ([1, -1] : List ℤ).all fun sgn ↦
      if x.getD b 0 == sgn * y.getD 0 0 then
        units.all fun a ↦
          (List.range ℓ).any fun j ↦ x.getD ((a * j + b) % ℓ) 0 != sgn * y.getD j 0
      else true

private lemma no_affine_comp_of_check {ℓ : ℕ} [NeZero ℓ] {x y : ZMod ℓ → ℤ} {xl yl : List ℤ}
    (hlenx : xl.length = ℓ)
    (hx : ∀ j : ZMod ℓ, x j = xl.getD j.val 0) (hy : ∀ j : ZMod ℓ, y j = yl.getD j.val 0)
    (hchk : checkNoAffineCompPair xl yl = true) :
    ∀ (a : (ZMod ℓ)ˣ) (b : ZMod ℓ) (sgn : ℤ),
      sgn = 1 ∨ sgn = -1 →
      ¬ (∀ j : ZMod ℓ, x ((a : ZMod ℓ) * j + b) = sgn * y j) := by
  intro a b sgn hsgn h
  let a₀ := (a : ZMod ℓ).val
  let b₀ := b.val
  have ha₀_lt : a₀ < ℓ := (a : ZMod ℓ).val_lt
  have hb₀_lt : b₀ < ℓ := b.val_lt
  have hgcd : Nat.gcd a₀ ℓ = 1 := (ZMod.val_coe_unit_coprime a).gcd_eq_one
  have h0_eq : xl.getD b₀ 0 = sgn * yl.getD 0 0 := by
    have h0 := h 0
    simp only [mul_zero, zero_add] at h0
    rw [hx b, hy 0, ZMod.val_zero] at h0
    exact h0
  simp only [checkNoAffineCompPair, hlenx, List.all_eq_true, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hchk
  have hb_chk := hchk b₀ hb₀_lt sgn hsgn
  have hbeq : (xl.getD b₀ 0 == sgn * yl.getD 0 0) = true := beq_iff_eq.mpr h0_eq
  simp only [hbeq, ↓reduceIte] at hb_chk
  simp only [List.all_eq_true, List.mem_filter, List.mem_range, beq_iff_eq, List.any_eq_true,
    bne_iff_ne] at hb_chk
  obtain ⟨j, hjlt, hjne⟩ := hb_chk a₀ ⟨ha₀_lt, hgcd⟩
  have hval : ((a : ZMod ℓ) * (j : ZMod ℓ) + b).val = (a₀ * j + b₀) % ℓ := by
    rw [ZMod.val_add, ZMod.val_mul, ZMod.val_natCast_of_lt hjlt, Nat.mod_add_mod]
  have hj := h (j : ZMod ℓ)
  rw [hx, hy, hval, ZMod.val_natCast_of_lt hjlt] at hj
  exact hjne hj

private lemma no_affine_comp_symm {ℓ : ℕ} {x y : ZMod ℓ → ℤ}
    (hno : ∀ (a : (ZMod ℓ)ˣ) (b : ZMod ℓ) (sgn : ℤ),
      sgn = 1 ∨ sgn = -1 → ¬ (∀ j : ZMod ℓ, x ((a : ZMod ℓ) * j + b) = sgn * y j)) :
    ∀ (a : (ZMod ℓ)ˣ) (b : ZMod ℓ) (sgn : ℤ),
      sgn = 1 ∨ sgn = -1 → ¬ (∀ j : ZMod ℓ, y ((a : ZMod ℓ) * j + b) = sgn * x j) := by
  intro a b sgn hsgn h
  apply hno a⁻¹ (-((a⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * b) sgn hsgn
  intro j
  have hpt := h (((a⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * j + -((a⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * b)
  have harg : (a : ZMod ℓ) *
      (((a⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * j + -((a⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * b) + b = j := by
    calc (a : ZMod ℓ) *
          (((a⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * j + -((a⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * b) + b
        = ((a * a⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * j -
            ((a * a⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * b + b := by
            rw [Units.val_mul]; ring
      _ = 1 * j - 1 * b + b := by rw [mul_inv_cancel, Units.val_one]
      _ = j := by ring
  rw [harg] at hpt
  rcases hsgn with rfl | rfl <;> omega

/-- Equivalence between row-level affine±1 equivalence and negative-support block equivalence up
to complementation on `ZMod ℓ`. -/
theorem affine_or_compl_blocks_iff {ℓ : ℕ} [NeZero ℓ] {x y : ZMod ℓ → ℤ}
    (hx : ∀ j, x j = 1 ∨ x j = -1) (hy : ∀ j, y j = 1 ∨ y j = -1)
    (a : (ZMod ℓ)ˣ) (b : ZMod ℓ) :
    (Finset.negSupportFinset x =
        (Finset.negSupportFinset y).image (fun j ↦ (a : ZMod ℓ) * j + b) ∨
      Finset.negSupportFinset x =
        (Finset.negSupportFinset y)ᶜ.image (fun j ↦ (a : ZMod ℓ) * j + b)) ↔
      ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧
        ∀ j : ZMod ℓ, x ((a : ZMod ℓ) * j + b) = sgn * y j := by
  let f : ZMod ℓ → ZMod ℓ := fun j ↦ (a : ZMod ℓ) * j + b
  have hf_bij : Function.Bijective f := by
    refine ⟨fun j₁ j₂ h ↦ ?_, fun k ↦ ⟨((a⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * (k - b), ?_⟩⟩
    · have hmul : (a : ZMod ℓ) * j₁ = (a : ZMod ℓ) * j₂ := add_right_cancel h
      have hinv := congrArg (((a⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * ·) hmul
      simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using hinv
    · dsimp only [f]
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, sub_add_cancel]
  constructor
  · rintro (heq | heq)
    · refine ⟨1, Or.inl rfl, fun j ↦ ?_⟩
      have hmem : f j ∈ Finset.negSupportFinset x ↔ j ∈ Finset.negSupportFinset y := by
        rw [heq, Finset.mem_image]
        exact ⟨fun ⟨k, hk, hfk⟩ ↦ (hf_bij.1 hfk) ▸ hk, fun hj ↦ ⟨j, hj, rfl⟩⟩
      simp only [Finset.mem_negSupportFinset] at hmem
      change x (f j) = 1 * y j
      rcases hx (f j) with h1 | h1 <;> rcases hy j with h2 | h2 <;> simp_all
    · refine ⟨-1, Or.inr rfl, fun j ↦ ?_⟩
      have hmem : f j ∈ Finset.negSupportFinset x ↔ j ∈ (Finset.negSupportFinset y)ᶜ := by
        rw [heq, Finset.mem_image]
        exact ⟨fun ⟨k, hk, hfk⟩ ↦ (hf_bij.1 hfk) ▸ hk, fun hj ↦ ⟨j, hj, rfl⟩⟩
      simp only [Finset.mem_compl, Finset.mem_negSupportFinset] at hmem
      change x (f j) = -1 * y j
      rcases hx (f j) with h1 | h1 <;> rcases hy j with h2 | h2 <;> simp_all
  · rintro ⟨sgn, hsgn, hrow⟩
    rcases hsgn with rfl | rfl
    · left
      ext k
      obtain ⟨j, rfl⟩ := hf_bij.2 k
      rw [Finset.mem_image]
      have hj_eq : x (f j) = y j := by simpa [f] using hrow j
      refine ⟨fun hk ↦ ⟨j, ?_, rfl⟩, fun ⟨j', hj', hjj'⟩ ↦ ?_⟩
      · simp only [Finset.mem_negSupportFinset] at hk ⊢
        exact hj_eq ▸ hk
      · rw [hf_bij.1 hjj'] at hj'
        simp only [Finset.mem_negSupportFinset] at hj' ⊢
        exact hj_eq.symm ▸ hj'
    · right
      ext k
      obtain ⟨j, rfl⟩ := hf_bij.2 k
      rw [Finset.mem_image]
      have hj_eq : x (f j) = -y j := by simpa [f] using hrow j
      refine ⟨fun hk ↦ ⟨j, ?_, rfl⟩, fun ⟨j', hj', hjj'⟩ ↦ ?_⟩
      · simp only [Finset.mem_compl, Finset.mem_negSupportFinset] at hk ⊢
        rcases hy j with h2 | h2 <;> simp [hj_eq, h2] at hk ⊢
      · rw [hf_bij.1 hjj'] at hj'
        simp only [Finset.mem_compl, Finset.mem_negSupportFinset] at hj' ⊢
        rcases hy j with h2 | h2 <;> simp [hj_eq, h2] at hj' ⊢

/-- Helper deriving pairwise block non-equivalence (even after complementation) from row-level
affine+complement non-equivalence. -/
theorem not_affine_or_compl_blocks_of_no_affine_comp {ℓ : ℕ} [NeZero ℓ] {x y : ZMod ℓ → ℤ}
    (hx : ∀ j, x j = 1 ∨ x j = -1) (hy : ∀ j, y j = 1 ∨ y j = -1)
    (hno : ∀ (a : (ZMod ℓ)ˣ) (b : ZMod ℓ) (sgn : ℤ),
      sgn = 1 ∨ sgn = -1 → ¬ (∀ j : ZMod ℓ, x ((a : ZMod ℓ) * j + b) = sgn * y j))
    (a : (ZMod ℓ)ˣ) (b : ZMod ℓ) :
    Finset.negSupportFinset x ≠
        (Finset.negSupportFinset y).image (fun j ↦ (a : ZMod ℓ) * j + b) ∧
      Finset.negSupportFinset x ≠
        (Finset.negSupportFinset y)ᶜ.image (fun j ↦ (a : ZMod ℓ) * j + b) := by
  have hiff := affine_or_compl_blocks_iff hx hy a b
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨sgn, hsgn, hrow⟩ := hiff.mp (Or.inl h)
    exact hno a b sgn hsgn hrow
  · obtain ⟨sgn, hsgn, hrow⟩ := hiff.mp (Or.inr h)
    exact hno a b sgn hsgn hrow

/-- Soundness of the six upper-triangular `checkNoAffineCompPair` checks: no two distinct rows
among `r0, r1, r2, r3` are affinely equivalent even up to sign complementation. -/
theorem no_affine_comp_pairwise_of_checks {ℓ : ℕ} [NeZero ℓ] {r0 r1 r2 r3 : ZMod ℓ → ℤ}
    {l0 l1 l2 l3 : List ℤ}
    (hl0 : l0.length = ℓ) (hl1 : l1.length = ℓ) (hl2 : l2.length = ℓ)
    (hr0 : ∀ j, r0 j = l0.getD j.val 0) (hr1 : ∀ j, r1 j = l1.getD j.val 0)
    (hr2 : ∀ j, r2 j = l2.getD j.val 0) (hr3 : ∀ j, r3 j = l3.getD j.val 0)
    (h01 : checkNoAffineCompPair l0 l1 = true) (h02 : checkNoAffineCompPair l0 l2 = true)
    (h03 : checkNoAffineCompPair l0 l3 = true) (h12 : checkNoAffineCompPair l1 l2 = true)
    (h13 : checkNoAffineCompPair l1 l3 = true) (h23 : checkNoAffineCompPair l2 l3 = true) :
    let rows : Fin 4 → ZMod ℓ → ℤ := ![r0, r1, r2, r3]
    ∀ (u v : Fin 4), u ≠ v → ∀ (a : (ZMod ℓ)ˣ) (b : ZMod ℓ) (sgn : ℤ),
      sgn = 1 ∨ sgn = -1 → ¬ (∀ j : ZMod ℓ, rows u ((a : ZMod ℓ) * j + b) = sgn * rows v j) := by
  intro rows u v huv a b sgn hsgn
  have p01 := no_affine_comp_of_check hl0 hr0 hr1 h01
  have p02 := no_affine_comp_of_check hl0 hr0 hr2 h02
  have p03 := no_affine_comp_of_check hl0 hr0 hr3 h03
  have p12 := no_affine_comp_of_check hl1 hr1 hr2 h12
  have p13 := no_affine_comp_of_check hl1 hr1 hr3 h13
  have p23 := no_affine_comp_of_check hl2 hr2 hr3 h23
  fin_cases u <;> fin_cases v
  · exact False.elim (huv rfl)
  · exact p01 a b sgn hsgn
  · exact p02 a b sgn hsgn
  · exact p03 a b sgn hsgn
  · exact no_affine_comp_symm p01 a b sgn hsgn
  · exact False.elim (huv rfl)
  · exact p12 a b sgn hsgn
  · exact p13 a b sgn hsgn
  · exact no_affine_comp_symm p02 a b sgn hsgn
  · exact no_affine_comp_symm p12 a b sgn hsgn
  · exact False.elim (huv rfl)
  · exact p23 a b sgn hsgn
  · exact no_affine_comp_symm p03 a b sgn hsgn
  · exact no_affine_comp_symm p13 a b sgn hsgn
  · exact no_affine_comp_symm p23 a b sgn hsgn
  · exact False.elim (huv rfl)

/-- Pairwise non-equivalence of the four negative-support blocks `Finset.negSupportFinset (rows u)`
even after complementation, derived from row-level pairwise affine+complement non-equivalence. -/
theorem no_affine_or_compl_blocks_pairwise_of_checks {ℓ : ℕ} [NeZero ℓ]
    {r0 r1 r2 r3 : ZMod ℓ → ℤ}
    (hs0 : ∀ j, r0 j = 1 ∨ r0 j = -1) (hs1 : ∀ j, r1 j = 1 ∨ r1 j = -1)
    (hs2 : ∀ j, r2 j = 1 ∨ r2 j = -1) (hs3 : ∀ j, r3 j = 1 ∨ r3 j = -1)
    (hno : let rows : Fin 4 → ZMod ℓ → ℤ := ![r0, r1, r2, r3]
      ∀ (u v : Fin 4), u ≠ v → ∀ (a : (ZMod ℓ)ˣ) (b : ZMod ℓ) (sgn : ℤ),
        sgn = 1 ∨ sgn = -1 → ¬ (∀ j : ZMod ℓ, rows u ((a : ZMod ℓ) * j + b) = sgn * rows v j)) :
    let blocks : Fin 4 → Finset (ZMod ℓ) :=
      ![Finset.negSupportFinset r0, Finset.negSupportFinset r1,
        Finset.negSupportFinset r2, Finset.negSupportFinset r3]
    ∀ (u v : Fin 4), u ≠ v → ∀ (a : (ZMod ℓ)ˣ) (b : ZMod ℓ),
      blocks u ≠ (blocks v).image (fun j ↦ (a : ZMod ℓ) * j + b) ∧
        blocks u ≠ (blocks v)ᶜ.image (fun j ↦ (a : ZMod ℓ) * j + b) := by
  intro blocks u v huv a b
  have hsign : ∀ w : Fin 4, ∀ j : ZMod ℓ, ![r0, r1, r2, r3] w j = 1 ∨ ![r0, r1, r2, r3] w j = -1 :=
    fun w ↦ by fin_cases w <;> simp [hs0, hs1, hs2, hs3]
  have hblk : ∀ w : Fin 4, blocks w = Finset.negSupportFinset (![r0, r1, r2, r3] w) := fun w ↦ by
    fin_cases w <;> rfl
  rw [hblk u, hblk v]
  exact not_affine_or_compl_blocks_of_no_affine_comp (hsign u) (hsign v) (hno u v huv) a b

/-- Sum of `d` strided entries of `rl` starting at `m` with step `p`. -/
@[expose] def strideSum : ℕ → ℕ → ℕ → List ℤ → ℤ
  | 0, _, _, _ => 0
  | d + 1, p, m, rl => rl.getD (m + d * p) 0 + strideSum d p m rl

/-- Half-compressed length-`p` integer list of a length-`d * p` row list `rl`. -/
@[expose] def compRowList (d p : ℕ) (rl : List ℤ) : List ℤ :=
  (List.range p).map fun m ↦ strideSum d p m rl / 2

/-- Length of `compRowList d p rl` equals `p`. -/
theorem compRowList_length (d p : ℕ) (rl : List ℤ) :
    (compRowList d p rl).length = p := by
  simp [compRowList]

private lemma strideSum_eq_sum_fin : ∀ (d p m : ℕ) (rl : List ℤ),
    strideSum d p m rl = ∑ t : Fin d, rl.getD (m + t.val * p) 0
  | 0, _, _, _ => by simp [strideSum]
  | d + 1, p, m, rl => by
    rw [strideSum, strideSum_eq_sum_fin d p m rl, Fin.sum_univ_castSucc, add_comm]
    rfl

/-- Pointwise agreement between `ZMod.halfIntCompress hd row` and `compRowList d (ℓ / d) rl`. -/
theorem halfIntCompress_eq_compRowList_getD {ℓ d : ℕ} [NeZero ℓ] [NeZero (ℓ / d)]
    (hd : d ∣ ℓ) {row : ZMod ℓ → ℤ} {rl : List ℤ}
    (hrow : ∀ j : ZMod ℓ, row j = rl.getD j.val 0) (m : ZMod (ℓ / d)) :
    ZMod.halfIntCompress hd row m = (compRowList d (ℓ / d) rl).getD m.val 0 := by
  have hm : m.val < ℓ / d := m.val_lt
  have hm_range : m.val < (List.range (ℓ / d)).length := by simpa using hm
  rw [ZMod.halfIntCompress_apply, ZMod.cyclicPeriodize_apply, compRowList,
    getD_map_of_lt (a₀ := 0) _ _ hm_range]
  have hrange : (List.range (ℓ / d)).getD m.val 0 = m.val := by
    rw [getD_eq_getElem_lt _ 0 hm_range, List.getElem_range]
  rw [hrange, strideSum_eq_sum_fin]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hrow]
  have hmul_lt : m.val + t.val * (ℓ / d) < ℓ := by
    have hdiv : d * (ℓ / d) = ℓ := Nat.mul_div_cancel' hd
    have ht : (t.val + 1) * (ℓ / d) ≤ d * (ℓ / d) := Nat.mul_le_mul_right _ t.isLt
    have : t.val * (ℓ / d) + (ℓ / d) ≤ ℓ := by
      simpa only [Nat.add_mul, Nat.one_mul, hdiv] using ht
    omega
  have hval : ((m.val : ZMod ℓ) + (t.val : ZMod ℓ) * ((ℓ / d : ℕ) : ZMod ℓ)).val =
      m.val + t.val * (ℓ / d) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast_of_lt hmul_lt]
  rw [hval]

/-- Executable Boolean check that the multiplicative stabilizer of `cl` in `(ZMod p)ˣ` is contained
in `{1, -1}`. -/
@[expose] def checkMulStabList (p : ℕ) (cl : List ℤ) : Bool :=
  let units := (List.range p).filter fun a ↦ Nat.gcd a p == 1
  units.all fun a ↦
    (a == 1 || a == p - 1) ||
      (List.range p).any fun m ↦ cl.getD ((a * m) % p) 0 != cl.getD m 0

/-- Soundness of `checkMulStabList`: the multiplicative stabilizer of a `Function.Even` sequence `z`
in `(ZMod p)ˣ` is `{1, -1}`. -/
theorem mul_stab_of_check {p : ℕ} [NeZero p] (hp : 2 ≤ p) {z : ZMod p → ℤ} {cl : List ℤ}
    (hz : ∀ m : ZMod p, z m = cl.getD m.val 0) (heven : Function.Even z)
    (hchk : checkMulStabList p cl = true) :
    ∀ a : (ZMod p)ˣ,
      (∀ m : ZMod p, z ((a : ZMod p) * m) = z m) ↔
        (a : ZMod p) = 1 ∨ (a : ZMod p) = -1 := by
  intro a
  constructor
  · intro hstab
    by_contra hnot
    let a₀ := (a : ZMod p).val
    have ha₀_lt : a₀ < p := (a : ZMod p).val_lt
    have hgcd : Nat.gcd a₀ p = 1 := (ZMod.val_coe_unit_coprime a).gcd_eq_one
    have hnot_a : ¬ (a₀ = 1 ∨ a₀ = p - 1) := by
      rintro (ha1 | ha1)
      · apply hnot; left
        rw [← ZMod.natCast_zmod_val (a : ZMod p)]; change (a₀ : ZMod p) = 1; rw [ha1]; simp
      · apply hnot; right
        rw [← ZMod.natCast_zmod_val (a : ZMod p)]; change (a₀ : ZMod p) = -1
        rw [ha1]; exact zmod_natCast_neg_one hp
    simp only [checkMulStabList, List.all_eq_true, List.mem_filter, List.mem_range, beq_iff_eq,
      Bool.or_eq_true, List.any_eq_true, bne_iff_ne] at hchk
    rcases hchk a₀ ⟨ha₀_lt, hgcd⟩ with (ha1 | ha1) | ⟨m, hmlt, hmne⟩
    · exact hnot_a (Or.inl ha1)
    · exact hnot_a (Or.inr ha1)
    · have hm := hstab (m : ZMod p)
      have hval : ((a : ZMod p) * (m : ZMod p)).val = (a₀ * m) % p := by
        rw [ZMod.val_mul, ZMod.val_natCast_of_lt hmlt]
      rw [hz, hz, hval, ZMod.val_natCast_of_lt hmlt] at hm
      exact hmne hm
  · rintro (ha1 | ha1) m
    · rw [ha1, one_mul]
    · rw [ha1, neg_one_mul]
      exact heven m

/-- Multiset of nonzero-residue fiber cardinalities of `z : ZMod p → ℤ` computed from `cl.drop 1`.
-/
theorem multiset_nonzero_counts_of_list {p : ℕ} [NeZero p] (hp : 1 ≤ p)
    {z : ZMod p → ℤ} {cl : List ℤ} (hcl : cl.length = p)
    (hz : ∀ m : ZMod p, z m = cl.getD m.val 0) :
    ((Finset.image z ((Finset.univ : Finset (ZMod p)).erase 0)).val.map fun v ↦
        #(((Finset.univ : Finset (ZMod p)).erase 0).filter fun m ↦ z m = v)) =
      (((cl.drop 1).dedup.map (cl.drop 1).count : List ℕ) : Multiset ℕ) := by
  let nzFin : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  let nzIdx : List (ZMod p) := (List.range (p - 1)).map fun k ↦ ((k + 1 : ℕ) : ZMod p)
  have hnodup : nzIdx.Nodup := by
    refine (List.nodup_map_iff_inj_on List.nodup_range).mpr ?_
    intro k₁ hk₁ k₂ hk₂ heq
    rw [List.mem_range] at hk₁ hk₂
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    omega
  have htoFinset : nzIdx.toFinset = nzFin := by
    ext m
    simp only [nzIdx, nzFin, List.mem_toFinset, List.mem_map, List.mem_range,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨k, hk, rfl⟩ h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      omega
    · intro hm0
      have hm_pos : 0 < m.val := Nat.pos_of_ne_zero fun hv ↦ hm0 ((ZMod.val_eq_zero m).mp hv)
      refine ⟨m.val - 1, by have := m.val_lt; omega, ?_⟩
      rw [show m.val - 1 + 1 = m.val from by omega, ZMod.natCast_zmod_val]
  have hval_nz : nzFin.val = (nzIdx : Multiset (ZMod p)) := by
    rw [← htoFinset, List.toFinset_val, hnodup.dedup]
  have hmap_eq : nzIdx.map z = cl.drop 1 := by
    refine List.ext_getElem (by simp [nzIdx, hcl]) fun k hk1 hk2 ↦ ?_
    have hklt : k < p - 1 := by simpa [nzIdx] using hk1
    simp only [nzIdx, List.getElem_map, List.getElem_range]
    rw [hz, ZMod.val_natCast_of_lt (by omega), List.getElem_drop,
      ← getD_eq_getElem_lt cl 0 (by omega)]
    exact congrArg (fun idx ↦ cl.getD idx 0) (Nat.add_comm k 1)
  have hmset_eq : nzFin.val.map z = ((cl.drop 1 : List ℤ) : Multiset ℤ) := by
    rw [hval_nz, Multiset.map_coe, hmap_eq]
  have himg_val : (Finset.image z nzFin).val = (((cl.drop 1).dedup : List ℤ) : Multiset ℤ) := by
    have himg : Finset.image z nzFin = (nzFin.val.map z).toFinset := by
      ext v
      simp only [Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val]
    rw [himg, hmset_eq, Multiset.toFinset_val, Multiset.coe_dedup]
  have hcnt : ∀ v : ℤ, #(nzFin.filter fun m ↦ z m = v) = (cl.drop 1).count v := by
    intro v
    have hfilt :
        nzFin.filter (fun m ↦ z m = v) = (nzIdx.filter fun m ↦ decide (z m = v)).toFinset := by
      ext m
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      rw [← List.mem_toFinset, htoFinset]
    rw [hfilt, List.toFinset_card_of_nodup (hnodup.filter _), ← List.countP_eq_length_filter]
    have hcnt' : (nzIdx.countP fun m ↦ decide (z m = v)) = (nzIdx.map z).count v := by
      induction nzIdx with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.countP_cons, List.count_cons, ih]
        by_cases hav : z a = v
        · simp [hav]
        · simp [hav]
    rw [hcnt', hmap_eq]
  rw [himg_val, Multiset.map_coe, List.map_congr_left fun v _ ↦ hcnt v]

private lemma zmod_natCast_ne_zero_of_pos_lt {p n : ℕ} (hpos : 0 < n) (hlt : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro h0
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
  omega

private lemma not_one_char_of_sq_witness {d ℓ : ℕ} [NeZero ℓ] [NeZero (ℓ / d)]
    (hd : d ∣ ℓ) {r : ZMod ℓ → ℤ} {rl : List ℤ}
    (hr : ∀ j : ZMod ℓ, r j = rl.getD j.val 0)
    (u₀ c₀ : ℕ) (hu0_pos : 0 < u₀) (hu0_lt : u₀ < ℓ / d)
    (hcop : Nat.Coprime c₀ (ℓ / d))
    (hne : (compRowList d (ℓ / d) rl).getD u₀ 0 ≠
      (compRowList d (ℓ / d) rl).getD ((u₀ * c₀ ^ 2) % (ℓ / d)) 0)
    (χ : ZMod (ℓ / d) → ℤ)
    (hχ : ∀ u v : ZMod (ℓ / d), u ≠ 0 → v ≠ 0 → (IsSquare u ↔ IsSquare v) → χ u = χ v)
    (α β : ℚ) :
    ¬ ∀ m : ZMod (ℓ / d), m ≠ 0 →
      (ZMod.halfIntCompress hd r m : ℚ) = α + β * (χ m : ℚ) := by
  intro h
  let p := ℓ / d
  let u : ZMod p := (u₀ : ZMod p)
  let c : (ZMod p)ˣ := ZMod.unitOfCoprime c₀ hcop
  let v : ZMod p := ((u₀ * c₀ ^ 2 : ℕ) : ZMod p)
  have hc_val : (c : ZMod p) = (c₀ : ZMod p) := ZMod.coe_unitOfCoprime c₀ hcop
  have hv_mul : v = u * (c : ZMod p) ^ 2 := by
    simp [u, v, hc_val, Nat.cast_mul, Nat.cast_pow]
  have hu0 : u ≠ 0 := zmod_natCast_ne_zero_of_pos_lt hu0_pos hu0_lt
  have hv0 : v ≠ 0 := by
    intro hvz
    apply hu0
    calc u = u * 1 := (mul_one u).symm
      _ = u * ((c * c⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by simp
      _ = (u * (c : ZMod p) ^ 2) * ((c⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by
          rw [Units.val_mul]; ring
      _ = v * ((c⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by rw [hv_mul]
      _ = 0 := by rw [hvz, zero_mul]
  have hsq : IsSquare u ↔ IsSquare v := by
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w * (c : ZMod p), ?_⟩
      rw [hv_mul, hw]
      ring
    · rintro ⟨w, hw⟩
      refine ⟨w * ((c⁻¹ : (ZMod p)ˣ) : ZMod p), ?_⟩
      have hcalc : w * ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * (w * ((c⁻¹ : (ZMod p)ˣ) : ZMod p)) =
          (w * w) * ((c⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by ring
      rw [hcalc, ← hw, hv_mul]
      calc u = u * ((c * c⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by simp
        _ = u * (c : ZMod p) ^ 2 * ((c⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by
            rw [Units.val_mul]; ring
  have hχuv := hχ u v hu0 hv0 hsq
  have hzu := h u hu0
  have hzv := h v hv0
  rw [hχuv, ← hzv] at hzu
  have hzeq := Int.cast_injective hzu
  rw [halfIntCompress_eq_compRowList_getD hd hr u,
    halfIntCompress_eq_compRowList_getD hd hr v,
    show u.val = u₀ from ZMod.val_natCast_of_lt hu0_lt,
    show v.val = (u₀ * c₀ ^ 2) % (ℓ / d) from ZMod.val_natCast _ _] at hzeq
  exact hne hzeq

/-- Executable check that `(u, (u * c^2) % p)` witnesses two distinct values in the same
quadratic-residue class of `compRowList d p rl`. -/
@[expose] def checkSqWitness (d p u c : ℕ) (rl : List ℤ) : Bool :=
  0 < u && u < p && Nat.gcd c p == 1 &&
    (compRowList d p rl).getD u 0 != (compRowList d p rl).getD ((u * c ^ 2) % p) 0

/-- Executable witness check across all four compressed Gray rows of `(stA, stB)`. -/
@[expose] def checkNotOneChar4 (d ℓ : ℕ) (stA stB : StringTree)
    (u₀ c₀ u₁ c₁ u₂ c₂ u₃ c₃ : ℕ) : Bool :=
  checkSqWitness d (ℓ / d) u₀ c₀ (posRowList stA) &&
    checkSqWitness d (ℓ / d) u₁ c₁ (negRowList stA) &&
    checkSqWitness d (ℓ / d) u₂ c₂ (posRowList stB) &&
    checkSqWitness d (ℓ / d) u₃ c₃ (negRowList stB)

private lemma not_one_char_of_checkSqWitness {d ℓ : ℕ} [NeZero ℓ] [NeZero (ℓ / d)]
    (hd : d ∣ ℓ) {r : ZMod ℓ → ℤ} {rl : List ℤ}
    (hr : ∀ j : ZMod ℓ, r j = rl.getD j.val 0) (u c : ℕ)
    (hchk : checkSqWitness d (ℓ / d) u c rl = true) (χ : ZMod (ℓ / d) → ℤ)
    (hχ : ∀ u' v' : ZMod (ℓ / d), u' ≠ 0 → v' ≠ 0 → (IsSquare u' ↔ IsSquare v') → χ u' = χ v')
    (α β : ℚ) :
    ¬ ∀ m : ZMod (ℓ / d), m ≠ 0 →
      (ZMod.halfIntCompress hd r m : ℚ) = α + β * (χ m : ℚ) := by
  simp only [checkSqWitness, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  rcases hchk with ⟨⟨⟨hu0, hu1⟩, hcop⟩, hne⟩
  exact not_one_char_of_sq_witness hd hr u c hu0 hu1 hcop hne χ hχ α β

/-- Soundness of `checkNotOneChar4`: rules out `α + β * χ m` for all four compressed Gray rows
whenever `χ` is invariant under quadratic-residue equivalence on `(ZMod (ℓ / d)) \ {0}`. -/
theorem not_one_char_four_rows {d ℓ : ℕ} [NeZero ℓ] [NeZero (ℓ / d)]
    (hd : d ∣ ℓ)
    {stA stB : StringTree} (hlenA : stA.toDigitTree.length = ℓ) (hlenB : stB.toDigitTree.length = ℓ)
    (u₀ c₀ u₁ c₁ u₂ c₂ u₃ c₃ : ℕ)
    (hchk : checkNotOneChar4 d ℓ stA stB u₀ c₀ u₁ c₁ u₂ c₂ u₃ c₃ = true)
    (χ : ZMod (ℓ / d) → ℤ)
    (hχ : ∀ u v : ZMod (ℓ / d), u ≠ 0 → v ≠ 0 → (IsSquare u ↔ IsSquare v) → χ u = χ v)
    (α β : ℚ) :
    (¬ ∀ m : ZMod (ℓ / d), m ≠ 0 →
      (ZMod.halfIntCompress hd (ZMod.grayRowPos (seqOfDigits ℓ stA.toString)) m : ℚ) =
        α + β * (χ m : ℚ)) ∧
    (¬ ∀ m : ZMod (ℓ / d), m ≠ 0 →
      (ZMod.halfIntCompress hd (ZMod.grayRowNeg (seqOfDigits ℓ stA.toString)) m : ℚ) =
        α + β * (χ m : ℚ)) ∧
    (¬ ∀ m : ZMod (ℓ / d), m ≠ 0 →
      (ZMod.halfIntCompress hd (ZMod.grayRowPos (seqOfDigits ℓ stB.toString)) m : ℚ) =
        α + β * (χ m : ℚ)) ∧
    (¬ ∀ m : ZMod (ℓ / d), m ≠ 0 →
      (ZMod.halfIntCompress hd (ZMod.grayRowNeg (seqOfDigits ℓ stB.toString)) m : ℚ) =
        α + β * (χ m : ℚ)) := by
  simp only [checkNotOneChar4, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  exact ⟨not_one_char_of_checkSqWitness hd (grayRowPos_seqOfDigits_eq_getD stA hlenA)
      u₀ c₀ h0 χ hχ α β,
    not_one_char_of_checkSqWitness hd (grayRowNeg_seqOfDigits_eq_getD stA hlenA)
      u₁ c₁ h1 χ hχ α β,
    not_one_char_of_checkSqWitness hd (grayRowPos_seqOfDigits_eq_getD stB hlenB)
      u₂ c₂ h2 χ hχ α β,
    not_one_char_of_checkSqWitness hd (grayRowNeg_seqOfDigits_eq_getD stB hlenB)
      u₃ c₃ h3 χ hχ α β⟩

end Papers.arxiv_2609_04589
