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

public import Papers.arxiv_2609_04589.Reduction
public import Papers.arxiv_2609_04589.Pairs

/-!
# Exact Length-72 Reversible Midpoint Diophantine Census

Formalization of the complete 14-profile midpoint Diophantine census for normalized reversible
quaternary Legendre pairs of length `72` from Nikita Lebedev, *Quaternary Legendre Pairs of
Lengths 42, 46, 52, 58, 66, 72, and 80* (`arXiv:2609.04589`, Section 4, Table `\ref{tab:search}`):

Because `72 = 2 * 36` with `36 = 2 * 18`, reflection invariance (`Function.Even`) pairs the `36`
odd-index residues into `18` antipodal pairs, forcing every Gray row's odd-index sum to be divisible
by `4`. Combined with `gray_row_even_odd_sums` and `midpoint_equation`, this forces
`4 ∣ a_r + a_i`, `4 ∣ a_r - a_i`, `4 ∣ 2 - b_r - b_i`, and `4 ∣ b_r - b_i`, cutting the `148`
parity-only solutions of `4(a_r^2 + a_i^2) + (2b_r - 1)^2 + (2b_i - 1)^2 = 146` down to exact
count `14`, with exact power-spectral split counts `(128, 18) ↦ 4`, `(64, 82) ↦ 8`, `(0, 146) ↦ 2`.

## Main declarations

* `Papers.arxiv_2609_04589.IsRevMidpointProfile72`,
  `Papers.arxiv_2609_04589.isRevMidpointProfile72_def`,
  `Papers.arxiv_2609_04589.isRevMidpointProfile72_iff`
* `Papers.arxiv_2609_04589.revMidpointProfile72_of_normalized_rev_qlp`
* `Papers.arxiv_2609_04589.revMidpointProfile72_card`
* `Papers.arxiv_2609_04589.revMidpointProfile72_split_counts`
* `Papers.arxiv_2609_04589.revMidpointProfile72_admissible_splits`
* `Papers.arxiv_2609_04589.seq72_midpointProfile`

## Source correspondence

* `main.tex` (Section `\label{sec:searches}`, lines 363–364 and
  Table `\ref{tab:search}`, line 390): complete 14-profile length-`72` midpoint census and
  consistency of `(seqA72, seqB72)` (`(0, 4, 1, 5)`, split `(64, 82)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04589

open scoped BigOperators Finset ZMod

private lemma nat_card_subtype_eq_sum72 {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    Nat.card { x : α // P x } = ∑ x : α, if P x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- Signed labeled midpoint Diophantine profile `(a_r, a_i, b_r, b_i)` of a normalized reversible
length-`72` quaternary Legendre pair: `4(a_r^2 + a_i^2) + (2b_r - 1)^2 + (2b_i - 1)^2 = 146` with
`4 ∣ a_r + a_i`, `4 ∣ a_r - a_i`, `4 ∣ 2 - b_r - b_i`, and `4 ∣ b_r - b_i`. -/
def IsRevMidpointProfile72 (q : ℤ × ℤ × ℤ × ℤ) : Prop :=
  4 * (q.1 ^ 2 + q.2.1 ^ 2) + (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 146 ∧
    4 ∣ (q.1 + q.2.1) ∧ 4 ∣ (q.1 - q.2.1) ∧
    4 ∣ (2 - q.2.2.1 - q.2.2.2) ∧ 4 ∣ (q.2.2.1 - q.2.2.2)

/-- Definitional formula for `IsRevMidpointProfile72`. -/
theorem isRevMidpointProfile72_def (q : ℤ × ℤ × ℤ × ℤ) :
    IsRevMidpointProfile72 q =
      (4 * (q.1 ^ 2 + q.2.1 ^ 2) + (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 146 ∧
        4 ∣ (q.1 + q.2.1) ∧ 4 ∣ (q.1 - q.2.1) ∧
        4 ∣ (2 - q.2.2.1 - q.2.2.2) ∧ 4 ∣ (q.2.2.1 - q.2.2.2)) := by
  rfl

/-- Equivalence characterization of `IsRevMidpointProfile72`. -/
@[simp, grind =]
theorem isRevMidpointProfile72_iff (q : ℤ × ℤ × ℤ × ℤ) :
    IsRevMidpointProfile72 q ↔
      4 * (q.1 ^ 2 + q.2.1 ^ 2) + (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 146 ∧
        4 ∣ (q.1 + q.2.1) ∧ 4 ∣ (q.1 - q.2.1) ∧
        4 ∣ (2 - q.2.2.1 - q.2.2.2) ∧ 4 ∣ (q.2.2.1 - q.2.2.2) := by
  exact Iff.rfl

private lemma dvd_four_oddIndexSum_36 {x : ZMod 72 → ℤ} (hx : ∀ j, x j = 1 ∨ x j = -1)
    (he : Function.Even x) :
    4 ∣ ZMod.oddIndexSum 36 x := by
  let f : Fin 36 → ℤ := fun t ↦ x ((2 * t.val + 1 : ℕ) : ZMod 72)
  have hdef : ZMod.oddIndexSum 36 x = ∑ t : Fin 36, f t := ZMod.oddIndexSum_def 36 x
  have hsplit : ∑ t : Fin 36, f t =
      (∑ t : Fin 18, f ⟨t.val, by omega⟩) + ∑ t : Fin 18, f ⟨18 + t.val, by omega⟩ := by
    rw [← Equiv.sum_comp (finCongr (show 18 + 18 = 36 by decide)), Fin.sum_univ_add]
    rfl
  have hrev : (∑ t : Fin 18, f ⟨18 + t.val, by omega⟩) = ∑ t : Fin 18, f ⟨t.val, by omega⟩ := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hrevt : (Fin.revPerm t).val = 18 - (t.val + 1) := Fin.val_rev t
    have hidx : (Fin.revPerm t).val = 17 - t.val := by omega
    have hneg : ((2 * (18 + (Fin.revPerm t).val) + 1 : ℕ) : ZMod 72) =
        -((2 * t.val + 1 : ℕ) : ZMod 72) := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add]
      have h72 : 2 * (18 + (Fin.revPerm t).val) + 1 + (2 * t.val + 1) = 72 := by
        rw [hidx]; omega
      rw [h72, ZMod.natCast_self]
    change x ((2 * (18 + (Fin.revPerm t).val) + 1 : ℕ) : ZMod 72) =
      x ((2 * t.val + 1 : ℕ) : ZMod 72)
    rw [hneg, he]
  have hdouble : ZMod.oddIndexSum 36 x = 2 * ∑ t : Fin 18, f ⟨t.val, by omega⟩ := by
    rw [hdef, hsplit, hrev, two_mul]
  have hdvd2 : (2 : ℤ) ∣ ∑ t : Fin 18, f ⟨t.val, by omega⟩ := by
    have hadd : (∑ t : Fin 18, f ⟨t.val, by omega⟩) + 18 =
        ∑ t : Fin 18, (f ⟨t.val, by omega⟩ + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    have hsum2 : (2 : ℤ) ∣ ∑ t : Fin 18, (f ⟨t.val, by omega⟩ + 1) := by
      refine Finset.dvd_sum fun t _ ↦ ?_
      rcases hx ((2 * t.val + 1 : ℕ) : ZMod 72) with h1 | h1
      · exact ⟨1, by dsimp [f]; omega⟩
      · exact ⟨0, by dsimp [f]; omega⟩
    rw [← hadd] at hsum2
    have h18 : (2 : ℤ) ∣ 18 := ⟨9, by norm_num⟩
    exact (Int.dvd_add_left h18).mp hsum2
  rcases hdvd2 with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [hdouble, hk]
  ring

/-- Every normalized reversible quaternary Legendre pair `(A, B)` of length `72` has even-index
midpoint profile `((evenIndexSum 36 A).re, (evenIndexSum 36 A).im, (evenIndexSum 36 B).re,
(evenIndexSum 36 B).im)` satisfying `IsRevMidpointProfile72`. -/
theorem revMidpointProfile72_of_normalized_rev_qlp {A B : ZMod 72 → GaussianInt}
    (hqlp : ZMod.IsQuaternaryLegendrePair A B)
    (hA0 : (∑ j : ZMod 72, A j) = 0)
    (hB0 : (∑ j : ZMod 72, B j) = ⟨1, 1⟩)
    (hep : Function.Even (ZMod.grayRowPos A))
    (heq : Function.Even (ZMod.grayRowNeg A))
    (her : Function.Even (ZMod.grayRowPos B))
    (hes : Function.Even (ZMod.grayRowNeg B)) :
    IsRevMidpointProfile72
      ((ZMod.evenIndexSum 36 A).re, (ZMod.evenIndexSum 36 A).im,
        (ZMod.evenIndexSum 36 B).re, (ZMod.evenIndexSum 36 B).im) := by
  rw [isRevMidpointProfile72_iff]
  have heq_mid := midpoint_equation (m := 36) hqlp hA0 hB0
  norm_num at heq_mid
  have hsums := gray_row_even_odd_sums (m := 36) hA0 hB0
  have hbiA := gray_map_bijection.2 hqlp.mem_unitary_left
  have hbiB := gray_map_bijection.2 hqlp.mem_unitary_right
  have hp4 := dvd_four_oddIndexSum_36 hbiA.1 hep
  have hq4 := dvd_four_oddIndexSum_36 hbiA.2.1 heq
  have hr4 := dvd_four_oddIndexSum_36 hbiB.1 her
  have hs4 := dvd_four_oddIndexSum_36 hbiB.2.1 hes
  have hp_eq : ZMod.oddIndexSum 36 (ZMod.grayRowPos A) =
      -((ZMod.evenIndexSum 36 A).re + (ZMod.evenIndexSum 36 A).im) := by
    have := congrArg Prod.snd hsums.1
    dsimp only at this
    omega
  have hq_eq : ZMod.oddIndexSum 36 (ZMod.grayRowNeg A) =
      -((ZMod.evenIndexSum 36 A).re - (ZMod.evenIndexSum 36 A).im) := by
    have := congrArg Prod.snd hsums.2.1
    dsimp only at this
    omega
  have hr_eq : ZMod.oddIndexSum 36 (ZMod.grayRowPos B) =
      2 - (ZMod.evenIndexSum 36 B).re - (ZMod.evenIndexSum 36 B).im :=
    congrArg Prod.snd hsums.2.2.1
  have hs_eq : ZMod.oddIndexSum 36 (ZMod.grayRowNeg B) =
      -((ZMod.evenIndexSum 36 B).re - (ZMod.evenIndexSum 36 B).im) := by
    have := congrArg Prod.snd hsums.2.2.2
    dsimp only at this
    omega
  rw [hp_eq, dvd_neg] at hp4
  rw [hq_eq, dvd_neg] at hq4
  rw [hr_eq] at hr4
  rw [hs_eq, dvd_neg] at hs4
  exact ⟨heq_mid, hp4, hq4, hr4, hs4⟩

private def isAProfile72 (p : Fin 13 × Fin 13) (k : ℕ) : Bool :=
  let ar : ℤ := (p.1.val : ℤ) - 6
  let ai : ℤ := (p.2.val : ℤ) - 6
  (ar + ai) % 4 == 0 && (ar - ai) % 4 == 0 && ar.natAbs ^ 2 + ai.natAbs ^ 2 == k

private def isBProfile72 (r : Fin 12 × Fin 12) (m : ℕ) : Bool :=
  let br : ℤ := (r.1.val : ℤ) - 5
  let bi : ℤ := (r.2.val : ℤ) - 5
  (2 - br - bi) % 4 == 0 && (br - bi) % 4 == 0 &&
    (2 * br - 1).natAbs ^ 2 + (2 * bi - 1).natAbs ^ 2 == m

private lemma isAProfile72_iff (p : Fin 13 × Fin 13) (k : ℕ) :
    isAProfile72 p k = true ↔
      4 ∣ (((p.1.val : ℤ) - 6) + ((p.2.val : ℤ) - 6)) ∧
        4 ∣ (((p.1.val : ℤ) - 6) - ((p.2.val : ℤ) - 6)) ∧
        ((p.1.val : ℤ) - 6) ^ 2 + ((p.2.val : ℤ) - 6) ^ 2 = (k : ℤ) := by
  simp only [isAProfile72, Bool.and_eq_true, beq_iff_eq, and_assoc, ← Int.dvd_iff_emod_eq_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← Int.natCast_inj, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]

private lemma isBProfile72_iff (r : Fin 12 × Fin 12) (m : ℕ) :
    isBProfile72 r m = true ↔
      4 ∣ (2 - ((r.1.val : ℤ) - 5) - ((r.2.val : ℤ) - 5)) ∧
        4 ∣ (((r.1.val : ℤ) - 5) - ((r.2.val : ℤ) - 5)) ∧
        (2 * ((r.1.val : ℤ) - 5) - 1) ^ 2 + (2 * ((r.2.val : ℤ) - 5) - 1) ^ 2 = (m : ℤ) := by
  simp only [isBProfile72, Bool.and_eq_true, beq_iff_eq, and_assoc, ← Int.dvd_iff_emod_eq_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← Int.natCast_inj, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]

private lemma revMidpointProfile72_bounds {q : ℤ × ℤ × ℤ × ℤ} (hq : IsRevMidpointProfile72 q) :
    -6 ≤ q.1 ∧ q.1 ≤ 6 ∧ -6 ≤ q.2.1 ∧ q.2.1 ≤ 6 ∧
      -5 ≤ q.2.2.1 ∧ q.2.2.1 ≤ 6 ∧ -5 ≤ q.2.2.2 ∧ q.2.2.2 ≤ 6 ∧
      (q.1 ^ 2 + q.2.1 ^ 2).toNat < 37 := by
  rcases (isRevMidpointProfile72_iff q).mp hq with ⟨heq, _, _, _, _⟩
  have h1 : q.1 ^ 2 ≤ 36 := by
    nlinarith [sq_nonneg q.2.1, sq_nonneg (2 * q.2.2.1 - 1), sq_nonneg (2 * q.2.2.2 - 1)]
  have h2 : q.2.1 ^ 2 ≤ 36 := by
    nlinarith [sq_nonneg q.1, sq_nonneg (2 * q.2.2.1 - 1), sq_nonneg (2 * q.2.2.2 - 1)]
  have h3 : (2 * q.2.2.1 - 1) ^ 2 ≤ 146 := by
    nlinarith [sq_nonneg q.1, sq_nonneg q.2.1, sq_nonneg (2 * q.2.2.2 - 1)]
  have h4 : (2 * q.2.2.2 - 1) ^ 2 ≤ 146 := by
    nlinarith [sq_nonneg q.1, sq_nonneg q.2.1, sq_nonneg (2 * q.2.2.1 - 1)]
  have hA : q.1 ^ 2 + q.2.1 ^ 2 ≤ 36 := by
    nlinarith [sq_nonneg (2 * q.2.2.1 - 1), sq_nonneg (2 * q.2.2.2 - 1)]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith, by omega⟩

private def midpoint72SplitEquiv (k : ℕ) (hk : k < 37) :
    { q : ℤ × ℤ × ℤ × ℤ // IsRevMidpointProfile72 q ∧ q.1 ^ 2 + q.2.1 ^ 2 = (k : ℤ) } ≃
      { p : Fin 13 × Fin 13 // isAProfile72 p k = true } ×
        { r : Fin 12 × Fin 12 // isBProfile72 r (146 - 4 * k) = true } where
  toFun q :=
    have hb := revMidpointProfile72_bounds q.2.1
    have hmp := (isRevMidpointProfile72_iff q.1).mp q.2.1
    have hq2 := q.2.2
    let a1 : Fin 13 := ⟨(q.1.1 + 6).toNat, by omega⟩
    let a2 : Fin 13 := ⟨(q.1.2.1 + 6).toNat, by omega⟩
    let b1 : Fin 12 := ⟨(q.1.2.2.1 + 5).toNat, by omega⟩
    let b2 : Fin 12 := ⟨(q.1.2.2.2 + 5).toNat, by omega⟩
    have ea1 : (a1.val : ℤ) - 6 = q.1.1 := by dsimp [a1]; omega
    have ea2 : (a2.val : ℤ) - 6 = q.1.2.1 := by dsimp [a2]; omega
    have eb1 : (b1.val : ℤ) - 5 = q.1.2.2.1 := by dsimp [b1]; omega
    have eb2 : (b2.val : ℤ) - 5 = q.1.2.2.2 := by dsimp [b2]; omega
    ⟨⟨(a1, a2), (isAProfile72_iff _ k).mpr
        ⟨by rw [ea1, ea2]; exact hmp.2.1,
         by rw [ea1, ea2]; exact hmp.2.2.1,
         by rw [ea1, ea2]; exact hq2⟩⟩,
      ⟨(b1, b2), (isBProfile72_iff _ (146 - 4 * k)).mpr
        ⟨by rw [eb1, eb2]; exact hmp.2.2.2.1,
         by rw [eb1, eb2]; exact hmp.2.2.2.2,
         by rw [eb1, eb2]; omega⟩⟩⟩
  invFun pr :=
    have hA := (isAProfile72_iff pr.1.1 k).mp pr.1.2
    have hB := (isBProfile72_iff pr.2.1 (146 - 4 * k)).mp pr.2.2
    ⟨((pr.1.1.1.val : ℤ) - 6, (pr.1.1.2.val : ℤ) - 6,
        (pr.2.1.1.val : ℤ) - 5, (pr.2.1.2.val : ℤ) - 5),
      (isRevMidpointProfile72_iff _).mpr
        ⟨by dsimp only; omega, hA.1, hA.2.1, hB.1, hB.2.1⟩, hA.2.2⟩
  left_inv q := by have hb := revMidpointProfile72_bounds q.2.1; ext <;> dsimp only <;> omega
  right_inv pr := by
    rcases pr with ⟨⟨⟨a1, a2⟩, ha⟩, ⟨⟨b1, b2⟩, hb⟩⟩
    have ha1 := a1.isLt; have ha2 := a2.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt
    apply Prod.ext <;> apply Subtype.ext <;> apply Prod.ext <;> apply Fin.ext <;>
      dsimp only <;> omega

private def midpoint72EquivSigma :
    { q : ℤ × ℤ × ℤ × ℤ // IsRevMidpointProfile72 q } ≃
      Σ k : Fin 37,
        { q : ℤ × ℤ × ℤ × ℤ // IsRevMidpointProfile72 q ∧ q.1 ^ 2 + q.2.1 ^ 2 = (k.val : ℤ) } where
  toFun q :=
    have hb := revMidpointProfile72_bounds q.2
    have hnn : 0 ≤ q.1.1 ^ 2 + q.1.2.1 ^ 2 := by positivity
    ⟨⟨(q.1.1 ^ 2 + q.1.2.1 ^ 2).toNat, hb.2.2.2.2.2.2.2.2⟩,
      ⟨q.1, q.2, by dsimp only; rw [Int.toNat_of_nonneg hnn]⟩⟩
  invFun s := ⟨s.2.1, s.2.2.1⟩
  left_inv q := Subtype.ext rfl
  right_inv s := by
    rcases s with ⟨k, ⟨q, hq, hqk⟩⟩
    have hb := revMidpointProfile72_bounds hq
    have hnn : 0 ≤ q.1 ^ 2 + q.2.1 ^ 2 := by positivity
    have htoNat : (q.1 ^ 2 + q.2.1 ^ 2).toNat = k.val := by
      have heq := Int.toNat_of_nonneg hnn; omega
    obtain rfl : k = ⟨(q.1 ^ 2 + q.2.1 ^ 2).toNat, hb.2.2.2.2.2.2.2.2⟩ := Fin.ext htoNat.symm
    rfl

private def cntA72 (k : ℕ) : ℕ :=
  ∑ a : Fin 13, ∑ b : Fin 13, if isAProfile72 (a, b) k then 1 else 0

private def cntB72 (m : ℕ) : ℕ :=
  ∑ a : Fin 12, ∑ b : Fin 12, if isBProfile72 (a, b) m then 1 else 0

private lemma card_aProfile72 (k : ℕ) :
    Nat.card { p : Fin 13 × Fin 13 // isAProfile72 p k = true } = cntA72 k := by
  rw [nat_card_subtype_eq_sum72, Fintype.sum_prod_type]; rfl

private lemma card_bProfile72 (m : ℕ) :
    Nat.card { r : Fin 12 × Fin 12 // isBProfile72 r m = true } = cntB72 m := by
  rw [nat_card_subtype_eq_sum72, Fintype.sum_prod_type]; rfl

private lemma card_midpoint72Split (k : ℕ) (hk : k < 37) :
    Nat.card { q : ℤ × ℤ × ℤ × ℤ //
        IsRevMidpointProfile72 q ∧ q.1 ^ 2 + q.2.1 ^ 2 = (k : ℤ) } =
      cntA72 k * cntB72 (146 - 4 * k) := by
  rw [Nat.card_congr (midpoint72SplitEquiv k hk), Nat.card_prod, card_aProfile72, card_bProfile72]

/-- Exact count `14` of signed labeled reversible length-`72` midpoint profiles
(`IsRevMidpointProfile72`). -/
theorem revMidpointProfile72_card :
    Nat.card { q : ℤ × ℤ × ℤ × ℤ // IsRevMidpointProfile72 q } = 14 := by
  rw [Nat.card_congr
      (midpoint72EquivSigma.trans
        (Equiv.sigmaCongrRight fun k ↦ midpoint72SplitEquiv k.val k.isLt)),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, Nat.card_prod, card_aProfile72, card_bProfile72]
  rfl

private lemma card_midpoint72Split_pair (k : ℕ) (A B : ℤ) (hk : k < 37)
    (hA : 4 * (k : ℤ) = A) (hB : 146 - 4 * (k : ℤ) = B) :
    Nat.card { q : ℤ × ℤ × ℤ × ℤ // IsRevMidpointProfile72 q ∧
        4 * (q.1 ^ 2 + q.2.1 ^ 2) = A ∧
        (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = B } =
      cntA72 k * cntB72 (146 - 4 * k) := by
  rw [← card_midpoint72Split k hk]
  refine Nat.card_congr
    { toFun := fun ⟨q, hq, h1, _⟩ ↦ ⟨q, hq, by omega⟩
      invFun := fun ⟨q, hq, hqk⟩ ↦
        have heq := ((isRevMidpointProfile72_iff q).mp hq).1
        ⟨q, hq, by omega, by omega⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Exact power-spectral split breakdown of the `14` reversible length-`72` profiles by
`(4 * (a_r^2 + a_i^2), (2 * b_r - 1)^2 + (2 * b_i - 1)^2)`:
`(128, 18) ↦ 4`, `(64, 82) ↦ 8`, and `(0, 146) ↦ 2`. -/
theorem revMidpointProfile72_split_counts :
    Nat.card { q : ℤ × ℤ × ℤ × ℤ // IsRevMidpointProfile72 q ∧
        4 * (q.1 ^ 2 + q.2.1 ^ 2) = 128 ∧
        (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 18 } = 4 ∧
      Nat.card { q : ℤ × ℤ × ℤ × ℤ // IsRevMidpointProfile72 q ∧
          4 * (q.1 ^ 2 + q.2.1 ^ 2) = 64 ∧
          (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 82 } = 8 ∧
      Nat.card { q : ℤ × ℤ × ℤ × ℤ // IsRevMidpointProfile72 q ∧
          4 * (q.1 ^ 2 + q.2.1 ^ 2) = 0 ∧
          (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 146 } = 2 ∧
      4 + 8 + 2 = 14 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · rw [card_midpoint72Split_pair 32 128 18 (by decide) (by norm_num) (by norm_num)]; rfl
  · rw [card_midpoint72Split_pair 16 64 82 (by decide) (by norm_num) (by norm_num)]; rfl
  · rw [card_midpoint72Split_pair 0 0 146 (by decide) (by norm_num) (by norm_num)]; rfl

private lemma admissible_k72_of_cnt {k : Fin 37}
    (hpos : 0 < cntA72 k.val * cntB72 (146 - 4 * k.val)) :
    k.val = 32 ∨ k.val = 16 ∨ k.val = 0 := by
  revert k hpos; decide

/-- Only the three power-spectral splits `(128, 18)`, `(64, 82)`, and `(0, 146)` can be realized
by a reversible length-`72` midpoint profile `IsRevMidpointProfile72`. -/
theorem revMidpointProfile72_admissible_splits {q : ℤ × ℤ × ℤ × ℤ}
    (hq : IsRevMidpointProfile72 q) :
    (4 * (q.1 ^ 2 + q.2.1 ^ 2) = 128 ∧
        (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 18) ∨
      (4 * (q.1 ^ 2 + q.2.1 ^ 2) = 64 ∧
        (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 82) ∨
      (4 * (q.1 ^ 2 + q.2.1 ^ 2) = 0 ∧
        (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 146) := by
  have hb := revMidpointProfile72_bounds hq
  have hnn : 0 ≤ q.1 ^ 2 + q.2.1 ^ 2 := by positivity
  let k : Fin 37 := ⟨(q.1 ^ 2 + q.2.1 ^ 2).toNat, hb.2.2.2.2.2.2.2.2⟩
  have hqk : q.1 ^ 2 + q.2.1 ^ 2 = (k.val : ℤ) := by
    dsimp [k]; rw [Int.toNat_of_nonneg hnn]
  let pr := midpoint72SplitEquiv k.val k.isLt ⟨q, hq, hqk⟩
  have hne1 : 0 < Nat.card { p : Fin 13 × Fin 13 // isAProfile72 p k.val = true } :=
    @Nat.card_pos _ ⟨pr.1⟩ _
  have hne2 : 0 < Nat.card { r : Fin 12 × Fin 12 // isBProfile72 r (146 - 4 * k.val) = true } :=
    @Nat.card_pos _ ⟨pr.2⟩ _
  rw [card_aProfile72] at hne1; rw [card_bProfile72] at hne2
  have heq := ((isRevMidpointProfile72_iff q).mp hq).1
  rcases admissible_k72_of_cnt (Nat.mul_pos hne1 hne2) with hk | hk | hk
  · left; omega
  · right; left; omega
  · right; right; omega

/-- The verified length-`72` reversible pair `(seqA72, seqB72)` realizes the profile `(0, 4, 1, 5)`
in `IsRevMidpointProfile72`, matching the `(64, 82)` midpoint split. -/
theorem seq72_midpointProfile :
    ((ZMod.evenIndexSum 36 seqA72).re, (ZMod.evenIndexSum 36 seqA72).im,
        (ZMod.evenIndexSum 36 seqB72).re, (ZMod.evenIndexSum 36 seqB72).im) = (0, 4, 1, 5) ∧
      IsRevMidpointProfile72 (0, 4, 1, 5) := by
  have hprof := revMidpointProfile72_of_normalized_rev_qlp isQuaternaryLegendrePair_72
    sums_72.1 sums_72.2 reversible_72.1 reversible_72.2.1 reversible_72.2.2.1
    reversible_72.2.2.2
  have hEA : ZMod.evenIndexSum 36 seqA72 = ⟨0, 4⟩ := by
    rw [seqA72_def]
    exact (evenIndexSum_seqOfDigits_of_stringTree (m := 36) stA72 rfl).trans rfl
  have hEB : ZMod.evenIndexSum 36 seqB72 = ⟨1, 5⟩ := by
    rw [seqB72_def]
    exact (evenIndexSum_seqOfDigits_of_stringTree (m := 36) stB72 rfl).trans rfl
  rw [hEA, hEB] at hprof
  exact ⟨by rw [hEA, hEB], hprof⟩

end Papers.arxiv_2609_04589
