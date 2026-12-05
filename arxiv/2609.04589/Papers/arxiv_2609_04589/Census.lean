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

/-!
# Exact Compressed Row and Midpoint Diophantine Censuses

Formalization of the exact compressed-row and midpoint Diophantine enumerations from Nikita
Lebedev, *Quaternary Legendre Pairs of Lengths 42, 46, 52, 58, 66, 72, and 80*
(`arXiv:2609.04589`, Section 4 and Section 8 Tier C):

1. **Length-`52` factor-`4` compressed symmetric row census**: exact enumeration of
   reflection-invariant integer sequences `z : ZMod 13 → ℤ` with `|z m| ≤ 2`, yielding `5,123`
   zero-sum rows and `3,437` one-sum rows via `Fin 3 → Fin 5` triple-sum convolution, and proof
   that factor-`4` integer compression of any normalized symmetric-row length-`52` quaternary
   Legendre pair lands in these classes with nonzero PAF `-4` and energy `49`.
2. **Length-`66` midpoint Diophantine census**: proof that every normalized length-`66`
   quaternary Legendre pair produces an even-index midpoint profile satisfying
   `IsMidpointProfile66`, exact count of all `136` signed labeled midpoint profiles, exact split
   counts `(116, 18) ↦ 16`, `(100, 34) ↦ 48`, `(52, 82) ↦ 32`, `(36, 98) ↦ 8`, `(4, 130) ↦ 32`,
   and realization exclusivity across those five splits.

## Main declarations

* `Papers.arxiv_2609_04589.IsFactor4SymRow52`,
  `Papers.arxiv_2609_04589.isFactor4SymRow52_def`,
  `Papers.arxiv_2609_04589.isFactor4SymRow52_iff`
* `Papers.arxiv_2609_04589.factor4SymRow52_zero_sum_card`,
  `Papers.arxiv_2609_04589.factor4SymRow52_one_sum_card`,
  `Papers.arxiv_2609_04589.normalized_52_compress_in_census`
* `Papers.arxiv_2609_04589.IsMidpointProfile66`,
  `Papers.arxiv_2609_04589.isMidpointProfile66_def`,
  `Papers.arxiv_2609_04589.isMidpointProfile66_iff`
* `Papers.arxiv_2609_04589.midpointProfile66_of_normalized_qlp`,
  `Papers.arxiv_2609_04589.midpointProfile66_card`,
  `Papers.arxiv_2609_04589.midpointProfile66_split_counts`,
  `Papers.arxiv_2609_04589.midpointProfile66_admissible_splits`

## Source correspondence

* `main.tex`:
  - Section `\label{sec:searches}` (lines 357–358) and Section `\label{sec:verification}`
    (Tier C, lines 591–592): `IsFactor4SymRow52`, `factor4SymRow52_zero_sum_card`,
    `factor4SymRow52_one_sum_card`, `normalized_52_compress_in_census`.
  - Section `\label{sec:searches}` (lines 361–363, Table `\ref{tab:search}` line 389) and
    Section `\label{sec:verification}` (Tier C, lines 589–590): `IsMidpointProfile66`,
    `midpointProfile66_of_normalized_qlp`, `midpointProfile66_card`,
    `midpointProfile66_split_counts`, `midpointProfile66_admissible_splits`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04589

open scoped BigOperators Finset ZMod

private lemma nat_card_subtype_eq_sum {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    Nat.card { x : α // P x } = ∑ x : α, if P x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

private lemma sum_subtype_coe {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℕ) :
    (∑ t : { x : α // P x }, f t.1) = ∑ x : α, if P x then f x else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun t _ ↦ t.1)
    (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-! ### Length-52 Factor-4 Compressed Symmetric Row Census -/

section Factor4SymRow52

/-- Reflection-invariant length-`13` integer row with entries bounded by `2` in absolute value,
arising from factor-`4` integer compression of a symmetric binary row of length `52`. -/
def IsFactor4SymRow52 (z : ZMod 13 → ℤ) : Prop :=
  Function.Even z ∧ ∀ m : ZMod 13, |z m| ≤ 2

/-- Definitional formula for `IsFactor4SymRow52`. -/
theorem isFactor4SymRow52_def (z : ZMod 13 → ℤ) :
    IsFactor4SymRow52 z = (Function.Even z ∧ ∀ m : ZMod 13, |z m| ≤ 2) := by
  rfl

/-- Equivalence characterization of `IsFactor4SymRow52`. -/
@[simp, grind =]
theorem isFactor4SymRow52_iff (z : ZMod 13 → ℤ) :
    IsFactor4SymRow52 z ↔ Function.Even z ∧ ∀ m : ZMod 13, |z m| ≤ 2 := by
  exact Iff.rfl

private def tripleSum3 (a : Fin 3 → Fin 5) : ℕ :=
  (a 0).val + (a 1).val + (a 2).val

private lemma tripleSum3_lt (a : Fin 3 → Fin 5) : tripleSum3 a < 13 := by
  have h0 := (a 0).isLt; have h1 := (a 1).isLt; have h2 := (a 2).isLt
  dsimp [tripleSum3]; omega

private def symRow52OfTuple (p : Fin 5 × (Fin 3 → Fin 5) × (Fin 3 → Fin 5))
    (m : ZMod 13) : ℤ :=
  match m.val with
  | 0 => (p.1.val : ℤ) - 2
  | 1 | 12 => ((p.2.1 0).val : ℤ) - 2
  | 2 | 11 => ((p.2.1 1).val : ℤ) - 2
  | 3 | 10 => ((p.2.1 2).val : ℤ) - 2
  | 4 | 9 => ((p.2.2 0).val : ℤ) - 2
  | 5 | 8 => ((p.2.2 1).val : ℤ) - 2
  | _ => ((p.2.2 2).val : ℤ) - 2

private lemma abs_fin5_sub_two_le (x : Fin 5) : |(x.val : ℤ) - 2| ≤ 2 := by
  have hx := x.isLt; rw [abs_le]; omega

private lemma isFactor4SymRow52_symRow52OfTuple
    (p : Fin 5 × (Fin 3 → Fin 5) × (Fin 3 → Fin 5)) :
    IsFactor4SymRow52 (symRow52OfTuple p) := by
  rw [isFactor4SymRow52_iff]
  exact ⟨fun m ↦ by fin_cases m <;> rfl, fun m ↦ by fin_cases m <;> exact abs_fin5_sub_two_le _⟩

private lemma sum_zmod13 (f : ZMod 13 → ℤ) :
    ∑ m : ZMod 13, f m =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  have h : (∑ m : ZMod 13, f m) = ∑ i : Fin 13, f (i.val : ZMod 13) :=
    Finset.sum_congr rfl fun i _ ↦ congrArg f (ZMod.natCast_zmod_val i).symm
  rw [h, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ f (i : ZMod 13))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; rfl

private lemma sum_symRow52OfTuple (p : Fin 5 × (Fin 3 → Fin 5) × (Fin 3 → Fin 5)) :
    ∑ m : ZMod 13, symRow52OfTuple p m =
      (p.1.val : ℤ) + 2 * ((tripleSum3 p.2.1 + tripleSum3 p.2.2 : ℕ) : ℤ) - 26 := by
  rw [sum_zmod13]
  change ((p.1.val : ℤ) - 2) + (((p.2.1 0).val : ℤ) - 2) + (((p.2.1 1).val : ℤ) - 2) +
      (((p.2.1 2).val : ℤ) - 2) + (((p.2.2 0).val : ℤ) - 2) + (((p.2.2 1).val : ℤ) - 2) +
      (((p.2.2 2).val : ℤ) - 2) + (((p.2.2 2).val : ℤ) - 2) + (((p.2.2 1).val : ℤ) - 2) +
      (((p.2.2 0).val : ℤ) - 2) + (((p.2.1 2).val : ℤ) - 2) + (((p.2.1 1).val : ℤ) - 2) +
      (((p.2.1 0).val : ℤ) - 2) = _
  dsimp [tripleSum3]; ring

private def toFin5 (x : ℤ) (hx : |x| ≤ 2) : Fin 5 :=
  ⟨(x + 2).toNat, by rw [abs_le] at hx; omega⟩

private lemma toFin5_sub_two {x : ℤ} (hx : |x| ≤ 2) : ((toFin5 x hx).val : ℤ) - 2 = x := by
  rw [abs_le] at hx; dsimp [toFin5]; omega

private lemma toFin5_fin5_sub_two (x : Fin 5) (hx : |(x.val : ℤ) - 2| ≤ 2) :
    toFin5 ((x.val : ℤ) - 2) hx = x := by
  apply Fin.ext; dsimp [toFin5]; omega

private def tupleOfSymRow52 (z : ZMod 13 → ℤ) (hz : IsFactor4SymRow52 z) :
    Fin 5 × (Fin 3 → Fin 5) × (Fin 3 → Fin 5) :=
  have hb := ((isFactor4SymRow52_iff z).mp hz).2
  (toFin5 (z 0) (hb 0),
    fun i ↦ toFin5 (z ((i.val + 1 : ℕ) : ZMod 13)) (hb _),
    fun i ↦ toFin5 (z ((i.val + 4 : ℕ) : ZMod 13)) (hb _))

private lemma symRow52OfTuple_tupleOfSymRow52 (z : ZMod 13 → ℤ) (hz : IsFactor4SymRow52 z) :
    symRow52OfTuple (tupleOfSymRow52 z hz) = z := by
  have he := ((isFactor4SymRow52_iff z).mp hz).1
  have hb := ((isFactor4SymRow52_iff z).mp hz).2
  ext m
  fin_cases m
  · exact toFin5_sub_two (hb 0)
  · exact toFin5_sub_two (hb 1)
  · exact toFin5_sub_two (hb 2)
  · exact toFin5_sub_two (hb 3)
  · exact toFin5_sub_two (hb 4)
  · exact toFin5_sub_two (hb 5)
  · exact toFin5_sub_two (hb 6)
  · exact (toFin5_sub_two (hb 6)).trans (he 6).symm
  · exact (toFin5_sub_two (hb 5)).trans (he 5).symm
  · exact (toFin5_sub_two (hb 4)).trans (he 4).symm
  · exact (toFin5_sub_two (hb 3)).trans (he 3).symm
  · exact (toFin5_sub_two (hb 2)).trans (he 2).symm
  · exact (toFin5_sub_two (hb 1)).trans (he 1).symm

private lemma tupleOfSymRow52_symRow52OfTuple
    (p : Fin 5 × (Fin 3 → Fin 5) × (Fin 3 → Fin 5)) :
    tupleOfSymRow52 (symRow52OfTuple p) (isFactor4SymRow52_symRow52OfTuple p) = p := by
  rcases p with ⟨z0, a, b⟩
  refine Prod.ext (toFin5_fin5_sub_two z0 (abs_fin5_sub_two_le z0))
    (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · fin_cases i <;> exact toFin5_fin5_sub_two (a _) (abs_fin5_sub_two_le (a _))
  · fin_cases i <;> exact toFin5_fin5_sub_two (b _) (abs_fin5_sub_two_le (b _))

private def symRow52EquivTuple (K : ℕ) :
    { z : ZMod 13 → ℤ // IsFactor4SymRow52 z ∧ (∑ m : ZMod 13, z m) = (K : ℤ) - 26 } ≃
      { p : Fin 5 × (Fin 3 → Fin 5) × (Fin 3 → Fin 5) //
        p.1.val + 2 * (tripleSum3 p.2.1 + tripleSum3 p.2.2) = K } where
  toFun x :=
    ⟨tupleOfSymRow52 x.1 x.2.1, by
      have hsum := sum_symRow52OfTuple (tupleOfSymRow52 x.1 x.2.1)
      rw [symRow52OfTuple_tupleOfSymRow52 x.1 x.2.1] at hsum
      have hxeq : ∑ m : ZMod 13, x.1 m = (K : ℤ) - 26 := x.2.2
      omega⟩
  invFun p :=
    ⟨symRow52OfTuple p.1, isFactor4SymRow52_symRow52OfTuple p.1, by
      rw [sum_symRow52OfTuple]; omega⟩
  left_inv x := Subtype.ext (symRow52OfTuple_tupleOfSymRow52 x.1 x.2.1)
  right_inv p := Subtype.ext (tupleOfSymRow52_symRow52OfTuple p.1)

private def symRow52TupleEquivSigma (K : ℕ) :
    { p : Fin 5 × (Fin 3 → Fin 5) × (Fin 3 → Fin 5) //
        p.1.val + 2 * (tripleSum3 p.2.1 + tripleSum3 p.2.2) = K } ≃
      Σ t : { t : Fin 5 × Fin 13 × Fin 13 // t.1.val + 2 * (t.2.1.val + t.2.2.val) = K },
        { a : Fin 3 → Fin 5 // tripleSum3 a = t.1.2.1.val } ×
          { b : Fin 3 → Fin 5 // tripleSum3 b = t.1.2.2.val } where
  toFun p :=
    ⟨⟨(p.1.1, ⟨tripleSum3 p.1.2.1, tripleSum3_lt p.1.2.1⟩,
        ⟨tripleSum3 p.1.2.2, tripleSum3_lt p.1.2.2⟩), p.2⟩,
      ⟨p.1.2.1, rfl⟩, ⟨p.1.2.2, rfl⟩⟩
  invFun q :=
    ⟨(q.1.1.1, q.2.1.1, q.2.2.1), by
      have h1 := q.2.1.2; have h2 := q.2.2.2; have h3 := q.1.2
      dsimp only at h1 h2 h3 ⊢; omega⟩
  left_inv p := by rcases p with ⟨⟨z0, a, b⟩, h⟩; rfl
  right_inv q := by
    rcases q with ⟨⟨⟨z0, s1, s2⟩, h⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩
    dsimp only at ha hb
    obtain rfl : s1 = ⟨tripleSum3 a, tripleSum3_lt a⟩ := Fin.ext ha.symm
    obtain rfl : s2 = ⟨tripleSum3 b, tripleSum3_lt b⟩ := Fin.ext hb.symm
    rfl

private def tripleEquivProd : (Fin 3 → Fin 5) ≃ Fin 5 × Fin 5 × Fin 5 where
  toFun a := (a 0, a 1, a 2)
  invFun p i := match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨x, y, z⟩; rfl

private def hist3 (s : ℕ) : ℕ :=
  match s with
  | 0 => 1 | 1 => 3 | 2 => 6 | 3 => 10 | 4 => 15 | 5 => 18 | 6 => 19
  | 7 => 18 | 8 => 15 | 9 => 10 | 10 => 6 | 11 => 3 | 12 => 1
  | _ => 0

private def hist3Sum (s : ℕ) : ℕ :=
  ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, if a.val + b.val + c.val = s then 1 else 0

private lemma hist3Sum_eq_hist3 : ∀ s : Fin 13, hist3Sum s.val = hist3 s.val := by
  decide

private lemma card_tripleSum3_eq_hist3 (s : Fin 13) :
    Nat.card { a : Fin 3 → Fin 5 // tripleSum3 a = s.val } = hist3 s.val := by
  have heq : Nat.card { a : Fin 3 → Fin 5 // tripleSum3 a = s.val } =
      Nat.card { p : Fin 5 × Fin 5 × Fin 5 // p.1.val + p.2.1.val + p.2.2.val = s.val } :=
    Nat.card_congr
      { toFun := fun ⟨a, ha⟩ ↦ ⟨tripleEquivProd a, ha⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨tripleEquivProd.symm p, hp⟩
        left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (tripleEquivProd.left_inv a)
        right_inv := fun ⟨p, _⟩ ↦ Subtype.ext (tripleEquivProd.right_inv p) }
  rw [heq, nat_card_subtype_eq_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  exact hist3Sum_eq_hist3 s

private lemma factor4SymRow52_sum_card_eq (K : ℕ) :
    Nat.card { z : ZMod 13 → ℤ // IsFactor4SymRow52 z ∧ (∑ m : ZMod 13, z m) = (K : ℤ) - 26 } =
      ∑ s₁ : Fin 13, ∑ s₂ : Fin 13, ∑ z₀ : Fin 5,
        if z₀.val + 2 * (s₁.val + s₂.val) = K then hist3 s₁.val * hist3 s₂.val else 0 := by
  rw [Nat.card_congr ((symRow52EquivTuple K).trans (symRow52TupleEquivSigma K)),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, Nat.card_prod, card_tripleSum3_eq_hist3]
  rw [sum_subtype_coe (fun t : Fin 5 × Fin 13 × Fin 13 ↦ t.1.val + 2 * (t.2.1.val + t.2.2.val) = K)
    (fun t ↦ hist3 t.2.1.val * hist3 t.2.2.val), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_comm

/-- Exact count `5,123` of zero-sum factor-`4` compressed symmetric rows of length `52`. -/
theorem factor4SymRow52_zero_sum_card :
    Nat.card { z : ZMod 13 → ℤ // IsFactor4SymRow52 z ∧ (∑ m : ZMod 13, z m) = 0 } = 5123 := by
  have h := factor4SymRow52_sum_card_eq 26
  rw [show ((26 : ℕ) : ℤ) - 26 = 0 by norm_num] at h
  exact h.trans rfl

/-- Exact count `3,437` of one-sum factor-`4` compressed symmetric rows of length `52`. -/
theorem factor4SymRow52_one_sum_card :
    Nat.card { z : ZMod 13 → ℤ // IsFactor4SymRow52 z ∧ (∑ m : ZMod 13, z m) = 1 } = 3437 := by
  have h := factor4SymRow52_sum_card_eq 27
  rw [show ((27 : ℕ) : ℤ) - 26 = 1 by norm_num] at h
  exact h.trans rfl

private def grayPosAddHom : GaussianInt →+ ℤ :=
  ⟨⟨GaussianInt.graySignPos, rfl⟩, fun a b ↦ by
    simp only [GaussianInt.graySignPos_def, Zsqrtd.re_add, Zsqrtd.im_add]; ring⟩

private def grayNegAddHom : GaussianInt →+ ℤ :=
  ⟨⟨GaussianInt.graySignNeg, rfl⟩, fun a b ↦ by
    simp only [GaussianInt.graySignNeg_def, Zsqrtd.re_add, Zsqrtd.im_add]; ring⟩

private lemma halfIntCompress_sum_eq {ℓ d : ℕ} [NeZero ℓ] [NeZero (ℓ / d)] (hd : d ∣ ℓ)
    (hd_even : Even d) {x : ZMod ℓ → ℤ} (hx : ∀ j, x j = 1 ∨ x j = -1) :
    2 * ∑ m : ZMod (ℓ / d), ZMod.halfIntCompress hd x m = ∑ j : ZMod ℓ, x j := by
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  have hcast :
      (∑ m : ZMod (ℓ / d), ((ZMod.halfIntCompress hd x m : ℤ) : ℚ)) =
        ∑ m : ZMod (ℓ / d), ZMod.halfCompress hd x m :=
    Finset.sum_congr rfl fun m _ ↦ ZMod.cast_halfIntCompress_eq_halfCompress hd hd_even hx m
  rw [hcast, ZMod.sum_halfCompress hd x]
  simp_rw [Int.cast_sum]
  ring

private lemma factor4_row52_ok {A : ZMod 52 → GaussianInt} {t : ℤ}
    (hA : ∀ j, A j ∈ unitary GaussianInt) (he : Function.Even (ZMod.grayRowPos A))
    (hsum : (∑ j : ZMod 52, A j).re + (∑ j : ZMod 52, A j).im = 2 * t) :
    IsFactor4SymRow52 (ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowPos A)) ∧
      (∑ m : ZMod 13, ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowPos A) m) = t := by
  have hd : 4 ∣ 52 := by decide
  have hd_even : Even 4 := by decide
  have hp := (gray_map_bijection.2 hA).1
  refine ⟨⟨divisor_compression_int_even hd he,
      fun m ↦ (divisor_compression_int_bound hd hd_even hp m).trans (by norm_num)⟩, ?_⟩
  have h1 := halfIntCompress_sum_eq hd hd_even hp
  have h2 : ∑ j : ZMod 52, ZMod.grayRowPos A j =
      (∑ j : ZMod 52, A j).re + (∑ j : ZMod 52, A j).im := by
    simp_rw [ZMod.grayRowPos_apply]
    exact (map_sum grayPosAddHom A Finset.univ).symm
  rw [h2, hsum] at h1
  change 2 * ∑ m : ZMod 13, ZMod.halfIntCompress hd (ZMod.grayRowPos A) m = 2 * t at h1
  omega

private lemma factor4_neg_row52_ok {A : ZMod 52 → GaussianInt}
    (hA : ∀ j, A j ∈ unitary GaussianInt) (he : Function.Even (ZMod.grayRowNeg A))
    (hsum : (∑ j : ZMod 52, A j).re - (∑ j : ZMod 52, A j).im = 0) :
    IsFactor4SymRow52 (ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowNeg A)) ∧
      (∑ m : ZMod 13, ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowNeg A) m) = 0 := by
  have hd : 4 ∣ 52 := by decide
  have hd_even : Even 4 := by decide
  have hq := (gray_map_bijection.2 hA).2.1
  refine ⟨⟨divisor_compression_int_even hd he,
      fun m ↦ (divisor_compression_int_bound hd hd_even hq m).trans (by norm_num)⟩, ?_⟩
  have h1 := halfIntCompress_sum_eq hd hd_even hq
  have h2 : ∑ j : ZMod 52, ZMod.grayRowNeg A j =
      (∑ j : ZMod 52, A j).re - (∑ j : ZMod 52, A j).im := by
    simp_rw [ZMod.grayRowNeg_apply]
    exact (map_sum grayNegAddHom A Finset.univ).symm
  rw [h2, hsum] at h1
  change 2 * ∑ m : ZMod 13, ZMod.halfIntCompress hd (ZMod.grayRowNeg A) m = 0 at h1
  omega

/-- Factor-`4` integer compression of any normalized symmetric-row length-`52` quaternary Legendre
pair `(A, B)`: compressed rows from `(p, q, s)` lie in the `5,123` zero-sum census class, the
compressed row from `r` lies in the `3,437` one-sum census class, the combined nonzero PAF on
`ZMod 13` equals `-4`, and the combined squared-entry energy equals `49`. -/
theorem normalized_52_compress_in_census {A B : ZMod 52 → GaussianInt}
    (hqlp : ZMod.IsQuaternaryLegendrePair A B)
    (hA0 : (∑ j : ZMod 52, A j) = 0)
    (hB0 : (∑ j : ZMod 52, B j) = ⟨1, 1⟩)
    (hep : Function.Even (ZMod.grayRowPos A))
    (heq : Function.Even (ZMod.grayRowNeg A))
    (her : Function.Even (ZMod.grayRowPos B))
    (hes : Function.Even (ZMod.grayRowNeg B)) :
    (IsFactor4SymRow52 (ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowPos A)) ∧
      (∑ m : ZMod 13, ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowPos A) m) = 0) ∧
    (IsFactor4SymRow52 (ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowNeg A)) ∧
      (∑ m : ZMod 13, ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowNeg A) m) = 0) ∧
    (IsFactor4SymRow52 (ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowPos B)) ∧
      (∑ m : ZMod 13, ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowPos B) m) = 1) ∧
    (IsFactor4SymRow52 (ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowNeg B)) ∧
      (∑ m : ZMod 13, ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowNeg B) m) = 0) ∧
    (∀ k : ZMod 13, k ≠ 0 →
      Function.periodicAutocorr
          (ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowPos A)) k +
        Function.periodicAutocorr
          (ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowNeg A)) k +
        Function.periodicAutocorr
          (ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowPos B)) k +
        Function.periodicAutocorr
          (ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowNeg B)) k = -4) ∧
    (∑ m : ZMod 13,
      (ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowPos A) m ^ 2 +
        ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowNeg A) m ^ 2 +
        ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowPos B) m ^ 2 +
        ZMod.halfIntCompress (by decide : 4 ∣ 52) (ZMod.grayRowNeg B) m ^ 2)) = 49 := by
  have hd : 4 ∣ 52 := by decide
  have hd_even : Even 4 := by decide
  have hpaf : ∀ w : ZMod 52, w ≠ 0 →
      Function.periodicAutocorr (ZMod.grayRowPos A) w +
        Function.periodicAutocorr (ZMod.grayRowNeg A) w +
        Function.periodicAutocorr (ZMod.grayRowPos B) w +
        Function.periodicAutocorr (ZMod.grayRowNeg B) w = -4 := by
    refine (symmetric_gray_row_qlp_iff (gray_map_bijection.2 hqlp.mem_unitary_left).1
      (gray_map_bijection.2 hqlp.mem_unitary_left).2.1
      (gray_map_bijection.2 hqlp.mem_unitary_right).1
      (gray_map_bijection.2 hqlp.mem_unitary_right).2.1 hep heq her hes).mp ?_
    rwa [(gray_map_bijection.2 hqlp.mem_unitary_left).2.2,
      (gray_map_bijection.2 hqlp.mem_unitary_right).2.2]
  exact ⟨factor4_row52_ok hqlp.mem_unitary_left hep (by rw [hA0]; rfl),
    factor4_neg_row52_ok hqlp.mem_unitary_left heq (by rw [hA0]; rfl),
    factor4_row52_ok hqlp.mem_unitary_right her (by rw [hB0]; rfl),
    factor4_neg_row52_ok hqlp.mem_unitary_right hes (by rw [hB0]; rfl),
    fun k hk ↦ divisor_compression_int_paf hd hd_even
      (gray_map_bijection.2 hqlp.mem_unitary_left).1
      (gray_map_bijection.2 hqlp.mem_unitary_left).2.1
      (gray_map_bijection.2 hqlp.mem_unitary_right).1
      (gray_map_bijection.2 hqlp.mem_unitary_right).2.1 hpaf hk,
    (divisor_compression_int_energy hd hd_even
      (gray_map_bijection.2 hqlp.mem_unitary_left).1
      (gray_map_bijection.2 hqlp.mem_unitary_left).2.1
      (gray_map_bijection.2 hqlp.mem_unitary_right).1
      (gray_map_bijection.2 hqlp.mem_unitary_right).2.1 hpaf).trans (by norm_num)⟩

end Factor4SymRow52

/-! ### Length-66 Midpoint Diophantine Census -/

section MidpointProfile66

/-- Signed labeled midpoint Diophantine profile `(a_r, a_i, b_r, b_i)` of a normalized
length-`66` quaternary Legendre pair: `4(a_r^2 + a_i^2) + (2b_r - 1)^2 + (2b_i - 1)^2 = 134`
with `a_r + a_i` and `b_r + b_i` both odd. -/
def IsMidpointProfile66 (q : ℤ × ℤ × ℤ × ℤ) : Prop :=
  4 * (q.1 ^ 2 + q.2.1 ^ 2) + (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 134 ∧
    Odd (q.1 + q.2.1) ∧ Odd (q.2.2.1 + q.2.2.2)

/-- Definitional formula for `IsMidpointProfile66`. -/
theorem isMidpointProfile66_def (q : ℤ × ℤ × ℤ × ℤ) :
    IsMidpointProfile66 q =
      (4 * (q.1 ^ 2 + q.2.1 ^ 2) + (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 134 ∧
        Odd (q.1 + q.2.1) ∧ Odd (q.2.2.1 + q.2.2.2)) := by
  rfl

/-- Equivalence characterization of `IsMidpointProfile66`. -/
@[simp, grind =]
theorem isMidpointProfile66_iff (q : ℤ × ℤ × ℤ × ℤ) :
    IsMidpointProfile66 q ↔
      4 * (q.1 ^ 2 + q.2.1 ^ 2) + (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 134 ∧
        Odd (q.1 + q.2.1) ∧ Odd (q.2.2.1 + q.2.2.2) := by
  exact Iff.rfl

private lemma odd_re_add_im_evenIndexSum_33 {X : ZMod 66 → GaussianInt}
    (hX : ∀ j : ZMod 66, X j ∈ unitary GaussianInt) :
    Odd ((ZMod.evenIndexSum 33 X).re + (ZMod.evenIndexSum 33 X).im) := by
  have hsum :
      (ZMod.evenIndexSum 33 X).re + (ZMod.evenIndexSum 33 X).im =
        ∑ t : Fin 33,
          ((X ((2 * t.val : ℕ) : ZMod 66)).re + (X ((2 * t.val : ℕ) : ZMod 66)).im) := by
    change grayPosAddHom (ZMod.evenIndexSum 33 X) =
      ∑ t : Fin 33, grayPosAddHom (X ((2 * t.val : ℕ) : ZMod 66))
    rw [ZMod.evenIndexSum_def, map_sum]
  choose k hk using fun t : Fin 33 ↦
    GaussianInt.odd_re_add_im_of_mem_unitary (hX ((2 * t.val : ℕ) : ZMod 66))
  refine ⟨(∑ t : Fin 33, k t) + 16, ?_⟩
  rw [hsum]
  simp_rw [hk, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  norm_num; ring

/-- Every normalized quaternary Legendre pair `(A, B)` on `ZMod 66` has even-index midpoint
profile `((evenIndexSum 33 A).re, (evenIndexSum 33 A).im, (evenIndexSum 33 B).re,
(evenIndexSum 33 B).im)` satisfying `IsMidpointProfile66`. -/
theorem midpointProfile66_of_normalized_qlp {A B : ZMod 66 → GaussianInt}
    (hqlp : ZMod.IsQuaternaryLegendrePair A B)
    (hA0 : (∑ j : ZMod 66, A j) = 0)
    (hB0 : (∑ j : ZMod 66, B j) = ⟨1, 1⟩) :
    IsMidpointProfile66
      ((ZMod.evenIndexSum 33 A).re, (ZMod.evenIndexSum 33 A).im,
        (ZMod.evenIndexSum 33 B).re, (ZMod.evenIndexSum 33 B).im) := by
  rw [isMidpointProfile66_iff]
  have heq := midpoint_equation (m := 33) hqlp hA0 hB0
  norm_num at heq
  exact ⟨heq, odd_re_add_im_evenIndexSum_33 hqlp.mem_unitary_left,
    odd_re_add_im_evenIndexSum_33 hqlp.mem_unitary_right⟩

private lemma odd_sub_five_add_iff (a b : ℕ) :
    Odd (((a : ℤ) - 5) + ((b : ℤ) - 5)) ↔ (a + b) % 2 = 1 := by
  rw [Int.odd_iff]; omega

private def isAProfile (p : Fin 11 × Fin 11) (k : ℕ) : Bool :=
  ((p.1.val + p.2.val) % 2 == 1) &&
    (((p.1.val : ℤ) - 5).natAbs ^ 2 + ((p.2.val : ℤ) - 5).natAbs ^ 2 == k)

private def isBProfile (r : Fin 12 × Fin 12) (m : ℕ) : Bool :=
  ((r.1.val + r.2.val) % 2 == 1) &&
    ((2 * ((r.1.val : ℤ) - 5) - 1).natAbs ^ 2 +
      (2 * ((r.2.val : ℤ) - 5) - 1).natAbs ^ 2 == m)

private lemma isAProfile_iff (p : Fin 11 × Fin 11) (k : ℕ) :
    isAProfile p k = true ↔
      Odd (((p.1.val : ℤ) - 5) + ((p.2.val : ℤ) - 5)) ∧
        ((p.1.val : ℤ) - 5) ^ 2 + ((p.2.val : ℤ) - 5) ^ 2 = (k : ℤ) := by
  simp only [isAProfile, Bool.and_eq_true, beq_iff_eq]
  rw [← odd_sub_five_add_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← Int.natCast_inj, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]

private lemma isBProfile_iff (r : Fin 12 × Fin 12) (m : ℕ) :
    isBProfile r m = true ↔
      Odd (((r.1.val : ℤ) - 5) + ((r.2.val : ℤ) - 5)) ∧
        (2 * ((r.1.val : ℤ) - 5) - 1) ^ 2 + (2 * ((r.2.val : ℤ) - 5) - 1) ^ 2 = (m : ℤ) := by
  simp only [isBProfile, Bool.and_eq_true, beq_iff_eq]
  rw [← odd_sub_five_add_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← Int.natCast_inj, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]

private lemma midpointProfile66_bounds {q : ℤ × ℤ × ℤ × ℤ} (hq : IsMidpointProfile66 q) :
    -5 ≤ q.1 ∧ q.1 ≤ 5 ∧ -5 ≤ q.2.1 ∧ q.2.1 ≤ 5 ∧
      -5 ≤ q.2.2.1 ∧ q.2.2.1 ≤ 6 ∧ -5 ≤ q.2.2.2 ∧ q.2.2.2 ≤ 6 ∧
      (q.1 ^ 2 + q.2.1 ^ 2).toNat < 34 := by
  rcases (isMidpointProfile66_iff q).mp hq with ⟨heq, _, _⟩
  have h1 : q.1 ^ 2 ≤ 33 := by
    nlinarith [sq_nonneg q.2.1, sq_nonneg (2 * q.2.2.1 - 1), sq_nonneg (2 * q.2.2.2 - 1)]
  have h2 : q.2.1 ^ 2 ≤ 33 := by
    nlinarith [sq_nonneg q.1, sq_nonneg (2 * q.2.2.1 - 1), sq_nonneg (2 * q.2.2.2 - 1)]
  have h3 : (2 * q.2.2.1 - 1) ^ 2 ≤ 134 := by
    nlinarith [sq_nonneg q.1, sq_nonneg q.2.1, sq_nonneg (2 * q.2.2.2 - 1)]
  have h4 : (2 * q.2.2.2 - 1) ^ 2 ≤ 134 := by
    nlinarith [sq_nonneg q.1, sq_nonneg q.2.1, sq_nonneg (2 * q.2.2.1 - 1)]
  have hA : q.1 ^ 2 + q.2.1 ^ 2 ≤ 33 := by
    nlinarith [sq_nonneg (2 * q.2.2.1 - 1), sq_nonneg (2 * q.2.2.2 - 1)]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith, by omega⟩

private def midpointSplitEquiv (k : ℕ) (hk : k < 34) :
    { q : ℤ × ℤ × ℤ × ℤ // IsMidpointProfile66 q ∧ q.1 ^ 2 + q.2.1 ^ 2 = (k : ℤ) } ≃
      { p : Fin 11 × Fin 11 // isAProfile p k = true } ×
        { r : Fin 12 × Fin 12 // isBProfile r (134 - 4 * k) = true } where
  toFun q :=
    have hb := midpointProfile66_bounds q.2.1
    have heq := ((isMidpointProfile66_iff q.1).mp q.2.1).1
    have ho1 := ((isMidpointProfile66_iff q.1).mp q.2.1).2.1
    have ho2 := ((isMidpointProfile66_iff q.1).mp q.2.1).2.2
    have hq2 := q.2.2
    let a1 : Fin 11 := ⟨(q.1.1 + 5).toNat, by omega⟩
    let a2 : Fin 11 := ⟨(q.1.2.1 + 5).toNat, by omega⟩
    let b1 : Fin 12 := ⟨(q.1.2.2.1 + 5).toNat, by omega⟩
    let b2 : Fin 12 := ⟨(q.1.2.2.2 + 5).toNat, by omega⟩
    have ea1 : (a1.val : ℤ) - 5 = q.1.1 := by dsimp [a1]; omega
    have ea2 : (a2.val : ℤ) - 5 = q.1.2.1 := by dsimp [a2]; omega
    have eb1 : (b1.val : ℤ) - 5 = q.1.2.2.1 := by dsimp [b1]; omega
    have eb2 : (b2.val : ℤ) - 5 = q.1.2.2.2 := by dsimp [b2]; omega
    ⟨⟨(a1, a2), (isAProfile_iff _ k).mpr ⟨by rw [ea1, ea2]; exact ho1,
        by rw [ea1, ea2]; exact hq2⟩⟩,
      ⟨(b1, b2), (isBProfile_iff _ (134 - 4 * k)).mpr ⟨by rw [eb1, eb2]; exact ho2,
        by rw [eb1, eb2]; omega⟩⟩⟩
  invFun pr :=
    have hA := (isAProfile_iff pr.1.1 k).mp pr.1.2
    have hB := (isBProfile_iff pr.2.1 (134 - 4 * k)).mp pr.2.2
    ⟨((pr.1.1.1.val : ℤ) - 5, (pr.1.1.2.val : ℤ) - 5,
        (pr.2.1.1.val : ℤ) - 5, (pr.2.1.2.val : ℤ) - 5),
      (isMidpointProfile66_iff _).mpr ⟨by dsimp only; omega, hA.1, hB.1⟩, hA.2⟩
  left_inv q := by have hb := midpointProfile66_bounds q.2.1; ext <;> dsimp only <;> omega
  right_inv pr := by
    rcases pr with ⟨⟨⟨a1, a2⟩, ha⟩, ⟨⟨b1, b2⟩, hb⟩⟩
    have ha1 := a1.isLt; have ha2 := a2.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt
    apply Prod.ext <;> apply Subtype.ext <;> apply Prod.ext <;> apply Fin.ext <;>
      dsimp only <;> omega

private def midpointEquivSigma :
    { q : ℤ × ℤ × ℤ × ℤ // IsMidpointProfile66 q } ≃
      Σ k : Fin 34,
        { q : ℤ × ℤ × ℤ × ℤ // IsMidpointProfile66 q ∧ q.1 ^ 2 + q.2.1 ^ 2 = (k.val : ℤ) } where
  toFun q :=
    have hb := midpointProfile66_bounds q.2
    have hnn : 0 ≤ q.1.1 ^ 2 + q.1.2.1 ^ 2 := by positivity
    ⟨⟨(q.1.1 ^ 2 + q.1.2.1 ^ 2).toNat, hb.2.2.2.2.2.2.2.2⟩,
      ⟨q.1, q.2, by dsimp only; rw [Int.toNat_of_nonneg hnn]⟩⟩
  invFun s := ⟨s.2.1, s.2.2.1⟩
  left_inv q := Subtype.ext rfl
  right_inv s := by
    rcases s with ⟨k, ⟨q, hq, hqk⟩⟩
    have hb := midpointProfile66_bounds hq
    have hnn : 0 ≤ q.1 ^ 2 + q.2.1 ^ 2 := by positivity
    have htoNat : (q.1 ^ 2 + q.2.1 ^ 2).toNat = k.val := by
      have heq := Int.toNat_of_nonneg hnn; omega
    obtain rfl : k = ⟨(q.1 ^ 2 + q.2.1 ^ 2).toNat, hb.2.2.2.2.2.2.2.2⟩ := Fin.ext htoNat.symm
    rfl

private def cntA (k : ℕ) : ℕ :=
  ∑ a : Fin 11, ∑ b : Fin 11, if isAProfile (a, b) k then 1 else 0

private def cntB (m : ℕ) : ℕ :=
  ∑ a : Fin 12, ∑ b : Fin 12, if isBProfile (a, b) m then 1 else 0

private lemma card_aProfile (k : ℕ) :
    Nat.card { p : Fin 11 × Fin 11 // isAProfile p k = true } = cntA k := by
  rw [nat_card_subtype_eq_sum, Fintype.sum_prod_type]; rfl

private lemma card_bProfile (m : ℕ) :
    Nat.card { r : Fin 12 × Fin 12 // isBProfile r m = true } = cntB m := by
  rw [nat_card_subtype_eq_sum, Fintype.sum_prod_type]; rfl

private lemma card_midpointSplit (k : ℕ) (hk : k < 34) :
    Nat.card { q : ℤ × ℤ × ℤ × ℤ // IsMidpointProfile66 q ∧ q.1 ^ 2 + q.2.1 ^ 2 = (k : ℤ) } =
      cntA k * cntB (134 - 4 * k) := by
  rw [Nat.card_congr (midpointSplitEquiv k hk), Nat.card_prod, card_aProfile, card_bProfile]

/-- Exact count `136` of signed labeled length-`66` midpoint profiles (`IsMidpointProfile66`). -/
theorem midpointProfile66_card :
    Nat.card { q : ℤ × ℤ × ℤ × ℤ // IsMidpointProfile66 q } = 136 := by
  rw [Nat.card_congr
      (midpointEquivSigma.trans (Equiv.sigmaCongrRight fun k ↦ midpointSplitEquiv k.val k.isLt)),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, Nat.card_prod, card_aProfile, card_bProfile]
  rfl

private lemma card_midpointSplit_pair (k : ℕ) (A B : ℤ) (hk : k < 34)
    (hA : 4 * (k : ℤ) = A) (hB : 134 - 4 * (k : ℤ) = B) :
    Nat.card { q : ℤ × ℤ × ℤ × ℤ // IsMidpointProfile66 q ∧
        4 * (q.1 ^ 2 + q.2.1 ^ 2) = A ∧
        (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = B } =
      cntA k * cntB (134 - 4 * k) := by
  rw [← card_midpointSplit k hk]
  refine Nat.card_congr
    { toFun := fun ⟨q, hq, h1, _⟩ ↦ ⟨q, hq, by omega⟩
      invFun := fun ⟨q, hq, hqk⟩ ↦
        have heq := ((isMidpointProfile66_iff q).mp hq).1
        ⟨q, hq, by omega, by omega⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Exact midpoint split breakdown of the `136` length-`66` profiles by
`(4 * (a_r^2 + a_i^2), (2 * b_r - 1)^2 + (2 * b_i - 1)^2)`:
`(116, 18) ↦ 16`, `(100, 34) ↦ 48`, `(52, 82) ↦ 32`, `(36, 98) ↦ 8`, and `(4, 130) ↦ 32`. -/
theorem midpointProfile66_split_counts :
    Nat.card { q : ℤ × ℤ × ℤ × ℤ // IsMidpointProfile66 q ∧
        4 * (q.1 ^ 2 + q.2.1 ^ 2) = 116 ∧
        (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 18 } = 16 ∧
      Nat.card { q : ℤ × ℤ × ℤ × ℤ // IsMidpointProfile66 q ∧
          4 * (q.1 ^ 2 + q.2.1 ^ 2) = 100 ∧
          (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 34 } = 48 ∧
      Nat.card { q : ℤ × ℤ × ℤ × ℤ // IsMidpointProfile66 q ∧
          4 * (q.1 ^ 2 + q.2.1 ^ 2) = 52 ∧
          (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 82 } = 32 ∧
      Nat.card { q : ℤ × ℤ × ℤ × ℤ // IsMidpointProfile66 q ∧
          4 * (q.1 ^ 2 + q.2.1 ^ 2) = 36 ∧
          (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 98 } = 8 ∧
      Nat.card { q : ℤ × ℤ × ℤ × ℤ // IsMidpointProfile66 q ∧
          4 * (q.1 ^ 2 + q.2.1 ^ 2) = 4 ∧
          (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 130 } = 32 ∧
      16 + 48 + 32 + 8 + 32 = 136 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide⟩
  · rw [card_midpointSplit_pair 29 116 18 (by decide) (by norm_num) (by norm_num)]; rfl
  · rw [card_midpointSplit_pair 25 100 34 (by decide) (by norm_num) (by norm_num)]; rfl
  · rw [card_midpointSplit_pair 13 52 82 (by decide) (by norm_num) (by norm_num)]; rfl
  · rw [card_midpointSplit_pair 9 36 98 (by decide) (by norm_num) (by norm_num)]; rfl
  · rw [card_midpointSplit_pair 1 4 130 (by decide) (by norm_num) (by norm_num)]; rfl

private lemma admissible_k_of_cnt {k : Fin 34}
    (hpos : 0 < cntA k.val * cntB (134 - 4 * k.val)) :
    k.val = 29 ∨ k.val = 25 ∨ k.val = 13 ∨ k.val = 9 ∨ k.val = 1 := by
  revert k hpos; decide

/-- Only the five power-spectral splits `(116, 18)`, `(100, 34)`, `(52, 82)`, `(36, 98)`, and
`(4, 130)` can be realized by a length-`66` midpoint profile `IsMidpointProfile66`. -/
theorem midpointProfile66_admissible_splits {q : ℤ × ℤ × ℤ × ℤ} (hq : IsMidpointProfile66 q) :
    (4 * (q.1 ^ 2 + q.2.1 ^ 2) = 116 ∧
        (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 18) ∨
      (4 * (q.1 ^ 2 + q.2.1 ^ 2) = 100 ∧
        (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 34) ∨
      (4 * (q.1 ^ 2 + q.2.1 ^ 2) = 52 ∧
        (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 82) ∨
      (4 * (q.1 ^ 2 + q.2.1 ^ 2) = 36 ∧
        (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 98) ∨
      (4 * (q.1 ^ 2 + q.2.1 ^ 2) = 4 ∧
        (2 * q.2.2.1 - 1) ^ 2 + (2 * q.2.2.2 - 1) ^ 2 = 130) := by
  have hb := midpointProfile66_bounds hq
  have hnn : 0 ≤ q.1 ^ 2 + q.2.1 ^ 2 := by positivity
  let k : Fin 34 := ⟨(q.1 ^ 2 + q.2.1 ^ 2).toNat, hb.2.2.2.2.2.2.2.2⟩
  have hqk : q.1 ^ 2 + q.2.1 ^ 2 = (k.val : ℤ) := by
    dsimp [k]; rw [Int.toNat_of_nonneg hnn]
  let pr := midpointSplitEquiv k.val k.isLt ⟨q, hq, hqk⟩
  have hne1 : 0 < Nat.card { p : Fin 11 × Fin 11 // isAProfile p k.val = true } :=
    @Nat.card_pos _ ⟨pr.1⟩ _
  have hne2 : 0 < Nat.card { r : Fin 12 × Fin 12 // isBProfile r (134 - 4 * k.val) = true } :=
    @Nat.card_pos _ ⟨pr.2⟩ _
  rw [card_aProfile] at hne1; rw [card_bProfile] at hne2
  have heq := ((isMidpointProfile66_iff q).mp hq).1
  rcases admissible_k_of_cnt (Nat.mul_pos hne1 hne2) with hk | hk | hk | hk | hk
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; left; omega
  · right; right; right; right; omega

end MidpointProfile66

end Papers.arxiv_2609_04589
