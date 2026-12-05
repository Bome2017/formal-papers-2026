module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassie Grace and José Felipe Voloch,
   "Algebraic capsets", arXiv:2602.05254 (2026-03-09), https://arxiv.org/abs/2602.05254.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2602_05254.Defs

/-!
# Two-Conic Capsets and Complete Capsets of Size $O(\sqrt{3^n})$

This module formalizes the two-parabola capset construction in `GaloisField 3 m × GaloisField 3 m`,
its completeness characterization in terms of the parity of `m`, product doubling by `{0, 1}`, and
the construction of complete capsets in `Fin n → ZMod 3` of cardinality $O(\sqrt{3^n})$ for all
`n : ℕ`.

1. **Quadratic character and non-squares in `GaloisField 3 m`**: Over any finite field `F`, the
   product of two non-squares is a square, and in odd characteristic `(Nat.card F - 1) / 2`
   elements are non-squares. In `GaloisField 3 m` (`m ≠ 0`), `-1` is a square iff `Even m` (and a
   non-square iff `Odd m`), so for `Odd m` every `b` satisfies `IsSquare b` or `IsSquare (-b)`.
2. **Two-conic capsets (`GaloisField.twoConicsCapset`)**: The union of two punctured opposite
   parabolas `{(x, x ^ 2) | x ≠ 0} ∪ {(x, -x ^ 2) | x ≠ 0}` is a capset of size `2 * (3 ^ m - 1)`
   (`m ≠ 0`), complete when `Odd m` and incomplete when `m ≠ 0` and `Even m`.
3. **Product doubling (`Set.IsCapset.prod_zero_one`, `Finset.snocZeroOne`)**: Taking `C ×ˢ {0, 1}`
   over any `ZMod 3`-module preserves capsets and complete capsets, doubling cardinality in
   `Fin (n + 1) → ZMod 3`.
4. **Even-`m` completion bound and $O(\sqrt{3^n})$ complete capsets
   (`Finset.smallCompleteCapSet`)**: Every point outside
   `twoConicsCapset m ∪ ({0} ×ˢ {b | ¬ IsSquare b})` is `ZMod 3`-collinear with two distinct
   points of `twoConicsCapset m`, bounding any capset extending `twoConicsCapset m` by
   `5 * (3 ^ m - 1) / 2` (`m ≠ 0`) and yielding complete capsets in `Fin n → ZMod 3` of size at
   most `3 * √(3 ^ n)` for all `n : ℕ`.

## Main declarations

* `FiniteField.isSquare_mul_of_not_isSquare`, `FiniteField.isSquare_or_isSquare_neg`,
  `FiniteField.ncard_not_isSquare`, `GaloisField.isSquare_neg_one_iff_even`,
  `GaloisField.not_isSquare_neg_one_iff_odd`, `GaloisField.not_isSquare_neg_one_of_odd`,
  `GaloisField.isSquare_or_isSquare_neg_of_odd`, `GaloisField.ncard_not_isSquare`:
  quadratic character of `-1` and non-square counting in finite fields and `GaloisField 3 m`.
* `GaloisField.twoConicsCapset`, `GaloisField.twoConicsCapset_def`,
  `GaloisField.mem_twoConicsCapset`, `GaloisField.isCapset_twoConicsCapset`,
  `GaloisField.ncard_twoConicsCapset`, `GaloisField.exists_ne_mem_twoConicsCapset_add_eq_zero`,
  `GaloisField.collinear_pair_twoConicsCapset_of_notMem`,
  `GaloisField.isCompleteCapset_twoConicsCapset`,
  `GaloisField.not_isCompleteCapset_twoConicsCapset`,
  `GaloisField.isCapSet_prodToFinset_twoConicsCapset`,
  `GaloisField.card_prodToFinset_twoConicsCapset`,
  `GaloisField.isCompleteCapSet_prodToFinset_twoConicsCapset`,
  `GaloisField.not_isCompleteCapSet_prodToFinset_twoConicsCapset`:
  two-conic capsets in `GaloisField 3 m × GaloisField 3 m` and `Fin (2 * m) → ZMod 3`.
* `Set.IsCapset.prod_zero_one`, `Set.IsCompleteCapset.prod_zero_one`, `Finset.snocZeroOne`,
  `Finset.snocZeroOne_def`, `Finset.mem_snocZeroOne`, `Finset.card_snocZeroOne`,
  `Finset.IsCapSet.snocZeroOne`, `Finset.IsCompleteCapSet.snocZeroOne`:
  product doubling `C × {0, 1}` in `V × ZMod 3` and `Fin (n + 1) → ZMod 3`.
* `GaloisField.subset_twoConicsCapset_union_of_isCapset`,
  `GaloisField.ncard_le_of_isCapset_of_twoConicsCapset_subset`,
  `GaloisField.ncard_le_five_mul_div_two_of_isCapset_of_twoConicsCapset_subset`,
  `GaloisField.exists_nonsquare_sqrt_and_nonsquare_two`,
  `GaloisField.not_isCompleteCapset_nonsquareScaledSqUnion`,
  `Finset.smallCompleteCapSet`, `Finset.isCompleteCapSet_smallCompleteCapSet`,
  `Finset.card_smallCompleteCapSet_sq_le`, `Finset.card_smallCompleteCapSet_le`,
  `Finset.isBigO_card_smallCompleteCapSet`,
  `Finset.exists_isCompleteCapSet_card_isBigO_sqrt_three_pow`:
  even-`m` completion upper bounds, concrete family of small complete capsets, explicit `3 * √(3^n)`
  bound, and asymptotic $O(\sqrt{3^n})$ bound.

## Source correspondence

Corresponds to the first half of Section 2 (Constructions) of Grace and Voloch, *Algebraic capsets*,
`arXiv:2602.05254` (`merged.tex`, lines 446–528):

*  (lines 455–501): `GaloisField.twoConicsCapset`,
  `GaloisField.isCapset_twoConicsCapset`, `GaloisField.ncard_twoConicsCapset`,
  `GaloisField.isCompleteCapset_twoConicsCapset`,
  `GaloisField.not_isCompleteCapset_twoConicsCapset`,
  `GaloisField.isCapSet_prodToFinset_twoConicsCapset`,
  `GaloisField.card_prodToFinset_twoConicsCapset`,
  `GaloisField.isCompleteCapSet_prodToFinset_twoConicsCapset`.
*  (lines 511–527): `Set.IsCapset.prod_zero_one`,
  `Set.IsCompleteCapset.prod_zero_one`, `Finset.IsCapSet.snocZeroOne`,
  `Finset.IsCompleteCapSet.snocZeroOne`,
  `GaloisField.collinear_pair_twoConicsCapset_of_notMem`,
  `GaloisField.subset_twoConicsCapset_union_of_isCapset`,
  `GaloisField.ncard_le_five_mul_div_two_of_isCapset_of_twoConicsCapset_subset`,
  `Finset.smallCompleteCapSet`, `Finset.isCompleteCapSet_smallCompleteCapSet`,
  `Finset.card_smallCompleteCapSet_le`, `Finset.isBigO_card_smallCompleteCapSet`,
  `Finset.exists_isCompleteCapSet_card_isBigO_sqrt_three_pow`.

## Formalization Notes

* Proof of  (`merged.tex`, line 521): The
  statement of  holds unconditionally as written, and the observation at the
  beginning of line 521 that any capset extending `twoConicsCapset m` in `𝔽_{3^m}^2` can only add
  points `(0, b)` with `b` non-square already bounds every complete capset extending
  `twoConicsCapset m` by `2 * (3 ^ m - 1) + (3 ^ m - 1) / 2 = 5 * (3 ^ m - 1) / 2 = O(√(3^{2m}))`.
  However, the specific iterative subset `S = {λ(±1 + x√d)^2 | x ∈ 𝔽_{3^{m/2}}^*}` proposed in
  line 521 collapses the two signs because `(-1 + x√d)^2 = (1 + (-x)√d)^2`, tracing only a single
  punctured parabola of size `3^{m/2} - 1` rather than two opposite parabolas of size
  `2 * (3^{m/2} - 1)`, and does not yield a complete capset
  (`GaloisField.not_isCompleteCapset_nonsquareScaledSqUnion` verifies for `m = 2` that `S` has
  size `2`, is not complete in `GaloisField 3 2`, and leaves `twoConicsCapset 2 ∪ ({0} ×ˢ S)`
  incomplete in `GaloisField 3 2 × GaloisField 3 2`).
-/

public section

namespace Papers.arxiv_2602_05254

/-! ### 1. Quadratic Character and Non-Squares in `GaloisField 3 m` -/

namespace FiniteField
open _root_.FiniteField

section NonSquares

variable {F : Type*} [Field F]

private lemma not_isSquare_mul_of_not_isSquare_of_isSquare {u t : F}
    (hu : ¬ IsSquare u) (ht0 : t ≠ 0) (ht : IsSquare t) : ¬ IsSquare (u * t) := by
  rcases ht with ⟨r, rfl⟩
  rintro ⟨s, hs⟩
  have hr0 : r ≠ 0 := fun h ↦ ht0 (by rw [h, mul_zero])
  apply hu
  refine ⟨s * r⁻¹, ?_⟩
  have hmul : u * (r * r) * (r⁻¹ * r⁻¹) = s * s * (r⁻¹ * r⁻¹) :=
    congrArg (· * (r⁻¹ * r⁻¹)) hs
  have hlhs : u * (r * r) * (r⁻¹ * r⁻¹) = u := by
    calc u * (r * r) * (r⁻¹ * r⁻¹) = u * ((r * r⁻¹) * (r * r⁻¹)) := by ring
      _ = u := by rw [mul_inv_cancel₀ hr0, mul_one, mul_one]
  exact hlhs.symm.trans (hmul.trans (by ring))

variable [Finite F]

/-- In any finite field `F`, the product of two non-squares is a square. -/
theorem isSquare_mul_of_not_isSquare {a b : F} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    IsSquare (a * b) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hF : ringChar F ≠ 2 := fun h2 ↦ ha (FiniteField.isSquare_of_char_two h2 a)
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ IsSquare.zero)
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ IsSquare.zero)
  have hapow : a ^ (Fintype.card F / 2) = -1 :=
    (FiniteField.pow_dichotomy hF ha0).resolve_left ((FiniteField.isSquare_iff hF ha0).not.mp ha)
  have hbpow : b ^ (Fintype.card F / 2) = -1 :=
    (FiniteField.pow_dichotomy hF hb0).resolve_left ((FiniteField.isSquare_iff hF hb0).not.mp hb)
  rw [FiniteField.isSquare_iff hF (mul_ne_zero ha0 hb0), mul_pow, hapow, hbpow, neg_one_mul,
    neg_neg]

/-- In any finite field `F` in which `-1` is not a square, every element `b : F` satisfies either
`IsSquare b` or `IsSquare (-b)`. -/
theorem isSquare_or_isSquare_neg (hneg : ¬ IsSquare (-1 : F)) (b : F) :
    IsSquare b ∨ IsSquare (-b) := by
  by_cases hb : IsSquare b
  · exact Or.inl hb
  · refine Or.inr ?_
    simpa only [neg_one_mul] using isSquare_mul_of_not_isSquare hneg hb

/-- In any finite field `F` of odd characteristic (`ringChar F ≠ 2`), exactly
`(Nat.card F - 1) / 2` elements of `F` are non-squares. -/
theorem ncard_not_isSquare (hF : ringChar F ≠ 2) :
    {b : F | ¬ IsSquare b}.ncard = (Nat.card F - 1) / 2 := by
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := F) hF
  have hu0 : u ≠ 0 := fun h ↦ hu (h ▸ IsSquare.zero)
  let Spos : Set F := {x : F | x ≠ 0 ∧ IsSquare x}
  let Sneg : Set F := {b : F | ¬ IsSquare b}
  have himg : (fun x : F ↦ u * x) '' Spos = Sneg := by
    ext b
    refine ⟨?_, fun hb ↦ ?_⟩
    · rintro ⟨x, ⟨hx0, hxsq⟩, rfl⟩
      exact not_isSquare_mul_of_not_isSquare_of_isSquare hu hx0 hxsq
    · have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ IsSquare.zero)
      have hu_inv : ¬ IsSquare u⁻¹ := fun ⟨r, hr⟩ ↦
        hu ⟨r⁻¹, by simpa [inv_inv, mul_inv] using congrArg Inv.inv hr⟩
      refine ⟨u⁻¹ * b, ⟨mul_ne_zero (inv_ne_zero hu0) hb0,
        isSquare_mul_of_not_isSquare hu_inv hb⟩, ?_⟩
      dsimp only
      rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
  have hcard_eq : Spos.ncard = Sneg.ncard := by
    rw [← himg, Set.ncard_image_of_injective Spos (mul_right_injective₀ hu0)]
  have hunion : ({0} : Set F) ∪ (Spos ∪ Sneg) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ, iff_true,
      Spos, Sneg]
    exact (em (x = 0)).imp_right fun hx0 ↦ (em (IsSquare x)).imp_left (⟨hx0, ·⟩)
  have hdisj1 : Disjoint ({0} : Set F) (Spos ∪ Sneg) :=
    Set.disjoint_singleton_left.mpr fun h ↦ h.elim (fun h1 ↦ h1.1 rfl) (fun h2 ↦ h2 IsSquare.zero)
  have hdisj2 : Disjoint Spos Sneg := Set.disjoint_left.mpr fun _ hx hnx ↦ hnx hx.2
  have huniv : (Set.univ : Set F).ncard = 1 + (Spos.ncard + Sneg.ncard) := by
    rw [← hunion, Set.ncard_union_eq hdisj1, Set.ncard_union_eq hdisj2, Set.ncard_singleton]
  rw [Set.ncard_univ, hcard_eq] at huniv
  change Sneg.ncard = (Nat.card F - 1) / 2
  omega

end NonSquares

end FiniteField

namespace GaloisField
open _root_.GaloisField

private lemma three_char_zero (m : ℕ) : (3 : GaloisField 3 m) = 0 :=
  CharP.cast_eq_zero (GaloisField 3 m) 3

private lemma ringChar_galoisField_three_ne_two (m : ℕ) : ringChar (GaloisField 3 m) ≠ 2 := by
  rw [ringChar.eq (GaloisField 3 m) 3]; decide

/-- In `GaloisField 3 m` with `m ≠ 0`, `-1` is a square if and only if `m` is even. -/
theorem isSquare_neg_one_iff_even {m : ℕ} (hm : m ≠ 0) :
    IsSquare (-1 : GaloisField 3 m) ↔ Even m := by
  let _ : Fintype (GaloisField 3 m) := Fintype.ofFinite (GaloisField 3 m)
  have hchar2 : ringChar (GaloisField 3 m) ≠ 2 := ringChar_galoisField_three_ne_two m
  have hcard : Fintype.card (GaloisField 3 m) = 3 ^ m :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 3 m hm)
  rw [FiniteField.isSquare_iff hchar2 (neg_ne_zero.mpr one_ne_zero), hcard]
  refine ⟨fun hpow ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · by_contra hnot_even
    rcases Nat.not_even_iff_odd.mp hnot_even with ⟨k, rfl⟩
    have hmod : 3 ^ (2 * k + 1) % 4 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    have hodd_div : Odd (3 ^ (2 * k + 1) / 2) := ⟨3 ^ (2 * k + 1) / 4, by omega⟩
    rw [Odd.neg_one_pow hodd_div] at hpow
    exact Ring.neg_one_ne_one_of_char_ne_two hchar2 hpow
  · subst hk
    have hmod : 3 ^ (k + k) % 4 = 1 := by
      rw [show k + k = 2 * k by omega, pow_mul, Nat.pow_mod]; norm_num
    have heven_div : Even (3 ^ (k + k) / 2) := ⟨3 ^ (k + k) / 4, by omega⟩
    exact Even.neg_one_pow heven_div

/-- In `GaloisField 3 m` with `m ≠ 0`, `-1` is a non-square if and only if `m` is odd. -/
theorem not_isSquare_neg_one_iff_odd {m : ℕ} (hm : m ≠ 0) :
    ¬ IsSquare (-1 : GaloisField 3 m) ↔ Odd m := by
  rw [isSquare_neg_one_iff_even hm, Nat.not_even_iff_odd]

/-- In `GaloisField 3 m` for odd `m`, `-1` is not a square. -/
theorem not_isSquare_neg_one_of_odd {m : ℕ} (hm : Odd m) :
    ¬ IsSquare (-1 : GaloisField 3 m) :=
  (not_isSquare_neg_one_iff_odd hm.pos.ne').mpr hm

/-- In `GaloisField 3 m` for odd `m`, every element `b` satisfies `IsSquare b` or
`IsSquare (-b)`. -/
theorem isSquare_or_isSquare_neg_of_odd {m : ℕ} (hm : Odd m) (b : GaloisField 3 m) :
    IsSquare b ∨ IsSquare (-b) :=
  FiniteField.isSquare_or_isSquare_neg (not_isSquare_neg_one_of_odd hm) b

/-- In `GaloisField 3 m` with `m ≠ 0`, exactly `(3 ^ m - 1) / 2` elements are non-squares. -/
theorem ncard_not_isSquare {m : ℕ} (hm : m ≠ 0) :
    {b : GaloisField 3 m | ¬ IsSquare b}.ncard = (3 ^ m - 1) / 2 := by
  rw [FiniteField.ncard_not_isSquare (ringChar_galoisField_three_ne_two m),
    GaloisField.card 3 m hm]

/-! ### 2. Two-Conic Capsets in `GaloisField 3 m × GaloisField 3 m` -/

/-- The union of two punctured opposite parabolas
`{(x, x ^ 2) | x ≠ 0} ∪ {(x, -x ^ 2) | x ≠ 0}` in `GaloisField 3 m × GaloisField 3 m`. -/
def twoConicsCapset (m : ℕ) : Set (GaloisField 3 m × GaloisField 3 m) :=
  {(x, x ^ 2) | (x : GaloisField 3 m) (_ : x ≠ 0)} ∪
    {(x, -x ^ 2) | (x : GaloisField 3 m) (_ : x ≠ 0)}

theorem twoConicsCapset_def (m : ℕ) :
    twoConicsCapset m =
      {(x, x ^ 2) | (x : GaloisField 3 m) (_ : x ≠ 0)} ∪
        {(x, -x ^ 2) | (x : GaloisField 3 m) (_ : x ≠ 0)} := by
  rfl

@[simp, grind =]
theorem mem_twoConicsCapset {m : ℕ} {p : GaloisField 3 m × GaloisField 3 m} :
    p ∈ twoConicsCapset m ↔ p.1 ≠ 0 ∧ (p.2 = p.1 ^ 2 ∨ p.2 = -p.1 ^ 2) := by
  rw [twoConicsCapset_def]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨hx, Or.inl rfl⟩
    · exact ⟨hx, Or.inr rfl⟩
  · rintro ⟨hp1, hp2 | hp2⟩
    · exact Or.inl ⟨p.1, hp1, Prod.ext rfl hp2.symm⟩
    · exact Or.inr ⟨p.1, hp1, Prod.ext rfl hp2.symm⟩

private lemma eq_of_add_eq_zero_of_sq_add_eq_zero {m : ℕ} {x₁ x₂ x₃ : GaloisField 3 m}
    (hsum : x₁ + x₂ + x₃ = 0) (hsq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 0) :
    x₁ = x₂ ∧ x₂ = x₃ := by
  have h3 := three_char_zero m
  have hx3 : x₃ = -(x₁ + x₂) := eq_neg_of_add_eq_zero_right hsum
  have hdiff_sq : (x₁ - x₂) ^ 2 = 0 := by
    calc (x₁ - x₂) ^ 2
        = (3 : GaloisField 3 m) * (x₁ ^ 2 + x₂ ^ 2) -
            (x₁ ^ 2 + x₂ ^ 2 + (-(x₁ + x₂)) ^ 2) := by ring
      _ = 0 := by rw [h3, zero_mul, ← hx3, hsq, sub_self]
  have hx12 : x₁ = x₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
  subst hx12
  refine ⟨rfl, ?_⟩
  calc x₁ = (3 : GaloisField 3 m) * x₁ - (x₁ + x₁) := by ring
    _ = x₃ := by rw [h3, zero_mul, zero_sub, hx3]

private lemma false_of_add_eq_zero_of_sq_sub_eq_zero {m : ℕ} (u v w : GaloisField 3 m)
    (hu : u ≠ 0) (hv : v ≠ 0) (hsum : u + v + w = 0) (hsq : u ^ 2 + v ^ 2 - w ^ 2 = 0) :
    False := by
  have h3 := three_char_zero m
  have hw : w = -(u + v) := eq_neg_of_add_eq_zero_right hsum
  have huv : u * v = 0 := by
    calc u * v
        = (u ^ 2 + v ^ 2 - (-(u + v)) ^ 2) + (3 : GaloisField 3 m) * (u * v) := by ring
      _ = 0 := by rw [← hw, hsq, h3, zero_mul, add_zero]
  exact mul_ne_zero hu hv huv

/-- For every `m : ℕ`, `twoConicsCapset m` is a capset in
`GaloisField 3 m × GaloisField 3 m`. -/
theorem isCapset_twoConicsCapset (m : ℕ) : Set.IsCapset (twoConicsCapset m) := by
  rw [Set.isCapset_iff_add_eq_zero]
  rintro ⟨x₁, y₁⟩ hp ⟨x₂, y₂⟩ hq ⟨x₃, y₃⟩ hr hsum
  simp only [mem_twoConicsCapset] at hp hq hr
  have h1 : x₁ + x₂ + x₃ = 0 := congrArg Prod.fst hsum
  have h2 : y₁ + y₂ + y₃ = 0 := congrArg Prod.snd hsum
  rcases hp with ⟨hx₁, rfl | rfl⟩ <;>
    rcases hq with ⟨hx₂, rfl | rfl⟩ <;>
    rcases hr with ⟨hx₃, rfl | rfl⟩
  · rcases eq_of_add_eq_zero_of_sq_add_eq_zero h1 h2 with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · exact False.elim (false_of_add_eq_zero_of_sq_sub_eq_zero x₁ x₂ x₃ hx₁ hx₂ h1
      (by linear_combination h2))
  · exact False.elim (false_of_add_eq_zero_of_sq_sub_eq_zero x₁ x₃ x₂ hx₁ hx₃
      (by linear_combination h1) (by linear_combination h2))
  · exact False.elim (false_of_add_eq_zero_of_sq_sub_eq_zero x₂ x₃ x₁ hx₂ hx₃
      (by linear_combination h1) (by linear_combination -h2))
  · exact False.elim (false_of_add_eq_zero_of_sq_sub_eq_zero x₂ x₃ x₁ hx₂ hx₃
      (by linear_combination h1) (by linear_combination h2))
  · exact False.elim (false_of_add_eq_zero_of_sq_sub_eq_zero x₁ x₃ x₂ hx₁ hx₃
      (by linear_combination h1) (by linear_combination -h2))
  · exact False.elim (false_of_add_eq_zero_of_sq_sub_eq_zero x₁ x₂ x₃ hx₁ hx₂ h1
      (by linear_combination -h2))
  · rcases eq_of_add_eq_zero_of_sq_add_eq_zero h1 (by linear_combination -h2) with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- For `m ≠ 0`, `twoConicsCapset m` has cardinality `2 * (3 ^ m - 1)`. -/
theorem ncard_twoConicsCapset {m : ℕ} (hm : m ≠ 0) :
    (twoConicsCapset m).ncard = 2 * (3 ^ m - 1) := by
  let F := GaloisField 3 m
  let S : Set F := {x : F | x ≠ 0}
  let Cpos : Set (F × F) := {(x, x ^ 2) | (x : F) (_ : x ≠ 0)}
  let Cneg : Set (F × F) := {(x, -x ^ 2) | (x : F) (_ : x ≠ 0)}
  have hS_union : ({0} : Set F) ∪ S = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ em (x = 0)
  have hS_disj : Disjoint ({0} : Set F) S := Set.disjoint_singleton_left.mpr fun h ↦ h rfl
  have hS_card : S.ncard = 3 ^ m - 1 := by
    have huniv : (Set.univ : Set F).ncard = 1 + S.ncard := by
      rw [← hS_union, Set.ncard_union_eq hS_disj, Set.ncard_singleton]
    rw [Set.ncard_univ, GaloisField.card 3 m hm] at huniv; omega
  have hpos_img : Cpos = (fun x : F ↦ (x, x ^ 2)) '' S := by ext p; simp [Cpos, S]
  have hneg_img : Cneg = (fun x : F ↦ (x, -x ^ 2)) '' S := by ext p; simp [Cneg, S]
  have hdisj : Disjoint Cpos Cneg := Set.disjoint_left.mpr fun _ ⟨x, hx, hp1⟩ ⟨x', _, hp2⟩ ↦ by
    have heq : (x, x ^ 2) = (x', -x' ^ 2) := hp1.trans hp2.symm
    have hxx : x' = x := (congrArg Prod.fst heq).symm
    have hsq : x ^ 2 = -x ^ 2 := by simpa [hxx] using congrArg Prod.snd heq
    exact hx <| sq_eq_zero_iff.mp <| by
      calc x ^ 2 = (3 : F) * x ^ 2 - (x ^ 2 - (-x ^ 2)) := by ring
        _ = 0 := by rw [three_char_zero m, zero_mul, ← hsq, sub_self, sub_self]
  rw [twoConicsCapset_def]
  change (Cpos ∪ Cneg).ncard = 2 * (3 ^ m - 1)
  rw [Set.ncard_union_eq hdisj, hpos_img, hneg_img,
    Set.ncard_image_of_injective S (fun _ _ h ↦ congrArg Prod.fst h),
    Set.ncard_image_of_injective S (fun _ _ h ↦ congrArg Prod.fst h), hS_card, two_mul]

/-- Every point `p` outside `twoConicsCapset m ∪ ({0} ×ˢ {b | ¬ IsSquare b})` sums to `0` with two
distinct points of `twoConicsCapset m`. -/
theorem exists_ne_mem_twoConicsCapset_add_eq_zero {m : ℕ}
    {p : GaloisField 3 m × GaloisField 3 m}
    (hp : p ∉ twoConicsCapset m ∪ ({0} ×ˢ {b : GaloisField 3 m | ¬ IsSquare b})) :
    ∃ q ∈ twoConicsCapset m, ∃ r ∈ twoConicsCapset m, q ≠ r ∧ p + q + r = 0 := by
  have hpC : p ∉ twoConicsCapset m := fun h ↦ hp (Set.mem_union_left _ h)
  have hpN : p ∉ ({0} : Set (GaloisField 3 m)) ×ˢ {b : GaloisField 3 m | ¬ IsSquare b} :=
    fun h ↦ hp (Set.mem_union_right _ h)
  have h3 := three_char_zero m
  rcases p with ⟨a, b⟩
  by_cases ha : a = 0
  · subst ha
    have hbsq : IsSquare b := by by_contra hnb; exact hpN ⟨rfl, hnb⟩
    by_cases hb0 : b = 0
    · subst hb0
      have h1_ne : (1 : GaloisField 3 m) ≠ -1 :=
        (Ring.neg_one_ne_one_of_char_ne_two (ringChar_galoisField_three_ne_two m)).symm
      exact ⟨(1, 1), by simp, (-1, -1),
        by simp [neg_ne_zero.mpr (one_ne_zero (α := GaloisField 3 m))],
        fun h ↦ h1_ne (congrArg Prod.fst h), by ext <;> simp⟩
    · rcases hbsq with ⟨x, hx⟩
      have hx0 : x ≠ 0 := fun h ↦ hb0 (by rw [hx, h, mul_zero])
      have hx_ne_neg : x ≠ -x := fun heq ↦ hx0 <| by
        calc x = (3 : GaloisField 3 m) * x - (x - (-x)) := by ring
          _ = 0 := by rw [h3, zero_mul, ← heq, sub_self, sub_self]
      refine ⟨(x, x ^ 2), by simp [hx0], (-x, x ^ 2), by simp [hx0],
        fun h ↦ hx_ne_neg (congrArg Prod.fst h), Prod.ext (by simp) ?_⟩
      simp only [Prod.mk_add_mk, Prod.snd_zero, hx, ← sq]
      calc x ^ 2 + x ^ 2 + x ^ 2 = (3 : GaloisField 3 m) * x ^ 2 := by ring
        _ = 0 := by rw [h3, zero_mul]
  · simp only [mem_twoConicsCapset, ha, Ne, not_false_eq_true, true_and, not_or] at hpC
    rcases hpC with ⟨hb_pos, hb_neg⟩
    let x₁ : GaloisField 3 m := (a ^ 2 - b) / a
    let x₂ : GaloisField 3 m := -(a + x₁)
    have hnum : a * x₁ = a ^ 2 - b := mul_div_cancel₀ (a ^ 2 - b) ha
    have hx₁ : x₁ ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hb_pos)) ha
    have hx₂ : x₂ ≠ 0 := fun h0 ↦ hb_neg <| eq_neg_of_add_eq_zero_left <| by
      have hmul : a * (a + x₁) = 0 := by rw [neg_eq_zero.mp h0, mul_zero]
      calc b + a ^ 2 = (3 : GaloisField 3 m) * a ^ 2 - (a * a + a * x₁) := by rw [hnum]; ring
        _ = (3 : GaloisField 3 m) * a ^ 2 - a * (a + x₁) := by ring
        _ = 0 := by rw [h3, zero_mul, hmul, sub_self]
    have hsum : (a, b) + (x₁, x₁ ^ 2) + (x₂, -x₂ ^ 2) = 0 := by
      refine Prod.ext (by simp only [Prod.mk_add_mk, Prod.fst_zero, x₂]; ring) ?_
      simp only [Prod.mk_add_mk, Prod.snd_zero, x₂]
      calc b + x₁ ^ 2 + -(-(a + x₁)) ^ 2
          = b - a ^ 2 + a * x₁ - (3 : GaloisField 3 m) * (a * x₁) := by ring
        _ = 0 := by rw [hnum, h3, zero_mul, sub_zero]; ring
    have hqr_ne : ((x₁, x₁ ^ 2) : GaloisField 3 m × GaloisField 3 m) ≠ (x₂, -x₂ ^ 2) := fun heq ↦
      hx₁ <| sq_eq_zero_iff.mp <| by
        have hx12 : x₁ = x₂ := congrArg Prod.fst heq
        have hyy : x₁ ^ 2 = -x₁ ^ 2 := by simpa [← hx12] using congrArg Prod.snd heq
        calc x₁ ^ 2 = (3 : GaloisField 3 m) * x₁ ^ 2 - (x₁ ^ 2 - (-x₁ ^ 2)) := by ring
          _ = 0 := by rw [h3, zero_mul, ← hyy, sub_self, sub_self]
    exact ⟨(x₁, x₁ ^ 2), by simp [hx₁], (x₂, -x₂ ^ 2), by simp [hx₂], hqr_ne, hsum⟩

/-- Every point `p` outside `twoConicsCapset m ∪ ({0} ×ˢ {b | ¬ IsSquare b})` is
`ZMod 3`-collinear with two distinct points of `twoConicsCapset m`. -/
theorem collinear_pair_twoConicsCapset_of_notMem {m : ℕ}
    {p : GaloisField 3 m × GaloisField 3 m}
    (hp : p ∉ twoConicsCapset m ∪ ({0} ×ˢ {b : GaloisField 3 m | ¬ IsSquare b})) :
    ∃ q ∈ twoConicsCapset m, ∃ r ∈ twoConicsCapset m,
      q ≠ r ∧ Collinear (ZMod 3) ({p, q, r} : Set (GaloisField 3 m × GaloisField 3 m)) := by
  have hpC : p ∉ twoConicsCapset m := fun h ↦ hp (Set.mem_union_left _ h)
  rcases exists_ne_mem_twoConicsCapset_add_eq_zero hp with ⟨q, hq, r, hr, hqr, hsum⟩
  exact ⟨q, hq, r, hr, hqr, (Set.collinear_zmod_three_triple_iff
    (by rintro rfl; exact hpC hq) hqr (by rintro rfl; exact hpC hr)).mpr hsum⟩

/-- When `m` is odd, `twoConicsCapset m` is a complete capset in
`GaloisField 3 m × GaloisField 3 m`. -/
theorem isCompleteCapset_twoConicsCapset {m : ℕ} (hm : Odd m) :
    Set.IsCompleteCapset (twoConicsCapset m) := by
  rw [Set.isCompleteCapset_iff_exists_add_eq_zero]
  refine ⟨isCapset_twoConicsCapset m, fun p hpC ↦ ?_⟩
  by_cases hp : p ∈ twoConicsCapset m ∪ ({0} ×ˢ {b : GaloisField 3 m | ¬ IsSquare b})
  · rcases hp with hp1 | ⟨hp1, hnb⟩
    · exact False.elim (hpC hp1)
    · rcases p with ⟨a, b⟩; dsimp only at hp1 hnb; subst hp1
      rcases (isSquare_or_isSquare_neg_of_odd hm b).resolve_left hnb with ⟨x, hx⟩
      have hx0 : x ≠ 0 := fun h0 ↦
        hnb ((neg_eq_zero.mp (hx.trans (by rw [h0, mul_zero]))) ▸ IsSquare.zero)
      have hb_eq : b = -x ^ 2 := by simpa [neg_neg, ← sq] using congrArg Neg.neg hx
      refine ⟨(x, -x ^ 2), by simp [hx0], (-x, -x ^ 2), by simp [hx0], Prod.ext (by simp) ?_⟩
      simp only [Prod.mk_add_mk, Prod.snd_zero, hb_eq]
      calc -x ^ 2 + -x ^ 2 + -x ^ 2 = -((3 : GaloisField 3 m) * x ^ 2) := by ring
        _ = 0 := by rw [three_char_zero m, zero_mul, neg_zero]
  · rcases exists_ne_mem_twoConicsCapset_add_eq_zero hp with ⟨q, hq, r, hr, _, hsum⟩
    exact ⟨q, hq, r, hr, hsum⟩

private lemma isSquare_of_zero_add_twoConicsCapset {m : ℕ} (hm0 : m ≠ 0) (hme : Even m)
    {b : GaloisField 3 m} {q r : GaloisField 3 m × GaloisField 3 m}
    (hq : q ∈ twoConicsCapset m) (hr : r ∈ twoConicsCapset m)
    (hsum : (0, b) + q + r = 0) : IsSquare b := by
  rcases q with ⟨x₁, y₁⟩; rcases r with ⟨x₂, y₂⟩
  simp only [mem_twoConicsCapset] at hq hr
  have hx₂_eq : x₂ = -x₁ := eq_neg_of_add_eq_zero_right (by simpa using congrArg Prod.fst hsum)
  have hx₂_sq : x₂ ^ 2 = x₁ ^ 2 := by rw [hx₂_eq, neg_sq]
  have hy_sum : b + y₁ + y₂ = 0 := congrArg Prod.snd hsum
  have h3 := three_char_zero m
  have hneg1_sq : IsSquare (-1 : GaloisField 3 m) := (isSquare_neg_one_iff_even hm0).mpr hme
  rcases hq with ⟨_, rfl | rfl⟩ <;> rcases hr with ⟨_, rfl | rfl⟩ <;> rw [hx₂_sq] at hy_sum
  · have hb_eq : b = x₁ ^ 2 := by
      calc b = (b + x₁ ^ 2 + x₁ ^ 2) + x₁ ^ 2 - (3 : GaloisField 3 m) * x₁ ^ 2 := by ring
        _ = x₁ ^ 2 := by rw [hy_sum, h3, zero_mul, zero_add, sub_zero]
    exact ⟨x₁, by rw [hb_eq, sq]⟩
  · exact (show b = 0 by linear_combination hy_sum) ▸ IsSquare.zero
  · exact (show b = 0 by linear_combination hy_sum) ▸ IsSquare.zero
  · have hb_eq : b = (-1 : GaloisField 3 m) * x₁ ^ 2 := by
      calc b = (b + -x₁ ^ 2 + -x₁ ^ 2) + (3 : GaloisField 3 m) * x₁ ^ 2 +
            (-1 : GaloisField 3 m) * x₁ ^ 2 := by ring
        _ = (-1 : GaloisField 3 m) * x₁ ^ 2 := by rw [hy_sum, h3]; ring
    exact hb_eq ▸ hneg1_sq.mul ⟨x₁, sq x₁⟩

/-- When `m ≠ 0` and `m` is even, `twoConicsCapset m` is not a complete capset in
`GaloisField 3 m × GaloisField 3 m`. -/
theorem not_isCompleteCapset_twoConicsCapset {m : ℕ} (hm0 : m ≠ 0) (hme : Even m) :
    ¬ Set.IsCompleteCapset (twoConicsCapset m) := by
  intro hcomp
  obtain ⟨b, hnb⟩ := FiniteField.exists_nonsquare (ringChar_galoisField_three_ne_two m)
  have hp_not : ((0 : GaloisField 3 m), b) ∉ twoConicsCapset m := by simp
  rcases (Set.isCompleteCapset_iff_exists_add_eq_zero (twoConicsCapset m)).mp hcomp |>.2
      (0, b) hp_not with ⟨q, hq, r, hr, hsum⟩
  exact hnb (isSquare_of_zero_add_twoConicsCapset hm0 hme hq hr hsum)

/-- Coordinate transport of `twoConicsCapset m` to `Finset (Fin (2 * m) → ZMod 3)` is a cap set
for every `m ≠ 0`. -/
theorem isCapSet_prodToFinset_twoConicsCapset {m : ℕ} (hm : m ≠ 0) :
    (prodToFinset hm (twoConicsCapset m)).IsCapSet :=
  (isCapSet_prodToFinset_iff hm (twoConicsCapset m)).mpr (isCapset_twoConicsCapset m)

/-- Coordinate transport of `twoConicsCapset m` to `Finset (Fin (2 * m) → ZMod 3)` has cardinality
`2 * (3 ^ m - 1)` for every `m ≠ 0`. -/
theorem card_prodToFinset_twoConicsCapset {m : ℕ} (hm : m ≠ 0) :
    (prodToFinset hm (twoConicsCapset m)).card = 2 * (3 ^ m - 1) :=
  (card_prodToFinset hm (twoConicsCapset m)).trans (ncard_twoConicsCapset hm)

/-- For odd `m`, the coordinate transport of `twoConicsCapset m` to
`Finset (Fin (2 * m) → ZMod 3)` is a complete cap set. -/
theorem isCompleteCapSet_prodToFinset_twoConicsCapset {m : ℕ} (hm : Odd m) :
    Finset.IsCompleteCapSet (prodToFinset hm.pos.ne' (twoConicsCapset m)) :=
  (isCompleteCapSet_prodToFinset_iff hm.pos.ne' (twoConicsCapset m)).mpr
    (isCompleteCapset_twoConicsCapset hm)

/-- For `m ≠ 0` and even `m`, the coordinate transport of `twoConicsCapset m` to
`Finset (Fin (2 * m) → ZMod 3)` is not a complete cap set. -/
theorem not_isCompleteCapSet_prodToFinset_twoConicsCapset {m : ℕ} (hm0 : m ≠ 0) (hme : Even m) :
    ¬ Finset.IsCompleteCapSet (prodToFinset hm0 (twoConicsCapset m)) := by
  rw [isCompleteCapSet_prodToFinset_iff]
  exact not_isCompleteCapset_twoConicsCapset hm0 hme

end GaloisField

/-! ### 3. Product Doubling `C × {0, 1}` -/

private lemma zmod3_cases (c : ZMod 3) : c = 0 ∨ c = 1 ∨ c = 2 :=
  (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) c

namespace Set
open _root_.Set

section ProdZeroOne

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

private lemma add_self_add_self_zmod3_mod (v : V) : v + v + v = 0 := by
  have h1 : ((1 : ZMod 3) + 1 + 1) • v = (0 : ZMod 3) • v := rfl
  simpa only [add_smul, one_smul, zero_smul] using h1

private lemma zero_one_sum_eq_zero_zmod3 {a b c : ZMod 3}
    (ha : a ∈ ({0, 1} : Set (ZMod 3))) (hb : b ∈ ({0, 1} : Set (ZMod 3)))
    (hc : c ∈ ({0, 1} : Set (ZMod 3))) (hsum : a + b + c = 0) : a = b ∧ b = c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    revert hsum <;> decide

/-- If `C` is a capset in a `ZMod 3`-module `V`, then `C ×ˢ {0, 1}` is a capset in
`V × ZMod 3`. -/
theorem IsCapset.prod_zero_one {C : Set V} (hC : Set.IsCapset C) :
    Set.IsCapset (C ×ˢ ({0, 1} : Set (ZMod 3))) := by
  rw [isCapset_iff_add_eq_zero] at hC ⊢
  rintro ⟨x₁, c₁⟩ ⟨hx₁, hc₁⟩ ⟨x₂, c₂⟩ ⟨hx₂, hc₂⟩ ⟨x₃, c₃⟩ ⟨hx₃, hc₃⟩ hsum
  rcases hC hx₁ hx₂ hx₃ (congrArg Prod.fst hsum) with ⟨rfl, rfl⟩
  rcases zero_one_sum_eq_zero_zmod3 hc₁ hc₂ hc₃ (congrArg Prod.snd hsum) with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

/-- If `C` is a complete capset in a `ZMod 3`-module `V`, then `C ×ˢ {0, 1}` is a complete capset
in `V × ZMod 3`. -/
theorem IsCompleteCapset.prod_zero_one {C : Set V} (hC : Set.IsCompleteCapset C) :
    Set.IsCompleteCapset (C ×ˢ ({0, 1} : Set (ZMod 3))) := by
  rw [isCompleteCapset_iff_exists_add_eq_zero] at hC ⊢
  rcases hC with ⟨hCcap, hCcov⟩
  refine ⟨hCcap.prod_zero_one, ?_⟩
  rintro ⟨p₀, c⟩ hp
  have h111 : (1 : ZMod 3) + 1 + 1 = 0 := by decide
  have h201 : (2 : ZMod 3) + 0 + 1 = 0 := by decide
  rcases zmod3_cases c with rfl | rfl | rfl
  · rcases hCcov p₀ (fun h ↦ hp ⟨h, Or.inl rfl⟩) with ⟨q₀, hq₀, q₁, hq₁, hsum⟩
    exact ⟨(q₀, 0), ⟨hq₀, Or.inl rfl⟩, (q₁, 0), ⟨hq₁, Or.inl rfl⟩, Prod.ext hsum rfl⟩
  · rcases hCcov p₀ (fun h ↦ hp ⟨h, Or.inr rfl⟩) with ⟨q₀, hq₀, q₁, hq₁, hsum⟩
    exact ⟨(q₀, 1), ⟨hq₀, Or.inr rfl⟩, (q₁, 1), ⟨hq₁, Or.inr rfl⟩, Prod.ext hsum h111⟩
  · by_cases hp₀ : p₀ ∈ C
    · exact ⟨(p₀, 0), ⟨hp₀, Or.inl rfl⟩, (p₀, 1), ⟨hp₀, Or.inr rfl⟩,
        Prod.ext (add_self_add_self_zmod3_mod p₀) h201⟩
    · rcases hCcov p₀ hp₀ with ⟨q₀, hq₀, q₁, hq₁, hsum⟩
      exact ⟨(q₀, 0), ⟨hq₀, Or.inl rfl⟩, (q₁, 1), ⟨hq₁, Or.inr rfl⟩, Prod.ext hsum h201⟩

end ProdZeroOne

end Set

namespace Finset
open _root_.Finset

private def snocLinearEquiv (n : ℕ) :
    ((Fin n → ZMod 3) × ZMod 3) ≃ₗ[ZMod 3] (Fin (n + 1) → ZMod 3) where
  toFun p := Fin.snoc p.1 p.2
  invFun v := (Fin.init v, v (Fin.last n))
  map_add' _ _ := by ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
  map_smul' _ _ := by ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
  left_inv _ := by ext <;> simp
  right_inv v := Fin.snoc_init_self v

/-- Appends final coordinates `0` and `1` to each vector in `A ⊆ Fin n → ZMod 3`, yielding a
subset of `Fin (n + 1) → ZMod 3` of cardinality `2 * A.card`. -/
def snocZeroOne {n : ℕ} (A : Finset (Fin n → ZMod 3)) : Finset (Fin (n + 1) → ZMod 3) :=
  (A ×ˢ ({0, 1} : Finset (ZMod 3))).map
    ⟨fun p ↦ Fin.snoc p.1 p.2, fun p q h ↦
      Prod.ext (by simpa using congrArg Fin.init h)
        (by simpa using congrArg (fun v ↦ v (Fin.last n)) h)⟩

theorem snocZeroOne_def {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    snocZeroOne A =
      (A ×ˢ ({0, 1} : Finset (ZMod 3))).map
        ⟨fun p ↦ Fin.snoc p.1 p.2, fun p q h ↦
          Prod.ext (by simpa using congrArg Fin.init h)
            (by simpa using congrArg (fun v ↦ v (Fin.last n)) h)⟩ := by
  rfl

@[simp, grind =]
theorem mem_snocZeroOne {n : ℕ} {A : Finset (Fin n → ZMod 3)} {v : Fin (n + 1) → ZMod 3} :
    v ∈ snocZeroOne A ↔ Fin.init v ∈ A ∧ (v (Fin.last n) = 0 ∨ v (Fin.last n) = 1) := by
  rw [snocZeroOne_def, mem_map]
  constructor
  · rintro ⟨⟨u, c⟩, hmem, heq⟩
    have hv : Fin.snoc u c = v := heq
    subst hv
    rw [Fin.init_snoc, Fin.snoc_last]
    simpa only [mem_product, mem_insert, mem_singleton] using hmem
  · rintro ⟨hinit, hlast⟩
    refine ⟨(Fin.init v, v (Fin.last n)), ?_, Fin.snoc_init_self v⟩
    simpa only [mem_product, mem_insert, mem_singleton] using ⟨hinit, hlast⟩

private lemma coe_snocZeroOne {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    (snocZeroOne A : Set (Fin (n + 1) → ZMod 3)) =
      snocLinearEquiv n '' ((A : Set (Fin n → ZMod 3)) ×ˢ ({0, 1} : Set (ZMod 3))) := by
  ext v
  rw [mem_coe, mem_snocZeroOne]
  constructor
  · rintro ⟨hinit, hlast⟩
    exact ⟨(Fin.init v, v (Fin.last n)), ⟨hinit, hlast⟩, Fin.snoc_init_self v⟩
  · rintro ⟨⟨u, c⟩, ⟨hu, hc⟩, heq⟩
    have hv : Fin.snoc u c = v := heq
    subst hv
    rw [Fin.init_snoc, Fin.snoc_last]
    exact ⟨hu, hc⟩

@[simp]
theorem card_snocZeroOne {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    (snocZeroOne A).card = 2 * A.card := by
  rw [snocZeroOne_def, card_map, card_product]
  have h01 : ({0, 1} : Finset (ZMod 3)).card = 2 := by decide
  rw [h01, mul_comm]

/-- Appending `{0, 1}` in the last coordinate preserves `Finset.IsCapSet`. -/
theorem IsCapSet.snocZeroOne {n : ℕ} {A : Finset (Fin n → ZMod 3)} (hA : A.IsCapSet) :
    (snocZeroOne A).IsCapSet := by
  rw [← isCapset_coe_iff, coe_snocZeroOne, Set.isCapset_image_linearEquiv_iff]
  exact ((isCapset_coe_iff A).mpr hA).prod_zero_one

/-- Appending `{0, 1}` in the last coordinate preserves `Finset.IsCompleteCapSet`. -/
theorem IsCompleteCapSet.snocZeroOne {n : ℕ} {A : Finset (Fin n → ZMod 3)}
    (hA : IsCompleteCapSet A) : IsCompleteCapSet (snocZeroOne A) := by
  rw [← isCompleteCapSet_coe_iff, coe_snocZeroOne, Set.isCompleteCapset_image_linearEquiv_iff]
  exact ((isCompleteCapSet_coe_iff A).mpr hA).prod_zero_one

end Finset

/-! ### 4. Even-`m` Completion Bounds and Small Complete Capsets of Size $O(\sqrt{3^n})$ -/

namespace GaloisField
open _root_.GaloisField

/-- Any capset `C` in `GaloisField 3 m × GaloisField 3 m` containing `twoConicsCapset m` is
contained in `twoConicsCapset m ∪ ({0} ×ˢ {b | ¬ IsSquare b})`. -/
theorem subset_twoConicsCapset_union_of_isCapset {m : ℕ}
    {C : Set (GaloisField 3 m × GaloisField 3 m)}
    (hC : Set.IsCapset C) (hsub : twoConicsCapset m ⊆ C) :
    C ⊆ twoConicsCapset m ∪ ({0} ×ˢ {b : GaloisField 3 m | ¬ IsSquare b}) := by
  intro p hpC
  by_contra hp_not
  rcases exists_ne_mem_twoConicsCapset_add_eq_zero hp_not with ⟨q, hq, r, hr, hqr, hsum⟩
  have heq := (Set.isCapset_iff_add_eq_zero C).mp hC hpC (hsub hq) (hsub hr) hsum
  exact hqr heq.2

/-- For `m ≠ 0`, every capset `C` in `GaloisField 3 m × GaloisField 3 m` containing
`twoConicsCapset m` satisfies `C.ncard ≤ 2 * (3 ^ m - 1) + (3 ^ m - 1) / 2`. -/
theorem ncard_le_of_isCapset_of_twoConicsCapset_subset {m : ℕ} (hm : m ≠ 0)
    {C : Set (GaloisField 3 m × GaloisField 3 m)}
    (hC : Set.IsCapset C) (hsub : twoConicsCapset m ⊆ C) :
    C.ncard ≤ 2 * (3 ^ m - 1) + (3 ^ m - 1) / 2 := by
  let N : Set (GaloisField 3 m × GaloisField 3 m) :=
    ({0} : Set (GaloisField 3 m)) ×ˢ {b : GaloisField 3 m | ¬ IsSquare b}
  have hN_img : N = (fun b : GaloisField 3 m ↦ ((0 : GaloisField 3 m), b)) ''
      {b : GaloisField 3 m | ¬ IsSquare b} := by
    ext ⟨a, b⟩
    simp [N, eq_comm, and_comm]
  have hN_card : N.ncard = (3 ^ m - 1) / 2 := by
    rw [hN_img, Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
      ncard_not_isSquare hm]
  calc C.ncard
      ≤ (twoConicsCapset m ∪ N).ncard :=
        Set.ncard_le_ncard (subset_twoConicsCapset_union_of_isCapset hC hsub) (Set.toFinite _)
    _ ≤ (twoConicsCapset m).ncard + N.ncard := Set.ncard_union_le (twoConicsCapset m) N
    _ = 2 * (3 ^ m - 1) + (3 ^ m - 1) / 2 := by rw [ncard_twoConicsCapset hm, hN_card]

/-- For `m ≠ 0`, every capset `C` in `GaloisField 3 m × GaloisField 3 m` containing
`twoConicsCapset m` satisfies `C.ncard ≤ 5 * (3 ^ m - 1) / 2`. -/
theorem ncard_le_five_mul_div_two_of_isCapset_of_twoConicsCapset_subset {m : ℕ} (hm : m ≠ 0)
    {C : Set (GaloisField 3 m × GaloisField 3 m)}
    (hC : Set.IsCapset C) (hsub : twoConicsCapset m ⊆ C) :
    C.ncard ≤ 5 * (3 ^ m - 1) / 2 := by
  have hle := ncard_le_of_isCapset_of_twoConicsCapset_subset hm hC hsub
  omega

/-- Non-vacuity witness for `GaloisField.not_isCompleteCapset_nonsquareScaledSqUnion`: there exist
a non-square `d : ZMod 3`, an element `s : GaloisField 3 2` with
`s ^ 2 = algebraMap (ZMod 3) (GaloisField 3 2) d`, and a non-square `lam : GaloisField 3 2`. -/
theorem exists_nonsquare_sqrt_and_nonsquare_two :
    ∃ (d : ZMod 3) (s lam : GaloisField 3 2),
      ¬ IsSquare d ∧ s ^ 2 = algebraMap (ZMod 3) (GaloisField 3 2) d ∧ ¬ IsSquare lam := by
  have hd : ¬ IsSquare (2 : ZMod 3) := by decide
  have hmap : algebraMap (ZMod 3) (GaloisField 3 2) 2 = -1 := by
    have h2 : (2 : ZMod 3) = -1 := by decide
    rw [h2, map_neg, map_one]
  obtain ⟨s, hs⟩ := (isSquare_neg_one_iff_even (m := 2) (by decide)).mpr ⟨1, rfl⟩
  obtain ⟨lam, hlam⟩ := FiniteField.exists_nonsquare (ringChar_galoisField_three_ne_two 2)
  exact ⟨2, s, lam, hd, by rw [sq, ← hs, hmap], hlam⟩

private lemma isCapset_twoConicsCapset_union_zero_prod {m : ℕ} (hm0 : m ≠ 0) (hme : Even m)
    {T : Set (GaloisField 3 m)} (hT : Set.IsCapset T) (hTnonsq : ∀ u ∈ T, ¬ IsSquare u) :
    Set.IsCapset (twoConicsCapset m ∪ (({0} : Set (GaloisField 3 m)) ×ˢ T)) := by
  rw [Set.isCapset_iff_add_eq_zero] at hT ⊢
  intro p hp q hq r hr hsum
  have h1 : p.1 + q.1 + r.1 = 0 := congrArg Prod.fst hsum
  have hno : ∀ {u : GaloisField 3 m × GaloisField 3 m}
      {v w : GaloisField 3 m × GaloisField 3 m},
      u.1 = 0 → u.2 ∈ T → v ∈ twoConicsCapset m → w ∈ twoConicsCapset m →
      u + v + w = 0 → False := fun {u v w} hu0 huT hv hw huvw ↦ by
    rcases u with ⟨u₁, u₂⟩
    dsimp only at hu0 huT
    subst hu0
    exact hTnonsq u₂ huT (isSquare_of_zero_add_twoConicsCapset hm0 hme hv hw huvw)
  rcases hp with hpC | ⟨hp0, hpT⟩ <;> rcases hq with hqC | ⟨hq0, hqT⟩ <;>
    rcases hr with hrC | ⟨hr0, hrT⟩
  · exact (Set.isCapset_iff_add_eq_zero (twoConicsCapset m)).mp
      (isCapset_twoConicsCapset m) hpC hqC hrC hsum
  · exact False.elim (hno hr0 hrT hpC hqC (by linear_combination hsum))
  · exact False.elim (hno hq0 hqT hpC hrC (by linear_combination hsum))
  · exact False.elim ((mem_twoConicsCapset.mp hpC).1
      (by rwa [hq0, hr0, add_zero, add_zero] at h1))
  · exact False.elim (hno hp0 hpT hqC hrC hsum)
  · exact False.elim ((mem_twoConicsCapset.mp hqC).1
      (by rwa [hp0, hr0, zero_add, add_zero] at h1))
  · exact False.elim ((mem_twoConicsCapset.mp hrC).1
      (by rwa [hp0, hq0, zero_add, zero_add] at h1))
  · rcases hT hpT hqT hrT (congrArg Prod.snd hsum) with ⟨h2pq, h2qr⟩
    exact ⟨Prod.ext (hp0.trans hq0.symm) h2pq, Prod.ext (hq0.trans hr0.symm) h2qr⟩

/-- For `m = 2`, for every non-square `d : ZMod 3`, every root `s : GaloisField 3 2` of
`s ^ 2 = algebraMap (ZMod 3) (GaloisField 3 2) d`, and every non-square `lam : GaloisField 3 2`,
the non-square subset
`S = {lam * (1 + x • s) ^ 2 | x ≠ 0} ∪ {lam * (-1 + x • s) ^ 2 | x ≠ 0}` has cardinality `2`
(`S = {lam * s, -(lam * s)}`), is not a complete capset in `GaloisField 3 2`, and adjoining
`{0} ×ˢ S` to `twoConicsCapset 2` produces a capset of cardinality `18` that is not complete in
`GaloisField 3 2 × GaloisField 3 2`. -/
theorem not_isCompleteCapset_nonsquareScaledSqUnion {d : ZMod 3} {s lam : GaloisField 3 2}
    (hd : ¬ IsSquare d) (hs : s ^ 2 = algebraMap (ZMod 3) (GaloisField 3 2) d)
    (hlam : ¬ IsSquare lam) :
    let S : Set (GaloisField 3 2) :=
      {lam * (1 + algebraMap (ZMod 3) (GaloisField 3 2) x * s) ^ 2 | (x : ZMod 3) (_ : x ≠ 0)} ∪
      {lam * (-1 + algebraMap (ZMod 3) (GaloisField 3 2) x * s) ^ 2 | (x : ZMod 3) (_ : x ≠ 0)}
    S = {lam * s, -(lam * s)} ∧
      S.ncard = 2 ∧
      Set.IsCapset (twoConicsCapset 2 ∪ (({0} : Set (GaloisField 3 2)) ×ˢ S)) ∧
      ¬ Set.IsCompleteCapset S ∧
      ¬ Set.IsCompleteCapset (twoConicsCapset 2 ∪ (({0} : Set (GaloisField 3 2)) ×ˢ S)) := by
  intro S
  have hd_eq : d = -1 := by
    rcases zmod3_cases d with rfl | rfl | rfl
    · exact False.elim (hd ⟨0, by decide⟩)
    · exact False.elim (hd ⟨1, by decide⟩)
    · decide
  have hs_sq : s ^ 2 = -1 := by rw [hs, hd_eq, map_neg, map_one]
  have h3 := three_char_zero 2
  have hlam0 : lam ≠ 0 := fun h ↦ hlam (h ▸ IsSquare.zero)
  have hs0 : s ≠ 0 := fun h ↦
    one_ne_zero (α := GaloisField 3 2) (neg_eq_zero.mp (hs_sq.symm.trans (by rw [h]; ring)))
  have hsq_plus : (1 + s) ^ 2 = -s := by
    calc (1 + s) ^ 2 = 1 + s ^ 2 + (3 : GaloisField 3 2) * s - s := by ring
      _ = -s := by rw [hs_sq, h3]; ring
  have hsq_minus : (1 - s) ^ 2 = s := by
    calc (1 - s) ^ 2 = 1 + s ^ 2 - (3 : GaloisField 3 2) * s + s := by ring
      _ = s := by rw [hs_sq, h3]; ring
  have hmap2 : algebraMap (ZMod 3) (GaloisField 3 2) 2 = -1 := by
    rw [(by decide : (2 : ZMod 3) = -1), map_neg, map_one]
  have hS_eq : S = {lam * s, -(lam * s)} := by
    ext u
    simp only [S, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> rcases zmod3_cases x with rfl | rfl | rfl
      · exact False.elim (hx rfl)
      · exact Or.inr (by rw [map_one, one_mul, hsq_plus, mul_neg])
      · exact Or.inl (by rw [hmap2, neg_one_mul, ← sub_eq_add_neg, hsq_minus])
      · exact False.elim (hx rfl)
      · exact Or.inl (by rw [map_one, one_mul, show (-1 + s) ^ 2 = (1 - s) ^ 2 by ring, hsq_minus])
      · exact Or.inr (by
          rw [hmap2, neg_one_mul, show (-1 + -s) ^ 2 = (1 + s) ^ 2 by ring, hsq_plus, mul_neg])
    · rintro (rfl | rfl)
      · exact Or.inr ⟨1, by decide, by
          rw [map_one, one_mul, show (-1 + s) ^ 2 = (1 - s) ^ 2 by ring, hsq_minus]⟩
      · exact Or.inl ⟨1, by decide, by rw [map_one, one_mul, hsq_plus, mul_neg]⟩
  have hlams_ne : lam * s ≠ -(lam * s) := fun heq ↦ mul_ne_zero hlam0 hs0 <| by
    calc lam * s = (3 : GaloisField 3 2) * (lam * s) - (lam * s - -(lam * s)) := by ring
      _ = 0 := by rw [h3, zero_mul, ← heq, sub_self, sub_self]
  have h1_ne : (-1 : GaloisField 3 2) ≠ 1 :=
    Ring.neg_one_ne_one_of_char_ne_two (ringChar_galoisField_three_ne_two 2)
  have hlam_notMem : lam ∉ S := by
    rw [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h1 | h2)
    · have hs1 : s = 1 := mul_left_cancel₀ hlam0 (h1.symm.trans (mul_one lam).symm)
      exact h1_ne (hs_sq.symm.trans (by rw [hs1, one_pow]))
    · have h2' : lam * (-s) = lam * 1 := by rw [mul_neg, ← h2, mul_one]
      have hs1 : s = -1 := neg_eq_iff_eq_neg.mp (mul_left_cancel₀ hlam0 h2')
      exact h1_ne (hs_sq.symm.trans (by rw [hs1]; ring))
  have hlam_no_pair : ∀ a ∈ S, ∀ b ∈ S, lam + a + b ≠ 0 := by
    rw [hS_eq]
    rintro a (rfl | rfl) b (rfl | rfl) hsum
    · have hsub : lam - lam * s = 0 := by
        calc lam - lam * s = (lam + lam * s + lam * s) - (3 : GaloisField 3 2) * (lam * s) := by
              ring
          _ = 0 := by rw [hsum, h3, zero_mul, sub_zero]
      exact hlam_notMem (by rw [hS_eq]; exact Or.inl (sub_eq_zero.mp hsub))
    · exact hlam0 (by linear_combination hsum)
    · exact hlam0 (by linear_combination hsum)
    · have hsub : lam - -(lam * s) = 0 := by
        calc lam - -(lam * s)
            = (lam + -(lam * s) + -(lam * s)) + (3 : GaloisField 3 2) * (lam * s) := by ring
          _ = 0 := by rw [hsum, h3, zero_mul, add_zero]
      exact hlam_notMem (by rw [hS_eq]; exact Or.inr (sub_eq_zero.mp hsub))
  have hS_nonsq : ∀ u ∈ S, ¬ IsSquare u := by
    rw [hS_eq]
    rintro u (rfl | rfl)
    · exact FiniteField.not_isSquare_mul_of_not_isSquare_of_isSquare hlam hs0
        ⟨1 - s, by rw [← sq, hsq_minus]⟩
    · simpa only [mul_neg] using
        FiniteField.not_isSquare_mul_of_not_isSquare_of_isSquare hlam (neg_ne_zero.mpr hs0)
          ⟨1 + s, by rw [← sq, hsq_plus]⟩
  have hU_cap : Set.IsCapset (twoConicsCapset 2 ∪ (({0} : Set (GaloisField 3 2)) ×ˢ S)) :=
    isCapset_twoConicsCapset_union_zero_prod (by decide) ⟨1, rfl⟩
      (hS_eq ▸ Set.isCapset_pair _ _) hS_nonsq
  refine ⟨hS_eq, by rw [hS_eq, Set.ncard_pair hlams_ne], hU_cap,
    fun hcomp ↦ ?_, fun hcomp ↦ ?_⟩
  · rcases (Set.isCompleteCapset_iff_exists_add_eq_zero S).mp hcomp |>.2 lam hlam_notMem with
      ⟨a, ha, b, hb, hsum⟩
    exact hlam_no_pair a ha b hb hsum
  · have hp_notMem : ((0 : GaloisField 3 2), lam) ∉
        twoConicsCapset 2 ∪ (({0} : Set (GaloisField 3 2)) ×ˢ S) := by
      rintro (hC | ⟨_, hS⟩)
      · exact (mem_twoConicsCapset.mp hC).1 rfl
      · exact hlam_notMem hS
    rcases (Set.isCompleteCapset_iff_exists_add_eq_zero _).mp hcomp |>.2 (0, lam) hp_notMem with
      ⟨q, hqU, r, hrU, hsum⟩
    have h1 : 0 + q.1 + r.1 = 0 := congrArg Prod.fst hsum
    rcases hqU with hqC | ⟨hq0, hqS⟩ <;> rcases hrU with hrC | ⟨hr0, hrS⟩
    · exact hlam (isSquare_of_zero_add_twoConicsCapset (by decide) ⟨1, rfl⟩ hqC hrC hsum)
    · exact (mem_twoConicsCapset.mp hqC).1 (by rwa [hr0, zero_add, add_zero] at h1)
    · exact (mem_twoConicsCapset.mp hrC).1 (by rwa [hq0, zero_add, zero_add] at h1)
    · exact hlam_no_pair q.2 hqS r.2 hrS (congrArg Prod.snd hsum)

end GaloisField

namespace Finset
open _root_.Finset

private def finCastLinearEquiv {a b : ℕ} (h : a = b) :
    (Fin a → ZMod 3) ≃ₗ[ZMod 3] (Fin b → ZMod 3) where
  toFun v := v ∘ Fin.cast h.symm
  invFun w := w ∘ Fin.cast h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private lemma isCompleteCapSet_map_finCast {a b : ℕ} (h : a = b) (A : Finset (Fin a → ZMod 3))
    (hA : Finset.IsCompleteCapSet A) :
    Finset.IsCompleteCapSet (A.map (finCastLinearEquiv h).toEquiv.toEmbedding) := by
  rw [← isCompleteCapSet_coe_iff, coe_map]
  change Set.IsCompleteCapset ((finCastLinearEquiv h) '' (A : Set (Fin a → ZMod 3)))
  exact ((isCompleteCapSet_coe_iff A).mpr hA).image_linearEquiv (finCastLinearEquiv h)

private noncomputable def evenSmallCompleteCapSet (m : ℕ) : Finset (Fin (2 * m) → ZMod 3) :=
  if hm : m = 0 then {0}
  else
    (IsCapSet.exists_superset_isCompleteCapSet
      (GaloisField.isCapSet_prodToFinset_twoConicsCapset hm)).choose

private lemma isCompleteCapSet_evenSmallCompleteCapSet (m : ℕ) :
    Finset.IsCompleteCapSet (evenSmallCompleteCapSet m) := by
  unfold evenSmallCompleteCapSet
  split_ifs with hm
  · subst hm
    rw [isCompleteCapSet_iff_exists_add_eq_zero]
    exact ⟨isCapSet_singleton 0, fun p hp ↦ False.elim (hp (mem_singleton.mpr
      (funext fun i ↦ Fin.elim0 i)))⟩
  · exact (IsCapSet.exists_superset_isCompleteCapSet
      (GaloisField.isCapSet_prodToFinset_twoConicsCapset hm)).choose_spec.2

private lemma card_evenSmallCompleteCapSet_zero : (evenSmallCompleteCapSet 0).card = 1 := by
  simp [evenSmallCompleteCapSet]

private lemma card_evenSmallCompleteCapSet_le {m : ℕ} (hm : m ≠ 0) :
    (evenSmallCompleteCapSet m).card ≤ 5 * (3 ^ m - 1) / 2 := by
  let hex := IsCapSet.exists_superset_isCompleteCapSet
    (GaloisField.isCapSet_prodToFinset_twoConicsCapset hm)
  have hdef : evenSmallCompleteCapSet m = hex.choose := by simp [evenSmallCompleteCapSet, hm]
  let B := hex.choose
  have hspec := hex.choose_spec
  let e := Basis.prodFinEquiv (GaloisField.zmodThreeBasis hm)
  let C : Set (GaloisField 3 m × GaloisField 3 m) := e.symm '' (B : Set (Fin (2 * m) → ZMod 3))
  have hC_cap : Set.IsCapset C :=
    ((isCapset_coe_iff B).mpr hspec.2.isCapSet).image_linearEquiv e.symm
  have hC_sub : GaloisField.twoConicsCapset m ⊆ C := fun p hp ↦
    ⟨e p, coe_subset.mpr hspec.1 (by rw [GaloisField.coe_prodToFinset]; exact ⟨p, hp, rfl⟩),
      e.symm_apply_apply p⟩
  have hB_card : B.card = C.ncard := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective (B : Set _) e.symm.injective]
  rw [hdef]
  change B.card ≤ 5 * (3 ^ m - 1) / 2
  rw [hB_card]
  exact GaloisField.ncard_le_five_mul_div_two_of_isCapset_of_twoConicsCapset_subset hm hC_cap hC_sub

/-- Concrete family of small complete cap sets in `Fin n → ZMod 3` of cardinality at most
`3 * √(3 ^ n)`, constructed by completing `GaloisField.twoConicsCapset m` in even dimensions
`n = 2 * m` (`{0}` for `n = 0`) and doubling via `Finset.snocZeroOne` in odd dimensions
`n = 2 * m + 1`. -/
noncomputable def smallCompleteCapSet (n : ℕ) : Finset (Fin n → ZMod 3) :=
  if h : n % 2 = 0 then
    (evenSmallCompleteCapSet (n / 2)).map
      (finCastLinearEquiv (by omega : 2 * (n / 2) = n)).toEquiv.toEmbedding
  else
    (snocZeroOne (evenSmallCompleteCapSet (n / 2))).map
      (finCastLinearEquiv (by omega : 2 * (n / 2) + 1 = n)).toEquiv.toEmbedding

/-- For every `n : ℕ`, `Finset.smallCompleteCapSet n` is a complete cap set in `Fin n → ZMod 3`. -/
theorem isCompleteCapSet_smallCompleteCapSet (n : ℕ) :
    Finset.IsCompleteCapSet (smallCompleteCapSet n) := by
  unfold smallCompleteCapSet
  split_ifs with h
  · exact isCompleteCapSet_map_finCast _ _ (isCompleteCapSet_evenSmallCompleteCapSet (n / 2))
  · exact isCompleteCapSet_map_finCast _ _
      (isCompleteCapSet_evenSmallCompleteCapSet (n / 2)).snocZeroOne

/-- Natural-number squared cardinality bound `(smallCompleteCapSet n).card ^ 2 ≤ 9 * 3 ^ n` for
all `n : ℕ`. -/
theorem card_smallCompleteCapSet_sq_le (n : ℕ) :
    (smallCompleteCapSet n).card ^ 2 ≤ 9 * 3 ^ n := by
  unfold smallCompleteCapSet
  split_ifs with h
  · rw [card_map]
    have hn : 2 * (n / 2) = n := by omega
    by_cases hm : n / 2 = 0
    · rw [hm, card_evenSmallCompleteCapSet_zero]
      have hpos : 0 < 3 ^ n := Nat.pow_pos (by decide)
      omega
    · have hle : (evenSmallCompleteCapSet (n / 2)).card ≤ 3 * 3 ^ (n / 2) :=
        (card_evenSmallCompleteCapSet_le hm).trans (by omega)
      calc (evenSmallCompleteCapSet (n / 2)).card ^ 2
          ≤ (3 * 3 ^ (n / 2)) ^ 2 := Nat.pow_le_pow_left hle 2
        _ = 9 * 3 ^ (2 * (n / 2)) := by rw [mul_pow, ← pow_mul, mul_comm (n / 2) 2]; ring
        _ = 9 * 3 ^ n := by rw [hn]
  · rw [card_map, card_snocZeroOne]
    have hn : 2 * (n / 2) + 1 = n := by omega
    by_cases hm : n / 2 = 0
    · rw [hm, show n = 1 by omega, card_evenSmallCompleteCapSet_zero]; decide
    · have hle : 2 * (evenSmallCompleteCapSet (n / 2)).card ≤ 5 * 3 ^ (n / 2) := by
        have h1 := card_evenSmallCompleteCapSet_le hm; omega
      calc (2 * (evenSmallCompleteCapSet (n / 2)).card) ^ 2
          ≤ (5 * 3 ^ (n / 2)) ^ 2 := Nat.pow_le_pow_left hle 2
        _ = 25 * 3 ^ (2 * (n / 2)) := by rw [mul_pow, ← pow_mul, mul_comm (n / 2) 2]; ring
        _ ≤ 27 * 3 ^ (2 * (n / 2)) := Nat.mul_le_mul_right _ (by decide)
        _ = 9 * 3 ^ (2 * (n / 2) + 1) := by rw [pow_succ]; ring
        _ = 9 * 3 ^ n := by rw [hn]

/-- Explicit real cardinality bound `((smallCompleteCapSet n).card : ℝ) ≤ 3 * √(3 ^ n)` for all
`n : ℕ`. -/
theorem card_smallCompleteCapSet_le (n : ℕ) :
    ((smallCompleteCapSet n).card : ℝ) ≤ 3 * Real.sqrt ((3 : ℝ) ^ n) := by
  have hsq_real : ((smallCompleteCapSet n).card : ℝ) ^ 2 ≤ 9 * (3 : ℝ) ^ n := by
    exact_mod_cast card_smallCompleteCapSet_sq_le n
  have hrhs_sq : (3 * Real.sqrt ((3 : ℝ) ^ n)) ^ 2 = 9 * (3 : ℝ) ^ n := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  nlinarith [ (by positivity : 0 ≤ 3 * Real.sqrt ((3 : ℝ) ^ n)) ]

/-- The cardinality of `Finset.smallCompleteCapSet n` is $O(\sqrt{3^n})$ as `n → ∞`. -/
theorem isBigO_card_smallCompleteCapSet :
    (fun n : ℕ ↦ ((smallCompleteCapSet n).card : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt ((3 : ℝ) ^ n)) := by
  refine Asymptotics.IsBigO.of_bound 3 (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact card_smallCompleteCapSet_le n

/-- For every `n : ℕ`, there exists a complete cap set in `Fin n → ZMod 3` of size
$O(\sqrt{3^n})$. -/
theorem exists_isCompleteCapSet_card_isBigO_sqrt_three_pow :
    ∃ C : ∀ n : ℕ, Finset (Fin n → ZMod 3),
      (∀ n, Finset.IsCompleteCapSet (C n)) ∧
        (fun n ↦ ((C n).card : ℝ)) =O[Filter.atTop] (fun n ↦ Real.sqrt ((3 : ℝ) ^ n)) :=
  ⟨smallCompleteCapSet, isCompleteCapSet_smallCompleteCapSet, isBigO_card_smallCompleteCapSet⟩

end Finset

end Papers.arxiv_2602_05254
