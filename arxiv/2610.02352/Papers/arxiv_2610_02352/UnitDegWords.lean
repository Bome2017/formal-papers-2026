module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Niedbala Giraudin, "The proportion of
   polynomials over F_2 with positive orthogonal multiplicity", arXiv:2610.02352,
   https://arxiv.org/abs/2610.02352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import Papers.arxiv_2610_02352.Basic

import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Unit-Degree Words, Continuants, and Continued Fractions over $\mathbb{F}_2[T]$

This module formalizes words over the alphabet $\{T, T + 1\} \subset \mathbb{F}_2[T]$, their
Euler continuants `GenContFract.continuant`, and the characterization of pairs `(f, g)` whose
polynomial continued fraction expansion `g / f` has all partial quotients of degree `1` (Section 1,
lines 58–78).

## Main declarations

- `Papers.«arxiv-2610.02352».IsUnitDegWord`: predicate that every letter in a word belongs to
  `{X, X + 1}`.
- `Papers.«arxiv-2610.02352».unitDegWords`: the finite set `{X, X + 1} ^ d` of cardinality `2 ^ d`.
- `Papers.«arxiv-2610.02352».monic_continuant_of_isUnitDegWord`,
  `Papers.«arxiv-2610.02352».natDegree_continuant_of_isUnitDegWord`,
  `Papers.«arxiv-2610.02352».eq_of_continuant_eq_of_isUnitDegWord`: monicity, degree, and unique
  recovery of unit-degree words from consecutive continuants `(K(w), K(w.tail))`.
- `Papers.«arxiv-2610.02352».HasAllDegOnePartialQuotients`,
  `Papers.«arxiv-2610.02352».hasAllDegOnePartialQuotients_iff_convs`,
  `Papers.«arxiv-2610.02352».AllEuclidPQsDegOne`,
  `Papers.«arxiv-2610.02352».hasAllDegOnePartialQuotients_iff_euclid`: equivalence between
  word-continuant representation, terminal convergents of `[0; w]` in `F2RatFunc`, and degree-`1`
  Euclidean partial quotients of `f / g`.

## Source correspondence

`main.tex` Section 1, lines 58–78.
-/

public section

namespace Papers.arxiv_2610_02352

open Polynomial

/-- A word `w : List F2Poly` has unit-degree entries if every entry lies in `{X, X + 1}`. -/
def IsUnitDegWord (w : List F2Poly) : Prop := ∀ a ∈ w, a = X ∨ a = X + 1

/-- Definitional unfolding of `IsUnitDegWord`. -/
theorem isUnitDegWord_def (w : List F2Poly) :
    IsUnitDegWord w ↔ ∀ a ∈ w, a = X ∨ a = X + 1 := Iff.rfl

/-- Over $\mathbb{F}_2$, a polynomial is monic of degree `1` if and only if it is `X` or `X + 1`. -/
theorem monic_and_natDegree_one_iff (a : F2Poly) :
    a.Monic ∧ a.natDegree = 1 ↔ a = X ∨ a = X + 1 := by
  constructor
  · rintro ⟨hmon, hdeg⟩
    have ha : a = X + C (a.coeff 0) := by
      ext n; rcases n with _ | _ | n
      · simp
      · have h1 : a.coeff 1 = a.leadingCoeff := by rw [← hdeg]; rfl
        simp [h1, hmon.leadingCoeff]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_add,
          Polynomial.coeff_X_of_ne_one (by omega), Polynomial.coeff_C_of_ne_zero (by omega),
          add_zero]
    rcases zmod2_eq_zero_or_one (a.coeff 0) with hc0 | hc1
    · left; simpa [hc0] using ha
    · right; simpa [hc1] using ha
  · rintro (rfl | rfl)
    · exact ⟨monic_X, natDegree_X⟩
    · refine ⟨monic_X.add_of_left (by simp), ?_⟩
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X]

/-- Over $\mathbb{F}_2$, a polynomial has `natDegree = 1` if and only if it is `X` or `X + 1`. -/
theorem natDegree_eq_one_iff (a : F2Poly) : a.natDegree = 1 ↔ a = X ∨ a = X + 1 := by
  constructor
  · intro hdeg
    have ha0 : a ≠ 0 := by intro h0; simp [h0] at hdeg
    exact (monic_and_natDegree_one_iff a).mp ⟨f2Poly_monic_of_ne_zero ha0, hdeg⟩
  · intro h
    exact ((monic_and_natDegree_one_iff a).mpr h).2

/-- The finite set `{X, X + 1}^d` of all words of length `d` in the letters `X` and `X + 1`. -/
noncomputable def unitDegWords : ℕ → Finset (List F2Poly)
  | 0 => {[]}
  | d + 1 => ((unitDegWords d).image (X :: ·)) ∪ ((unitDegWords d).image ((X + 1) :: ·))

/-- Membership in `unitDegWords d` characterizes unit-degree words of exact length `d`. -/
@[simp, grind =]
theorem mem_unitDegWords_iff {d : ℕ} {w : List F2Poly} :
    w ∈ unitDegWords d ↔ IsUnitDegWord w ∧ w.length = d := by
  induction d generalizing w with
  | zero =>
    simp only [unitDegWords, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun hw ↦ by subst hw; exact ⟨fun _ h ↦ absurd h List.not_mem_nil, rfl⟩, fun h ↦ h.2⟩
  | succ d ih =>
    simp only [unitDegWords, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨w', ⟨hw', hlen⟩, rfl⟩ | ⟨w', ⟨hw', hlen⟩, rfl⟩)
      · exact ⟨fun a ha ↦ (List.mem_cons.mp ha).elim (Or.inl ·) (hw' a), by simp [hlen]⟩
      · exact ⟨fun a ha ↦ (List.mem_cons.mp ha).elim (Or.inr ·) (hw' a), by simp [hlen]⟩
    · rintro ⟨hw, hlen⟩; cases w with
      | nil => simp at hlen
      | cons a w' =>
        have hw' : IsUnitDegWord w' := fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
        rcases hw a List.mem_cons_self with rfl | rfl
        · exact Or.inl ⟨w', ⟨hw', by simpa using hlen⟩, rfl⟩
        · exact Or.inr ⟨w', ⟨hw', by simpa using hlen⟩, rfl⟩

/-- There are `2 ^ d` words in `unitDegWords d`. -/
@[simp, grind =]
theorem card_unitDegWords (d : ℕ) : (unitDegWords d).card = 2 ^ d := by
  induction d with
  | zero => simp [unitDegWords]
  | succ d ih =>
    simp only [unitDegWords]
    have hdisj : Disjoint ((unitDegWords d).image (X :: ·))
        ((unitDegWords d).image ((X + 1) :: ·)) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨_, _, heq⟩
      exact X_ne_X_add_one (List.cons.inj heq).1.symm
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), ih, pow_succ']
    omega

private theorem monic_and_natDegree_continuant_aux :
    ∀ w : List F2Poly, IsUnitDegWord w →
      (GenContFract.continuant w).Monic ∧ (GenContFract.continuant w).natDegree = w.length
  | [], _ => ⟨by simp, by simp⟩
  | [b], hw => by simpa using (monic_and_natDegree_one_iff b).mpr (hw b List.mem_cons_self)
  | a :: b :: rest, hw => by
    have ha := (monic_and_natDegree_one_iff a).mpr (hw a List.mem_cons_self)
    have hbr : IsUnitDegWord (b :: rest) := fun x hx ↦ hw x (List.mem_cons_of_mem a hx)
    obtain ⟨hm1, hd1⟩ := monic_and_natDegree_continuant_aux (b :: rest) hbr
    obtain ⟨hm0, hd0⟩ := monic_and_natDegree_continuant_aux rest
      (fun x hx ↦ hbr x (List.mem_cons_of_mem b hx))
    have hmul_mon : (a * GenContFract.continuant (b :: rest)).Monic := ha.1.mul hm1
    have hmul_deg :
        (a * GenContFract.continuant (b :: rest)).natDegree = (a :: b :: rest).length := by
      rw [ha.1.natDegree_mul hm1, ha.2, hd1]; simp [Nat.add_comm]
    have hlt : (GenContFract.continuant rest).degree <
        (a * GenContFract.continuant (b :: rest)).degree := by
      rw [Polynomial.degree_eq_natDegree hm0.ne_zero,
        Polynomial.degree_eq_natDegree hmul_mon.ne_zero, Nat.cast_lt]
      simp [hd0, hmul_deg]
    rw [GenContFract.continuant_cons_cons]
    refine ⟨hmul_mon.add_of_left hlt, ?_⟩
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt),
      hmul_deg]

/-- For every unit-degree word `w`, the Euler continuant `GenContFract.continuant w` is monic. -/
theorem monic_continuant_of_isUnitDegWord {w : List F2Poly} (hw : IsUnitDegWord w) :
    (GenContFract.continuant w).Monic := (monic_and_natDegree_continuant_aux w hw).1

/-- For every unit-degree word `w`, `GenContFract.continuant w` has `natDegree` equal to
`w.length`. -/
theorem natDegree_continuant_of_isUnitDegWord {w : List F2Poly} (hw : IsUnitDegWord w) :
    (GenContFract.continuant w).natDegree = w.length :=
  (monic_and_natDegree_continuant_aux w hw).2

/-- For every unit-degree word `w`, `GenContFract.continuant w` is nonzero. -/
theorem continuant_ne_zero_of_isUnitDegWord {w : List F2Poly} (hw : IsUnitDegWord w) :
    GenContFract.continuant w ≠ 0 := (monic_continuant_of_isUnitDegWord hw).ne_zero

/-- For any nonempty word `w`, `GenContFract.continuant w.tail` and `GenContFract.continuant w`
are Bézout-coprime. -/
theorem isCoprime_continuant_tail_of_isUnitDegWord {w : List F2Poly} (hw_ne : w ≠ []) :
    IsCoprime (GenContFract.continuant w.tail) (GenContFract.continuant w) := by
  cases w with
  | nil => exact absurd rfl hw_ne
  | cons a rest => exact (GenContFract.isCoprime_continuant_cons a rest).symm

/-- **Uniqueness of unit-degree words from consecutive continuants**: two unit-degree words `w₁`
and `w₂` with equal continuant and equal tail continuant must coincide. -/
theorem eq_of_continuant_eq_of_isUnitDegWord {w₁ w₂ : List F2Poly}
    (hw₁ : IsUnitDegWord w₁) (hw₂ : IsUnitDegWord w₂)
    (hk : GenContFract.continuant w₁ = GenContFract.continuant w₂)
    (hkt : GenContFract.continuant w₁.tail = GenContFract.continuant w₂.tail) : w₁ = w₂ := by
  have hlen : w₁.length = w₂.length := by
    rw [← natDegree_continuant_of_isUnitDegWord hw₁, hk, natDegree_continuant_of_isUnitDegWord hw₂]
  induction w₁ generalizing w₂ with
  | nil => cases w₂ with | nil => rfl | cons _ _ => simp at hlen
  | cons a₁ rest₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons a₂ rest₂ =>
      cases rest₁ with
      | nil =>
        cases rest₂ with
        | nil => simp only [GenContFract.continuant_singleton] at hk; rw [hk]
        | cons _ _ => simp at hlen
      | cons b₁ r₁ =>
        cases rest₂ with
        | nil => simp at hlen
        | cons b₂ r₂ =>
          have hbr₁ : IsUnitDegWord (b₁ :: r₁) := fun x hx ↦ hw₁ x (List.mem_cons_of_mem a₁ hx)
          have hbr₂ : IsUnitDegWord (b₂ :: r₂) := fun x hx ↦ hw₂ x (List.mem_cons_of_mem a₂ hx)
          have hr₁ : IsUnitDegWord r₁ := fun x hx ↦ hbr₁ x (List.mem_cons_of_mem b₁ hx)
          have hr₂ : IsUnitDegWord r₂ := fun x hx ↦ hbr₂ x (List.mem_cons_of_mem b₂ hx)
          have hq : GenContFract.continuant (b₁ :: r₁) = GenContFract.continuant (b₂ :: r₂) := by
            simpa using hkt
          have hlen_r : r₁.length = r₂.length := by
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            exact hlen
          have hrec : GenContFract.continuant (b₁ :: r₁) * (a₁ - a₂) =
              GenContFract.continuant r₂ - GenContFract.continuant r₁ := by
            simp only [GenContFract.continuant_cons_cons] at hk
            rw [hq] at hk ⊢
            linear_combination hk
          have ha_eq : a₁ = a₂ := by
            by_contra hne
            have hdeg_lhs : (GenContFract.continuant (b₁ :: r₁)).degree ≤
                (GenContFract.continuant (b₁ :: r₁) * (a₁ - a₂)).degree :=
              Polynomial.degree_le_mul_left _ (sub_ne_zero.mpr hne)
            have hdeg_rhs : (GenContFract.continuant r₂ - GenContFract.continuant r₁).degree <
                (GenContFract.continuant (b₁ :: r₁)).degree := by
              refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
              · rw [Polynomial.degree_eq_natDegree (continuant_ne_zero_of_isUnitDegWord hr₂),
                  Polynomial.degree_eq_natDegree (continuant_ne_zero_of_isUnitDegWord hbr₁),
                  Nat.cast_lt, natDegree_continuant_of_isUnitDegWord hr₂,
                  natDegree_continuant_of_isUnitDegWord hbr₁]; simp [hlen_r]
              · rw [Polynomial.degree_eq_natDegree (continuant_ne_zero_of_isUnitDegWord hr₁),
                  Polynomial.degree_eq_natDegree (continuant_ne_zero_of_isUnitDegWord hbr₁),
                  Nat.cast_lt, natDegree_continuant_of_isUnitDegWord hr₁,
                  natDegree_continuant_of_isUnitDegWord hbr₁]; simp
            rw [hrec] at hdeg_lhs; exact not_lt_of_ge hdeg_lhs hdeg_rhs
          subst ha_eq
          have hkr_eq : GenContFract.continuant r₁ = GenContFract.continuant r₂ := by
            rw [sub_self, mul_zero, eq_comm, sub_eq_zero] at hrec; exact hrec.symm
          rw [ih hbr₁ hbr₂ hq (by simpa using hkr_eq) (by simpa using hlen)]

/-- `HasAllDegOnePartialQuotients f g` asserts that `(f, g)` arises as the consecutive
continuants `(K(w), K(w.tail))` of a word `w` with degree-`1` partial quotients in `{X, X + 1}`. -/
def HasAllDegOnePartialQuotients (f g : F2Poly) : Prop :=
  ∃ w : List F2Poly,
    IsUnitDegWord w ∧ GenContFract.continuant w = f ∧ GenContFract.continuant w.tail = g

/-- Definitional unfolding of `HasAllDegOnePartialQuotients`. -/
theorem hasAllDegOnePartialQuotients_def (f g : F2Poly) :
    HasAllDegOnePartialQuotients f g ↔
      ∃ w : List F2Poly,
        IsUnitDegWord w ∧ GenContFract.continuant w = f ∧ GenContFract.continuant w.tail = g :=
  Iff.rfl

/-- Terminal convergent of `[0; w]` in `F2RatFunc` for any nonempty word `w : List F2Poly`. -/
theorem convs_ofSimpList_map_continuant {w : List F2Poly} (hw_ne : w ≠ []) :
    (GenContFract.ofSimpList (0 : F2RatFunc) (w.map (algebraMap F2Poly F2RatFunc))).convs
        w.length =
      (algebraMap F2Poly F2RatFunc (GenContFract.continuant w.tail)) /
        (algebraMap F2Poly F2RatFunc (GenContFract.continuant w)) := by
  cases w with
  | nil => exact absurd rfl hw_ne
  | cons a rest =>
    set φ := algebraMap F2Poly F2RatFunc
    rw [GenContFract.conv_eq_num_div_den, ← List.length_map φ,
      GenContFract.nums_ofSimpList_length, GenContFract.dens_ofSimpList_length]
    simp only [List.map_cons, GenContFract.continuant_cons_cons, zero_mul, zero_add,
      List.tail_cons, GenContFract.map_continuant]

/-- For monic `f` of positive degree and reduced coprime `g`, `HasAllDegOnePartialQuotients f g` is
equivalent to `g / f` being the terminal convergent of `[0; w]` for a unit-degree word `w`. -/
theorem hasAllDegOnePartialQuotients_iff_convs {f g : F2Poly}
    (hf : f.Monic) (hd : 1 ≤ f.natDegree) (hcop : IsCoprime g f) :
    HasAllDegOnePartialQuotients f g ↔
      ∃ w : List F2Poly, IsUnitDegWord w ∧ w ≠ [] ∧
        (GenContFract.ofSimpList (0 : F2RatFunc) (w.map (algebraMap F2Poly F2RatFunc))).convs
            w.length = (algebraMap F2Poly F2RatFunc g) / (algebraMap F2Poly F2RatFunc f) := by
  set φ := algebraMap F2Poly F2RatFunc
  constructor
  · rintro ⟨w, hw, hwf, hwg⟩
    have hw_ne : w ≠ [] := by rintro rfl; simp [← hwf] at hd
    exact ⟨w, hw, hw_ne, by rw [convs_ofSimpList_map_continuant hw_ne, hwf, hwg]⟩
  · rintro ⟨w, hw, hw_ne, hconv⟩
    rw [convs_ofSimpList_map_continuant hw_ne] at hconv
    have hKw_ne : φ (GenContFract.continuant w) ≠ 0 :=
      (map_ne_zero_iff φ (IsFractionRing.injective F2Poly F2RatFunc)).mpr
        (continuant_ne_zero_of_isUnitDegWord hw)
    have hf_ne : φ f ≠ 0 :=
      (map_ne_zero_iff φ (IsFractionRing.injective F2Poly F2RatFunc)).mpr hf.ne_zero
    rw [div_eq_div_iff hKw_ne hf_ne] at hconv
    have hmul : GenContFract.continuant w.tail * f = g * GenContFract.continuant w := by
      apply IsFractionRing.injective F2Poly F2RatFunc; simpa only [map_mul] using hconv
    have hdvd1 : f ∣ GenContFract.continuant w :=
      hcop.symm.dvd_of_dvd_mul_left ⟨GenContFract.continuant w.tail, by linear_combination -hmul⟩
    have hdvd2 : GenContFract.continuant w ∣ f :=
      (isCoprime_continuant_tail_of_isUnitDegWord hw_ne).symm.dvd_of_dvd_mul_left
        ⟨g, by linear_combination hmul⟩
    have hwf : GenContFract.continuant w = f :=
      Polynomial.eq_of_monic_of_associated (monic_continuant_of_isUnitDegWord hw) hf
        (associated_of_dvd_dvd hdvd2 hdvd1)
    exact ⟨w, hw, hwf, by rw [hwf] at hmul; exact mul_right_cancel₀ hf.ne_zero hmul⟩

/-- Euclidean partial-quotient degree-`1` condition for `g / f`: dividing `f` by `g` produces
quotient `f /ₘ g` of degree `1`, recursively down to remainder `0` (where the last divisor must
be `1`). -/
def AllEuclidPQsDegOne (f g : F2Poly) : Prop :=
  if g = 0 then f = 1
  else (f /ₘ g).natDegree = 1 ∧ AllEuclidPQsDegOne g (f %ₘ g)
termination_by g.natDegree + (if g = 0 then 0 else 1)
decreasing_by
  have hg : g ≠ 0 := by assumption
  have hg_mon : g.Monic := f2Poly_monic_of_ne_zero hg
  have hrem := Polynomial.degree_modByMonic_lt f hg_mon
  by_cases hr0 : f %ₘ g = 0
  · simp [hr0, hg]
  · have hlt : (f %ₘ g).natDegree < g.natDegree := by
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hg, Nat.cast_lt]
        at hrem
      exact hrem
    simp only [hr0, hg, ↓reduceIte]; omega

/-- Unfolding identity for `AllEuclidPQsDegOne`. -/
theorem allEuclidPQsDegOne_def (f g : F2Poly) :
    AllEuclidPQsDegOne f g ↔
      if g = 0 then f = 1
      else (f /ₘ g).natDegree = 1 ∧ AllEuclidPQsDegOne g (f %ₘ g) := by
  conv_lhs => unfold AllEuclidPQsDegOne

private lemma allEuclidPQsDegOne_of_word :
    ∀ w : List F2Poly, IsUnitDegWord w → w ≠ [] →
      AllEuclidPQsDegOne (GenContFract.continuant w) (GenContFract.continuant w.tail)
  | [], _, hne => absurd rfl hne
  | [a], hw, _ => by
    have ha := (monic_and_natDegree_one_iff a).mpr (hw a List.mem_cons_self)
    rw [allEuclidPQsDegOne_def]
    simp only [List.tail_cons, GenContFract.continuant_nil, GenContFract.continuant_singleton,
      one_ne_zero, ↓reduceIte, divByMonic_one, modByMonic_one, ha.2, true_and]
    rw [allEuclidPQsDegOne_def]; simp
  | a :: b :: rest, hw, _ => by
    have ha := (monic_and_natDegree_one_iff a).mpr (hw a List.mem_cons_self)
    have hbr : IsUnitDegWord (b :: rest) := fun x hx ↦ hw x (List.mem_cons_of_mem a hx)
    have hr : IsUnitDegWord rest := fun x hx ↦ hbr x (List.mem_cons_of_mem b hx)
    have hm1 := monic_continuant_of_isUnitDegWord hbr
    have hm0 := monic_continuant_of_isUnitDegWord hr
    have hd1 := natDegree_continuant_of_isUnitDegWord hbr
    have hd0 := natDegree_continuant_of_isUnitDegWord hr
    have hlt : (GenContFract.continuant rest).degree <
        (GenContFract.continuant (b :: rest)).degree := by
      rw [degree_eq_natDegree hm0.ne_zero, degree_eq_natDegree hm1.ne_zero, Nat.cast_lt, hd0, hd1]
      simp
    have hsum : GenContFract.continuant rest + GenContFract.continuant (b :: rest) * a =
        GenContFract.continuant (a :: b :: rest) := by
      rw [GenContFract.continuant_cons_cons, mul_comm, add_comm]
    have hdm := div_modByMonic_unique a (GenContFract.continuant rest) hm1 ⟨hsum, hlt⟩
    rw [allEuclidPQsDegOne_def]
    simp only [List.tail_cons, hm1.ne_zero, ↓reduceIte, hdm.1, hdm.2, ha.2, true_and]
    exact allEuclidPQsDegOne_of_word (b :: rest) hbr (List.cons_ne_nil b rest)

private lemma hasAllDegOne_of_euclid_aux :
    ∀ (m : ℕ) (f g : F2Poly), g.natDegree ≤ m →
      1 ≤ f.natDegree → g.degree < f.degree → IsCoprime g f → AllEuclidPQsDegOne f g →
      HasAllDegOnePartialQuotients f g
  | m, f, g, hm, hd, hgf, hcop, heuc => by
    have hg0 : g ≠ 0 := by
      rintro rfl
      have hunit := isCoprime_zero_left.mp hcop
      have := natDegree_eq_zero_of_isUnit hunit
      omega
    have hg_mon : g.Monic := f2Poly_monic_of_ne_zero hg0
    rw [allEuclidPQsDegOne_def] at heuc
    simp only [hg0, ↓reduceIte] at heuc
    obtain ⟨hq1, htail⟩ := heuc
    have hq_unit := (natDegree_eq_one_iff (f /ₘ g)).mp hq1
    have hdecomp : f %ₘ g + g * (f /ₘ g) = f := modByMonic_add_div f g
    by_cases hr0 : f %ₘ g = 0
    · rw [hr0, allEuclidPQsDegOne_def] at htail
      simp only [↓reduceIte] at htail
      subst htail
      rw [hr0, zero_add, one_mul] at hdecomp
      refine ⟨[f], fun x hx ↦ ?_, by simp, by simp⟩
      rw [List.mem_singleton.mp hx, ← hdecomp]
      exact hq_unit
    · have hg_pos : 1 ≤ g.natDegree := by
        by_contra h0
        have hgd : g.natDegree = 0 := by omega
        have hg1 : g = 1 := eq_one_of_monic_natDegree_zero hg_mon hgd
        rw [hg1, modByMonic_one] at hr0
        exact hr0 rfl
      have hrem_deg : (f %ₘ g).degree < g.degree := degree_modByMonic_lt f hg_mon
      have hrem_nat : (f %ₘ g).natDegree < g.natDegree :=
        natDegree_lt_of_degree_lt_pos hg_pos hrem_deg
      have hcop_rem : IsCoprime (f %ₘ g) g := by
        obtain ⟨u, v, huv⟩ := hcop
        refine ⟨v, u + v * (f /ₘ g), ?_⟩
        linear_combination huv + v * hdecomp
      rcases m with _ | m'
      · omega
      · obtain ⟨w', hw', hwg, hwr⟩ := hasAllDegOne_of_euclid_aux m' g (f %ₘ g) (by omega)
          hg_pos hrem_deg hcop_rem htail
        have hw'_ne : w' ≠ [] := by
          rintro rfl; simp [← hwg] at hg_pos
        cases w' with
        | nil => exact absurd rfl hw'_ne
        | cons b rest =>
          simp only [List.tail_cons] at hwr
          refine ⟨(f /ₘ g) :: b :: rest, fun x hx ↦ ?_, ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hmem
            · exact hq_unit
            · exact hw' x hmem
          · rw [GenContFract.continuant_cons_cons, hwg, hwr]
            linear_combination hdecomp
          · exact hwg

/-- For monic `f` of positive degree and `g` of smaller degree coprime to `f`,
`HasAllDegOnePartialQuotients f g` holds if and only if all Euclidean partial quotients of
`f / g` have degree `1`. -/
theorem hasAllDegOnePartialQuotients_iff_euclid {f g : F2Poly}
    (hf : f.Monic) (hd : 1 ≤ f.natDegree) (hg : g.degree < f.degree) (hcop : IsCoprime g f) :
    HasAllDegOnePartialQuotients f g ↔ AllEuclidPQsDegOne f g := by
  constructor
  · rintro ⟨w, hw, rfl, rfl⟩
    have hw_ne : w ≠ [] := by rintro rfl; simp at hd
    exact allEuclidPQsDegOne_of_word w hw hw_ne
  · exact hasAllDegOne_of_euclid_aux g.natDegree f g le_rfl hd hg hcop

end Papers.arxiv_2610_02352
