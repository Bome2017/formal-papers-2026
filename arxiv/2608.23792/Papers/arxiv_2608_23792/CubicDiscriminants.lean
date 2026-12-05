module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "Collapsing Fifty
   Dilogarithm Arguments to Five Terms over $\mathbb{Q}\bigl(u,\sqrt{4-3u^{2}}\bigr)$",
   arXiv:2608.23792 (v1), https://arxiv.org/abs/2608.23792. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23792.ExponentClassification

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Tactic

/-!
# Cubic-Band Discriminant Classes, Linearity Disproof, and Partition Counts

This module refines the Section 5.4 (, cubic degeneracy bullet) analysis of
`Papers.arxiv_2608_23792.ExponentClassification` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
* disproves the claim (`main.tex:689-692`) that six of the `10` surviving degree-`3` triples have
  quadratic discriminant linear in `u` (`deg_three_quadDiscriminant_not_linear`,
  `card_deg_three_linear_discriminant_eq_zero`);
* proves that modulo squares in `RatFunc ℚ` under arbitrary affine substitution `u ↦ α * u + β`
  (`α ≠ 0`), the `10` discriminants partition into **three** pairwise disjoint classes
  (`not_sameModSq_squareNegThree_linearQuad`, `not_sameModSq_linearQuad_irredSextic`,
  `not_sameModSq_squareNegThree_irredSextic`), refuting the "two remaining classes" phrasing;
* computes the exact quadratic factor discriminant for all `10` surviving cubic triples and
  establishes the exact `(3, 6, 1)` class counts (`cubic_discriminant_class_counts`).

## Main declarations

- `Papers.arxiv_2608_23792.IsCubicSquareNegThreeDisc`,
  `Papers.arxiv_2608_23792.IsCubicLinearQuadDisc`,
  `Papers.arxiv_2608_23792.IsCubicIrredSexticDisc`, `Papers.arxiv_2608_23792.SameModSq`,
  `Papers.arxiv_2608_23792.HasQuadFactorWithDisc`:
  the three cubic discriminant classes, modulo-squares equivalence in `RatFunc ℚ`, and quadratic
  divisor discriminant predicate.
- `Papers.arxiv_2608_23792.deg_three_quadDiscriminant_not_linear`,
  `Papers.arxiv_2608_23792.card_deg_three_linear_discriminant_eq_zero`: compiling disproof that
  zero (not six) of the `10` degree-`3` cases have discriminant linear in `u`.
- `Papers.arxiv_2608_23792.not_sameModSq_squareNegThree_linearQuad`,
  `Papers.arxiv_2608_23792.not_sameModSq_linearQuad_irredSextic`,
  `Papers.arxiv_2608_23792.not_sameModSq_squareNegThree_irredSextic`,
  `Papers.arxiv_2608_23792.cubic_pure_power_not_two_classes`: proof that the three classes are
  pairwise distinct modulo `(RatFunc ℚ) ^ 2` under affine `u ↦ α * u + β`.
- `Papers.arxiv_2608_23792.cubic_unique_quad_discriminant_cases`,
  `Papers.arxiv_2608_23792.cubic_discriminant_class_counts`:
  exact discriminant formulas and `(3, 6, 1)` class counts across the `10` cubic triples.

## Source correspondence

- `main.tex` (`arXiv:2608.23792v1`), Subsection 5.4, lines 689--693.

## Formalization notes

- Lines 689--692 of `arXiv:2608.23792v1` claim that among the `10` degree-`3` cases, six have
  discriminant linear in `u` and the remaining discriminants form two affine-mod-squares classes
  (`4u - 3u^2` and `4 - 3u^2`). In fact, every one of the `10` discriminants is quadratic of degree
  `2` in `u` with leading term `-3u^2` (zero are linear in `u`), and they partition into three
  distinct affine-mod-squares classes with counts `(3, 6, 1)`.
-/

public section

namespace Papers.arxiv_2608_23792

open scoped Polynomial

/-! ### 1. Cubic discriminant classes and modulo-squares equivalence over `RatFunc ℚ` -/

/-- Class 1 of degree-`3` discriminants: `-3 * (u + β) ^ 2` up to nonzero rational squares,
producing the constant quadratic extension `ℚ(√-3)`. -/
def IsCubicSquareNegThreeDisc (Δ : RatFunc ℚ) : Prop :=
  ∃ s β : ℚ, s ≠ 0 ∧
    Δ = (s : RatFunc ℚ) ^ 2 * (-3 * ((RatFunc.X : RatFunc ℚ) + (β : RatFunc ℚ)) ^ 2)

theorem isCubicSquareNegThreeDisc_def (Δ : RatFunc ℚ) :
    IsCubicSquareNegThreeDisc Δ ↔
      ∃ s β : ℚ, s ≠ 0 ∧
        Δ = (s : RatFunc ℚ) ^ 2 * (-3 * ((RatFunc.X : RatFunc ℚ) + (β : RatFunc ℚ)) ^ 2) := by
  rfl

/-- Class 2 of degree-`3` discriminants: `4 * v - 3 * v ^ 2` under invertible affine substitution
`v = α * u + β` (`α ≠ 0`) up to nonzero rational squares. -/
def IsCubicLinearQuadDisc (Δ : RatFunc ℚ) : Prop :=
  ∃ s α β : ℚ, s ≠ 0 ∧ α ≠ 0 ∧
    Δ = (s : RatFunc ℚ) ^ 2 *
      (4 * ((α : RatFunc ℚ) * RatFunc.X + (β : RatFunc ℚ)) -
        3 * ((α : RatFunc ℚ) * RatFunc.X + (β : RatFunc ℚ)) ^ 2)

theorem isCubicLinearQuadDisc_def (Δ : RatFunc ℚ) :
    IsCubicLinearQuadDisc Δ ↔
      ∃ s α β : ℚ, s ≠ 0 ∧ α ≠ 0 ∧
        Δ = (s : RatFunc ℚ) ^ 2 *
          (4 * ((α : RatFunc ℚ) * RatFunc.X + (β : RatFunc ℚ)) -
            3 * ((α : RatFunc ℚ) * RatFunc.X + (β : RatFunc ℚ)) ^ 2) := by
  rfl

/-- Class 3 of degree-`3` discriminants: irreducible `4 - 3 * v ^ 2` under invertible affine
substitution `v = α * u + β` (`α ≠ 0`) up to nonzero rational squares. -/
def IsCubicIrredSexticDisc (Δ : RatFunc ℚ) : Prop :=
  ∃ s α β : ℚ, s ≠ 0 ∧ α ≠ 0 ∧
    Δ = (s : RatFunc ℚ) ^ 2 * (4 - 3 * ((α : RatFunc ℚ) * RatFunc.X + (β : RatFunc ℚ)) ^ 2)

theorem isCubicIrredSexticDisc_def (Δ : RatFunc ℚ) :
    IsCubicIrredSexticDisc Δ ↔
      ∃ s α β : ℚ, s ≠ 0 ∧ α ≠ 0 ∧
        Δ = (s : RatFunc ℚ) ^ 2 *
          (4 - 3 * ((α : RatFunc ℚ) * RatFunc.X + (β : RatFunc ℚ)) ^ 2) := by
  rfl

/-- Predicate stating that `shiftedProfileDiff a b c` has a monic irreducible quadratic divisor
`q` over `RatFunc ℚ` whose discriminant satisfies `P (quadDiscriminant q)`. -/
def HasQuadFactorWithDisc (P : RatFunc ℚ → Prop) (a b c : ℕ) : Prop :=
  ∃ q : (RatFunc ℚ)[X], q.Monic ∧ Irreducible q ∧ q ∣ shiftedProfileDiff a b c ∧
    q.natDegree = 2 ∧ P (quadDiscriminant q)

theorem hasQuadFactorWithDisc_def (P : RatFunc ℚ → Prop) (a b c : ℕ) :
    HasQuadFactorWithDisc P a b c ↔
      ∃ q : (RatFunc ℚ)[X], q.Monic ∧ Irreducible q ∧ q ∣ shiftedProfileDiff a b c ∧
        q.natDegree = 2 ∧ P (quadDiscriminant q) := by
  rfl

noncomputable instance instDecidableHasQuadFactorWithDisc (P : RatFunc ℚ → Prop) (a b c : ℕ) :
    Decidable (HasQuadFactorWithDisc P a b c) := Classical.dec _

/-- Predicate stating that `shiftedProfileDiff a b c` has a monic irreducible quadratic divisor
whose discriminant is linear (`α * u + β`) in `u = RatFunc.X`. -/
def HasLinearQuadDiscriminant (a b c : ℕ) : Prop :=
  HasQuadFactorWithDisc
    (fun Δ ↦ ∃ α β : ℚ, Δ = (α : RatFunc ℚ) * RatFunc.X + (β : RatFunc ℚ)) a b c

theorem hasLinearQuadDiscriminant_def (a b c : ℕ) :
    HasLinearQuadDiscriminant a b c ↔
      HasQuadFactorWithDisc
        (fun Δ ↦ ∃ α β : ℚ, Δ = (α : RatFunc ℚ) * RatFunc.X + (β : RatFunc ℚ)) a b c := by
  rfl

noncomputable instance instDecidableHasLinearQuadDiscriminant (a b c : ℕ) :
    Decidable (HasLinearQuadDiscriminant a b c) := Classical.dec _

/-- Equality modulo nonzero squares in `RatFunc ℚ`: `Δ₁ = g ^ 2 * Δ₂` with `g ≠ 0`. -/
def SameModSq (Δ₁ Δ₂ : RatFunc ℚ) : Prop :=
  ∃ g : RatFunc ℚ, g ≠ 0 ∧ Δ₁ = g ^ 2 * Δ₂

theorem sameModSq_def (Δ₁ Δ₂ : RatFunc ℚ) :
    SameModSq Δ₁ Δ₂ ↔ ∃ g : RatFunc ℚ, g ≠ 0 ∧ Δ₁ = g ^ 2 * Δ₂ := by
  rfl

theorem sameModSq_refl (Δ : RatFunc ℚ) : SameModSq Δ Δ :=
  ⟨1, one_ne_zero, by simp⟩

theorem SameModSq.symm {Δ₁ Δ₂ : RatFunc ℚ} (h : SameModSq Δ₁ Δ₂) : SameModSq Δ₂ Δ₁ := by
  rcases h with ⟨g, hg, rfl⟩
  refine ⟨g⁻¹, inv_ne_zero hg, ?_⟩
  field_simp [hg]

/-! ### 2. Disproof of linearity in `u` across all `10` surviving degree-`3` triples -/

private lemma algebraMap_C_rat (q : ℚ) :
    algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C q) = (q : RatFunc ℚ) := by
  simp

private lemma ratFunc_eq_zero_of_C_mul_eq_linear {c d₁ d₀ α β : ℚ}
    (h : (c : RatFunc ℚ) * RatFunc.X ^ 2 + (d₁ : RatFunc ℚ) * RatFunc.X + (d₀ : RatFunc ℚ) =
      (α : RatFunc ℚ) * RatFunc.X + (β : RatFunc ℚ)) : c = 0 := by
  have hmap : algebraMap ℚ[X] (RatFunc ℚ)
      (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d₁ * Polynomial.X + Polynomial.C d₀) =
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C α * Polynomial.X + Polynomial.C β) := by
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X, algebraMap_C_rat]
    exact h
  have hpoly := RatFunc.algebraMap_injective ℚ hmap
  have hc2 := congr_arg (fun p : ℚ[X] ↦ p.coeff 2) hpoly
  simpa [Polynomial.coeff_X, Polynomial.coeff_C] using hc2

/-- Every monic irreducible quadratic divisor `q` of `shiftedProfileDiff a b c` in the degree-`3`
band has a non-linear discriminant of degree `2` in `u = RatFunc.X`: none of the `10` cases has
discriminant linear in `u`. -/
theorem deg_three_quadDiscriminant_not_linear {a b c : ℕ}
    (hadm : (a, (b, c)) ∈ admissibleExponents) (hdeg : a + b + c = 3)
    (hgen : GeneratesQuadraticField a b c) {q : (RatFunc ℚ)[X]}
    (hqm : q.Monic) (hqi : Irreducible q) (hqdvd : q ∣ shiftedProfileDiff a b c)
    (hqd : q.natDegree = 2) :
    ¬ ∃ α β : ℚ, quadDiscriminant q = (α : RatFunc ℚ) * RatFunc.X + (β : RatFunc ℚ) := by
  rintro ⟨α', β', hlin⟩
  obtain ⟨q₀, hq₀, _⟩ := deg_three_monic_quad_discriminant_class hadm hdeg hgen
  have heq : q = q₀ := by
    rcases hq₀ with ⟨hq₀m, hq₀i, hq₀d, hq₀deg, _⟩
    by_contra hne
    have hcop : IsCoprime q q₀ := by
      refine hqi.coprime_iff_not_dvd.mpr fun hdvd ↦ hne ?_
      rcases hdvd with ⟨r, hr⟩
      have hrm : r.Monic := Polynomial.Monic.of_mul_monic_left hqm (hr ▸ hq₀m)
      have hrd : r.natDegree = 0 := by
        have := hr ▸ hqm.natDegree_mul hrm
        omega
      rw [hr, Polynomial.eq_one_of_monic_natDegree_zero hrm hrd, mul_one]
    have hmul := hcop.mul_dvd hqdvd hq₀d
    have hnz : shiftedProfileDiff a b c ≠ 0 := by
      apply Polynomial.ne_zero_of_natDegree_gt (n := 0)
      rw [natDegree_shiftedProfileDiff, hdeg]
      decide
    have hle := Polynomial.natDegree_le_of_dvd hmul hnz
    rw [hqm.natDegree_mul hq₀m, hqd, hq₀deg, natDegree_shiftedProfileDiff, hdeg] at hle
    omega
  subst heq
  rcases hq₀.2.2.2.2 with ⟨β, hΔ⟩ | ⟨s, α, β, hs, hα, hΔ⟩ | hΔ
  · rw [hΔ] at hlin
    have h' : ((-3 : ℚ) : RatFunc ℚ) * RatFunc.X ^ 2 + ((-6 * β : ℚ) : RatFunc ℚ) * RatFunc.X +
        ((-3 * β ^ 2 : ℚ) : RatFunc ℚ) = (α' : RatFunc ℚ) * RatFunc.X + (β' : RatFunc ℚ) := by
      push_cast; linear_combination hlin
    have h0 := ratFunc_eq_zero_of_C_mul_eq_linear (c := -3) h'
    norm_num at h0
  · rw [hΔ] at hlin
    have h' : ((-3 * s ^ 2 * α ^ 2 : ℚ) : RatFunc ℚ) * RatFunc.X ^ 2 +
        ((s ^ 2 * (4 * α - 6 * α * β) : ℚ) : RatFunc ℚ) * RatFunc.X +
        ((s ^ 2 * (4 * β - 3 * β ^ 2) : ℚ) : RatFunc ℚ) =
        (α' : RatFunc ℚ) * RatFunc.X + (β' : RatFunc ℚ) := by
      push_cast; linear_combination hlin
    have h0 := ratFunc_eq_zero_of_C_mul_eq_linear (c := -3 * s ^ 2 * α ^ 2) h'
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)) (pow_ne_zero 2 hα) h0
  · rw [hΔ] at hlin
    have h' : ((-3 : ℚ) : RatFunc ℚ) * RatFunc.X ^ 2 + ((0 : ℚ) : RatFunc ℚ) * RatFunc.X +
        ((4 : ℚ) : RatFunc ℚ) = (α' : RatFunc ℚ) * RatFunc.X + (β' : RatFunc ℚ) := by
      push_cast; linear_combination hlin
    have h0 := ratFunc_eq_zero_of_C_mul_eq_linear (c := -3) h'
    norm_num at h0

/-- Compiling refutation of the "six have discriminant linear in `u`" claim (`main.tex:689`):
among all admissible degree-`3` quadratic-field triples, `0` (not `6`) have linear discriminant. -/
theorem card_deg_three_linear_discriminant_eq_zero :
    (admissibleExponents.filter (fun t ↦
      t.1 + t.2.1 + t.2.2 = 3 ∧ GeneratesQuadraticField t.1 t.2.1 t.2.2 ∧
        HasLinearQuadDiscriminant t.1 t.2.1 t.2.2)).card =
      0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht ⟨hdeg, hgen, q, hqm, hqi, hqdvd, hqd, hlin⟩
  exact deg_three_quadDiscriminant_not_linear ht hdeg hgen hqm hqi hqdvd hqd hlin

/-! ### 3. Pairwise distinctness of the three classes modulo `(RatFunc ℚ) ^ 2` -/

private lemma poly_eq_of_sameModSq {F₁ F₂ : ℚ[X]} {g : RatFunc ℚ} (hg : g ≠ 0)
    (heq : algebraMap ℚ[X] (RatFunc ℚ) F₁ = g ^ 2 * algebraMap ℚ[X] (RatFunc ℚ) F₂) :
    g.denom ^ 2 * F₁ = g.num ^ 2 * F₂ ∧ g.num ≠ 0 ∧ g.denom ≠ 0 := by
  have hd0 : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hn0 : g.num ≠ 0 := fun h0 ↦ hg (by rw [← RatFunc.num_div_denom g, h0, map_zero, zero_div])
  have hd_map : algebraMap ℚ[X] (RatFunc ℚ) g.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr hd0
  rw [← RatFunc.num_div_denom g, div_pow, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero 2 hd_map), ← map_pow, ← map_pow, ← map_mul, ← map_mul, mul_comm F₁]
    at heq
  exact ⟨RatFunc.algebraMap_injective ℚ heq, hn0, hd0⟩

private lemma four_sub_three_sq_ne_zero_rat (t : ℚ) : 4 - 3 * t ^ 2 ≠ 0 := by
  intro h0
  have hdvd : Polynomial.X - Polynomial.C t ∣ (4 - 3 * Polynomial.X ^ 2 : ℚ[X]) :=
    Polynomial.dvd_iff_isRoot.mpr (by simpa [Polynomial.IsRoot.def] using h0)
  rcases hdvd with ⟨r, hr⟩
  rcases irreducible_four_sub_three_X_sq.isUnit_or_isUnit hr with hunit | hunit
  · exact Polynomial.not_isUnit_X_sub_C t hunit
  · have hdeg2 : (4 - 3 * Polynomial.X ^ 2 : ℚ[X]).natDegree = 2 := by
      have hform : (4 - 3 * Polynomial.X ^ 2 : ℚ[X]) =
          Polynomial.C (-3 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (4 : ℚ) := by
        simp only [map_neg, map_ofNat]; ring
      rw [hform, Polynomial.natDegree_add_C,
        Polynomial.natDegree_C_mul (by norm_num : (-3 : ℚ) ≠ 0), Polynomial.natDegree_X_pow]
    have hrd : r.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    have hr0 : r ≠ 0 := hunit.ne_zero
    have hmul_deg := congr_arg Polynomial.natDegree hr
    rw [hdeg2, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero t) hr0,
      Polynomial.natDegree_X_sub_C, hrd] at hmul_deg
    omega

private lemma rootMultiplicity_sq_mul {p q : ℚ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (r : ℚ) :
    (p ^ 2 * q).rootMultiplicity r = 2 * p.rootMultiplicity r + q.rootMultiplicity r := by
  rw [sq, mul_assoc, Polynomial.rootMultiplicity_mul (mul_ne_zero hp (mul_ne_zero hp hq)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hp hq), two_mul, add_assoc]

private lemma rootMultiplicity_linearQuad_odd {s α β : ℚ} (hs : s ≠ 0) (hα : α ≠ 0) :
    let F : ℚ[X] := Polynomial.C (s ^ 2) *
      ((Polynomial.C α * Polynomial.X + Polynomial.C β) *
        (4 - 3 * (Polynomial.C α * Polynomial.X + Polynomial.C β)))
    F ≠ 0 ∧ F.rootMultiplicity (-β / α) = 1 := by
  intro F
  set r₀ : ℚ := -β / α
  have hlin : Polynomial.C α * Polynomial.X + Polynomial.C β =
      Polynomial.C α * (Polynomial.X - Polynomial.C r₀) := by
    rw [mul_sub, ← map_mul, show α * r₀ = -β by dsimp [r₀]; field_simp [hα], map_neg]
    ring
  set G : ℚ[X] := 4 - 3 * (Polynomial.C α * Polynomial.X + Polynomial.C β)
  have hG_eval : G.eval r₀ = 4 := by
    simp [G, r₀, mul_div_cancel₀ _ hα]
  have hG_ne : G ≠ 0 := fun h0 ↦ by simp [h0] at hG_eval
  have hF_eq : F = Polynomial.C (s ^ 2 * α) * (Polynomial.X - Polynomial.C r₀) * G := by
    dsimp [F, G]; rw [hlin, map_mul]; ring
  have hc_ne : Polynomial.C (s ^ 2 * α) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hs) hα)
  have hF_ne : F ≠ 0 := by
    rw [hF_eq]
    exact mul_ne_zero (mul_ne_zero hc_ne (Polynomial.X_sub_C_ne_zero r₀)) hG_ne
  refine ⟨hF_ne, ?_⟩
  have hG_nroot : ¬ G.IsRoot r₀ := by rw [Polynomial.IsRoot.def, hG_eval]; norm_num
  rw [hF_eq, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (mul_ne_zero hc_ne (Polynomial.X_sub_C_ne_zero r₀)) hG_ne),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hc_ne (Polynomial.X_sub_C_ne_zero r₀)),
    Polynomial.rootMultiplicity_C, zero_add, Polynomial.rootMultiplicity_X_sub_C,
    Polynomial.rootMultiplicity_eq_zero hG_nroot]
  simp

/-- Class 1 (`-3 * (u + β) ^ 2`) and Class 2 (`4 * v - 3 * v ^ 2`) are disjoint modulo squares in
`RatFunc ℚ` under arbitrary affine substitutions. -/
theorem not_sameModSq_squareNegThree_linearQuad {Δ₁ Δ₂ : RatFunc ℚ}
    (h1 : IsCubicSquareNegThreeDisc Δ₁) (h2 : IsCubicLinearQuadDisc Δ₂) :
    ¬ SameModSq Δ₁ Δ₂ := by
  rcases h1 with ⟨s₁, β₁, hs₁, rfl⟩
  rcases h2 with ⟨s₂, α₂, β₂, hs₂, hα₂, rfl⟩
  rintro ⟨g, hg, heq⟩
  let F₁ : ℚ[X] := Polynomial.C (s₁ ^ 2 * -3) * (Polynomial.X + Polynomial.C β₁) ^ 2
  let F₂ : ℚ[X] := Polynomial.C (s₂ ^ 2) *
    ((Polynomial.C α₂ * Polynomial.X + Polynomial.C β₂) *
      (4 - 3 * (Polynomial.C α₂ * Polynomial.X + Polynomial.C β₂)))
  have hmap1 : algebraMap ℚ[X] (RatFunc ℚ) F₁ =
      (s₁ : RatFunc ℚ) ^ 2 * (-3 * ((RatFunc.X : RatFunc ℚ) + (β₁ : RatFunc ℚ)) ^ 2) := by
    simp only [F₁, map_mul, map_pow, map_add, map_neg, map_ofNat, RatFunc.algebraMap_X,
      algebraMap_C_rat]
    ring
  have hmap2 : algebraMap ℚ[X] (RatFunc ℚ) F₂ =
      (s₂ : RatFunc ℚ) ^ 2 *
        (4 * ((α₂ : RatFunc ℚ) * RatFunc.X + (β₂ : RatFunc ℚ)) -
          3 * ((α₂ : RatFunc ℚ) * RatFunc.X + (β₂ : RatFunc ℚ)) ^ 2) := by
    simp only [F₂, map_mul, map_sub, map_add, map_pow, map_ofNat, RatFunc.algebraMap_X,
      algebraMap_C_rat]
    ring
  rw [← hmap1, ← hmap2] at heq
  obtain ⟨hpoly, hn0, hd0⟩ := poly_eq_of_sameModSq hg heq
  obtain ⟨hF₂_ne, hmult2⟩ := rootMultiplicity_linearQuad_odd hs₂ hα₂
  have hlin1_ne : Polynomial.X + Polynomial.C β₁ ≠ 0 := by
    simpa [sub_eq_add_neg] using Polynomial.X_sub_C_ne_zero (-β₁)
  have hF₁_ne : F₁ ≠ 0 := mul_ne_zero
    (Polynomial.C_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hs₁) (by norm_num)))
    (pow_ne_zero 2 hlin1_ne)
  have hrm := congr_arg (Polynomial.rootMultiplicity (-β₂ / α₂)) hpoly
  rw [rootMultiplicity_sq_mul hd0 hF₁_ne, rootMultiplicity_sq_mul hn0 hF₂_ne, hmult2] at hrm
  have hm1 : F₁.rootMultiplicity (-β₂ / α₂) =
      2 * (Polynomial.X + Polynomial.C β₁).rootMultiplicity (-β₂ / α₂) := by
    dsimp [F₁]
    rw [Polynomial.rootMultiplicity_mul hF₁_ne, Polynomial.rootMultiplicity_C, zero_add,
      sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hlin1_ne hlin1_ne), two_mul]
  rw [hm1] at hrm
  omega

/-- Class 2 (`4 * v - 3 * v ^ 2`) and Class 3 (`4 - 3 * v ^ 2`) are disjoint modulo squares in
`RatFunc ℚ` under arbitrary affine substitutions. -/
theorem not_sameModSq_linearQuad_irredSextic {Δ₁ Δ₂ : RatFunc ℚ}
    (h1 : IsCubicLinearQuadDisc Δ₁) (h2 : IsCubicIrredSexticDisc Δ₂) :
    ¬ SameModSq Δ₁ Δ₂ := by
  rcases h1 with ⟨s₂, α₂, β₂, hs₂, hα₂, rfl⟩
  rcases h2 with ⟨s₃, α₃, β₃, hs₃, hα₃, rfl⟩
  rintro ⟨g, hg, heq⟩
  let F₂ : ℚ[X] := Polynomial.C (s₂ ^ 2) *
    ((Polynomial.C α₂ * Polynomial.X + Polynomial.C β₂) *
      (4 - 3 * (Polynomial.C α₂ * Polynomial.X + Polynomial.C β₂)))
  let F₃ : ℚ[X] := Polynomial.C (s₃ ^ 2) *
    (4 - 3 * (Polynomial.C α₃ * Polynomial.X + Polynomial.C β₃) ^ 2)
  have hmap2 : algebraMap ℚ[X] (RatFunc ℚ) F₂ =
      (s₂ : RatFunc ℚ) ^ 2 *
        (4 * ((α₂ : RatFunc ℚ) * RatFunc.X + (β₂ : RatFunc ℚ)) -
          3 * ((α₂ : RatFunc ℚ) * RatFunc.X + (β₂ : RatFunc ℚ)) ^ 2) := by
    simp only [F₂, map_mul, map_sub, map_add, map_pow, map_ofNat, RatFunc.algebraMap_X,
      algebraMap_C_rat]
    ring
  have hmap3 : algebraMap ℚ[X] (RatFunc ℚ) F₃ =
      (s₃ : RatFunc ℚ) ^ 2 * (4 - 3 * ((α₃ : RatFunc ℚ) * RatFunc.X + (β₃ : RatFunc ℚ)) ^ 2) := by
    simp only [F₃, map_mul, map_sub, map_add, map_pow, map_ofNat, RatFunc.algebraMap_X,
      algebraMap_C_rat]
  rw [← hmap2, ← hmap3] at heq
  obtain ⟨hpoly, hn0, hd0⟩ := poly_eq_of_sameModSq hg heq
  obtain ⟨hF₂_ne, hmult2⟩ := rootMultiplicity_linearQuad_odd hs₂ hα₂
  have hF₃_eval : F₃.eval (-β₂ / α₂) ≠ 0 := by
    simp only [F₃, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
    exact mul_ne_zero (pow_ne_zero 2 hs₃) (four_sub_three_sq_ne_zero_rat _)
  have hF₃_ne : F₃ ≠ 0 := fun h0 ↦ hF₃_eval (by simp [h0])
  have hF₃_nroot : ¬ F₃.IsRoot (-β₂ / α₂) := fun h ↦ hF₃_eval h
  have hrm := congr_arg (Polynomial.rootMultiplicity (-β₂ / α₂)) hpoly
  rw [rootMultiplicity_sq_mul hd0 hF₂_ne, rootMultiplicity_sq_mul hn0 hF₃_ne, hmult2,
    Polynomial.rootMultiplicity_eq_zero hF₃_nroot, add_zero] at hrm
  omega

/-- Class 1 (`-3 * (u + β) ^ 2`) and Class 3 (`4 - 3 * v ^ 2`) are disjoint modulo squares in
`RatFunc ℚ` under arbitrary affine substitutions. -/
theorem not_sameModSq_squareNegThree_irredSextic {Δ₁ Δ₂ : RatFunc ℚ}
    (h1 : IsCubicSquareNegThreeDisc Δ₁) (h2 : IsCubicIrredSexticDisc Δ₂) :
    ¬ SameModSq Δ₁ Δ₂ := by
  rcases h1 with ⟨s₁, β₁, hs₁, rfl⟩
  rcases h2 with ⟨s₃, α₃, β₃, hs₃, hα₃, rfl⟩
  rintro ⟨g, hg, heq⟩
  let F₁ : ℚ[X] := Polynomial.C (s₁ ^ 2 * -3) * (Polynomial.X + Polynomial.C β₁) ^ 2
  let F₃ : ℚ[X] := Polynomial.C (s₃ ^ 2) *
    (4 - 3 * (Polynomial.C α₃ * Polynomial.X + Polynomial.C β₃) ^ 2)
  have hmap1 : algebraMap ℚ[X] (RatFunc ℚ) F₁ =
      (s₁ : RatFunc ℚ) ^ 2 * (-3 * ((RatFunc.X : RatFunc ℚ) + (β₁ : RatFunc ℚ)) ^ 2) := by
    simp only [F₁, map_mul, map_pow, map_add, map_neg, map_ofNat, RatFunc.algebraMap_X,
      algebraMap_C_rat]
    ring
  have hmap3 : algebraMap ℚ[X] (RatFunc ℚ) F₃ =
      (s₃ : RatFunc ℚ) ^ 2 * (4 - 3 * ((α₃ : RatFunc ℚ) * RatFunc.X + (β₃ : RatFunc ℚ)) ^ 2) := by
    simp only [F₃, map_mul, map_sub, map_add, map_pow, map_ofNat, RatFunc.algebraMap_X,
      algebraMap_C_rat]
  rw [← hmap1, ← hmap3] at heq
  obtain ⟨hpoly, hn0, _⟩ := poly_eq_of_sameModSq hg heq
  let f : ℕ → ℚ := fun k ↦ (1 / ((k : ℚ) + 2) - β₃) / α₃
  have hf_inj : Function.Injective f := fun k₁ k₂ hfk ↦ by
    dsimp [f] at hfk
    have h12 : (1 / ((k₁ : ℚ) + 2)) = 1 / ((k₂ : ℚ) + 2) := by
      have := congr_arg (fun z ↦ z * α₃ + β₃) hfk
      simpa [div_mul_cancel₀ _ hα₃] using this
    simp only [one_div, inv_inj] at h12
    exact Nat.cast_injective (by linarith : (k₁ : ℚ) = k₂)
  have hcard : ((Finset.range (g.num.roots.card + 1)).image f).card = g.num.roots.card + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hnot_sub : ¬ ((Finset.range (g.num.roots.card + 1)).image f) ⊆ g.num.roots.toFinset := by
    intro hsub
    have hle := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le g.num.roots)
    omega
  obtain ⟨u₀, hu₀_img, hu₀_not⟩ := Finset.not_subset.mp hnot_sub
  rcases Finset.mem_image.mp hu₀_img with ⟨k, _, rfl⟩
  have hpk : g.num.eval (f k) ≠ 0 := by
    intro hev
    exact hu₀_not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn0).mpr hev))
  have hev := congr_arg (Polynomial.eval (f k)) hpoly
  simp only [F₁, F₃, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat] at hev
  have haff : α₃ * f k + β₃ = 1 / ((k : ℚ) + 2) := by
    dsimp [f]; field_simp [hα₃]; ring
  rw [haff] at hev
  have hpos_den : (0 : ℚ) < (k : ℚ) + 2 := by positivity
  have hinv_le : 1 / ((k : ℚ) + 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hpos_den (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℚ) k]
  have hsq_le : (1 / ((k : ℚ) + 2)) ^ 2 ≤ 1 / 4 := by nlinarith [div_pos one_pos hpos_den]
  have hrhs_pos : 0 < g.num.eval (f k) ^ 2 * (s₃ ^ 2 * (4 - 3 * (1 / ((k : ℚ) + 2)) ^ 2)) :=
    mul_pos (sq_pos_of_ne_zero hpk) (mul_pos (sq_pos_of_ne_zero hs₃) (by linarith))
  have hlhs_nonpos : g.denom.eval (f k) ^ 2 * (s₁ ^ 2 * -3 * (f k + β₁) ^ 2) ≤ 0 := by
    have hnn : 0 ≤ g.denom.eval (f k) ^ 2 * (s₁ ^ 2 * (f k + β₁) ^ 2) := by positivity
    linarith
  linarith

/-! ### 4. Exact quadratic factor formulas and `(3, 6, 1)` class counts -/

private lemma cubic_factor_quad_eq {a b c : ℕ} (s : ℚ) (hs : s ≠ 0) (Q : (RatFunc ℚ)[X])
    (hQm : Q.Monic) (hQd : Q.natDegree = 2)
    (hfac : shiftedProfileDiff a b c =
      Polynomial.C (s : RatFunc ℚ) * (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) * Q)
    {q : (RatFunc ℚ)[X]} (hqm : q.Monic) (hqi : Irreducible q)
    (hqdvd : q ∣ shiftedProfileDiff a b c) (hqd : q.natDegree = 2) :
    q = Q := by
  rw [hfac] at hqdvd
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hqi).dvd_or_dvd hqdvd with hlin | hQ
  · exfalso
    have hne : Polynomial.C (s : RatFunc ℚ) *
        (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr (Rat.cast_ne_zero.mpr hs))
        (Polynomial.X_sub_C_ne_zero _)
    have hle := Polynomial.natDegree_le_of_dvd hlin hne
    have hdeg1 : (Polynomial.C (s : RatFunc ℚ) *
        (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ))).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul (Rat.cast_ne_zero.mpr hs), Polynomial.natDegree_X_sub_C]
    omega
  · rcases hQ with ⟨r, hr⟩
    have hrm : r.Monic := Polynomial.Monic.of_mul_monic_left hqm (hr ▸ hQm)
    have hrd : r.natDegree = 0 := by
      have := hr ▸ hqm.natDegree_mul hrm
      omega
    rw [hr, Polynomial.eq_one_of_monic_natDegree_zero hrm hrd, mul_one]

private noncomputable def cQuad (b₀ c₁ c₀ : ℚ) : (RatFunc ℚ)[X] :=
  Polynomial.X ^ 2 + Polynomial.C ((RatFunc.X : RatFunc ℚ) + (b₀ : RatFunc ℚ)) * Polynomial.X +
    Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ 2 + (c₁ : RatFunc ℚ) * RatFunc.X + (c₀ : RatFunc ℚ))

private lemma cQuad_monic_natDegree (b₀ c₁ c₀ : ℚ) :
    (cQuad b₀ c₁ c₀).Monic ∧ (cQuad b₀ c₁ c₀).natDegree = 2 := by
  unfold cQuad
  set B : RatFunc ℚ := RatFunc.X + (b₀ : RatFunc ℚ)
  set A : RatFunc ℚ := RatFunc.X ^ 2 + (c₁ : RatFunc ℚ) * RatFunc.X + (c₀ : RatFunc ℚ)
  have hc2 : (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C A).coeff 2 = 1 := by
    simp
  have hd : (Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C A).natDegree = 2 := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_) (hc2 ▸ one_ne_zero)
    rcases n with _ | _ | _ | n <;> first | omega | simp
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, hc2], hd⟩

private lemma cQuad_irreducible (b₀ c₁ c₀ : ℚ) : Irreducible (cQuad b₀ c₁ c₀) := by
  rcases cQuad_monic_natDegree b₀ c₁ c₀ with ⟨_, hd⟩
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun r hr ↦ ?_
  let B : RatFunc ℚ := RatFunc.X + (b₀ : RatFunc ℚ)
  let A : RatFunc ℚ := RatFunc.X ^ 2 + (c₁ : RatFunc ℚ) * RatFunc.X + (c₀ : RatFunc ℚ)
  have hev : r ^ 2 + B * r + A = 0 := by
    simpa [cQuad, B, A, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hr
  let Δ : ℚ[X] := Polynomial.C (-3 : ℚ) * Polynomial.X ^ 2 +
    Polynomial.C (2 * b₀ - 4 * c₁) * Polynomial.X + Polynomial.C (b₀ ^ 2 - 4 * c₀)
  have hmap : algebraMap ℚ[X] (RatFunc ℚ) Δ = B ^ 2 - 4 * A := by
    simp only [Δ, B, A, map_add, map_sub, map_mul, map_pow, RatFunc.algebraMap_X, algebraMap_C_rat]
    ring
  have hsq : (2 * r + B) ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) Δ := by
    calc (2 * r + B) ^ 2 = 4 * (r ^ 2 + B * r + A) + (B ^ 2 - 4 * A) := by ring
      _ = algebraMap ℚ[X] (RatFunc ℚ) Δ := by rw [hev, mul_zero, zero_add, hmap]
  set f := 2 * r + B
  have hd0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hd_map : algebraMap ℚ[X] (RatFunc ℚ) f.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr hd0
  rw [← RatFunc.num_div_denom f, div_pow, div_eq_iff (pow_ne_zero 2 hd_map),
    ← map_pow, ← map_pow, ← map_mul] at hsq
  have hlc := congr_arg Polynomial.leadingCoeff (RatFunc.algebraMap_injective ℚ hsq)
  rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow] at hlc
  have hΔ_lc : Δ.leadingCoeff = -3 := by
    have hc2 : Δ.coeff 2 = -3 := by
      simp only [Δ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hdeg : Δ.natDegree = 2 := by
      refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_) (by rw [hc2]; norm_num)
      simp only [Δ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      have hne2 : n ≠ 2 := by omega
      have hne1 : (1 : ℕ) ≠ n := by omega
      have hne0 : n ≠ 0 := by omega
      simp [hne2, hne1, hne0]
    rw [Polynomial.leadingCoeff, hdeg, hc2]
  rw [hΔ_lc] at hlc
  linarith [sq_nonneg f.num.leadingCoeff,
    mul_neg_of_neg_of_pos (by norm_num : (-3 : ℚ) < 0)
      (sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hd0))]

private lemma cQuad_disc (b₀ c₁ c₀ : ℚ) :
    quadDiscriminant (cQuad b₀ c₁ c₀) =
      ((RatFunc.X : RatFunc ℚ) + (b₀ : RatFunc ℚ)) ^ 2 -
        4 * ((RatFunc.X : RatFunc ℚ) ^ 2 + (c₁ : RatFunc ℚ) * RatFunc.X + (c₀ : RatFunc ℚ)) := by
  rw [cQuad, quadDiscriminant_X_sq_add]

private lemma cubic_disc_of_fac {a b c : ℕ} (s b₀ c₁ c₀ : ℚ) (hs : s ≠ 0)
    (hfac : shiftedProfileDiff a b c =
      Polynomial.C (s : RatFunc ℚ) * (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) *
        cQuad b₀ c₁ c₀)
    {q : (RatFunc ℚ)[X]} (hqm : q.Monic) (hqi : Irreducible q)
    (hqdvd : q ∣ shiftedProfileDiff a b c) (hqd : q.natDegree = 2) :
    quadDiscriminant q =
      ((RatFunc.X : RatFunc ℚ) + (b₀ : RatFunc ℚ)) ^ 2 -
        4 * ((RatFunc.X : RatFunc ℚ) ^ 2 + (c₁ : RatFunc ℚ) * RatFunc.X + (c₀ : RatFunc ℚ)) := by
  rcases cQuad_monic_natDegree b₀ c₁ c₀ with ⟨hQm, hQd⟩
  rw [cubic_factor_quad_eq s hs (cQuad b₀ c₁ c₀) hQm hQd hfac hqm hqi hqdvd hqd, cQuad_disc]

private lemma cubic_fac_300 : shiftedProfileDiff 3 0 0 =
    Polynomial.C ((-1 : ℚ) : RatFunc ℚ) * (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) *
      cQuad 0 0 0 := by
  simp only [shiftedProfileDiff_def, profilePoly_def, cQuad, map_mul, map_pow, map_sub, map_add,
    map_one, Polynomial.aeval_X]
  push_cast; simp only [map_neg, map_zero, map_one]; ring

private lemma cubic_fac_030 : shiftedProfileDiff 0 3 0 =
    Polynomial.C ((1 : ℚ) : RatFunc ℚ) * (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) *
      cQuad (-3) (-3) 3 := by
  simp only [shiftedProfileDiff_def, profilePoly_def, cQuad, map_mul, map_pow, map_sub, map_add,
    map_one, Polynomial.aeval_X]
  push_cast; simp only [map_neg, map_one, map_ofNat]; ring

private lemma cubic_fac_003 : shiftedProfileDiff 0 0 3 =
    Polynomial.C ((-1 : ℚ) : RatFunc ℚ) * (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) *
      cQuad 3 3 3 := by
  simp only [shiftedProfileDiff_def, profilePoly_def, cQuad, map_mul, map_pow, map_sub, map_add,
    map_one, Polynomial.aeval_X]
  push_cast; simp only [map_neg, map_one, map_ofNat]; ring

private lemma cubic_fac_210 : shiftedProfileDiff 2 1 0 =
    Polynomial.C ((1 : ℚ) : RatFunc ℚ) * (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) *
      cQuad (-1) (-1) 0 := by
  simp only [shiftedProfileDiff_def, profilePoly_def, cQuad, map_mul, map_pow, map_sub, map_add,
    map_one, Polynomial.aeval_X]
  push_cast; simp only [map_neg, map_zero, map_one]; ring

private lemma cubic_fac_201 : shiftedProfileDiff 2 0 1 =
    Polynomial.C ((-1 : ℚ) : RatFunc ℚ) * (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) *
      cQuad 1 1 0 := by
  simp only [shiftedProfileDiff_def, profilePoly_def, cQuad, map_mul, map_pow, map_sub, map_add,
    map_one, Polynomial.aeval_X]
  push_cast; simp only [map_neg, map_zero, map_one]; ring

private lemma cubic_fac_120 : shiftedProfileDiff 1 2 0 =
    Polynomial.C ((-1 : ℚ) : RatFunc ℚ) * (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) *
      cQuad (-2) (-2) 1 := by
  simp only [shiftedProfileDiff_def, profilePoly_def, cQuad, map_mul, map_pow, map_sub, map_add,
    map_one, Polynomial.aeval_X]
  push_cast; simp only [map_neg, map_one, map_ofNat]; ring

private lemma cubic_fac_102 : shiftedProfileDiff 1 0 2 =
    Polynomial.C ((-1 : ℚ) : RatFunc ℚ) * (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) *
      cQuad 2 2 1 := by
  simp only [shiftedProfileDiff_def, profilePoly_def, cQuad, map_mul, map_pow, map_sub, map_add,
    map_one, Polynomial.aeval_X]
  push_cast; simp only [map_neg, map_one, map_ofNat]; ring

private lemma cubic_fac_021 : shiftedProfileDiff 0 2 1 =
    Polynomial.C ((-1 : ℚ) : RatFunc ℚ) * (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) *
      cQuad (-1) (-1) (-1) := by
  simp only [shiftedProfileDiff_def, profilePoly_def, cQuad, map_mul, map_pow, map_sub, map_add,
    map_one, Polynomial.aeval_X]
  push_cast; simp only [map_neg, map_one]; ring

private lemma cubic_fac_012 : shiftedProfileDiff 0 1 2 =
    Polynomial.C ((1 : ℚ) : RatFunc ℚ) * (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) *
      cQuad 1 1 (-1) := by
  simp only [shiftedProfileDiff_def, profilePoly_def, cQuad, map_mul, map_pow, map_sub, map_add,
    map_one, Polynomial.aeval_X]
  push_cast; simp only [map_neg, map_one]; ring

private lemma cubic_fac_111 : shiftedProfileDiff 1 1 1 =
    Polynomial.C ((1 : ℚ) : RatFunc ℚ) * (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) *
      cQuad 0 0 (-1) := by
  simp only [shiftedProfileDiff_def, profilePoly_def, cQuad, map_mul, map_pow, map_sub, map_add,
    map_one, Polynomial.aeval_X]
  push_cast; simp only [map_neg, map_zero, map_one]; ring

private lemma generatesQuadraticField_of_cubic_fac {a b c : ℕ} (s b₀ c₁ c₀ : ℚ) (hs : s ≠ 0)
    (hfac : shiftedProfileDiff a b c =
      Polynomial.C (s : RatFunc ℚ) * (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) *
        cQuad b₀ c₁ c₀) :
    GeneratesQuadraticField a b c := by
  rcases cQuad_monic_natDegree b₀ c₁ c₀ with ⟨hQm, hQd⟩
  have hQi := cQuad_irreducible b₀ c₁ c₀
  have hQdvd : cQuad b₀ c₁ c₀ ∣ shiftedProfileDiff a b c := hfac ▸ dvd_mul_left _ _
  rw [generatesQuadraticField_iff, splitsIntoAtMostQuadratics_iff]
  refine ⟨fun q hqi hdvd ↦ ?_, cQuad b₀ c₁ c₀, hQi, hQdvd, hQd⟩
  rw [hfac] at hdvd
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hqi).dvd_or_dvd hdvd with hlin | hQ
  · have hne : Polynomial.C (s : RatFunc ℚ) *
        (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr (Rat.cast_ne_zero.mpr hs))
        (Polynomial.X_sub_C_ne_zero _)
    have hle := Polynomial.natDegree_le_of_dvd hlin hne
    have hdeg1 : (Polynomial.C (s : RatFunc ℚ) *
        (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ))).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul (Rat.cast_ne_zero.mpr hs), Polynomial.natDegree_X_sub_C]
    omega
  · exact (Polynomial.natDegree_le_of_dvd hQ hQm.ne_zero).trans hQd.le

/-- Exact discriminant evaluation for every monic irreducible quadratic divisor `q` across all `10`
surviving degree-`3` triples: `3` pure-power cases in Class 1, `6` mixed cases in Class 2, and
`(1, 1, 1)` in Class 3. -/
theorem cubic_unique_quad_discriminant_cases {a b c : ℕ} {q : (RatFunc ℚ)[X]}
    (hqm : q.Monic) (hqi : Irreducible q) (hqdvd : q ∣ shiftedProfileDiff a b c)
    (hqd : q.natDegree = 2) :
    ((a = 3 ∧ b = 0 ∧ c = 0) → quadDiscriminant q = -3 * (RatFunc.X : RatFunc ℚ) ^ 2) ∧
    ((a = 0 ∧ b = 3 ∧ c = 0) →
      quadDiscriminant q = -3 * ((RatFunc.X : RatFunc ℚ) - 1) ^ 2) ∧
    ((a = 0 ∧ b = 0 ∧ c = 3) →
      quadDiscriminant q = -3 * ((RatFunc.X : RatFunc ℚ) + 1) ^ 2) ∧
    ((a = 2 ∧ b = 1 ∧ c = 0) →
      quadDiscriminant q = -3 * (RatFunc.X : RatFunc ℚ) ^ 2 + 2 * RatFunc.X + 1) ∧
    ((a = 2 ∧ b = 0 ∧ c = 1) →
      quadDiscriminant q = -3 * (RatFunc.X : RatFunc ℚ) ^ 2 - 2 * RatFunc.X + 1) ∧
    ((a = 1 ∧ b = 2 ∧ c = 0) →
      quadDiscriminant q = 4 * (RatFunc.X : RatFunc ℚ) - 3 * RatFunc.X ^ 2) ∧
    ((a = 1 ∧ b = 0 ∧ c = 2) →
      quadDiscriminant q = -4 * (RatFunc.X : RatFunc ℚ) - 3 * RatFunc.X ^ 2) ∧
    ((a = 0 ∧ b = 2 ∧ c = 1) →
      quadDiscriminant q = -3 * (RatFunc.X : RatFunc ℚ) ^ 2 + 2 * RatFunc.X + 5) ∧
    ((a = 0 ∧ b = 1 ∧ c = 2) →
      quadDiscriminant q = -3 * (RatFunc.X : RatFunc ℚ) ^ 2 - 2 * RatFunc.X + 5) ∧
    ((a = 1 ∧ b = 1 ∧ c = 1) →
      quadDiscriminant q = 4 - 3 * (RatFunc.X : RatFunc ℚ) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [cubic_disc_of_fac (-1) 0 0 0 (by norm_num) cubic_fac_300 hqm hqi hqdvd hqd]
    push_cast; ring
  · rintro ⟨rfl, rfl, rfl⟩
    rw [cubic_disc_of_fac 1 (-3) (-3) 3 (by norm_num) cubic_fac_030 hqm hqi hqdvd hqd]
    push_cast; ring
  · rintro ⟨rfl, rfl, rfl⟩
    rw [cubic_disc_of_fac (-1) 3 3 3 (by norm_num) cubic_fac_003 hqm hqi hqdvd hqd]
    push_cast; ring
  · rintro ⟨rfl, rfl, rfl⟩
    rw [cubic_disc_of_fac 1 (-1) (-1) 0 (by norm_num) cubic_fac_210 hqm hqi hqdvd hqd]
    push_cast; ring
  · rintro ⟨rfl, rfl, rfl⟩
    rw [cubic_disc_of_fac (-1) 1 1 0 (by norm_num) cubic_fac_201 hqm hqi hqdvd hqd]
    push_cast; ring
  · rintro ⟨rfl, rfl, rfl⟩
    rw [cubic_disc_of_fac (-1) (-2) (-2) 1 (by norm_num) cubic_fac_120 hqm hqi hqdvd hqd]
    push_cast; ring
  · rintro ⟨rfl, rfl, rfl⟩
    rw [cubic_disc_of_fac (-1) 2 2 1 (by norm_num) cubic_fac_102 hqm hqi hqdvd hqd]
    push_cast; ring
  · rintro ⟨rfl, rfl, rfl⟩
    rw [cubic_disc_of_fac (-1) (-1) (-1) (-1) (by norm_num) cubic_fac_021 hqm hqi hqdvd hqd]
    push_cast; ring
  · rintro ⟨rfl, rfl, rfl⟩
    rw [cubic_disc_of_fac 1 1 1 (-1) (by norm_num) cubic_fac_012 hqm hqi hqdvd hqd]
    push_cast; ring
  · rintro ⟨rfl, rfl, rfl⟩
    rw [cubic_disc_of_fac 1 0 0 (-1) (by norm_num) cubic_fac_111 hqm hqi hqdvd hqd]
    push_cast; ring

/-- Compiling disproof of the "two remaining classes" claim (`main.tex:690-692`): the three pure
cube triples `(3, 0, 0)`, `(0, 3, 0)`, and `(0, 0, 3)` lie in `IsCubicSquareNegThreeDisc`, and
none of their discriminants is equivalent modulo `(RatFunc ℚ) ^ 2` to any element of the
`4 * u - 3 * u ^ 2` class or the `4 - 3 * u ^ 2` class. -/
theorem cubic_pure_power_not_two_classes :
    ∀ t ∈ ({(3, (0, 0)), (0, (3, 0)), (0, (0, 3))} : Finset (ℕ × ℕ × ℕ)),
      ∃! q : (RatFunc ℚ)[X], q.Monic ∧ Irreducible q ∧ q ∣ shiftedProfileDiff t.1 t.2.1 t.2.2 ∧
        q.natDegree = 2 ∧
        IsCubicSquareNegThreeDisc (quadDiscriminant q) ∧
        (¬ ∃ Δ', IsCubicLinearQuadDisc Δ' ∧ SameModSq (quadDiscriminant q) Δ') ∧
        (¬ ∃ Δ', IsCubicIrredSexticDisc Δ' ∧ SameModSq (quadDiscriminant q) Δ') := by
  intro ⟨a, b, c⟩ hm
  have hm' : (a = 3 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 3 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 3) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using hm
  have hadm : (a, (b, c)) ∈ admissibleExponents := by
    rcases hm' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      exact mem_admissibleExponents_iff.mpr (by decide)
  have hdeg : a + b + c = 3 := by
    rcases hm' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
  have hgen : GeneratesQuadraticField a b c := by
    rcases hm' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact generatesQuadraticField_of_cubic_fac (-1) 0 0 0 (by norm_num) cubic_fac_300
    · exact generatesQuadraticField_of_cubic_fac 1 (-3) (-3) 3 (by norm_num) cubic_fac_030
    · exact generatesQuadraticField_of_cubic_fac (-1) 3 3 3 (by norm_num) cubic_fac_003
  obtain ⟨q, ⟨hqm, hqi, hqdvd, hqd, _⟩, _⟩ := deg_three_monic_quad_discriminant_class hadm hdeg hgen
  have hcases := cubic_unique_quad_discriminant_cases hqm hqi hqdvd hqd
  have hcls1 : IsCubicSquareNegThreeDisc (quadDiscriminant q) := by
    rcases hm' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨1, 0, one_ne_zero, ?_⟩
      rw [hcases.1 ⟨rfl, rfl, rfl⟩]; simp
    · refine ⟨1, -1, one_ne_zero, ?_⟩
      rw [hcases.2.1 ⟨rfl, rfl, rfl⟩]; push_cast; ring
    · refine ⟨1, 1, one_ne_zero, ?_⟩
      rw [hcases.2.2.1 ⟨rfl, rfl, rfl⟩]; push_cast; ring
  refine ⟨q, ⟨hqm, hqi, hqdvd, hqd, hcls1, ?_, ?_⟩, fun q' hq' ↦ ?_⟩
  · rintro ⟨Δ', hΔ', hsame⟩
    exact not_sameModSq_squareNegThree_linearQuad hcls1 hΔ' hsame
  · rintro ⟨Δ', hΔ', hsame⟩
    exact not_sameModSq_squareNegThree_irredSextic hcls1 hΔ' hsame
  · rcases hm' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hcQ := cQuad_monic_natDegree 0 0 0
      have h1 := cubic_factor_quad_eq (-1) (by norm_num) (cQuad 0 0 0) hcQ.1 hcQ.2
        cubic_fac_300 hqm hqi hqdvd hqd
      have h2 := cubic_factor_quad_eq (-1) (by norm_num) (cQuad 0 0 0) hcQ.1 hcQ.2
        cubic_fac_300 hq'.1 hq'.2.1 hq'.2.2.1 hq'.2.2.2.1
      exact h2.trans h1.symm
    · have hcQ := cQuad_monic_natDegree (-3) (-3) 3
      have h1 := cubic_factor_quad_eq 1 (by norm_num) (cQuad (-3) (-3) 3) hcQ.1 hcQ.2
        cubic_fac_030 hqm hqi hqdvd hqd
      have h2 := cubic_factor_quad_eq 1 (by norm_num) (cQuad (-3) (-3) 3) hcQ.1 hcQ.2
        cubic_fac_030 hq'.1 hq'.2.1 hq'.2.2.1 hq'.2.2.2.1
      exact h2.trans h1.symm
    · have hcQ := cQuad_monic_natDegree 3 3 3
      have h1 := cubic_factor_quad_eq (-1) (by norm_num) (cQuad 3 3 3) hcQ.1 hcQ.2
        cubic_fac_003 hqm hqi hqdvd hqd
      have h2 := cubic_factor_quad_eq (-1) (by norm_num) (cQuad 3 3 3) hcQ.1 hcQ.2
        cubic_fac_003 hq'.1 hq'.2.1 hq'.2.2.1 hq'.2.2.2.1
      exact h2.trans h1.symm

private noncomputable def cubicTenFinset : Finset (ℕ × ℕ × ℕ) :=
  {(3, (0, 0)), (0, (3, 0)), (0, (0, 3)), (2, (1, 0)), (2, (0, 1)),
   (1, (2, 0)), (1, (0, 2)), (0, (2, 1)), (0, (1, 2)), (1, (1, 1))}

private lemma mem_cubicTenFinset_props {a b c : ℕ} (hm : (a, (b, c)) ∈ cubicTenFinset) :
    (a, (b, c)) ∈ admissibleExponents ∧ a + b + c = 3 ∧ GeneratesQuadraticField a b c := by
  have hm' : (a = 3 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 3 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 3) ∨
      (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨
      (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 2) ∨
      (a = 1 ∧ b = 1 ∧ c = 1) := by
    simpa only [cubicTenFinset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using hm
  have hadm : (a, (b, c)) ∈ admissibleExponents := by
    rcases hm' with h | h | h | h | h | h | h | h | h | h <;>
      rcases h with ⟨rfl, rfl, rfl⟩ <;> exact mem_admissibleExponents_iff.mpr (by decide)
  have hdeg : a + b + c = 3 := by
    rcases hm' with h | h | h | h | h | h | h | h | h | h <;>
      rcases h with ⟨rfl, rfl, rfl⟩ <;> rfl
  refine ⟨hadm, hdeg, ?_⟩
  rcases hm' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact generatesQuadraticField_of_cubic_fac (-1) 0 0 0 (by norm_num) cubic_fac_300
  · exact generatesQuadraticField_of_cubic_fac 1 (-3) (-3) 3 (by norm_num) cubic_fac_030
  · exact generatesQuadraticField_of_cubic_fac (-1) 3 3 3 (by norm_num) cubic_fac_003
  · exact generatesQuadraticField_of_cubic_fac 1 (-1) (-1) 0 (by norm_num) cubic_fac_210
  · exact generatesQuadraticField_of_cubic_fac (-1) 1 1 0 (by norm_num) cubic_fac_201
  · exact generatesQuadraticField_of_cubic_fac (-1) (-2) (-2) 1 (by norm_num) cubic_fac_120
  · exact generatesQuadraticField_of_cubic_fac (-1) 2 2 1 (by norm_num) cubic_fac_102
  · exact generatesQuadraticField_of_cubic_fac (-1) (-1) (-1) (-1) (by norm_num) cubic_fac_021
  · exact generatesQuadraticField_of_cubic_fac 1 1 1 (-1) (by norm_num) cubic_fac_012
  · exact generatesQuadraticField_of_cubic_fac 1 0 0 (-1) (by norm_num) cubic_fac_111

private lemma filter_deg_three_eq_cubicTenFinset :
    admissibleExponents.filter
      (fun t ↦ t.1 + t.2.1 + t.2.2 = 3 ∧ GeneratesQuadraticField t.1 t.2.1 t.2.2) =
      cubicTenFinset := by
  have hsub :
      cubicTenFinset ⊆ quadraticFieldTriples18.filter (fun t ↦ t.1 + t.2.1 + t.2.2 = 3) := by
    intro ⟨a, b, c⟩ hm
    rcases mem_cubicTenFinset_props hm with ⟨hadm, hdeg, hgen⟩
    exact Finset.mem_filter.mpr
      ⟨(generatesQuadraticField_iff_mem_quadraticFieldTriples18 hadm).mp hgen, hdeg⟩
  have hcard : (quadraticFieldTriples18.filter (fun t ↦ t.1 + t.2.1 + t.2.2 = 3)).card ≤
      cubicTenFinset.card := by
    have h10 := generatesQuadraticField_degree_counts.2.1
    have h10' : cubicTenFinset.card = 10 := by decide
    omega
  have heq : cubicTenFinset = quadraticFieldTriples18.filter (fun t ↦ t.1 + t.2.1 + t.2.2 = 3) :=
    Finset.eq_of_subset_of_card_le hsub hcard
  ext ⟨a, b, c⟩
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hadm, hdeg, hgen⟩
    rw [heq, Finset.mem_filter]
    exact ⟨(generatesQuadraticField_iff_mem_quadraticFieldTriples18 hadm).mp hgen, hdeg⟩
  · intro hm
    exact mem_cubicTenFinset_props hm

private lemma cubic_triple_class_membership {a b c : ℕ} (hm : (a, (b, c)) ∈ cubicTenFinset) :
    (HasQuadFactorWithDisc IsCubicSquareNegThreeDisc a b c ↔
      (a, (b, c)) ∈ ({(3, (0, 0)), (0, (3, 0)), (0, (0, 3))} : Finset (ℕ × ℕ × ℕ))) ∧
    (HasQuadFactorWithDisc IsCubicLinearQuadDisc a b c ↔
      (a, (b, c)) ∈ ({(2, (1, 0)), (2, (0, 1)), (1, (2, 0)), (1, (0, 2)),
        (0, (2, 1)), (0, (1, 2))} : Finset (ℕ × ℕ × ℕ))) ∧
    (HasQuadFactorWithDisc IsCubicIrredSexticDisc a b c ↔
      (a, (b, c)) = (1, (1, 1))) := by
  rcases mem_cubicTenFinset_props hm with ⟨hadm, hdeg, hgen⟩
  obtain ⟨q₀, ⟨hq₀m, hq₀i, hq₀d, hq₀deg, _⟩, _⟩ :=
    deg_three_monic_quad_discriminant_class hadm hdeg hgen
  have huniq : ∀ q : (RatFunc ℚ)[X], q.Monic → Irreducible q → q ∣ shiftedProfileDiff a b c →
      q.natDegree = 2 → q = q₀ := by
    intro q hqm hqi hqdvd hqd
    have hm' : (a = 3 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 3 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 3) ∨
        (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨
        (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 2) ∨
        (a = 1 ∧ b = 1 ∧ c = 1) := by
      simpa only [cubicTenFinset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using hm
    rcases hm' with h | h | h | h | h | h | h | h | h | h
    all_goals rcases h with ⟨rfl, rfl, rfl⟩
    · exact (cubic_factor_quad_eq (-1) (by norm_num) (cQuad 0 0 0) (cQuad_monic_natDegree _ _ _).1
        (cQuad_monic_natDegree _ _ _).2 cubic_fac_300 hqm hqi hqdvd hqd).trans
        (cubic_factor_quad_eq (-1) (by norm_num) (cQuad 0 0 0) (cQuad_monic_natDegree _ _ _).1
        (cQuad_monic_natDegree _ _ _).2 cubic_fac_300 hq₀m hq₀i hq₀d hq₀deg).symm
    · exact (cubic_factor_quad_eq 1 (by norm_num) (cQuad (-3) (-3) 3)
        (cQuad_monic_natDegree _ _ _).1 (cQuad_monic_natDegree _ _ _).2 cubic_fac_030
        hqm hqi hqdvd hqd).trans
        (cubic_factor_quad_eq 1 (by norm_num) (cQuad (-3) (-3) 3)
        (cQuad_monic_natDegree _ _ _).1 (cQuad_monic_natDegree _ _ _).2 cubic_fac_030
        hq₀m hq₀i hq₀d hq₀deg).symm
    · exact (cubic_factor_quad_eq (-1) (by norm_num) (cQuad 3 3 3) (cQuad_monic_natDegree _ _ _).1
        (cQuad_monic_natDegree _ _ _).2 cubic_fac_003 hqm hqi hqdvd hqd).trans
        (cubic_factor_quad_eq (-1) (by norm_num) (cQuad 3 3 3) (cQuad_monic_natDegree _ _ _).1
        (cQuad_monic_natDegree _ _ _).2 cubic_fac_003 hq₀m hq₀i hq₀d hq₀deg).symm
    · exact (cubic_factor_quad_eq 1 (by norm_num) (cQuad (-1) (-1) 0)
        (cQuad_monic_natDegree _ _ _).1 (cQuad_monic_natDegree _ _ _).2 cubic_fac_210
        hqm hqi hqdvd hqd).trans
        (cubic_factor_quad_eq 1 (by norm_num) (cQuad (-1) (-1) 0)
        (cQuad_monic_natDegree _ _ _).1 (cQuad_monic_natDegree _ _ _).2 cubic_fac_210
        hq₀m hq₀i hq₀d hq₀deg).symm
    · exact (cubic_factor_quad_eq (-1) (by norm_num) (cQuad 1 1 0) (cQuad_monic_natDegree _ _ _).1
        (cQuad_monic_natDegree _ _ _).2 cubic_fac_201 hqm hqi hqdvd hqd).trans
        (cubic_factor_quad_eq (-1) (by norm_num) (cQuad 1 1 0) (cQuad_monic_natDegree _ _ _).1
        (cQuad_monic_natDegree _ _ _).2 cubic_fac_201 hq₀m hq₀i hq₀d hq₀deg).symm
    · exact (cubic_factor_quad_eq (-1) (by norm_num) (cQuad (-2) (-2) 1)
        (cQuad_monic_natDegree _ _ _).1 (cQuad_monic_natDegree _ _ _).2 cubic_fac_120
        hqm hqi hqdvd hqd).trans (cubic_factor_quad_eq (-1) (by norm_num) (cQuad (-2) (-2) 1)
        (cQuad_monic_natDegree _ _ _).1 (cQuad_monic_natDegree _ _ _).2 cubic_fac_120
        hq₀m hq₀i hq₀d hq₀deg).symm
    · exact (cubic_factor_quad_eq (-1) (by norm_num) (cQuad 2 2 1) (cQuad_monic_natDegree _ _ _).1
        (cQuad_monic_natDegree _ _ _).2 cubic_fac_102 hqm hqi hqdvd hqd).trans
        (cubic_factor_quad_eq (-1) (by norm_num) (cQuad 2 2 1) (cQuad_monic_natDegree _ _ _).1
        (cQuad_monic_natDegree _ _ _).2 cubic_fac_102 hq₀m hq₀i hq₀d hq₀deg).symm
    · exact (cubic_factor_quad_eq (-1) (by norm_num) (cQuad (-1) (-1) (-1))
        (cQuad_monic_natDegree _ _ _).1 (cQuad_monic_natDegree _ _ _).2 cubic_fac_021
        hqm hqi hqdvd hqd).trans (cubic_factor_quad_eq (-1) (by norm_num) (cQuad (-1) (-1) (-1))
        (cQuad_monic_natDegree _ _ _).1 (cQuad_monic_natDegree _ _ _).2 cubic_fac_021
        hq₀m hq₀i hq₀d hq₀deg).symm
    · exact (cubic_factor_quad_eq 1 (by norm_num) (cQuad 1 1 (-1)) (cQuad_monic_natDegree _ _ _).1
        (cQuad_monic_natDegree _ _ _).2 cubic_fac_012 hqm hqi hqdvd hqd).trans
        (cubic_factor_quad_eq 1 (by norm_num) (cQuad 1 1 (-1)) (cQuad_monic_natDegree _ _ _).1
        (cQuad_monic_natDegree _ _ _).2 cubic_fac_012 hq₀m hq₀i hq₀d hq₀deg).symm
    · exact (cubic_factor_quad_eq 1 (by norm_num) (cQuad 0 0 (-1)) (cQuad_monic_natDegree _ _ _).1
        (cQuad_monic_natDegree _ _ _).2 cubic_fac_111 hqm hqi hqdvd hqd).trans
        (cubic_factor_quad_eq 1 (by norm_num) (cQuad 0 0 (-1)) (cQuad_monic_natDegree _ _ _).1
        (cQuad_monic_natDegree _ _ _).2 cubic_fac_111 hq₀m hq₀i hq₀d hq₀deg).symm
  have hc0 := cubic_unique_quad_discriminant_cases hq₀m hq₀i hq₀d hq₀deg
  have hpart :
      (IsCubicSquareNegThreeDisc (quadDiscriminant q₀) ∧
          (a, (b, c)) ∈ ({(3, (0, 0)), (0, (3, 0)), (0, (0, 3))} : Finset (ℕ × ℕ × ℕ))) ∨
      (IsCubicLinearQuadDisc (quadDiscriminant q₀) ∧
          (a, (b, c)) ∈ ({(2, (1, 0)), (2, (0, 1)), (1, (2, 0)), (1, (0, 2)),
            (0, (2, 1)), (0, (1, 2))} : Finset (ℕ × ℕ × ℕ))) ∨
      (IsCubicIrredSexticDisc (quadDiscriminant q₀) ∧ (a, (b, c)) = (1, (1, 1))) := by
    simp only [cubicTenFinset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h
    · refine Or.inl ⟨⟨1, 0, one_ne_zero, ?_⟩, by simp [h]⟩
      rw [hc0.1 h]; simp
    · refine Or.inl ⟨⟨1, -1, one_ne_zero, ?_⟩, by simp [h]⟩
      rw [hc0.2.1 h]; push_cast; ring
    · refine Or.inl ⟨⟨1, 1, one_ne_zero, ?_⟩, by simp [h]⟩
      rw [hc0.2.2.1 h]; push_cast; ring
    · refine Or.inr (Or.inl ⟨⟨1, -1, 1, one_ne_zero, by norm_num, ?_⟩, by simp [h]⟩)
      rw [hc0.2.2.2.1 h]; push_cast; ring
    · refine Or.inr (Or.inl ⟨⟨1, 1, 1, one_ne_zero, by norm_num, ?_⟩, by simp [h]⟩)
      rw [hc0.2.2.2.2.1 h]; push_cast; ring
    · refine Or.inr (Or.inl ⟨⟨1, 1, 0, one_ne_zero, by norm_num, ?_⟩, by simp [h]⟩)
      rw [hc0.2.2.2.2.2.1 h]; push_cast; ring
    · refine Or.inr (Or.inl ⟨⟨1, -1, 0, one_ne_zero, by norm_num, ?_⟩, by simp [h]⟩)
      rw [hc0.2.2.2.2.2.2.1 h]; push_cast; ring
    · refine Or.inr (Or.inl ⟨⟨2, 1 / 2, 1 / 2, by norm_num, by norm_num, ?_⟩, by simp [h]⟩)
      rw [hc0.2.2.2.2.2.2.2.1 h]; push_cast; ring
    · refine Or.inr (Or.inl ⟨⟨2, -1 / 2, 1 / 2, by norm_num, by norm_num, ?_⟩, by simp [h]⟩)
      rw [hc0.2.2.2.2.2.2.2.2.1 h]; push_cast; ring
    · refine Or.inr (Or.inr ⟨⟨1, 1, 0, one_ne_zero, one_ne_zero, ?_⟩,
        by rcases h with ⟨rfl, rfl, rfl⟩; rfl⟩)
      rw [hc0.2.2.2.2.2.2.2.2.2 h]; push_cast; ring
  rcases hpart with ⟨hcls, hmem⟩ | ⟨hcls, hmem⟩ | ⟨hcls, hmem⟩
  · refine ⟨⟨fun _ ↦ hmem, fun _ ↦ ⟨q₀, hq₀m, hq₀i, hq₀d, hq₀deg, hcls⟩⟩,
      ⟨fun ⟨q, hqm, hqi, hqdvd, hqd, h2⟩ ↦ False.elim (by
          rw [huniq q hqm hqi hqdvd hqd] at h2
          exact not_sameModSq_squareNegThree_linearQuad hcls h2 (sameModSq_refl _)),
        fun hm2 ↦ False.elim (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem hm2
          omega)⟩,
      ⟨fun ⟨q, hqm, hqi, hqdvd, hqd, h3⟩ ↦ False.elim (by
          rw [huniq q hqm hqi hqdvd hqd] at h3
          exact not_sameModSq_squareNegThree_irredSextic hcls h3 (sameModSq_refl _)),
        fun hm3 ↦ False.elim (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem hm3
          omega)⟩⟩
  · refine ⟨⟨fun ⟨q, hqm, hqi, hqdvd, hqd, h1⟩ ↦ False.elim (by
          rw [huniq q hqm hqi hqdvd hqd] at h1
          exact not_sameModSq_squareNegThree_linearQuad h1 hcls (sameModSq_refl _)),
        fun hm1 ↦ False.elim (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem hm1
          omega)⟩,
      ⟨fun _ ↦ hmem, fun _ ↦ ⟨q₀, hq₀m, hq₀i, hq₀d, hq₀deg, hcls⟩⟩,
      ⟨fun ⟨q, hqm, hqi, hqdvd, hqd, h3⟩ ↦ False.elim (by
          rw [huniq q hqm hqi hqdvd hqd] at h3
          exact not_sameModSq_linearQuad_irredSextic hcls h3 (sameModSq_refl _)),
        fun hm3 ↦ False.elim (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem hm3
          omega)⟩⟩
  · refine ⟨⟨fun ⟨q, hqm, hqi, hqdvd, hqd, h1⟩ ↦ False.elim (by
          rw [huniq q hqm hqi hqdvd hqd] at h1
          exact not_sameModSq_squareNegThree_irredSextic h1 hcls (sameModSq_refl _)),
        fun hm1 ↦ False.elim (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem hm1
          omega)⟩,
      ⟨fun ⟨q, hqm, hqi, hqdvd, hqd, h2⟩ ↦ False.elim (by
          rw [huniq q hqm hqi hqdvd hqd] at h2
          exact not_sameModSq_linearQuad_irredSextic h2 hcls (sameModSq_refl _)),
        fun hm2 ↦ False.elim (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem hm2
          omega)⟩,
      ⟨fun _ ↦ hmem, fun _ ↦ ⟨q₀, hq₀m, hq₀i, hq₀d, hq₀deg, hcls⟩⟩⟩

/-- Exact `(3, 6, 1)` class counts across the `10` surviving degree-`3` quadratic-field triples:
`3` triples in Class 1 (`-3 * (u + β) ^ 2`), `6` in Class 2 (`4 * v - 3 * v ^ 2`), and `1` in
Class 3 (`4 - 3 * u ^ 2`, uniquely `(1, 1, 1)`). -/
theorem cubic_discriminant_class_counts :
    let cubicSurvivors := admissibleExponents.filter
      (fun t ↦ t.1 + t.2.1 + t.2.2 = 3 ∧ GeneratesQuadraticField t.1 t.2.1 t.2.2)
    cubicSurvivors.card = 10 ∧
      (cubicSurvivors.filter
        (fun t ↦ HasQuadFactorWithDisc IsCubicSquareNegThreeDisc t.1 t.2.1 t.2.2)).card = 3 ∧
      (cubicSurvivors.filter
        (fun t ↦ HasQuadFactorWithDisc IsCubicLinearQuadDisc t.1 t.2.1 t.2.2)).card = 6 ∧
      (cubicSurvivors.filter
        (fun t ↦ HasQuadFactorWithDisc IsCubicIrredSexticDisc t.1 t.2.1 t.2.2)).card = 1 := by
  intro cubicSurvivors
  have hS_eq : cubicSurvivors = cubicTenFinset := filter_deg_three_eq_cubicTenFinset
  have h1_eq : cubicSurvivors.filter
      (fun t ↦ HasQuadFactorWithDisc IsCubicSquareNegThreeDisc t.1 t.2.1 t.2.2) =
      ({(3, (0, 0)), (0, (3, 0)), (0, (0, 3))} : Finset (ℕ × ℕ × ℕ)) := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, hS_eq]
    refine ⟨fun ⟨ht, hq⟩ ↦ (cubic_triple_class_membership ht).1.mp hq, fun hm ↦ ?_⟩
    have ht : (a, (b, c)) ∈ cubicTenFinset := by
      have hsub : ({(3, (0, 0)), (0, (3, 0)), (0, (0, 3))} : Finset (ℕ × ℕ × ℕ)) ⊆
          cubicTenFinset := by decide
      exact hsub hm
    exact ⟨ht, (cubic_triple_class_membership ht).1.mpr hm⟩
  have h2_eq : cubicSurvivors.filter
      (fun t ↦ HasQuadFactorWithDisc IsCubicLinearQuadDisc t.1 t.2.1 t.2.2) =
      ({(2, (1, 0)), (2, (0, 1)), (1, (2, 0)), (1, (0, 2)),
        (0, (2, 1)), (0, (1, 2))} : Finset (ℕ × ℕ × ℕ)) := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, hS_eq]
    refine ⟨fun ⟨ht, hq⟩ ↦ (cubic_triple_class_membership ht).2.1.mp hq, fun hm ↦ ?_⟩
    have ht : (a, (b, c)) ∈ cubicTenFinset := by
      have hsub : ({(2, (1, 0)), (2, (0, 1)), (1, (2, 0)), (1, (0, 2)),
          (0, (2, 1)), (0, (1, 2))} : Finset (ℕ × ℕ × ℕ)) ⊆ cubicTenFinset := by decide
      exact hsub hm
    exact ⟨ht, (cubic_triple_class_membership ht).2.1.mpr hm⟩
  have h3_eq : cubicSurvivors.filter
      (fun t ↦ HasQuadFactorWithDisc IsCubicIrredSexticDisc t.1 t.2.1 t.2.2) =
      {(1, (1, 1))} := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_singleton, hS_eq]
    refine ⟨fun ⟨ht, hq⟩ ↦ (cubic_triple_class_membership ht).2.2.mp hq, fun hm ↦ ?_⟩
    have ht : (a, (b, c)) ∈ cubicTenFinset := by rw [hm]; decide
    exact ⟨ht, (cubic_triple_class_membership ht).2.2.mpr hm⟩
  refine ⟨by rw [hS_eq]; decide, by rw [h1_eq]; decide, by rw [h2_eq]; decide,
    by rw [h3_eq]; decide⟩

end Papers.arxiv_2608_23792
