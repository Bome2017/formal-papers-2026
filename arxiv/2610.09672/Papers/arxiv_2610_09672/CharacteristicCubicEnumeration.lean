module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masaaki Homma and Seon Jeong Kim, "Rational points and inflexions on Hermitian-relative curves",
arXiv:2610.09672 (v1), https://arxiv.org/abs/2610.09672. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_09672.CharacteristicCubicRoots

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ComputeDegree

/-!
# Classification and Complete Enumeration of Characteristic Cubics `f_c`

Five-way splitting and irreducibility classification of the characteristic cubic polynomials
`f_c(X) = X^3 - c^{√q} X^2 + c^{√q} X - c^{√q - 1}` (`c ∈ Fˣ`) over a finite field `F` of square
cardinality `q`, together with exact polynomial and parameter counts across all residue classes of
`√q` modulo `3`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.09672».charCubic_injective`,
  `Papers.«arxiv-2610.09672».ncard_image_charCubic_eq`,
  `Papers.«arxiv-2610.09672».IsCharCubicCaseI`, `Papers.«arxiv-2610.09672».IsCharCubicCaseII`,
  `Papers.«arxiv-2610.09672».IsCharCubicCaseIII`, `Papers.«arxiv-2610.09672».IsCharCubicCaseIV`,
  `Papers.«arxiv-2610.09672».IsCharCubicCaseV`
* `Papers.«arxiv-2610.09672».charCubic_five_cases`,
  `Papers.«arxiv-2610.09672».splits_or_irreducible_charCubic`,
  `Papers.«arxiv-2610.09672».not_irreducible_of_dvd_charCubic_of_natDegree_eq_two`,
  `Papers.«arxiv-2610.09672».exists_unitNorm_isRoot_charCubic_of_not_irreducible`
* `Papers.«arxiv-2610.09672».ncard_isCharCubicCaseIV`,
  `Papers.«arxiv-2610.09672».charCubic_enum_mod_three_eq_zero`,
  `Papers.«arxiv-2610.09672».charCubic_enum_mod_three_eq_one`,
  `Papers.«arxiv-2610.09672».charCubic_enum_mod_three_eq_two`,
  `Papers.«arxiv-2610.09672».ncard_isCharCubicCaseIII`,
  `Papers.«arxiv-2610.09672».ncard_isCharCubicCaseI`,
  `Papers.«arxiv-2610.09672».ncard_charCubic_cases_summary`

## Source correspondence

* `Hom-Kim-arXiv.tex` (`arXiv:2610.09672v1`, lines 668--704 and
  1133--1319): Theorem `\label{5polys}` and Remark (`charCubic_five_cases`), Lemmas
  `\label{polysq03}`, `\label{polysq13}`, `\label{polysq23}`, `\label{conj3roots}`,
  `\label{irrpoly}`, and Table 2 `\label{Cctable}` (`ncard_charCubic_cases_summary`).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2610_09672

/-! ### 1. Injectivity, Root Multisets, and Five-Way Classification of `charCubic` -/

section Classification

private lemma multiset_roots_prod_three {K : Type*} [Field K] (a b d : K) :
    ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C d)).roots = {a, b, d} := by
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero a)
      (Polynomial.X_sub_C_ne_zero b)) (Polynomial.X_sub_C_ne_zero d)),
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a)
      (Polynomial.X_sub_C_ne_zero b)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp [Multiset.insert_eq_cons]

private lemma multiset_pair_eq_iff {α : Type*} {x y u v : α} :
    (x ::ₘ {y} : Multiset α) = u ::ₘ {v} ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hx : x ∈ (u ::ₘ {v} : Multiset α) := by rw [← h]; exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_cons.mp hx with rfl | hxv
    · exact Or.inl ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)⟩
    · rcases Multiset.mem_singleton.mp hxv with rfl
      have hsw : (u ::ₘ {x} : Multiset α) = x ::ₘ {u} := by
        simp only [← Multiset.singleton_add]; abel
      exact Or.inr ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp (h.trans hsw))⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp only [← Multiset.singleton_add]; abel

variable {F : Type*} [Field F] [Fintype F]

/-- Quadratic coefficient of `charCubic hq c`. -/
@[simp]
theorem coeff_charCubic_two (hq : IsSquare (Fintype.card F)) (c : F) :
    (charCubic hq c).coeff 2 = -c ^ sqrtCard F := by
  rw [charCubic_eq]; simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num

/-- Linear coefficient of `charCubic hq c`. -/
@[simp]
theorem coeff_charCubic_one (hq : IsSquare (Fintype.card F)) (c : F) :
    (charCubic hq c).coeff 1 = c ^ sqrtCard F := by
  rw [charCubic_eq]; simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num

/-- Constant coefficient of `charCubic hq c`. -/
@[simp]
theorem coeff_charCubic_zero (hq : IsSquare (Fintype.card F)) (c : F) :
    (charCubic hq c).coeff 0 = -c ^ (sqrtCard F - 1) := by
  rw [charCubic_eq]; simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num

/-- The map `c ↦ charCubic hq c` is injective on `F`. -/
theorem charCubic_injective (hq : IsSquare (Fintype.card F)) :
    Function.Injective (charCubic hq) := fun c₁ c₂ h ↦ by
  have h1 := congrArg (fun p : F[X] ↦ p.coeff 1) h
  simp only [coeff_charCubic_one, ← halfFrobenius_apply hq] at h1
  exact (halfFrobenius hq).injective h1

/-- Injectivity of `charCubic hq` identifies polynomial counts with parameter counts on any set. -/
theorem ncard_image_charCubic_eq (hq : IsSquare (Fintype.card F)) (S : Set F) :
    (charCubic hq '' S).ncard = S.ncard :=
  Set.ncard_image_of_injective S (charCubic_injective hq)

/-- Root multiset of `charCubic hq c` when `IsCharCubicRootTriple hq c α β γ` holds. -/
theorem roots_charCubic_of_isCharCubicRootTriple (hq : IsSquare (Fintype.card F)) {c α β γ : F}
    (h : IsCharCubicRootTriple hq c α β γ) :
    (charCubic hq c).roots = {α, β, γ} := by
  rw [isCharCubicRootTriple_def] at h; rw [h, multiset_roots_prod_three]

/-- Recovering the parameter `c` from the root sum `(α + β + γ) ^ √q`. -/
theorem eq_pow_sqrtCard_of_isCharCubicRootTriple (hq : IsSquare (Fintype.card F)) {c α β γ : F}
    (h : IsCharCubicRootTriple hq c α β γ) :
    c = (α + β + γ) ^ sqrtCard F := by
  rw [((isCharCubicRootTriple_iff_vieta hq).mp h).1, pow_sqrtCard_pow_sqrtCard hq]

/-- `sqrtCard F` is divisible by `3` if and only if `F` has characteristic `3`. -/
theorem sqrtCard_mod_three_eq_zero_iff (hq : IsSquare (Fintype.card F)) :
    sqrtCard F % 3 = 0 ↔ ringChar F = 3 := by
  obtain ⟨m, hm, hprime, hsqrt, _⟩ := exists_prime_pow_sqrtCard hq
  exact ⟨fun h0 ↦ (Nat.Prime.dvd_iff_eq hprime (by decide : 3 ≠ 1)).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_three (hsqrt ▸ Nat.dvd_of_mod_eq_zero h0)),
    fun hp3 ↦ by rw [hsqrt, hp3, Nat.pow_mod, Nat.mod_self, zero_pow hm.ne', Nat.zero_mod]⟩

/-- Case I of the characteristic cubic classification: `c ≠ 0` and `charCubic hq c` is irreducible
over `F`. -/
def IsCharCubicCaseI (hq : IsSquare (Fintype.card F)) (c : F) : Prop :=
  c ≠ 0 ∧ Irreducible (charCubic hq c)

theorem isCharCubicCaseI_def (hq : IsSquare (Fintype.card F)) :
    IsCharCubicCaseI hq = fun c ↦ c ≠ 0 ∧ Irreducible (charCubic hq c) := by rfl

@[simp, grind =]
theorem isCharCubicCaseI_iff (hq : IsSquare (Fintype.card F)) {c : F} :
    IsCharCubicCaseI hq c ↔ c ≠ 0 ∧ Irreducible (charCubic hq c) := by rfl

/-- Case II of the characteristic cubic classification: `c ≠ 0` and `charCubic hq c` has a triple
root in `F`. -/
def IsCharCubicCaseII (hq : IsSquare (Fintype.card F)) (c : F) : Prop :=
  c ≠ 0 ∧ ∃ α : F, charCubic hq c = (Polynomial.X - Polynomial.C α) ^ 3

theorem isCharCubicCaseII_def (hq : IsSquare (Fintype.card F)) :
    IsCharCubicCaseII hq =
      fun c ↦ c ≠ 0 ∧ ∃ α : F, charCubic hq c = (Polynomial.X - Polynomial.C α) ^ 3 := by rfl

@[simp, grind =]
theorem isCharCubicCaseII_iff (hq : IsSquare (Fintype.card F)) {c : F} :
    IsCharCubicCaseII hq c ↔
      c ≠ 0 ∧ ∃ α : F, charCubic hq c = (Polynomial.X - Polynomial.C α) ^ 3 := by rfl

/-- Case III of the characteristic cubic classification: `c ≠ 0` and `charCubic hq c` has three
distinct roots in `F`, with one in `μ_{√q + 1}` and the other two non-unit-norm roots satisfying
`β ^ √q * γ = 1`. -/
def IsCharCubicCaseIII (hq : IsSquare (Fintype.card F)) (c : F) : Prop :=
  c ≠ 0 ∧ ∃ α β γ : F, α ≠ β ∧ β ≠ γ ∧ α ≠ γ ∧ α ^ (sqrtCard F + 1) = 1 ∧
    β ^ (sqrtCard F + 1) ≠ 1 ∧ γ ^ (sqrtCard F + 1) ≠ 1 ∧ β ^ sqrtCard F * γ = 1 ∧
    IsCharCubicRootTriple hq c α β γ

theorem isCharCubicCaseIII_def (hq : IsSquare (Fintype.card F)) :
    IsCharCubicCaseIII hq = fun c ↦ c ≠ 0 ∧ ∃ α β γ : F, α ≠ β ∧ β ≠ γ ∧ α ≠ γ ∧
      α ^ (sqrtCard F + 1) = 1 ∧ β ^ (sqrtCard F + 1) ≠ 1 ∧ γ ^ (sqrtCard F + 1) ≠ 1 ∧
      β ^ sqrtCard F * γ = 1 ∧ IsCharCubicRootTriple hq c α β γ := by rfl

@[simp, grind =]
theorem isCharCubicCaseIII_iff (hq : IsSquare (Fintype.card F)) {c : F} :
    IsCharCubicCaseIII hq c ↔ c ≠ 0 ∧ ∃ α β γ : F, α ≠ β ∧ β ≠ γ ∧ α ≠ γ ∧
      α ^ (sqrtCard F + 1) = 1 ∧ β ^ (sqrtCard F + 1) ≠ 1 ∧ γ ^ (sqrtCard F + 1) ≠ 1 ∧
      β ^ sqrtCard F * γ = 1 ∧ IsCharCubicRootTriple hq c α β γ := by rfl

/-- Case IV of the characteristic cubic classification: `c ≠ 0` and `charCubic hq c` has a double
root and a distinct simple root, both in `μ_{√q + 1}`. -/
def IsCharCubicCaseIV (hq : IsSquare (Fintype.card F)) (c : F) : Prop :=
  c ≠ 0 ∧ ∃ α β : F, α ≠ β ∧ α ^ (sqrtCard F + 1) = 1 ∧ β ^ (sqrtCard F + 1) = 1 ∧
    IsCharCubicRootTriple hq c α α β

theorem isCharCubicCaseIV_def (hq : IsSquare (Fintype.card F)) :
    IsCharCubicCaseIV hq = fun c ↦ c ≠ 0 ∧ ∃ α β : F, α ≠ β ∧ α ^ (sqrtCard F + 1) = 1 ∧
      β ^ (sqrtCard F + 1) = 1 ∧ IsCharCubicRootTriple hq c α α β := by rfl

@[simp, grind =]
theorem isCharCubicCaseIV_iff (hq : IsSquare (Fintype.card F)) {c : F} :
    IsCharCubicCaseIV hq c ↔ c ≠ 0 ∧ ∃ α β : F, α ≠ β ∧ α ^ (sqrtCard F + 1) = 1 ∧
      β ^ (sqrtCard F + 1) = 1 ∧ IsCharCubicRootTriple hq c α α β := by rfl

/-- Case V of the characteristic cubic classification: `c ≠ 0` and `charCubic hq c` has three
distinct simple roots, all in `μ_{√q + 1}`. -/
def IsCharCubicCaseV (hq : IsSquare (Fintype.card F)) (c : F) : Prop :=
  c ≠ 0 ∧ ∃ α β γ : F, α ≠ β ∧ β ≠ γ ∧ α ≠ γ ∧ α ^ (sqrtCard F + 1) = 1 ∧
    β ^ (sqrtCard F + 1) = 1 ∧ γ ^ (sqrtCard F + 1) = 1 ∧ IsCharCubicRootTriple hq c α β γ

theorem isCharCubicCaseV_def (hq : IsSquare (Fintype.card F)) :
    IsCharCubicCaseV hq = fun c ↦ c ≠ 0 ∧ ∃ α β γ : F, α ≠ β ∧ β ≠ γ ∧ α ≠ γ ∧
      α ^ (sqrtCard F + 1) = 1 ∧ β ^ (sqrtCard F + 1) = 1 ∧ γ ^ (sqrtCard F + 1) = 1 ∧
      IsCharCubicRootTriple hq c α β γ := by rfl

@[simp, grind =]
theorem isCharCubicCaseV_iff (hq : IsSquare (Fintype.card F)) {c : F} :
    IsCharCubicCaseV hq c ↔ c ≠ 0 ∧ ∃ α β γ : F, α ≠ β ∧ β ≠ γ ∧ α ≠ γ ∧
      α ^ (sqrtCard F + 1) = 1 ∧ β ^ (sqrtCard F + 1) = 1 ∧ γ ^ (sqrtCard F + 1) = 1 ∧
      IsCharCubicRootTriple hq c α β γ := by rfl

private lemma three_ne_zero_of_char_ne_three (hq : IsSquare (Fintype.card F))
    (hp : ringChar F ≠ 3) : (3 : F) ≠ 0 := fun h3 ↦ by
  obtain ⟨_, _, hprime, _, _⟩ := exists_prime_pow_sqrtCard hq
  exact hp ((Nat.Prime.dvd_iff_eq Nat.prime_three hprime.ne_one).mp (ringChar.dvd h3)).symm

/-- `IsCharCubicCaseII hq c` holds if and only if `ringChar F ≠ 3` and `c = 3` (with triple root
`1`). -/
theorem isCharCubicCaseII_iff_eq_three (hq : IsSquare (Fintype.card F)) {c : F} :
    IsCharCubicCaseII hq c ↔ ringChar F ≠ 3 ∧ c = 3 := by
  rw [isCharCubicCaseII_iff]
  refine ⟨fun ⟨hc, α, hα⟩ ↦ ?_, fun ⟨hp, hc3⟩ ↦ ?_⟩
  · obtain ⟨hp, _, hc3⟩ := (exists_triple_root_charCubic_iff hq hc).mp hα.symm
    exact ⟨hp, hc3⟩
  · subst hc3
    have hc : (3 : F) ≠ 0 := three_ne_zero_of_char_ne_three hq hp
    exact ⟨hc, 1, ((exists_triple_root_charCubic_iff hq hc).mpr ⟨hp, rfl, rfl⟩).symm⟩

private lemma not_irreducible_of_isCharCubicRootTriple (hq : IsSquare (Fintype.card F))
    {c α β γ : F} (htr : IsCharCubicRootTriple hq c α β γ) :
    ¬ Irreducible (charCubic hq c) := by
  intro hirr; rw [isCharCubicRootTriple_def] at htr
  rcases hirr.isUnit_or_isUnit htr with hu1 | hu2
  · have hd := Polynomial.natDegree_eq_zero_of_isUnit hu1
    rw [(Polynomial.monic_X_sub_C α).natDegree_mul (Polynomial.monic_X_sub_C β),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C] at hd; omega
  · have hd := Polynomial.natDegree_eq_zero_of_isUnit hu2
    rw [Polynomial.natDegree_X_sub_C] at hd; omega

private lemma isCharCubicRootTriple_of_cube_eq (hq : IsSquare (Fintype.card F)) {c α : F}
    (h : charCubic hq c = (Polynomial.X - Polynomial.C α) ^ 3) :
    IsCharCubicRootTriple hq c α α α := by
  rw [isCharCubicRootTriple_def, h]; ring

omit [Fintype F] in
private lemma irreducible_cubic_of_no_roots {p : F[X]} (hd : p.natDegree = 3)
    (hnoroot : ∀ a : F, ¬ p.IsRoot a) : Irreducible p := by
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro f g hfg; by_contra! hnot; obtain ⟨hf_nu, hg_nu⟩ := hnot
  have hp0 : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hp0)
  have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hp0)
  have hpos : ∀ {q : F[X]}, q ≠ 0 → ¬ IsUnit q → 0 < q.natDegree := fun {q} hq0 hqu ↦
    Nat.pos_of_ne_zero fun h0 ↦ by
      have hqc := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : q.coeff 0 ≠ 0 := fun hc ↦ hq0 (by rw [hqc, hc, map_zero])
      exact hqu (hqc ▸ Polynomial.isUnit_C.mpr hc0.isUnit)
  have hfd := hpos hf0 hf_nu; have hgd := hpos hg0 hg_nu
  have hsum : f.natDegree + g.natDegree = 3 := by rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hd]
  rcases (by omega : f.natDegree = 1 ∨ g.natDegree = 1) with hf1 | hg1
  · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_degree_eq_one
      ((Polynomial.degree_eq_natDegree hf0).trans (by rw [hf1]; rfl))
    exact hnoroot a (by rw [Polynomial.IsRoot.def, hfg, Polynomial.eval_mul, ha, zero_mul])
  · obtain ⟨a, ha⟩ := Polynomial.exists_root_of_degree_eq_one
      ((Polynomial.degree_eq_natDegree hg0).trans (by rw [hg1]; rfl))
    exact hnoroot a (by rw [Polynomial.IsRoot.def, hfg, Polynomial.eval_mul, ha, mul_zero])

private lemma mem_range_algebraMap_iff_pow_card_eq {K : Type*} [Field K] [Algebra F K] (x : K) :
    x ∈ Set.range (algebraMap F K) ↔ x ^ Fintype.card F = x := by
  classical
  refine ⟨by rintro ⟨a, rfl⟩; rw [← map_pow, FiniteField.pow_card], fun hx ↦ ?_⟩
  by_contra hx_not
  let Q : K[X] := Polynomial.X ^ Fintype.card F - Polynomial.X
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  have hQ0 : Q ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hcard
  let U : Finset K := Finset.univ.map ⟨algebraMap F K, (algebraMap F K).injective⟩
  have hxU : x ∉ U := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨a, -, ha⟩; exact hx_not ⟨a, ha⟩
  have hle : (insert x U).card ≤ Q.natDegree := by
    refine Polynomial.card_le_degree_of_subset_roots (Z := insert x U) fun y hy ↦ ?_
    rw [Polynomial.mem_roots hQ0, Polynomial.IsRoot.def]
    rcases Finset.mem_insert.mp hy with rfl | hyU
    · simp [Q, hx]
    · rcases Finset.mem_map.mp hyU with ⟨a, -, rfl⟩
      simp [Q, ← map_pow, FiniteField.pow_card]
  rw [Finset.card_insert_of_notMem hxU, Polynomial.natDegree_X_pow_sub_X hcard] at hle
  simp [U] at hle

private lemma mem_range_algebraMap_of_pow_sqrtCard_add_one_eq_one
    (hq : IsSquare (Fintype.card F)) {K : Type*} [Field K] [Algebra F K] {x : K}
    (hx : x ^ (sqrtCard F + 1) = 1) : x ∈ Set.range (algebraMap F K) := by
  rw [mem_range_algebraMap_iff_pow_card_eq]
  have h1 : 1 ≤ Fintype.card F := le_trans (by decide : 1 ≤ 4) (four_le_card hq)
  conv_lhs => rw [← Nat.sub_add_cancel h1]
  rw [pow_succ, card_sub_one_eq hq, Nat.mul_comm (sqrtCard F - 1), pow_mul, hx, one_pow, one_mul]

private lemma exists_algClosure_roots_charCubic (hq : IsSquare (Fintype.card F)) {c : F}
    (hc : c ≠ 0) :
    let K := AlgebraicClosure F
    ∃ r₁ r₂ r₃ : K, (charCubic hq c).map (algebraMap F K) =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
          (Polynomial.X - Polynomial.C r₃) ∧ r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ r₃ ≠ 0 ∧
      ({r₁ ^ sqrtCard F, r₂ ^ sqrtCard F, r₃ ^ sqrtCard F} : Multiset K) =
        {r₁⁻¹, r₂⁻¹, r₃⁻¹} := by
  let K := AlgebraicClosure F; let ι := algebraMap F K; let P : K[X] := (charCubic hq c).map ι
  have hmon : P.Monic := (monic_charCubic hq c).map ι
  have hsp : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = 3 := by
    rw [Polynomial.splits_iff_card_roots.mp hsp, (monic_charCubic hq c).natDegree_map ι,
      natDegree_charCubic hq c]
  obtain ⟨r₁, hr₁_mem⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < P.roots.card)
  obtain ⟨m₁, hm₁⟩ := Multiset.exists_cons_of_mem hr₁_mem
  have hc₁ : m₁.card = 2 := by rw [hm₁, Multiset.card_cons] at hcard; omega
  obtain ⟨r₂, hr₂_mem⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < m₁.card)
  obtain ⟨m₂, hm₂⟩ := Multiset.exists_cons_of_mem hr₂_mem
  have hc₂ : m₂.card = 1 := by rw [hm₂, Multiset.card_cons] at hc₁; omega
  obtain ⟨r₃, hm₃⟩ := Multiset.card_eq_one.mp hc₂
  have hprod : P = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃) := by
    have heq := hsp.eq_prod_roots_of_monic hmon
    rw [hm₁, hm₂, hm₃] at heq; simpa [mul_assoc] using heq
  have hexp3 : ∀ a b d : K, (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C d) = Polynomial.X ^ 3 - Polynomial.C (a + b + d) *
      Polynomial.X ^ 2 + Polynomial.C (a * b + b * d + a * d) * Polynomial.X -
      Polynomial.C (a * b * d) := fun a b d ↦ by simp only [map_add, map_mul]; ring
  have hexpP : P = Polynomial.X ^ 3 - Polynomial.C (ι (c ^ sqrtCard F)) * Polynomial.X ^ 2 +
      Polynomial.C (ι (c ^ sqrtCard F)) * Polynomial.X -
      Polynomial.C (ι (c ^ (sqrtCard F - 1))) := by
    simp only [P, charCubic_eq, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have hcoeff := hexpP.symm.trans (hprod.trans (hexp3 r₁ r₂ r₃))
  have hk2 := congrArg (fun p : K[X] ↦ p.coeff 2) hcoeff
  have hk1 := congrArg (fun p : K[X] ↦ p.coeff 1) hcoeff
  have hk0 := congrArg (fun p : K[X] ↦ p.coeff 0) hcoeff
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hk2 hk1 hk0
  norm_num at hk2 hk1 hk0
  have hv1 : r₁ + r₂ + r₃ = ι (c ^ sqrtCard F) := by rw [map_pow]; linear_combination hk2
  have hv2 : r₁ * r₂ + r₂ * r₃ + r₁ * r₃ = ι (c ^ sqrtCard F) := by
    rw [map_pow]; linear_combination -hk1
  have hv3 : r₁ * r₂ * r₃ = ι (c ^ (sqrtCard F - 1)) := by rw [map_pow]; linear_combination -hk0
  have hprod_ne : r₁ * r₂ * r₃ ≠ 0 :=
    hv3 ▸ (map_ne_zero_iff ι ι.injective).mpr (pow_ne_zero _ hc)
  have hr10 : r₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
  have hr20 : r₂ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
  have hr30 : r₃ ≠ 0 := right_ne_zero_of_mul hprod_ne
  obtain ⟨_, _, hprime, hsqrt, _⟩ := exists_prime_pow_sqrtCard hq
  have _ : CharP K (ringChar F) := ⟨fun n ↦ by
    rw [← map_natCast ι, map_eq_zero_iff ι ι.injective, CharP.cast_eq_zero_iff F (ringChar F)]⟩
  have _ : ExpChar K (ringChar F) := ExpChar.prime hprime
  have hadd_pow : ∀ x y : K, (x + y) ^ sqrtCard F = x ^ sqrtCard F + y ^ sqrtCard F :=
    fun x y ↦ by rw [hsqrt, add_pow_expChar_pow]
  have h1le : 1 ≤ sqrtCard F := le_trans (by decide : 1 ≤ 2) (two_le_sqrtCard hq)
  have hpow_c : c ^ sqrtCard F = c ^ (sqrtCard F - 1) * c := by
    rw [← pow_succ, Nat.sub_add_cancel h1le]
  have hc_div : c ^ sqrtCard F / c ^ (sqrtCard F - 1) = c := by
    rw [hpow_c, mul_div_cancel_left₀ _ (pow_ne_zero _ hc)]
  have hc_inv_pow : (c ^ (sqrtCard F - 1)) ^ sqrtCard F = (c ^ (sqrtCard F - 1))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by
      rw [← pow_succ', ← pow_mul, ← card_sub_one_eq hq]
      exact FiniteField.pow_card_sub_one_eq_one c hc)
  have hs1_eq : r₁ ^ sqrtCard F + r₂ ^ sqrtCard F + r₃ ^ sqrtCard F = r₁⁻¹ + r₂⁻¹ + r₃⁻¹ := by
    calc r₁ ^ sqrtCard F + r₂ ^ sqrtCard F + r₃ ^ sqrtCard F
        = ι c := by rw [← hadd_pow, ← hadd_pow, hv1, ← map_pow, pow_sqrtCard_pow_sqrtCard hq]
      _ = (r₁ * r₂ + r₂ * r₃ + r₁ * r₃) / (r₁ * r₂ * r₃) := by rw [hv2, hv3, ← map_div₀, hc_div]
      _ = r₁⁻¹ + r₂⁻¹ + r₃⁻¹ := by field_simp; ring
  have hs2_eq : r₁ ^ sqrtCard F * r₂ ^ sqrtCard F + r₂ ^ sqrtCard F * r₃ ^ sqrtCard F +
      r₁ ^ sqrtCard F * r₃ ^ sqrtCard F = r₁⁻¹ * r₂⁻¹ + r₂⁻¹ * r₃⁻¹ + r₁⁻¹ * r₃⁻¹ := by
    calc r₁ ^ sqrtCard F * r₂ ^ sqrtCard F + r₂ ^ sqrtCard F * r₃ ^ sqrtCard F +
          r₁ ^ sqrtCard F * r₃ ^ sqrtCard F
        = ι c := by rw [← mul_pow, ← mul_pow, ← mul_pow, ← hadd_pow, ← hadd_pow, hv2, ← map_pow,
            pow_sqrtCard_pow_sqrtCard hq]
      _ = (r₁ + r₂ + r₃) / (r₁ * r₂ * r₃) := by rw [hv1, hv3, ← map_div₀, hc_div]
      _ = r₁⁻¹ * r₂⁻¹ + r₂⁻¹ * r₃⁻¹ + r₁⁻¹ * r₃⁻¹ := by field_simp; ring
  have hs3_eq : r₁ ^ sqrtCard F * r₂ ^ sqrtCard F * r₃ ^ sqrtCard F = r₁⁻¹ * r₂⁻¹ * r₃⁻¹ := by
    rw [← mul_pow, ← mul_pow, hv3, ← map_pow, hc_inv_pow, map_inv₀, ← hv3, mul_inv, mul_inv]
  have hmset := congrArg Polynomial.roots (by rw [hexp3, hexp3, hs1_eq, hs2_eq, hs3_eq] :
    (Polynomial.X - Polynomial.C (r₁ ^ sqrtCard F)) *
      (Polynomial.X - Polynomial.C (r₂ ^ sqrtCard F)) *
      (Polynomial.X - Polynomial.C (r₃ ^ sqrtCard F)) =
    (Polynomial.X - Polynomial.C r₁⁻¹) * (Polynomial.X - Polynomial.C r₂⁻¹) *
      (Polynomial.X - Polynomial.C r₃⁻¹))
  rw [multiset_roots_prod_three, multiset_roots_prod_three] at hmset
  exact ⟨r₁, r₂, r₃, hprod, hr10, hr20, hr30, hmset⟩

private lemma lift_rootTriple_from_algClosure (hq : IsSquare (Fintype.card F)) {c : F}
    {r₁ r₂ r₃ : AlgebraicClosure F}
    (hprod : (charCubic hq c).map (algebraMap F (AlgebraicClosure F)) =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃))
    {α β γ : F} (hα : algebraMap F (AlgebraicClosure F) α = r₁)
    (hβ : algebraMap F (AlgebraicClosure F) β = r₂)
    (hγ : algebraMap F (AlgebraicClosure F) γ = r₃) :
    IsCharCubicRootTriple hq c α β γ := by
  rw [isCharCubicRootTriple_def]
  apply Polynomial.map_injective (algebraMap F (AlgebraicClosure F))
    (algebraMap F (AlgebraicClosure F)).injective
  simpa [hα, hβ, hγ] using hprod

private lemma distinct_subcase_one_fixed (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0)
    {r₁ r₂ r₃ : AlgebraicClosure F}
    (hprod : (charCubic hq c).map (algebraMap F (AlgebraicClosure F)) =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃))
    (hr10 : r₁ ≠ 0) (_hr20 : r₂ ≠ 0) (hr30 : r₃ ≠ 0)
    (hne12 : r₁ ≠ r₂) (hne23 : r₂ ≠ r₃) (hne13 : r₁ ≠ r₃)
    (hmset : ({r₁ ^ sqrtCard F, r₂ ^ sqrtCard F, r₃ ^ sqrtCard F} :
      Multiset (AlgebraicClosure F)) = {r₁⁻¹, r₂⁻¹, r₃⁻¹})
    (hfix1 : r₁ ^ sqrtCard F = r₁⁻¹)
    (hnotall : ¬ (r₂ ^ sqrtCard F = r₂⁻¹ ∧ r₃ ^ sqrtCard F = r₃⁻¹)) :
    IsCharCubicCaseIII hq c := by
  simp only [Multiset.insert_eq_cons] at hmset; rw [hfix1] at hmset
  obtain ⟨hr2_eq, hr3_eq⟩ : r₂ ^ sqrtCard F = r₃⁻¹ ∧ r₃ ^ sqrtCard F = r₂⁻¹ := by
    rcases multiset_pair_eq_iff.mp ((Multiset.cons_inj_right _).mp hmset) with hsame | hswap
    exacts [absurd hsame hnotall, hswap]
  have hr1_pow1 : r₁ ^ (sqrtCard F + 1) = 1 := by rw [pow_succ, hfix1, inv_mul_cancel₀ hr10]
  have hr2_card : r₂ ^ Fintype.card F = r₂ := by
    rw [← sqrtCard_mul_sqrtCard hq, pow_mul, hr2_eq, inv_pow, hr3_eq, inv_inv]
  have hr3_card : r₃ ^ Fintype.card F = r₃ := by
    rw [← sqrtCard_mul_sqrtCard hq, pow_mul, hr3_eq, inv_pow, hr2_eq, inv_inv]
  obtain ⟨α, hα⟩ := mem_range_algebraMap_of_pow_sqrtCard_add_one_eq_one hq hr1_pow1
  obtain ⟨β, hβ⟩ := (mem_range_algebraMap_iff_pow_card_eq r₂).mpr hr2_card
  obtain ⟨γ, hγ⟩ := (mem_range_algebraMap_iff_pow_card_eq r₃).mpr hr3_card
  let ι := algebraMap F (AlgebraicClosure F)
  have hα_u : α ^ (sqrtCard F + 1) = 1 := ι.injective (by rw [map_pow, map_one, hα, hr1_pow1])
  have hβγ_conj : β ^ sqrtCard F * γ = 1 :=
    ι.injective (by rw [map_mul, map_pow, map_one, hβ, hγ, hr2_eq, inv_mul_cancel₀ hr30])
  have hne_βγ : β ≠ γ := fun h ↦ hne23 (by rw [← hβ, ← hγ, h])
  have hβ_nu : β ^ (sqrtCard F + 1) ≠ 1 := fun h ↦ hne_βγ <|
    mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hβγ_conj) (by rw [← pow_succ, h, hβγ_conj])
  have hγ_nu : γ ^ (sqrtCard F + 1) ≠ 1 := fun h ↦ hne_βγ <|
    (mul_left_cancel₀ (right_ne_zero_of_mul_eq_one
      ((pow_sqrtCard_mul_eq_one_iff_mul_pow_eq_one hq).mp hβγ_conj))
      (by rw [← pow_succ, h, mul_comm,
        (pow_sqrtCard_mul_eq_one_iff_mul_pow_eq_one hq).mp hβγ_conj])).symm
  exact ⟨hc, α, β, γ, fun h ↦ hne12 (by rw [← hα, ← hβ, h]), hne_βγ,
    fun h ↦ hne13 (by rw [← hα, ← hγ, h]), hα_u, hβ_nu, hγ_nu, hβγ_conj,
    lift_rootTriple_from_algClosure hq hprod hα hβ hγ⟩

/-- Pairwise mutual exclusion among the five characteristic cubic predicates `IsCharCubicCaseI`
through `IsCharCubicCaseV`. -/
theorem charCubic_cases_pairwise_disjoint (hq : IsSquare (Fintype.card F)) {c : F} :
    ¬ (IsCharCubicCaseI hq c ∧ IsCharCubicCaseII hq c) ∧
    ¬ (IsCharCubicCaseI hq c ∧ IsCharCubicCaseIII hq c) ∧
    ¬ (IsCharCubicCaseI hq c ∧ IsCharCubicCaseIV hq c) ∧
    ¬ (IsCharCubicCaseI hq c ∧ IsCharCubicCaseV hq c) ∧
    ¬ (IsCharCubicCaseII hq c ∧ IsCharCubicCaseIII hq c) ∧
    ¬ (IsCharCubicCaseII hq c ∧ IsCharCubicCaseIV hq c) ∧
    ¬ (IsCharCubicCaseII hq c ∧ IsCharCubicCaseV hq c) ∧
    ¬ (IsCharCubicCaseIII hq c ∧ IsCharCubicCaseIV hq c) ∧
    ¬ (IsCharCubicCaseIII hq c ∧ IsCharCubicCaseV hq c) ∧
    ¬ (IsCharCubicCaseIV hq c ∧ IsCharCubicCaseV hq c) := by
  have hnoII : ∀ {x y z : F}, (x ≠ y ∨ x ≠ z) → IsCharCubicRootTriple hq c x y z →
      ¬ IsCharCubicCaseII hq c := fun {x y z} hne htr ⟨_, α, hα⟩ ↦ by
    have hm := (roots_charCubic_of_isCharCubicRootTriple hq
      (isCharCubicRootTriple_of_cube_eq hq hα)).symm.trans
        (roots_charCubic_of_isCharCubicRootTriple hq htr)
    have hx : x ∈ ({α, α, α} : Multiset F) := by rw [hm]; simp
    have hy : y ∈ ({α, α, α} : Multiset F) := by rw [hm]; simp
    have hz : z ∈ ({α, α, α} : Multiset F) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self]
      at hx hy hz
    exact hne.elim (fun h ↦ h (hx.trans hy.symm)) (fun h ↦ h (hx.trans hz.symm))
  have hnoIV : ∀ {x y z : F}, x ≠ y → y ≠ z → x ≠ z → IsCharCubicRootTriple hq c x y z →
      ¬ IsCharCubicCaseIV hq c := fun {x y z} hxy hyz hxz htr ⟨_, a, b, _, _, _, htr4⟩ ↦ by
    have hm := (roots_charCubic_of_isCharCubicRootTriple hq htr4).symm.trans
      (roots_charCubic_of_isCharCubicRootTriple hq htr)
    have hnd : ({x, y, z} : Multiset F).Nodup := by
      simp [Multiset.insert_eq_cons, Multiset.nodup_cons, hxy, hyz, hxz]
    have hnot : ¬ ({a, a, b} : Multiset F).Nodup := by
      simp [Multiset.insert_eq_cons, Multiset.nodup_cons]
    exact hnot (hm ▸ hnd)
  refine ⟨fun ⟨h1, _, α, hα⟩ ↦ not_irreducible_of_isCharCubicRootTriple hq
      (isCharCubicRootTriple_of_cube_eq hq hα) h1.2,
    fun ⟨h1, _, _, _, _, _, _, _, _, _, _, _, htr⟩ ↦
      not_irreducible_of_isCharCubicRootTriple hq htr h1.2,
    fun ⟨h1, _, _, _, _, _, _, htr⟩ ↦ not_irreducible_of_isCharCubicRootTriple hq htr h1.2,
    fun ⟨h1, _, _, _, _, _, _, _, _, _, _, htr⟩ ↦
      not_irreducible_of_isCharCubicRootTriple hq htr h1.2,
    fun ⟨h2, _, _, _, _, hxy, _, _, _, _, _, _, htr⟩ ↦ hnoII (Or.inl hxy) htr h2,
    fun ⟨h2, _, _, _, hxy, _, _, htr⟩ ↦ hnoII (Or.inr hxy) htr h2,
    fun ⟨h2, _, _, _, _, hxy, _, _, _, _, _, htr⟩ ↦ hnoII (Or.inl hxy) htr h2,
    fun ⟨⟨_, _, _, _, hxy, hyz, hxz, _, _, _, _, htr⟩, h4⟩ ↦ hnoIV hxy hyz hxz htr h4,
    fun ⟨⟨_, _, y, _, _, _, _, _, hy_nu, _, _, htr3⟩, _, a, b, d, _, _, _, ha, hb, hd, htr5⟩ ↦ ?_,
    fun ⟨h4, _, _, _, _, hxy, hyz, hxz, _, _, _, htr⟩ ↦ hnoIV hxy hyz hxz htr h4⟩
  have hm := (roots_charCubic_of_isCharCubicRootTriple hq htr3).symm.trans
    (roots_charCubic_of_isCharCubicRootTriple hq htr5)
  have hy_mem : y ∈ ({a, b, d} : Multiset F) := by rw [← hm]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy_mem
  rcases hy_mem with rfl | rfl | rfl <;> exact hy_nu ‹_›

/-- Five-way classification of `charCubic hq c` for every `c ≠ 0`: `c` satisfies at least one —
and, by `charCubic_cases_pairwise_disjoint`, at most one — of `IsCharCubicCaseI` through
`IsCharCubicCaseV`. -/
theorem charCubic_five_cases (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    IsCharCubicCaseI hq c ∨ IsCharCubicCaseII hq c ∨ IsCharCubicCaseIII hq c ∨
      IsCharCubicCaseIV hq c ∨ IsCharCubicCaseV hq c := by
  classical
  obtain ⟨r₁, r₂, r₃, hprod, hr10, hr20, hr30, hmset⟩ := exists_algClosure_roots_charCubic hq hc
  let K := AlgebraicClosure F
  let ι := algebraMap F K
  have hperm12 : ∀ a b d : K, ({b, a, d} : Multiset K) = {a, b, d} := fun a b d ↦ by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have hperm23 : ∀ a b d : K, ({a, d, b} : Multiset K) = {a, b, d} := fun a b d ↦ by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have hperm312 : ∀ a b d : K, ({d, a, b} : Multiset K) = {a, b, d} := fun a b d ↦ by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have hdouble : ∀ {u v : K}, u ≠ 0 → v ≠ 0 → u ≠ v →
      (charCubic hq c).map ι =
        (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C u) *
          (Polynomial.X - Polynomial.C v) →
      ({u ^ sqrtCard F, u ^ sqrtCard F, v ^ sqrtCard F} : Multiset K) = {u⁻¹, u⁻¹, v⁻¹} →
      IsCharCubicCaseIV hq c := by
    intro u v hu0 hv0 huv hp hm
    simp only [Multiset.insert_eq_cons] at hm
    have hu_fix : u ^ sqrtCard F = u⁻¹ := by
      by_contra hne
      have hcL : 2 ≤ Multiset.count (u ^ sqrtCard F)
          (u ^ sqrtCard F ::ₘ u ^ sqrtCard F ::ₘ {v ^ sqrtCard F}) := by simp
      rw [hm, Multiset.count_cons_of_ne hne, Multiset.count_cons_of_ne hne] at hcL
      have hcR : Multiset.count (u ^ sqrtCard F) ({v⁻¹} : Multiset K) ≤ 1 := by
        simpa using Multiset.count_le_card (u ^ sqrtCard F) ({v⁻¹} : Multiset K)
      omega
    rw [hu_fix] at hm
    have hv_fix : v ^ sqrtCard F = v⁻¹ := Multiset.singleton_inj.mp
      ((Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hm))
    have hu_pow : u ^ (sqrtCard F + 1) = 1 := by rw [pow_succ, hu_fix, inv_mul_cancel₀ hu0]
    have hv_pow : v ^ (sqrtCard F + 1) = 1 := by rw [pow_succ, hv_fix, inv_mul_cancel₀ hv0]
    obtain ⟨α, hα⟩ := mem_range_algebraMap_of_pow_sqrtCard_add_one_eq_one hq hu_pow
    obtain ⟨β, hβ⟩ := mem_range_algebraMap_of_pow_sqrtCard_add_one_eq_one hq hv_pow
    exact ⟨hc, α, β, fun h ↦ huv (by rw [← hα, ← hβ, h]),
      ι.injective (by rw [map_pow, map_one, hα, hu_pow]),
      ι.injective (by rw [map_pow, map_one, hβ, hv_pow]),
      lift_rootTriple_from_algClosure hq hp hα hα hβ⟩
  by_cases h12 : r₁ = r₂
  · subst h12
    by_cases h13 : r₁ = r₃
    · subst h13
      simp only [Multiset.insert_eq_cons] at hmset
      have hfix : r₁ ^ sqrtCard F = r₁⁻¹ := by
        have hmem : r₁ ^ sqrtCard F ∈ (r₁⁻¹ ::ₘ r₁⁻¹ ::ₘ {r₁⁻¹} : Multiset K) := by
          rw [← hmset]; exact Multiset.mem_cons_self _ _
        simpa using hmem
      have hpow1 : r₁ ^ (sqrtCard F + 1) = 1 := by rw [pow_succ, hfix, inv_mul_cancel₀ hr10]
      obtain ⟨α, hα⟩ := mem_range_algebraMap_of_pow_sqrtCard_add_one_eq_one hq hpow1
      have htr := lift_rootTriple_from_algClosure hq hprod hα hα hα
      rw [isCharCubicRootTriple_def] at htr
      exact Or.inr (Or.inl ⟨hc, α, by rw [htr]; ring⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hdouble hr10 hr30 h13 hprod hmset))))
  · by_cases h23 : r₂ = r₃
    · subst h23
      exact Or.inr (Or.inr (Or.inr (Or.inl (hdouble hr20 hr10 (Ne.symm h12)
        (by rw [hprod]; ring) ((hperm312 _ _ _).symm.trans (hmset.trans (hperm312 _ _ _)))))))
    · by_cases h13 : r₁ = r₃
      · subst h13
        exact Or.inr (Or.inr (Or.inr (Or.inl (hdouble hr10 hr20 h12
          (by rw [hprod]; ring) ((hperm23 _ _ _).trans (hmset.trans (hperm23 _ _ _).symm))))))
      · by_cases hall : r₁ ^ sqrtCard F = r₁⁻¹ ∧ r₂ ^ sqrtCard F = r₂⁻¹ ∧
            r₃ ^ sqrtCard F = r₃⁻¹
        · obtain ⟨hf1, hf2, hf3⟩ := hall
          have hp1 : r₁ ^ (sqrtCard F + 1) = 1 := by rw [pow_succ, hf1, inv_mul_cancel₀ hr10]
          have hp2 : r₂ ^ (sqrtCard F + 1) = 1 := by rw [pow_succ, hf2, inv_mul_cancel₀ hr20]
          have hp3 : r₃ ^ (sqrtCard F + 1) = 1 := by rw [pow_succ, hf3, inv_mul_cancel₀ hr30]
          obtain ⟨α, hα⟩ := mem_range_algebraMap_of_pow_sqrtCard_add_one_eq_one hq hp1
          obtain ⟨β, hβ⟩ := mem_range_algebraMap_of_pow_sqrtCard_add_one_eq_one hq hp2
          obtain ⟨γ, hγ⟩ := mem_range_algebraMap_of_pow_sqrtCard_add_one_eq_one hq hp3
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, α, β, γ,
            fun h ↦ h12 (by rw [← hα, ← hβ, h]), fun h ↦ h23 (by rw [← hβ, ← hγ, h]),
            fun h ↦ h13 (by rw [← hα, ← hγ, h]),
            ι.injective (by rw [map_pow, map_one, hα, hp1]),
            ι.injective (by rw [map_pow, map_one, hβ, hp2]),
            ι.injective (by rw [map_pow, map_one, hγ, hp3]),
            lift_rootTriple_from_algClosure hq hprod hα hβ hγ⟩)))
        · by_cases hf1 : r₁ ^ sqrtCard F = r₁⁻¹
          · exact Or.inr (Or.inr (Or.inl (distinct_subcase_one_fixed hq hc hprod hr10 hr20 hr30
              h12 h23 h13 hmset hf1 fun h23f ↦ hall ⟨hf1, h23f.1, h23f.2⟩)))
          · by_cases hf2 : r₂ ^ sqrtCard F = r₂⁻¹
            · exact Or.inr (Or.inr (Or.inl (distinct_subcase_one_fixed hq hc
                (by rw [hprod]; ring) hr20 hr10 hr30 (Ne.symm h12) h13 h23
                ((hperm12 _ _ _).trans (hmset.trans (hperm12 _ _ _).symm)) hf2
                fun h13f ↦ hall ⟨h13f.1, hf2, h13f.2⟩)))
            · by_cases hf3 : r₃ ^ sqrtCard F = r₃⁻¹
              · exact Or.inr (Or.inr (Or.inl (distinct_subcase_one_fixed hq hc
                  (by rw [hprod]; ring) hr30 hr10 hr20 (Ne.symm h13) h12 (Ne.symm h23)
                  ((hperm312 _ _ _).trans (hmset.trans (hperm312 _ _ _).symm)) hf3
                  fun h12f ↦ hall ⟨h12f.1, h12f.2, hf3⟩)))
              · refine Or.inl ⟨hc, irreducible_cubic_of_no_roots (natDegree_charCubic hq c)
                  fun a ha ↦ ?_⟩
                have haK : ((charCubic hq c).map ι).IsRoot (ι a) := by
                  rw [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_at_apply,
                    ha, map_zero]
                have hP0 : (charCubic hq c).map ι ≠ 0 := by
                  rw [hprod]
                  exact mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁)
                    (Polynomial.X_sub_C_ne_zero r₂)) (Polynomial.X_sub_C_ne_zero r₃)
                have hmem : ι a ∈ ({r₁, r₂, r₃} : Multiset K) := by
                  rw [← multiset_roots_prod_three, ← hprod]
                  exact (Polynomial.mem_roots hP0).mpr haK
                have hcyc : ∀ {x y z : K}, x ^ sqrtCard F ≠ x⁻¹ → y ^ sqrtCard F ≠ y⁻¹ →
                    z ^ sqrtCard F ≠ z⁻¹ → x ≠ y → x ≠ z →
                    ({x ^ sqrtCard F, y ^ sqrtCard F, z ^ sqrtCard F} : Multiset K) =
                      {x⁻¹, y⁻¹, z⁻¹} → x ^ Fintype.card F ≠ x := by
                  intro x y z hfx hfy hfz hxy hxz hm hcard_eq
                  simp only [Multiset.insert_eq_cons] at hm
                  have hx_mem : x ^ sqrtCard F ∈ (x⁻¹ ::ₘ y⁻¹ ::ₘ {z⁻¹} : Multiset K) := by
                    rw [← hm]; exact Multiset.mem_cons_self _ _
                  rcases Multiset.mem_cons.mp hx_mem with hx1 | hxy_or_z
                  · exact hfx hx1
                  · rcases Multiset.mem_cons.mp hxy_or_z with hxy_inv | hxz_inv
                    · have hsw : (x⁻¹ ::ₘ y⁻¹ ::ₘ {z⁻¹} : Multiset K) = y⁻¹ ::ₘ x⁻¹ ::ₘ {z⁻¹} := by
                        simp only [← Multiset.singleton_add]; abel
                      rw [hxy_inv, hsw] at hm
                      rcases multiset_pair_eq_iff.mp ((Multiset.cons_inj_right _).mp hm) with
                        ⟨_, hzz⟩ | ⟨hyz_inv, _⟩
                      · exact hfz hzz
                      · exact hxz (hcard_eq.symm.trans (by
                          rw [← sqrtCard_mul_sqrtCard hq, pow_mul, hxy_inv, inv_pow, hyz_inv,
                            inv_inv]))
                    · have hxz' : x ^ sqrtCard F = z⁻¹ := Multiset.mem_singleton.mp hxz_inv
                      have hsw : (x⁻¹ ::ₘ y⁻¹ ::ₘ {z⁻¹} : Multiset K) = z⁻¹ ::ₘ x⁻¹ ::ₘ {y⁻¹} := by
                        simp only [← Multiset.singleton_add]; abel
                      rw [hxz', hsw] at hm
                      rcases multiset_pair_eq_iff.mp ((Multiset.cons_inj_right _).mp hm) with
                        ⟨_, hzy⟩ | ⟨hyy, _⟩
                      · exact hxy (hcard_eq.symm.trans (by
                          rw [← sqrtCard_mul_sqrtCard hq, pow_mul, hxz', inv_pow, hzy, inv_inv]))
                      · exact hfy hyy
                have ha_card : (ι a) ^ Fintype.card F = ι a :=
                  (mem_range_algebraMap_iff_pow_card_eq (ι a)).mp ⟨a, rfl⟩
                simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
                  at hmem
                rcases hmem with ha1 | ha2 | ha3
                · exact hcyc hf1 hf2 hf3 h12 h13 hmset (ha1 ▸ ha_card)
                · exact hcyc hf2 hf3 hf1 h23 (Ne.symm h12)
                    ((hperm312 _ _ _).symm.trans (hmset.trans (hperm312 _ _ _))) (ha2 ▸ ha_card)
                · exact hcyc hf3 hf1 hf2 (Ne.symm h13) (Ne.symm h23)
                    ((hperm312 _ _ _).trans (hmset.trans (hperm312 _ _ _).symm)) (ha3 ▸ ha_card)

private lemma splits_of_isCharCubicRootTriple (hq : IsSquare (Fintype.card F)) {c α β γ : F}
    (htr : IsCharCubicRootTriple hq c α β γ) : (charCubic hq c).Splits := by
  rw [Polynomial.splits_iff_card_roots, roots_charCubic_of_isCharCubicRootTriple hq htr,
    natDegree_charCubic hq c]
  simp [Multiset.insert_eq_cons]

/-- For `c ≠ 0`, `charCubic hq c` splits into linear factors over `F` if and only if it is not
irreducible over `F`. -/
theorem splits_charCubic_iff_not_irreducible (hq : IsSquare (Fintype.card F)) {c : F}
    (hc : c ≠ 0) :
    (charCubic hq c).Splits ↔ ¬ Irreducible (charCubic hq c) := by
  refine ⟨fun hsp hirr ↦ ?_, fun hred ↦ ?_⟩
  · have hd := hsp.natDegree_eq_one_of_irreducible hirr
    rw [natDegree_charCubic hq c] at hd; omega
  · rcases charCubic_five_cases hq hc with hI | hII | hIII | hIV | hV
    · exact absurd hI.2 hred
    · obtain ⟨_, α, hα⟩ := hII
      exact splits_of_isCharCubicRootTriple hq (isCharCubicRootTriple_of_cube_eq hq hα)
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htr⟩ := hIII
      exact splits_of_isCharCubicRootTriple hq htr
    · obtain ⟨_, _, _, _, _, _, htr⟩ := hIV
      exact splits_of_isCharCubicRootTriple hq htr
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, htr⟩ := hV
      exact splits_of_isCharCubicRootTriple hq htr

/-- For every `c ≠ 0`, `charCubic hq c` either splits completely over `F` or is irreducible over
`F`. -/
theorem splits_or_irreducible_charCubic (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    (charCubic hq c).Splits ∨ Irreducible (charCubic hq c) := by
  by_cases hirr : Irreducible (charCubic hq c)
  · exact Or.inr hirr
  · exact Or.inl ((splits_charCubic_iff_not_irreducible hq hc).mpr hirr)

/-- For `c ≠ 0`, `charCubic hq c` has no irreducible factor of degree `2` over `F`. -/
theorem not_irreducible_of_dvd_charCubic_of_natDegree_eq_two (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) {g : F[X]} (hdvd : g ∣ charCubic hq c) (hdeg : g.natDegree = 2) :
    ¬ Irreducible g := by
  intro hgirr
  have hp0 : charCubic hq c ≠ 0 := (monic_charCubic hq c).ne_zero
  rcases splits_or_irreducible_charCubic hq hc with hsp | hirr
  · have hd1 := (hsp.of_dvd hp0 hdvd).natDegree_eq_one_of_irreducible hgirr; omega
  · rcases hdvd with ⟨k, hk⟩
    have hg0 : g ≠ 0 := left_ne_zero_of_mul (hk ▸ hp0)
    have hk0 : k ≠ 0 := right_ne_zero_of_mul (hk ▸ hp0)
    have hsum : g.natDegree + k.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hg0 hk0, ← hk, natDegree_charCubic hq c]
    rcases hirr.isUnit_or_isUnit hk with hgu | hku
    · have := Polynomial.natDegree_eq_zero_of_isUnit hgu; omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit hku; omega

/-- Every reducible `charCubic hq c` (`c ≠ 0`) possesses at least one root in `μ_{√q + 1}`. -/
theorem exists_unitNorm_isRoot_charCubic_of_not_irreducible (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) (hred : ¬ Irreducible (charCubic hq c)) :
    ∃ α : F, α ^ (sqrtCard F + 1) = 1 ∧ (charCubic hq c).IsRoot α := by
  have hroot : ∀ {α β γ : F}, IsCharCubicRootTriple hq c α β γ → (charCubic hq c).IsRoot α :=
    fun htr ↦ by rw [isCharCubicRootTriple_def] at htr; simp [Polynomial.IsRoot.def, htr]
  rcases charCubic_five_cases hq hc with hI | hII | hIII | hIV | hV
  · exact absurd hI.2 hred
  · obtain ⟨_, α, hα⟩ := hII
    obtain ⟨_, rfl, _⟩ := (exists_triple_root_charCubic_iff hq hc).mp hα.symm
    exact ⟨1, one_pow _, hroot (isCharCubicRootTriple_of_cube_eq hq hα)⟩
  · obtain ⟨_, α, _, _, _, _, _, hα, _, _, _, htr⟩ := hIII; exact ⟨α, hα, hroot htr⟩
  · obtain ⟨_, α, _, _, hα, _, htr⟩ := hIV; exact ⟨α, hα, hroot htr⟩
  · obtain ⟨_, α, _, _, _, _, _, hα, _, _, htr⟩ := hV; exact ⟨α, hα, hroot htr⟩

end Classification

/-! ### 2. Complete Enumeration of All Five Cases -/

section Enumeration

private lemma ncard_eq_mul_of_fiber_ncard {α β : Type*} [Finite α] [Finite β] {S : Set α}
    {T : Set β} (f : α → β) (k : ℕ) (hf : ∀ x ∈ S, f x ∈ T)
    (hfiber : ∀ y ∈ T, {x ∈ S | f x = y}.ncard = k) :
    S.ncard = k * T.ncard := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  have hpart : S.toFinset = T.toFinset.biUnion (fun y ↦ {x ∈ S | f x = y}.toFinset) := by
    ext x; simp only [Set.mem_toFinset, Finset.mem_biUnion, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨f x, hf x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hdisj : (T.toFinset : Set β).PairwiseDisjoint (fun y ↦ {x ∈ S | f x = y}.toFinset) := by
    intro y₁ _ y₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro x hx₁ hx₂; rw [Set.mem_toFinset] at hx₁ hx₂; exact hne (hx₁.2.symm.trans hx₂.2)
  have hS : S.ncard = S.toFinset.card := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hT : T.ncard = T.toFinset.card := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  rw [hS, hT, hpart, Finset.card_biUnion hdisj]
  have hfib' : ∀ y ∈ T.toFinset, ({x ∈ S | f x = y}.toFinset).card = k := fun y hy ↦ by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]; exact hfiber y (Set.mem_toFinset.mp hy)
  rw [Finset.sum_congr rfl hfib', Finset.sum_const, smul_eq_mul, mul_comm]

private lemma multiset_triple_eq_distinct_iff {α : Type*} {t : α × α × α} {a b d : α} :
    ({t.1, t.2.1, t.2.2} : Multiset α) = {a, b, d} ↔
      t ∈ ({(a, b, d), (a, d, b), (b, a, d), (b, d, a), (d, a, b), (d, b, a)} :
        Set (α × α × α)) := by
  rcases t with ⟨x, y, z⟩
  simp only [Multiset.insert_eq_cons, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hx : x ∈ (a ::ₘ b ::ₘ {d} : Multiset α) := by rw [← h]; exact Multiset.mem_cons_self _ _
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rcases multiset_pair_eq_iff.mp ((Multiset.cons_inj_right _).mp h) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)]
    · have hsw : (a ::ₘ x ::ₘ {d} : Multiset α) = x ::ₘ a ::ₘ {d} := by
        simp only [← Multiset.singleton_add]; abel
      rcases multiset_pair_eq_iff.mp ((Multiset.cons_inj_right _).mp (h.trans hsw)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))]
    · have hsw : (a ::ₘ b ::ₘ {x} : Multiset α) = x ::ₘ a ::ₘ {b} := by
        simp only [← Multiset.singleton_add]; abel
      rcases multiset_pair_eq_iff.mp ((Multiset.cons_inj_right _).mp (h.trans hsw)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))]
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rfl
    all_goals simp only [← Multiset.singleton_add]; abel

private lemma multiset_triple_eq_double_iff {α : Type*} {t : α × α × α} {a b : α} :
    ({t.1, t.2.1, t.2.2} : Multiset α) = {a, a, b} ↔
      t ∈ ({(a, a, b), (a, b, a), (b, a, a)} : Set (α × α × α)) := by
  rw [multiset_triple_eq_distinct_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
    fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩

private lemma ncard_double_perms {α : Type*} {a b : α} (hab : a ≠ b) :
    ({(a, a, b), (a, b, a), (b, a, a)} : Set (α × α × α)).ncard = 3 := by
  have hba := hab.symm
  rw [Set.ncard_insert_of_notMem (by simp_all), Set.ncard_pair (by simp_all)]

private lemma ncard_distinct_perms {α : Type*} {a b d : α} (hab : a ≠ b) (hbd : b ≠ d)
    (had : a ≠ d) :
    ({(a, b, d), (a, d, b), (b, a, d), (b, d, a), (d, a, b), (d, b, a)} :
      Set (α × α × α)).ncard = 6 := by
  have hba := hab.symm; have hdb := hbd.symm; have hda := had.symm
  repeat rw [Set.ncard_insert_of_notMem (by simp_all)]
  rw [Set.ncard_singleton]

variable {F : Type*} [Field F] [Fintype F]

/-- When `sqrtCard F % 3 = 0`, Case II is empty. -/
theorem setOf_isCharCubicCaseII_of_mod_three_eq_zero (hq : IsSquare (Fintype.card F))
    (hmod : sqrtCard F % 3 = 0) :
    {c : F | IsCharCubicCaseII hq c} = ∅ ∧ {c : F | IsCharCubicCaseII hq c}.ncard = 0 := by
  have hp3 : ringChar F = 3 := (sqrtCard_mod_three_eq_zero_iff hq).mp hmod
  have hset : {c : F | IsCharCubicCaseII hq c} = ∅ := by
    ext c; rw [Set.mem_ofPred_eq, isCharCubicCaseII_iff_eq_three]; simp [hp3]
  exact ⟨hset, by rw [hset, Set.ncard_empty]⟩

/-- When `sqrtCard F % 3 ≠ 0`, Case II is the singleton `{(3 : F)}` of cardinality `1`, with
triple root `1`. -/
theorem setOf_isCharCubicCaseII_of_mod_three_ne_zero (hq : IsSquare (Fintype.card F))
    (hmod : sqrtCard F % 3 ≠ 0) :
    {c : F | IsCharCubicCaseII hq c} = {(3 : F)} ∧
      charCubic hq 3 = (Polynomial.X - Polynomial.C 1) ^ 3 ∧
      {c : F | IsCharCubicCaseII hq c}.ncard = 1 := by
  have hp3 : ringChar F ≠ 3 := mt (sqrtCard_mod_three_eq_zero_iff hq).mpr hmod
  have hset : {c : F | IsCharCubicCaseII hq c} = {(3 : F)} := by
    ext c; rw [Set.mem_ofPred_eq, isCharCubicCaseII_iff_eq_three]; simp [hp3]
  have hc3 : (3 : F) ≠ 0 := three_ne_zero_of_char_ne_three hq hp3
  exact ⟨hset, ((exists_triple_root_charCubic_iff hq hc3).mpr ⟨hp3, rfl, rfl⟩).symm,
    by rw [hset, Set.ncard_singleton]⟩

/-- Exact cardinality of Case IV: `{c : F | IsCharCubicCaseIV hq c}.ncard = sqrtCard F` in every
characteristic. -/
theorem ncard_isCharCubicCaseIV (hq : IsSquare (Fintype.card F)) :
    {c : F | IsCharCubicCaseIV hq c}.ncard = sqrtCard F := by
  by_cases hp3 : ringChar F = 3
  · have h2eq : (2 : F) = -1 := (prod_and_sum_eq_one_char_three hp3 0 0).2.symm
    have h2pow : (2 : F) ^ (sqrtCard F + 1) = 1 := h2eq ▸ neg_one_pow_sqrtCard_add_one hq
    have himg : (fun β : F ↦ (1 + β) ^ sqrtCard F) ''
        {β : F | β ^ (sqrtCard F + 1) = 1 ∧ β ≠ -1} = {c : F | IsCharCubicCaseIV hq c} := by
      ext c
      constructor
      · rintro ⟨β, ⟨hβ, hβ_ne⟩, rfl⟩
        have hβ2 : β ≠ 2 := h2eq ▸ hβ_ne
        obtain ⟨hc0, _, htr⟩ := isCharCubicRootTriple_two_of_ringChar_eq_three hq hp3 hβ hβ2
        exact ⟨hc0, 2, β, hβ2.symm, h2pow, hβ, htr⟩
      · rintro ⟨hc, α, β, _, _, _, htr⟩
        obtain ⟨_, β', hβ', hβ'2, hc_eq, _⟩ := double_root_charCubic_of_ringChar_eq_three hq hp3 hc
          ((sq_sub_C_dvd_charCubic_iff hq).mpr ⟨β, htr⟩)
        exact ⟨β', ⟨hβ', h2eq.symm ▸ hβ'2⟩, hc_eq.symm⟩
    have hinj : Function.Injective (fun β : F ↦ (1 + β) ^ sqrtCard F) := fun β₁ β₂ h ↦ by
      simp only [← halfFrobenius_apply hq] at h
      exact add_left_cancel ((halfFrobenius hq).injective h)
    rw [← himg, Set.ncard_image_of_injective _ hinj,
      ncard_pow_sqrtCard_add_one_eq_one_ne_neg_one hq]
  · let cd : F → F := fun α ↦ (3 * α ^ 2 / (2 * α - 1)) ^ sqrtCard F
    let S : Set F := {α : F | α ^ (sqrtCard F + 1) = 1 ∧ α ≠ 1}
    have hcd_ne : ∀ {α : F}, α ^ (sqrtCard F + 1) = 1 → cd α ≠ 0 := fun {α} hα ↦ by
      obtain ⟨hc0, _, _⟩ := isCharCubicRootTriple_of_unitNorm_pair_ne_one hq hα hα
        (fun hs ↦ (two_mul_sub_one_ne_zero_of_pow_sqrtCard_add_one hq hp3 hα).1
          (by linear_combination hs))
        (by rw [show α ^ 2 + α * α + α ^ 2 = 3 * α ^ 2 by ring]
            exact mul_ne_zero (three_ne_zero_of_char_ne_three hq hp3)
              (pow_ne_zero 2 (ne_zero_of_pow_sqrtCard_add_one_eq_one hα)))
      simpa [cd, show α ^ 2 + α * α + α ^ 2 = 3 * α ^ 2 by ring,
        show α + α - 1 = 2 * α - 1 by ring] using hc0
    have himg : cd '' S = {c : F | IsCharCubicCaseIV hq c} := by
      ext c
      constructor
      · rintro ⟨α, ⟨hα, hα1⟩, rfl⟩
        obtain ⟨_, htr⟩ := existsUnique_double_root_charCubic_of_ringChar_ne_three hq hp3 hα
        exact ⟨hcd_ne hα, α, α * (2 - α) / (2 * α - 1),
          fun h ↦ hα1 ((double_root_companion_eq_self_iff hq hp3 hα).mp h.symm), hα,
          double_root_companion_pow_sqrtCard_add_one hq hp3 hα, htr⟩
      · rintro ⟨hc, α, β, hne, hα, _, htr⟩
        obtain ⟨⟨_, _, huniq⟩, htr_cd⟩ :=
          existsUnique_double_root_charCubic_of_ringChar_ne_three hq hp3 hα
        have hc_eq : c = cd α := (huniq c ⟨hc, (sq_sub_C_dvd_charCubic_iff hq).mpr ⟨β, htr⟩⟩).trans
          (huniq (cd α) ⟨hcd_ne hα, (sq_sub_C_dvd_charCubic_iff hq).mpr ⟨_, htr_cd⟩⟩).symm
        have hα1 : α ≠ 1 := fun h1 ↦ by
          subst h1
          have hcomp : (1 : F) * (2 - 1) / (2 * 1 - 1) = 1 :=
            (double_root_companion_eq_self_iff hq hp3 (one_pow _)).mpr rfl
          change IsCharCubicRootTriple hq (cd 1) 1 1 _ at htr_cd
          rw [hcomp, ← hc_eq] at htr_cd
          have hm := (roots_charCubic_of_isCharCubicRootTriple hq htr_cd).symm.trans
            (roots_charCubic_of_isCharCubicRootTriple hq htr)
          have hβ1 : β ∈ ({1, 1, 1} : Multiset F) := by rw [hm]; simp
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self]
            at hβ1
          exact hne hβ1.symm
        exact ⟨α, ⟨hα, hα1⟩, hc_eq.symm⟩
    have hinj : Set.InjOn cd S := by
      intro α₁ hα₁ α₂ hα₂ hcd_eq
      obtain ⟨_, htr₁⟩ := existsUnique_double_root_charCubic_of_ringChar_ne_three hq hp3 hα₁.1
      obtain ⟨_, htr₂⟩ := existsUnique_double_root_charCubic_of_ringChar_ne_three hq hp3 hα₂.1
      change IsCharCubicRootTriple hq (cd α₁) _ _ _ at htr₁
      change IsCharCubicRootTriple hq (cd α₂) _ _ _ at htr₂
      rw [hcd_eq] at htr₁
      have hm := (roots_charCubic_of_isCharCubicRootTriple hq htr₁).symm.trans
        (roots_charCubic_of_isCharCubicRootTriple hq htr₂)
      have hmem := multiset_triple_eq_double_iff
        (t := (α₁, α₁, α₁ * (2 - α₁) / (2 * α₁ - 1))).mp hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩
      exacts [h1, h1, h2]
    have hS_card : S.ncard = sqrtCard F := by
      rw [show S = {α : F | α ^ (sqrtCard F + 1) = 1} \ {1} by ext; simp [S],
        Set.ncard_sdiff_singleton_of_mem (one_pow _),
        ncard_pow_sqrtCard_add_one_eq_one hq, Nat.add_sub_cancel]
    rw [← himg, hinj.ncard_image, hS_card]

/-- Exact cardinality of `rootTripleSetS2 hq` across the three residue classes of `sqrtCard F`
modulo `3`. -/
theorem ncard_rootTripleSetS2 (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 → (rootTripleSetS2 hq).ncard = Fintype.card F + sqrtCard F) ∧
    (sqrtCard F % 3 = 1 → (rootTripleSetS2 hq).ncard = Fintype.card F + 2 * sqrtCard F + 1) ∧
    (sqrtCard F % 3 = 2 → (rootTripleSetS2 hq).ncard = Fintype.card F - 1) := by
  let U : Set F := {x : F | x ^ (sqrtCard F + 1) = 1}
  let Q : Set (F × F) := {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧
    p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0}
  have hbij : (rootTripleSetS2 hq).ncard = ((U ×ˢ U) \ Q).ncard := by
    refine Set.ncard_congr (fun t _ ↦ (t.1, t.2.1)) (fun t ht ↦ ?_) (fun t₁ t₂ ht₁ ht₂ heq ↦ ?_)
      (fun ⟨α, β⟩ hp ↦ ?_)
    · rw [mem_rootTripleSetS2] at ht
      exact ⟨⟨ht.1, ht.2.1⟩, fun hq0 ↦ ht.2.2.2.2.1 hq0.2.2⟩
    · rw [mem_rootTripleSetS2] at ht₁ ht₂
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      exact Prod.ext h1 (Prod.ext h2 (by rw [ht₁.2.2.2.2.2, ht₂.2.2.2.2.2, h1, h2]))
    · obtain ⟨⟨hα, hβ⟩, hnotQ⟩ := hp
      have hquad : α ^ 2 + α * β + β ^ 2 ≠ 0 := fun h0 ↦ hnotQ ⟨hα, hβ, h0⟩
      have hsum : α + β ≠ 1 := fun hs ↦
        hquad (mul_eq_one_and_quad_eq_zero_of_add_eq_one hq hα hβ hs).2
      obtain ⟨_, hγ_pow, _⟩ := isCharCubicRootTriple_of_unitNorm_pair_ne_one hq hα hβ hsum hquad
      exact ⟨(α, β, (α + β - α * β) / (α + β - 1)),
        (mem_rootTripleSetS2 hq).mpr ⟨hα, hβ, hγ_pow, hsum, hquad, rfl⟩, rfl⟩
  have hsub : Q ⊆ U ×ˢ U := fun p hp ↦ ⟨hp.1, hp.2.1⟩
  have hxp : (U ×ˢ U).ncard = Fintype.card F + 2 * sqrtCard F + 1 := by
    rw [Set.ncard_prod, ncard_pow_sqrtCard_add_one_eq_one hq, ← sqrtCard_sq hq]; ring
  have hdiff : ((U ×ˢ U) \ Q).ncard = Fintype.card F + 2 * sqrtCard F + 1 - Q.ncard := by
    rw [Set.ncard_sdiff hsub, hxp]
  have h4 := four_le_card hq
  obtain ⟨hq0, hq1, hq2⟩ := pair_unitNorm_quad_eq_zero_ncard hq
  exact ⟨fun hm0 ↦ by rw [hbij, hdiff, (hq0 hm0).2]; omega,
    fun hm1 ↦ by rw [hbij, hdiff, (hq1 hm1).2]; omega,
    fun hm2 ↦ by rw [hbij, hdiff, (hq2 hm2).2]; omega⟩

/-- Exact cardinality of `rootTripleSetS3 hq` across the three residue classes of `sqrtCard F`
modulo `3`. -/
theorem ncard_rootTripleSetS3 (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 → (rootTripleSetS3 hq).ncard = sqrtCard F) ∧
    (sqrtCard F % 3 = 1 → (rootTripleSetS3 hq).ncard = 0) ∧
    (sqrtCard F % 3 = 2 → (rootTripleSetS3 hq).ncard = 2 * sqrtCard F) := by
  let A : Set (F × F) := {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧
    p.1 + p.2 = 1}
  let G : Set F := {γ : F | γ ^ (sqrtCard F + 1) = 1 ∧ γ ≠ -1}
  have hbij : (rootTripleSetS3 hq).ncard = (A ×ˢ G).ncard :=
    Set.ncard_congr (fun t _ ↦ ((t.1, t.2.1), t.2.2))
      (fun t ht ↦ by
        rw [mem_rootTripleSetS3] at ht
        exact ⟨⟨ht.1, ht.2.1, ht.2.2.2.1⟩, ⟨ht.2.2.1, ht.2.2.2.2⟩⟩)
      (fun _ _ _ _ heq ↦ by
        obtain ⟨h12, h3⟩ := Prod.mk.inj heq; obtain ⟨h1, h2⟩ := Prod.mk.inj h12
        exact Prod.ext h1 (Prod.ext h2 h3))
      (fun ⟨⟨α, β⟩, γ⟩ ⟨⟨hα, hβ, hs⟩, ⟨hγ, hγ_ne⟩⟩ ↦
        ⟨(α, β, γ), (mem_rootTripleSetS3 hq).mpr ⟨hα, hβ, hγ, hs, hγ_ne⟩, rfl⟩)
  rw [hbij, Set.ncard_prod, ncard_pow_sqrtCard_add_one_eq_one_ne_neg_one hq]
  obtain ⟨ha0, ha1, ha2⟩ := pair_unitNorm_add_eq_one_ncard hq
  exact ⟨fun hm0 ↦ by rw [(ha0 hm0).2, one_mul],
    fun hm1 ↦ by rw [(ha1 hm1).2, zero_mul],
    fun hm2 ↦ by rw [(ha2 hm2).2]⟩

/-- Exact cardinality of `rootTripleSetS1 hq` across the three residue classes of `sqrtCard F`
modulo `3`. -/
theorem ncard_rootTripleSetS1 (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 → (rootTripleSetS1 hq).ncard = Fintype.card F + 2 * sqrtCard F) ∧
    (sqrtCard F % 3 = 1 → (rootTripleSetS1 hq).ncard = Fintype.card F + 2 * sqrtCard F + 1) ∧
    (sqrtCard F % 3 = 2 → (rootTripleSetS1 hq).ncard = Fintype.card F + 2 * sqrtCard F - 1) := by
  have hunion : (rootTripleSetS1 hq).ncard =
      (rootTripleSetS2 hq).ncard + (rootTripleSetS3 hq).ncard := by
    rw [rootTripleSetS1_eq_union hq,
      Set.ncard_union_eq (disjoint_rootTripleSetS2_rootTripleSetS3 hq)]
  obtain ⟨hs20, hs21, hs22⟩ := ncard_rootTripleSetS2 hq
  obtain ⟨hs30, hs31, hs32⟩ := ncard_rootTripleSetS3 hq
  have h4 := four_le_card hq
  exact ⟨fun hm0 ↦ by rw [hunion, hs20 hm0, hs30 hm0]; omega,
    fun hm1 ↦ by rw [hunion, hs21 hm1, hs31 hm1],
    fun hm2 ↦ by rw [hunion, hs22 hm2, hs32 hm2]; omega⟩

private lemma isCharCubicRootTriple_of_multiset_eq (hq : IsSquare (Fintype.card F))
    {c α β γ x y z : F} (htr : IsCharCubicRootTriple hq c α β γ)
    (hm : ({x, y, z} : Multiset F) = {α, β, γ}) :
    IsCharCubicRootTriple hq c x y z := by
  have hp : ∀ u v w : F, (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C v) *
      (Polynomial.X - Polynomial.C w) = (({u, v, w} : Multiset F).map
        (fun r ↦ Polynomial.X - Polynomial.C r)).prod := by
    intro u v w; simp [Multiset.insert_eq_cons, mul_assoc]
  rw [isCharCubicRootTriple_def] at htr ⊢
  rw [htr, hp α β γ, ← hm, ← hp x y z]

private lemma six_mul_ncard_isCharCubicCaseV (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 →
      6 * {c : F | IsCharCubicCaseV hq c}.ncard = Fintype.card F - sqrtCard F) ∧
    (sqrtCard F % 3 = 1 →
      6 * {c : F | IsCharCubicCaseV hq c}.ncard = Fintype.card F - sqrtCard F) ∧
    (sqrtCard F % 3 = 2 →
      6 * {c : F | IsCharCubicCaseV hq c}.ncard = Fintype.card F - sqrtCard F - 2) := by
  classical
  let T₃ : Set (F × F × F) := {t ∈ rootTripleSetS1 hq | t.1 = t.2.1 ∧ t.2.1 = t.2.2}
  let T₂ : Set (F × F × F) := {t ∈ rootTripleSetS1 hq |
    (t.1 = t.2.1 ∧ t.1 ≠ t.2.2) ∨ (t.1 = t.2.2 ∧ t.1 ≠ t.2.1) ∨ (t.2.1 = t.2.2 ∧ t.2.1 ≠ t.1)}
  let T₁ : Set (F × F × F) := {t ∈ rootTripleSetS1 hq | t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}
  have hpart : rootTripleSetS1 hq = T₃ ∪ T₂ ∪ T₁ := by
    ext ⟨x, y, z⟩; simp only [T₃, T₂, T₁, Set.mem_union, Set.mem_sep_iff]
    refine ⟨fun ht ↦ ?_, fun h ↦ by rcases h with (⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩ <;> exact ht⟩
    by_cases hxy : x = y
    · exact if hyz : y = z then Or.inl (Or.inl ⟨ht, hxy, hyz⟩)
        else Or.inl (Or.inr ⟨ht, Or.inl ⟨hxy, hxy ▸ hyz⟩⟩)
    · by_cases hxz : x = z
      · exact Or.inl (Or.inr ⟨ht, Or.inr (Or.inl ⟨hxz, hxy⟩)⟩)
      · exact if hyz : y = z then Or.inl (Or.inr ⟨ht, Or.inr (Or.inr ⟨hyz, hyz ▸ Ne.symm hxz⟩)⟩)
          else Or.inr ⟨ht, hxy, hyz, hxz⟩
  have hd32 : Disjoint T₃ T₂ := Set.disjoint_left.mpr fun ⟨x, y, z⟩ ⟨_, hxy, hyz⟩ ⟨_, hd⟩ ↦ by
    dsimp only at hxy hyz hd; rcases hd with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    exacts [h (hxy.trans hyz), h hxy, h hxy.symm]
  have hd321 : Disjoint (T₃ ∪ T₂) T₁ := Set.disjoint_left.mpr
      fun ⟨x, y, z⟩ h32 ⟨_, hxy, hyz, hxz⟩ ↦ by
    dsimp only at hxy hyz hxz
    rcases h32 with ⟨_, h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩
    exacts [hxy h1, hxy h1, hxz h1, hyz h1]
  have hsum : (rootTripleSetS1 hq).ncard = T₃.ncard + T₂.ncard + T₁.ncard := by
    rw [hpart, Set.ncard_union_eq hd321, Set.ncard_union_eq hd32]
  let Φ : F × F × F → F := fun t ↦ (t.1 + t.2.1 + t.2.2) ^ sqrtCard F
  have hpow_mem : ∀ {a b d u : F}, a ^ (sqrtCard F + 1) = 1 → b ^ (sqrtCard F + 1) = 1 →
      d ^ (sqrtCard F + 1) = 1 → u ∈ ({a, b, d} : Multiset F) → u ^ (sqrtCard F + 1) = 1 := by
    intro a b d u ha hb hd hu
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hT₂_card : T₂.ncard = 3 * sqrtCard F := by
    rw [← ncard_isCharCubicCaseIV hq]
    refine ncard_eq_mul_of_fiber_ncard Φ 3 (fun t ⟨ht, hd⟩ ↦ ?_) (fun c hc ↦ ?_)
    · rcases t with ⟨x, y, z⟩
      obtain ⟨hx, hy, hz, c, hc0, htr⟩ := (mem_rootTripleSetS1 hq).mp ht
      dsimp only at hx hy hz htr hd
      have hc_eq : Φ (x, y, z) = c := (eq_pow_sqrtCard_of_isCharCubicRootTriple hq htr).symm
      rw [Set.mem_ofPred_eq, hc_eq]
      rcases hd with ⟨rfl, hxz⟩ | ⟨rfl, hxy⟩ | ⟨rfl, hyx⟩
      · exact ⟨hc0, x, z, hxz, hx, hz, htr⟩
      · exact ⟨hc0, x, y, hxy, hx, hy, isCharCubicRootTriple_of_multiset_eq hq htr
          (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)⟩
      · exact ⟨hc0, y, x, hyx, hy, hx, isCharCubicRootTriple_of_multiset_eq hq htr
          (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)⟩
    · obtain ⟨hc0, α, β, hab, hα, hβ, htr⟩ := hc
      have hfib : {t ∈ T₂ | Φ t = c} = {(α, α, β), (α, β, α), (β, α, α)} := by
        ext t; simp only [Set.mem_sep_iff]
        refine ⟨fun ⟨⟨ht, _⟩, hΦ⟩ ↦ ?_, fun hmem ↦ ?_⟩
        · obtain ⟨_, _, _, c', _, htr'⟩ := (mem_rootTripleSetS1 hq).mp ht
          have hc' : c' = c := (eq_pow_sqrtCard_of_isCharCubicRootTriple hq htr').trans hΦ
          subst hc'
          exact multiset_triple_eq_double_iff.mp
            ((roots_charCubic_of_isCharCubicRootTriple hq htr').symm.trans
              (roots_charCubic_of_isCharCubicRootTriple hq htr))
        · have hm := multiset_triple_eq_double_iff.mpr hmem
          have htr' := isCharCubicRootTriple_of_multiset_eq hq htr hm
          have hΦ : Φ t = c := (eq_pow_sqrtCard_of_isCharCubicRootTriple hq htr').symm
          have ht1 : t.1 ^ (sqrtCard F + 1) = 1 := hpow_mem hα hα hβ (by rw [← hm]; simp)
          have ht2 : t.2.1 ^ (sqrtCard F + 1) = 1 := hpow_mem hα hα hβ (by rw [← hm]; simp)
          have ht3 : t.2.2 ^ (sqrtCard F + 1) = 1 := hpow_mem hα hα hβ (by rw [← hm]; simp)
          have hd : (t.1 = t.2.1 ∧ t.1 ≠ t.2.2) ∨ (t.1 = t.2.2 ∧ t.1 ≠ t.2.1) ∨
              (t.2.1 = t.2.2 ∧ t.2.1 ≠ t.1) := by
            rcases hmem with rfl | rfl | rfl
            exacts [Or.inl ⟨rfl, hab⟩, Or.inr (Or.inl ⟨rfl, hab⟩), Or.inr (Or.inr ⟨rfl, hab⟩)]
          exact ⟨⟨(mem_rootTripleSetS1 hq).mpr ⟨ht1, ht2, ht3, c, hc0, htr'⟩, hd⟩, hΦ⟩
      rw [hfib, ncard_double_perms hab]
  have hT₁_card : T₁.ncard = 6 * {c : F | IsCharCubicCaseV hq c}.ncard := by
    refine ncard_eq_mul_of_fiber_ncard Φ 6 (fun t ⟨ht, hxy, hyz, hxz⟩ ↦ ?_) (fun c hc ↦ ?_)
    · obtain ⟨hx, hy, hz, c, hc0, htr⟩ := (mem_rootTripleSetS1 hq).mp ht
      have hc_eq : Φ t = c := (eq_pow_sqrtCard_of_isCharCubicRootTriple hq htr).symm
      rw [Set.mem_ofPred_eq, hc_eq]
      exact ⟨hc0, t.1, t.2.1, t.2.2, hxy, hyz, hxz, hx, hy, hz, htr⟩
    · obtain ⟨hc0, α, β, γ, hab, hbc, hac, hα, hβ, hγ, htr⟩ := hc
      have hfib : {t ∈ T₁ | Φ t = c} =
          {(α, β, γ), (α, γ, β), (β, α, γ), (β, γ, α), (γ, α, β), (γ, β, α)} := by
        ext t; simp only [Set.mem_sep_iff]
        refine ⟨fun ⟨⟨ht, _⟩, hΦ⟩ ↦ ?_, fun hmem ↦ ?_⟩
        · obtain ⟨_, _, _, c', _, htr'⟩ := (mem_rootTripleSetS1 hq).mp ht
          have hc' : c' = c := (eq_pow_sqrtCard_of_isCharCubicRootTriple hq htr').trans hΦ
          subst hc'
          exact multiset_triple_eq_distinct_iff.mp
            ((roots_charCubic_of_isCharCubicRootTriple hq htr').symm.trans
              (roots_charCubic_of_isCharCubicRootTriple hq htr))
        · have hm := multiset_triple_eq_distinct_iff.mpr hmem
          have htr' := isCharCubicRootTriple_of_multiset_eq hq htr hm
          have hΦ : Φ t = c := (eq_pow_sqrtCard_of_isCharCubicRootTriple hq htr').symm
          have ht1 : t.1 ^ (sqrtCard F + 1) = 1 := hpow_mem hα hβ hγ (by rw [← hm]; simp)
          have ht2 : t.2.1 ^ (sqrtCard F + 1) = 1 := hpow_mem hα hβ hγ (by rw [← hm]; simp)
          have ht3 : t.2.2 ^ (sqrtCard F + 1) = 1 := hpow_mem hα hβ hγ (by rw [← hm]; simp)
          have hnd : ({t.1, t.2.1, t.2.2} : Multiset F).Nodup := by
            rw [hm]; simp [Multiset.insert_eq_cons, Multiset.nodup_cons, hab, hbc, hac]
          simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
            Multiset.mem_singleton, not_or, Multiset.nodup_singleton, and_true] at hnd
          exact ⟨⟨(mem_rootTripleSetS1 hq).mpr ⟨ht1, ht2, ht3, c, hc0, htr'⟩,
            hnd.1.1, hnd.2, hnd.1.2⟩, hΦ⟩
      rw [hfib, ncard_distinct_perms hab hbc hac]
  obtain ⟨hs10, hs11, hs12⟩ := ncard_rootTripleSetS1 hq
  have hsq := sqrtCard_sq hq
  have h2 := two_le_sqrtCard hq
  have hle_q : sqrtCard F + 2 ≤ Fintype.card F := by nlinarith
  have hT₃_ne0 : sqrtCard F % 3 ≠ 0 → T₃.ncard = 1 := fun hm ↦ by
    have hp3 : ringChar F ≠ 3 := mt (sqrtCard_mod_three_eq_zero_iff hq).mpr hm
    have hc3 : (3 : F) ≠ 0 := three_ne_zero_of_char_ne_three hq hp3
    have hset : T₃ = {(1, 1, 1)} := by
      ext ⟨x, y, z⟩
      rw [Set.mem_sep_iff, mem_rootTripleSetS1, Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq]
      refine ⟨fun ⟨⟨_, _, _, c, hc0, htr⟩, hxy, hyz⟩ ↦ ?_, ?_⟩
      · dsimp only at htr hxy hyz; subst hxy; subst hyz
        rw [isCharCubicRootTriple_def] at htr
        have hcube : (Polynomial.X - Polynomial.C x) ^ 3 = charCubic hq c := by rw [htr]; ring
        obtain ⟨_, hx1, _⟩ := (exists_triple_root_charCubic_iff hq hc0).mp hcube
        exact ⟨hx1, hx1, hx1⟩
      · rintro ⟨rfl, rfl, rfl⟩
        have hcube := ((exists_triple_root_charCubic_iff hq hc3).mpr ⟨hp3, rfl, rfl⟩).symm
        exact ⟨⟨one_pow _, one_pow _, one_pow _, 3, hc3,
          isCharCubicRootTriple_of_cube_eq hq hcube⟩, rfl, rfl⟩
    rw [hset, Set.ncard_singleton]
  refine ⟨fun hm0 ↦ ?_, fun hm1 ↦ ?_, fun hm2 ↦ ?_⟩
  · have hp3 : ringChar F = 3 := (sqrtCard_mod_three_eq_zero_iff hq).mp hm0
    have hT₃_0 : T₃.ncard = 0 := by
      have hset : T₃ = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro ⟨x, y, z⟩ hmem
        rw [Set.mem_sep_iff, mem_rootTripleSetS1] at hmem
        obtain ⟨⟨_, _, _, c, hc0, htr⟩, hxy, hyz⟩ := hmem
        dsimp only at htr hxy hyz; subst hxy; subst hyz
        rw [isCharCubicRootTriple_def] at htr
        have hcube : (Polynomial.X - Polynomial.C x) ^ 3 = charCubic hq c := by rw [htr]; ring
        exact ((exists_triple_root_charCubic_iff hq hc0).mp hcube).1 hp3
      rw [hset, Set.ncard_empty]
    have h := hs10 hm0; rw [hsum, hT₃_0, hT₂_card, hT₁_card] at h; omega
  · have h := hs11 hm1; rw [hsum, hT₃_ne0 (by omega), hT₂_card, hT₁_card] at h; omega
  · have h := hs12 hm2; rw [hsum, hT₃_ne0 (by omega), hT₂_card, hT₁_card] at h; omega

/-- Enumeration of Cases II, IV, and V when `sqrtCard F % 3 = 0`. -/
theorem charCubic_enum_mod_three_eq_zero (hq : IsSquare (Fintype.card F))
    (hmod : sqrtCard F % 3 = 0) :
    {c : F | IsCharCubicCaseII hq c} = ∅ ∧
    {c : F | IsCharCubicCaseII hq c}.ncard = 0 ∧
    {c : F | IsCharCubicCaseIV hq c}.ncard = sqrtCard F ∧
    6 ∣ Fintype.card F - sqrtCard F ∧
    {c : F | IsCharCubicCaseV hq c}.ncard = (Fintype.card F - sqrtCard F) / 6 := by
  obtain ⟨hII_set, hII_card⟩ := setOf_isCharCubicCaseII_of_mod_three_eq_zero hq hmod
  have h6 := (six_mul_ncard_isCharCubicCaseV hq).1 hmod
  exact ⟨hII_set, hII_card, ncard_isCharCubicCaseIV hq, ⟨_, h6.symm⟩, by omega⟩

/-- Enumeration of Cases II, IV, and V when `sqrtCard F % 3 = 1`. -/
theorem charCubic_enum_mod_three_eq_one (hq : IsSquare (Fintype.card F))
    (hmod : sqrtCard F % 3 = 1) :
    {c : F | IsCharCubicCaseII hq c} = {(3 : F)} ∧
    charCubic hq 3 = (Polynomial.X - Polynomial.C 1) ^ 3 ∧
    {c : F | IsCharCubicCaseII hq c}.ncard = 1 ∧
    {c : F | IsCharCubicCaseIV hq c}.ncard = sqrtCard F ∧
    6 ∣ Fintype.card F - sqrtCard F ∧
    {c : F | IsCharCubicCaseV hq c}.ncard = (Fintype.card F - sqrtCard F) / 6 := by
  obtain ⟨hII_set, hcube, hII_card⟩ :=
    setOf_isCharCubicCaseII_of_mod_three_ne_zero hq (by omega)
  have h6 := (six_mul_ncard_isCharCubicCaseV hq).2.1 hmod
  exact ⟨hII_set, hcube, hII_card, ncard_isCharCubicCaseIV hq, ⟨_, h6.symm⟩, by omega⟩

/-- Enumeration of Cases II, IV, and V when `sqrtCard F % 3 = 2`. -/
theorem charCubic_enum_mod_three_eq_two (hq : IsSquare (Fintype.card F))
    (hmod : sqrtCard F % 3 = 2) :
    {c : F | IsCharCubicCaseII hq c} = {(3 : F)} ∧
    charCubic hq 3 = (Polynomial.X - Polynomial.C 1) ^ 3 ∧
    {c : F | IsCharCubicCaseII hq c}.ncard = 1 ∧
    {c : F | IsCharCubicCaseIV hq c}.ncard = sqrtCard F ∧
    6 ∣ Fintype.card F - sqrtCard F - 2 ∧
    {c : F | IsCharCubicCaseV hq c}.ncard = (Fintype.card F - sqrtCard F - 2) / 6 := by
  obtain ⟨hII_set, hcube, hII_card⟩ :=
    setOf_isCharCubicCaseII_of_mod_three_ne_zero hq (by omega)
  have h6 := (six_mul_ncard_isCharCubicCaseV hq).2.2 hmod
  exact ⟨hII_set, hcube, hII_card, ncard_isCharCubicCaseIV hq, ⟨_, h6.symm⟩, by omega⟩

private lemma two_mul_ncard_isCharCubicCaseIII (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 →
      2 * {c : F | IsCharCubicCaseIII hq c}.ncard = Fintype.card F - sqrtCard F - 2) ∧
    (sqrtCard F % 3 = 1 →
      2 * {c : F | IsCharCubicCaseIII hq c}.ncard = Fintype.card F - sqrtCard F - 4) ∧
    (sqrtCard F % 3 = 2 →
      2 * {c : F | IsCharCubicCaseIII hq c}.ncard = Fintype.card F - sqrtCard F - 2) := by
  classical
  let CT : Set (F × F × F) := {t | t.1 ^ (sqrtCard F + 1) = 1 ∧ t.2.1 ≠ t.2.2 ∧
    t.2.1 ^ sqrtCard F * t.2.2 = 1 ∧ ∃ c : F, c ≠ 0 ∧ IsCharCubicRootTriple hq c t.1 t.2.1 t.2.2}
  let Φ : F × F × F → F := fun t ↦ (t.1 + t.2.1 + t.2.2) ^ sqrtCard F
  have hnu : ∀ {β γ : F}, β ≠ γ → β ^ sqrtCard F * γ = 1 →
      β ^ (sqrtCard F + 1) ≠ 1 ∧ γ ^ (sqrtCard F + 1) ≠ 1 := by
    intro β γ hne hconj
    have hconj' : γ ^ sqrtCard F * β = 1 :=
      mul_comm β _ ▸ (pow_sqrtCard_mul_eq_one_iff_mul_pow_eq_one hq).mp hconj
    exact ⟨fun hβ ↦ hne (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hconj)
        (by rw [← pow_succ, hβ, hconj])),
      fun hγ ↦ hne.symm (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hconj')
        (by rw [← pow_succ, hγ, hconj']))⟩
  have hCT_two : CT.ncard = 2 * {c : F | IsCharCubicCaseIII hq c}.ncard := by
    refine ncard_eq_mul_of_fiber_ncard Φ 2 (fun t ⟨hα, hne, hconj, c, hc0, htr⟩ ↦ ?_)
      (fun c hc ↦ ?_)
    · obtain ⟨hβ_nu, hγ_nu⟩ := hnu hne hconj
      have hc_eq : Φ t = c := (eq_pow_sqrtCard_of_isCharCubicRootTriple hq htr).symm
      rw [Set.mem_ofPred_eq, hc_eq]
      exact ⟨hc0, t.1, t.2.1, t.2.2, fun h ↦ hβ_nu (h ▸ hα), hne, fun h ↦ hγ_nu (h ▸ hα),
        hα, hβ_nu, hγ_nu, hconj, htr⟩
    · obtain ⟨hc0, α, β, γ, _, hbc, _, hα, hβ_nu, hγ_nu, hconj, htr⟩ := hc
      have hfib : {t ∈ CT | Φ t = c} = {(α, β, γ), (α, γ, β)} := by
        ext t
        simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨⟨hx, _, _, c', _, htr'⟩, hΦ⟩ ↦ ?_, fun hmem ↦ ?_⟩
        · rcases t with ⟨x, y, z⟩
          dsimp only at hx htr' hΦ
          have hc' : c' = c := (eq_pow_sqrtCard_of_isCharCubicRootTriple hq htr').trans hΦ
          subst hc'
          have hm := (roots_charCubic_of_isCharCubicRootTriple hq htr').symm.trans
            (roots_charCubic_of_isCharCubicRootTriple hq htr)
          simp only [Multiset.insert_eq_cons] at hm
          have hx_mem : x ∈ (α ::ₘ β ::ₘ {γ} : Multiset F) := by
            rw [← hm]; exact Multiset.mem_cons_self _ _
          simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx_mem
          rcases hx_mem with rfl | rfl | rfl
          · rcases multiset_pair_eq_iff.mp ((Multiset.cons_inj_right _).mp hm) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [Or.inl rfl, Or.inr rfl]
          · exact absurd hx hβ_nu
          · exact absurd hx hγ_nu
        · rcases hmem with rfl | rfl
          · exact ⟨⟨hα, hbc, hconj, c, hc0, htr⟩,
              (eq_pow_sqrtCard_of_isCharCubicRootTriple hq htr).symm⟩
          · have htr' : IsCharCubicRootTriple hq c α γ β :=
              isCharCubicRootTriple_of_multiset_eq hq htr
                (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
            exact ⟨⟨hα, hbc.symm,
              mul_comm β _ ▸ (pow_sqrtCard_mul_eq_one_iff_mul_pow_eq_one hq).mp hconj,
              c, hc0, htr'⟩, (eq_pow_sqrtCard_of_isCharCubicRootTriple hq htr').symm⟩
      rw [hfib, Set.ncard_pair (by simp [hbc])]
  let Cgen : Set (F × F × F) := {t ∈ CT | t.2.1 + t.2.2 ≠ 1}
  let Cdeg : Set (F × F × F) := {t ∈ CT | t.2.1 + t.2.2 = 1}
  have hCT_part : CT = Cgen ∪ Cdeg := by
    ext t; simp only [Cgen, Cdeg, Set.mem_union, Set.mem_sep_iff]
    exact ⟨fun ht ↦ if hs : t.2.1 + t.2.2 = 1 then Or.inr ⟨ht, hs⟩ else Or.inl ⟨ht, hs⟩,
      fun h ↦ h.elim And.left And.left⟩
  have hCT_disj : Disjoint Cgen Cdeg := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  have hCT_sum : CT.ncard = Cgen.ncard + Cdeg.ncard := by
    rw [hCT_part, Set.ncard_union_eq hCT_disj]
  let ConjNe : Set (F × F) := {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 ≠ p.2}
  let ConjQ0 : Set (F × F) := {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧
    p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0}
  have hConjNe_card : ConjNe.ncard = Fintype.card F - sqrtCard F - 2 := by
    let ConjAll : Set (F × F) := {p : F × F | p.1 ^ sqrtCard F * p.2 = 1}
    let ConjEq : Set (F × F) := {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 = p.2}
    have hAll : ConjAll.ncard = Fintype.card F - 1 := by
      have hb : ConjAll.ncard = ((Set.univ : Set F) \ {0}).ncard :=
        Set.ncard_congr (fun p _ ↦ p.1)
          (fun p hp ↦ ⟨trivial, (pow_sqrtCard_mul_eq_one_iff_eq_inv.mp hp).1⟩)
          (fun p₁ p₂ hp₁ hp₂ heq ↦ Prod.ext heq (by
            rw [(pow_sqrtCard_mul_eq_one_iff_eq_inv.mp hp₁).2,
              (pow_sqrtCard_mul_eq_one_iff_eq_inv.mp hp₂).2, heq]))
          (fun β ⟨_, hβ0⟩ ↦ ⟨(β, (β ^ sqrtCard F)⁻¹),
            pow_sqrtCard_mul_eq_one_iff_eq_inv.mpr ⟨hβ0, rfl⟩, rfl⟩)
      rw [hb, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ (0 : F)), Set.ncard_univ,
        Nat.card_eq_fintype_card]
    have hEq : ConjEq.ncard = sqrtCard F + 1 := by
      have hb : ConjEq.ncard = {x : F | x ^ (sqrtCard F + 1) = 1}.ncard :=
        Set.ncard_congr (fun p _ ↦ p.1)
          (fun p ⟨hc, hbg⟩ ↦ by rw [Set.mem_ofPred_eq, pow_succ]; rwa [← hbg] at hc)
          (fun p₁ p₂ hp₁ hp₂ heq ↦ Prod.ext heq (hp₁.2.symm.trans (heq.trans hp₂.2)))
          (fun β hβ ↦ ⟨(β, β), ⟨by rwa [← pow_succ], rfl⟩, rfl⟩)
      rw [hb, ncard_pow_sqrtCard_add_one_eq_one hq]
    have hdiff : ConjNe = ConjAll \ ConjEq := by
      ext p; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, h3⟩ ↦ h2 h3⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 ⟨h1, h3⟩⟩⟩
    have hsub : ConjEq ⊆ ConjAll := fun _ hp ↦ hp.1
    have h4 := four_le_card hq
    rw [hdiff, Set.ncard_sdiff hsub, hAll, hEq]; omega
  have hCgen_bij : Cgen.ncard = (ConjNe \ ConjQ0).ncard := by
    refine Set.ncard_congr (fun t _ ↦ (t.2.1, t.2.2))
      (fun ⟨α, β, γ⟩ ⟨⟨_, hne, hconj, c, hc0, htr⟩, hsum⟩ ↦ ?_)
      (fun ⟨α₁, β₁, γ₁⟩ ⟨α₂, β₂, γ₂⟩ ⟨⟨_, _, hconj₁, c₁, hc₁, htr₁⟩, hs₁⟩
          ⟨⟨_, _, hconj₂, c₂, hc₂, htr₂⟩, hs₂⟩ heq ↦ ?_)
      (fun ⟨β, γ⟩ ⟨⟨hconj, hne⟩, hnotQ⟩ ↦ ?_)
    · obtain ⟨hquad, _, _⟩ := (isCharCubicRootTriple_of_conj_ne_one hq hconj hsum).2 hc0 htr
      exact ⟨⟨hconj, hne⟩, fun hq0 ↦ hquad hq0.2⟩
    · dsimp only at heq hconj₁ htr₁ hs₁ hconj₂ htr₂ hs₂
      obtain ⟨hb, hg⟩ := Prod.mk.inj heq; subst hb; subst hg
      have hα₁ := ((isCharCubicRootTriple_of_conj_ne_one hq hconj₁ hs₁).2 hc₁ htr₁).2.1
      have hα₂ := ((isCharCubicRootTriple_of_conj_ne_one hq hconj₂ hs₂).2 hc₂ htr₂).2.1
      exact Prod.ext (hα₁.trans hα₂.symm) rfl
    · dsimp only at hconj hne hnotQ
      have hquad : β ^ 2 + β * γ + γ ^ 2 ≠ 0 := fun h0 ↦ hnotQ ⟨hconj, h0⟩
      have hsum : β + γ ≠ 1 := fun hs ↦ hquad (by
        have hp := (mem_halfSubfield_of_pow_sqrtCard_mul_eq_one_of_add_eq_one hq hconj hs).1
        linear_combination (β + γ + 1) * hs - hp)
      obtain ⟨hc0, hα_pow, htr⟩ := (isCharCubicRootTriple_of_conj_ne_one hq hconj hsum).1 hquad
      exact ⟨((β + γ - β * γ) / (β + γ - 1), β, γ),
        ⟨⟨hα_pow, hne, hconj, _, hc0, htr⟩, hsum⟩, rfl⟩
  let Adeg : Set F := (fun c : F ↦ c ^ (sqrtCard F - 1)) ''
    {c : F | c ^ sqrtCard F - c ^ (sqrtCard F - 1) - 1 = 0}
  have hAdeg_card : Adeg.ncard = sqrtCard F := by
    have hinj : Set.InjOn (fun c : F ↦ c ^ (sqrtCard F - 1))
        {c : F | c ^ sqrtCard F - c ^ (sqrtCard F - 1) - 1 = 0} := by
      intro c₁ hc₁ c₂ hc₂ heq
      rw [Set.mem_ofPred_eq] at hc₁ hc₂
      have hcr : c₁ ^ sqrtCard F = c₂ ^ sqrtCard F := by linear_combination hc₁ - hc₂ + heq
      rw [← pow_sqrtCard_pow_sqrtCard hq c₁, ← pow_sqrtCard_pow_sqrtCard hq c₂, hcr]
    rw [hinj.ncard_image, ncard_pow_sqrtCard_sub_pow_sub_one_sub_one_eq_zero hq]
  let Pdeg : Set (F × F) := {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 + p.2 = 1 ∧ p.1 ≠ p.2}
  have hCdeg_card : Cdeg.ncard = sqrtCard F * Pdeg.ncard := by
    rw [← hAdeg_card, ← Set.ncard_prod]
    refine Set.ncard_congr (fun t _ ↦ (t.1, (t.2.1, t.2.2)))
      (fun ⟨α, β, γ⟩ ⟨⟨_, hne, hconj, c, hc0, htr⟩, hs⟩ ↦ ?_)
      (fun _ _ _ _ heq ↦ Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj heq).2)
      (fun ⟨α, ⟨β, γ⟩⟩ ⟨⟨c, hc_eq, hαc⟩, ⟨hconj, hs, hne⟩⟩ ↦ ?_)
    · obtain ⟨hc_eq, hαc⟩ :=
        (isCharCubicRootTriple_of_conj_add_eq_one hq hconj hs).2.2.2.2 hc0 htr
      exact ⟨⟨c, hc_eq, hαc.symm⟩, ⟨hconj, hs, hne⟩⟩
    · dsimp only at hαc hconj hs hne; subst hαc
      obtain ⟨hc0, hcp, htr⟩ :=
        (isCharCubicRootTriple_of_conj_add_eq_one hq hconj hs).2.2.2.1 hc_eq
      exact ⟨(c ^ (sqrtCard F - 1), β, γ), ⟨⟨hcp, hne, hconj, c, hc0, htr⟩, hs⟩, rfl⟩
  obtain ⟨hq0, hq2, hq1⟩ := pair_conj_quad_eq_zero_ncard hq
  obtain ⟨ha0, ha1, ha2⟩ := pair_conj_add_eq_one_ncard hq
  rw [← hCT_two, hCT_sum, hCgen_bij, hCdeg_card]
  refine ⟨fun hm0 ↦ ?_, fun hm1 ↦ ?_, fun hm2 ↦ ?_⟩
  · have hdiff_eq : ConjNe \ ConjQ0 = ConjNe := by
      ext ⟨β, γ⟩
      exact ⟨And.left,
        fun ⟨hc, hne⟩ ↦ ⟨⟨hc, hne⟩, fun ⟨_, h0⟩ ↦ hne (((hq0 hm0).1 β γ hc).mp h0).1⟩⟩
    have hPdeg0 : Pdeg = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro ⟨β, γ⟩ ⟨hc, hs, hne⟩
      have hmem : (β, γ) ∈ ({(2, 2)} : Set (F × F)) := (ha0 hm0).1 ▸ ⟨hc, hs⟩
      rcases Set.mem_singleton_iff.mp hmem with ⟨⟩; exact hne rfl
    rw [hdiff_eq, hConjNe_card, hPdeg0, Set.ncard_empty, mul_zero, add_zero]
  · have hp3 : ringChar F ≠ 3 := mt (sqrtCard_mod_three_eq_zero_iff hq).mpr (by omega)
    have h3 : (3 : F) ≠ 0 := three_ne_zero_of_char_ne_three hq hp3
    have hsub : ConjQ0 ⊆ ConjNe := by
      rintro ⟨β, γ⟩ ⟨hc, h0⟩
      refine ⟨hc, fun hbg ↦ ?_⟩
      dsimp only at hc h0 hbg; subst hbg
      have hβ0 : β ≠ 0 := (pow_sqrtCard_mul_eq_one_iff_eq_inv.mp hc).1
      exact mul_ne_zero h3 (pow_ne_zero 2 hβ0) (by linear_combination h0)
    have hPdeg_eq : Pdeg = {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 + p.2 = 1} := by
      ext ⟨β, γ⟩
      refine ⟨fun ⟨hc, hs, _⟩ ↦ ⟨hc, hs⟩, fun ⟨hc, hs⟩ ↦ ⟨hc, hs, fun hbg ↦ ?_⟩⟩
      change β ^ sqrtCard F * γ = 1 at hc; change β + γ = 1 at hs
      change β = γ at hbg; subst hbg
      have hp : β * β = 1 :=
        (mem_halfSubfield_of_pow_sqrtCard_mul_eq_one_of_add_eq_one hq hc hs).1
      exact h3 (by linear_combination (β + β + 1) * hs - 4 * hp)
    have hr4 : 4 ≤ sqrtCard F := by have := two_le_sqrtCard hq; omega
    have hq_ge : 3 * sqrtCard F + 4 ≤ Fintype.card F := by rw [← sqrtCard_sq hq]; nlinarith
    rw [Set.ncard_sdiff hsub, hConjNe_card, (hq1 hm1).2, hPdeg_eq, (ha1 hm1).2]; omega
  · have hQ0 : ConjQ0 = ∅ := (hq2 hm2).1
    have hdiff_eq : ConjNe \ ConjQ0 = ConjNe := by rw [hQ0, Set.sdiff_empty]
    have hPdeg0 : Pdeg = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro ⟨β, γ⟩ ⟨hc, hs, _⟩
      have he := (ha2 hm2).1
      exact Set.notMem_empty (β, γ) (he ▸ ⟨hc, hs⟩)
    rw [hdiff_eq, hConjNe_card, hPdeg0, Set.ncard_empty, mul_zero, add_zero]

/-- Exact divisibility and cardinality of Case III across all residue classes of `sqrtCard F`
modulo `3`. -/
theorem ncard_isCharCubicCaseIII (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 →
      2 ∣ Fintype.card F - sqrtCard F - 2 ∧
      {c : F | IsCharCubicCaseIII hq c}.ncard = (Fintype.card F - sqrtCard F - 2) / 2) ∧
    (sqrtCard F % 3 = 1 →
      2 ∣ Fintype.card F - sqrtCard F - 4 ∧
      {c : F | IsCharCubicCaseIII hq c}.ncard = (Fintype.card F - sqrtCard F - 4) / 2) ∧
    (sqrtCard F % 3 = 2 →
      2 ∣ Fintype.card F - sqrtCard F - 2 ∧
      {c : F | IsCharCubicCaseIII hq c}.ncard = (Fintype.card F - sqrtCard F - 2) / 2) := by
  obtain ⟨h0, h1, h2⟩ := two_mul_ncard_isCharCubicCaseIII hq
  exact ⟨fun hm0 ↦ ⟨⟨_, (h0 hm0).symm⟩, by have := h0 hm0; omega⟩,
    fun hm1 ↦ ⟨⟨_, (h1 hm1).symm⟩, by have := h1 hm1; omega⟩,
    fun hm2 ↦ ⟨⟨_, (h2 hm2).symm⟩, by have := h2 hm2; omega⟩⟩

private lemma sum_ncard_all_five_cases (hq : IsSquare (Fintype.card F)) :
    {c : F | IsCharCubicCaseI hq c}.ncard + {c : F | IsCharCubicCaseII hq c}.ncard +
      {c : F | IsCharCubicCaseIII hq c}.ncard + {c : F | IsCharCubicCaseIV hq c}.ncard +
      {c : F | IsCharCubicCaseV hq c}.ncard = Fintype.card F - 1 := by
  let S₁ := {c : F | IsCharCubicCaseI hq c}
  let S₂ := {c : F | IsCharCubicCaseII hq c}
  let S₃ := {c : F | IsCharCubicCaseIII hq c}
  let S₄ := {c : F | IsCharCubicCaseIV hq c}
  let S₅ := {c : F | IsCharCubicCaseV hq c}
  have hunion : S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ = (Set.univ : Set F) \ {0} := by
    ext c
    simp only [S₁, S₂, S₃, S₄, S₅, Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff,
      Set.mem_univ, Set.mem_singleton_iff, true_and]
    refine ⟨fun h ↦ ?_, fun hc ↦ ?_⟩
    · rcases h with (((h | h) | h) | h) | h <;> exact h.1
    · rcases charCubic_five_cases hq hc with h1 | h2 | h3 | h4 | h5
      exacts [Or.inl (Or.inl (Or.inl (Or.inl h1))), Or.inl (Or.inl (Or.inl (Or.inr h2))),
        Or.inl (Or.inl (Or.inr h3)), Or.inl (Or.inr h4), Or.inr h5]
  have hd12 : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun c h1 h2 ↦
    (charCubic_cases_pairwise_disjoint hq (c := c)).1 ⟨h1, h2⟩
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Set.disjoint_left.mpr fun c h12 h3 ↦ by
    have hd := charCubic_cases_pairwise_disjoint hq (c := c)
    exact h12.elim (fun h1 ↦ hd.2.1 ⟨h1, h3⟩) (fun h2 ↦ hd.2.2.2.2.1 ⟨h2, h3⟩)
  have hd1234 : Disjoint (S₁ ∪ S₂ ∪ S₃) S₄ := Set.disjoint_left.mpr fun c h123 h4 ↦ by
    have hd := charCubic_cases_pairwise_disjoint hq (c := c)
    rcases h123 with (h1 | h2) | h3
    exacts [hd.2.2.1 ⟨h1, h4⟩, hd.2.2.2.2.2.1 ⟨h2, h4⟩, hd.2.2.2.2.2.2.2.1 ⟨h3, h4⟩]
  have hd12345 : Disjoint (S₁ ∪ S₂ ∪ S₃ ∪ S₄) S₅ := Set.disjoint_left.mpr fun c h1234 h5 ↦ by
    have hd := charCubic_cases_pairwise_disjoint hq (c := c)
    rcases h1234 with ((h1 | h2) | h3) | h4
    exacts [hd.2.2.2.1 ⟨h1, h5⟩, hd.2.2.2.2.2.2.1 ⟨h2, h5⟩,
      hd.2.2.2.2.2.2.2.2.1 ⟨h3, h5⟩, hd.2.2.2.2.2.2.2.2.2 ⟨h4, h5⟩]
  have hcard : ((Set.univ : Set F) \ {0}).ncard = Fintype.card F - 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ (0 : F)), Set.ncard_univ,
      Nat.card_eq_fintype_card]
  rw [← hcard, ← hunion, Set.ncard_union_eq hd12345, Set.ncard_union_eq hd1234,
    Set.ncard_union_eq hd123, Set.ncard_union_eq hd12]

/-- Exact divisibility and cardinality of Case I (irreducible characteristic cubics) across all
residue classes of `sqrtCard F` modulo `3`. -/
theorem ncard_isCharCubicCaseI (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 →
      3 ∣ Fintype.card F - sqrtCard F ∧
      {c : F | IsCharCubicCaseI hq c}.ncard = (Fintype.card F - sqrtCard F) / 3) ∧
    (sqrtCard F % 3 = 1 →
      3 ∣ Fintype.card F - sqrtCard F ∧
      {c : F | IsCharCubicCaseI hq c}.ncard = (Fintype.card F - sqrtCard F) / 3) ∧
    (sqrtCard F % 3 = 2 →
      3 ∣ Fintype.card F - sqrtCard F - 2 ∧
      {c : F | IsCharCubicCaseI hq c}.ncard = (Fintype.card F - sqrtCard F - 2) / 3) := by
  have hsum := sum_ncard_all_five_cases hq
  have hIV := ncard_isCharCubicCaseIV hq
  obtain ⟨hv0, hv1, hv2⟩ := six_mul_ncard_isCharCubicCaseV hq
  obtain ⟨h3_0, h3_1, h3_2⟩ := two_mul_ncard_isCharCubicCaseIII hq
  have hsq := sqrtCard_sq hq
  have h2 := two_le_sqrtCard hq
  refine ⟨fun hm0 ↦ ?_, fun hm1 ↦ ?_, fun hm2 ↦ ?_⟩
  · have hII := (setOf_isCharCubicCaseII_of_mod_three_eq_zero hq hm0).2
    have hv := hv0 hm0; have hIII := h3_0 hm0
    have hq_ge : sqrtCard F + 2 ≤ Fintype.card F := by nlinarith
    have hmul3 : 3 * {c : F | IsCharCubicCaseI hq c}.ncard = Fintype.card F - sqrtCard F := by
      omega
    exact ⟨⟨_, hmul3.symm⟩, by omega⟩
  · have hII := (setOf_isCharCubicCaseII_of_mod_three_ne_zero hq (by omega)).2.2
    have hv := hv1 hm1; have hIII := h3_1 hm1
    have hr4 : 4 ≤ sqrtCard F := by omega
    have hq_ge : sqrtCard F + 4 ≤ Fintype.card F := by nlinarith
    have hmul3 : 3 * {c : F | IsCharCubicCaseI hq c}.ncard = Fintype.card F - sqrtCard F := by
      omega
    exact ⟨⟨_, hmul3.symm⟩, by omega⟩
  · have hII := (setOf_isCharCubicCaseII_of_mod_three_ne_zero hq (by omega)).2.2
    have hv := hv2 hm2; have hIII := h3_2 hm2
    have hq_ge : sqrtCard F + 2 ≤ Fintype.card F := by nlinarith
    have hmul3 : 3 * {c : F | IsCharCubicCaseI hq c}.ncard =
        Fintype.card F - sqrtCard F - 2 := by omega
    exact ⟨⟨_, hmul3.symm⟩, by omega⟩

/-- Complete polynomial-set cardinality table for `charCubic hq '' {c | IsCharCubicCase* hq c}`
across all five cases and all residue classes of `sqrtCard F` modulo `3`. -/
theorem ncard_charCubic_cases_summary (hq : IsSquare (Fintype.card F)) :
    (charCubic hq '' {c : F | IsCharCubicCaseI hq c}).ncard =
      (if sqrtCard F % 3 = 2 then (Fintype.card F - sqrtCard F - 2) / 3
        else (Fintype.card F - sqrtCard F) / 3) ∧
    (charCubic hq '' {c : F | IsCharCubicCaseII hq c}).ncard =
      (if sqrtCard F % 3 = 0 then 0 else 1) ∧
    (charCubic hq '' {c : F | IsCharCubicCaseIII hq c}).ncard =
      (if sqrtCard F % 3 = 1 then (Fintype.card F - sqrtCard F - 4) / 2
        else (Fintype.card F - sqrtCard F - 2) / 2) ∧
    (charCubic hq '' {c : F | IsCharCubicCaseIV hq c}).ncard = sqrtCard F ∧
    (charCubic hq '' {c : F | IsCharCubicCaseV hq c}).ncard =
      (if sqrtCard F % 3 = 2 then (Fintype.card F - sqrtCard F - 2) / 6
        else (Fintype.card F - sqrtCard F) / 6) := by
  simp only [ncard_image_charCubic_eq]
  obtain ⟨hI0, hI1, hI2⟩ := ncard_isCharCubicCaseI hq
  obtain ⟨hIII0, hIII1, hIII2⟩ := ncard_isCharCubicCaseIII hq
  rcases (by omega : sqrtCard F % 3 = 0 ∨ sqrtCard F % 3 = 1 ∨ sqrtCard F % 3 = 2) with
    hm0 | hm1 | hm2
  · obtain ⟨_, hII, hIV, _, hV⟩ := charCubic_enum_mod_three_eq_zero hq hm0
    rw [(hI0 hm0).2, hII, (hIII0 hm0).2, hIV, hV]; simp [hm0]
  · obtain ⟨_, _, hII, hIV, _, hV⟩ := charCubic_enum_mod_three_eq_one hq hm1
    rw [(hI1 hm1).2, hII, (hIII1 hm1).2, hIV, hV]; simp [hm1]
  · obtain ⟨_, _, hII, hIV, _, hV⟩ := charCubic_enum_mod_three_eq_two hq hm2
    rw [(hI2 hm2).2, hII, (hIII2 hm2).2, hIV, hV]; simp [hm2]

end Enumeration

end Papers.arxiv_2610_09672
