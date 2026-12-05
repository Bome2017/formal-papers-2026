module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Kai Wang and Guodong Zhou, "A Symmetric Counterexample to
the Snashall--Solberg Conjecture", arXiv:2608.17706 (2026-08-18),
https://arxiv.org/abs/2608.17706. Original paper copyright (c) 2026 Kai Wang
and Guodong Zhou, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2608_17706/README.md. -/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Tactic.FinCases

/-!
# Target graded algebras for the Xu--Snashall Hochschild cohomology ring

This file formalizes the two commutative graded `K`-algebras appearing in the description of
`HH*(A) / N` for the Xu--Snashall algebra `A` over a field `K`:

* `K ⊕ K[x, y] y` (in characteristic `2`), realized as the subalgebra
  `xuSnashallTargetCharTwoSubalgebra K` of `MvPolynomial (Fin 2) K` with `x = X 0` (`polyX K`)
  and `y = X 1` (`polyY K`);
* `K ⊕ K[x^2, y^2] y^2` (in characteristic `≠ 2`), realized as the subalgebra
  `xuSnashallTargetCharNeTwoSubalgebra K` of `MvPolynomial (Fin 2) K`.

Both subalgebras are equipped with their internal `ℤ`-gradings (`GradedAlgebra`) induced by total
polynomial degree (so `y` has degree `1` and `xy` has degree `2` in `K ⊕ K[x, y] y`, while `y^2`
has degree `2` and `x^2 y^2` has degree `4` in `K ⊕ K[x^2, y^2] y^2`), reducedness, and direct
proofs that neither algebra is finitely generated (`¬ Algebra.FiniteType`) or Noetherian
(`¬ IsNoetherianRing`) over any nontrivial commutative semiring `K`. All results hold under
standard Lean axioms.

## Source correspondence

`Counterexample.tex` (`arXiv:2608.17706`), Section 1, Theorem A
(, lines 86--103): target graded algebras `K ⊕ K[x, y] y` and
`K ⊕ K[x^2, y^2] y^2`, degree assignments for `y` and `xy`, and non-Noetherianness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17706

open scoped DirectSum

/-! ### Polynomial variables and exponent helpers -/

/-- The first polynomial variable `x = X 0` in `MvPolynomial (Fin 2) K`. -/
noncomputable def polyX (K : Type*) [CommSemiring K] : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 0

/-- The second polynomial variable `y = X 1` in `MvPolynomial (Fin 2) K`. -/
noncomputable def polyY (K : Type*) [CommSemiring K] : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 1

/-- Definitional unfolding of `polyX`. -/
theorem polyX_def (K : Type*) [CommSemiring K] : polyX K = MvPolynomial.X 0 := by
  rfl

/-- Definitional unfolding of `polyY`. -/
theorem polyY_def (K : Type*) [CommSemiring K] : polyY K = MvPolynomial.X 1 := by
  rfl

private theorem eq_zero_of_mem_support_C {K : Type*} [CommSemiring K] {r : K} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (MvPolynomial.C (σ := Fin 2) r).support) : m = 0 := by
  have hne := MvPolynomial.mem_support_iff.1 hm
  rw [MvPolynomial.coeff_C] at hne
  split_ifs at hne with h
  · exact h.symm
  · exact absurd rfl hne

private theorem fin2_eq_single_zero_of_apply_one_eq_zero {m : Fin 2 →₀ ℕ} (hm : m 1 = 0) :
    m = Finsupp.single 0 (m 0) := by
  ext i; fin_cases i <;> simp [hm]

private theorem fin2_eq_add_single (m : Fin 2 →₀ ℕ) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
  ext i; fin_cases i <;> simp

private theorem sum_filter_eq_zero_monomial {K : Type*} [CommSemiring K]
    (f : MvPolynomial (Fin 2) K) :
    (∑ m ∈ f.support with m = 0, MvPolynomial.monomial m (f.coeff m)) =
      algebraMap K (MvPolynomial (Fin 2) K) (f.coeff 0) := by
  by_cases h0 : (0 : Fin 2 →₀ ℕ) ∈ f.support
  · have hfilt : {m ∈ f.support | m = 0} = {0} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h0, h⟩⟩
    rw [hfilt, Finset.sum_singleton, MvPolynomial.monomial_zero', MvPolynomial.algebraMap_eq]
  · have hfilt : {m ∈ f.support | m = 0} = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hm heq ↦ h0 (heq ▸ hm)
    rw [hfilt, Finset.sum_empty, MvPolynomial.notMem_support_iff.1 h0, map_zero]

private theorem mem_support_even_of_mem_adjoin_sq {K : Type*} [CommSemiring K]
    {g : MvPolynomial (Fin 2) K}
    (hg : g ∈ Algebra.adjoin K {polyX K ^ 2, polyY K ^ 2}) :
    ∀ m ∈ g.support, Even (m 0) ∧ Even (m 1) := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl <;> intro m hm
    · rw [polyX_def, MvPolynomial.X_pow_eq_monomial] at hm
      have hm' := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
      subst hm'; simp
    · rw [polyY_def, MvPolynomial.X_pow_eq_monomial] at hm
      have hm' := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
      subst hm'; simp
  | algebraMap r =>
    intro m hm
    rw [MvPolynomial.algebraMap_eq] at hm
    rw [eq_zero_of_mem_support_C hm]
    simp
  | add x y _ _ hx hy =>
    intro m hm
    rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with hm | hm
    · exact hx m hm
    · exact hy m hm
  | mul x y _ _ hx hy =>
    intro m hm
    have hm' := MvPolynomial.support_mul x y hm
    rw [Finset.mem_add] at hm'
    rcases hm' with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    obtain ⟨h10, h11⟩ := hx m₁ hm₁
    obtain ⟨h20, h21⟩ := hy m₂ hm₂
    exact ⟨by simpa using h10.add h20, by simpa using h11.add h21⟩

/-! ### The characteristic-two target subalgebra `K ⊕ K[x, y] y` -/

/-- The `K`-subalgebra `K ⊕ K[x, y] y` of `MvPolynomial (Fin 2) K`, consisting of polynomials
whose non-constant monomials all have positive degree in `y = X 1`. -/
noncomputable def xuSnashallTargetCharTwoSubalgebra (K : Type*) [CommSemiring K] :
    Subalgebra K (MvPolynomial (Fin 2) K) where
  carrier := { f : MvPolynomial (Fin 2) K | ∀ m ∈ f.support, m = 0 ∨ 1 ≤ m 1 }
  zero_mem' m hm := by simp at hm
  one_mem' m hm := by
    rw [← MvPolynomial.C_1] at hm
    exact Or.inl (eq_zero_of_mem_support_C hm)
  add_mem' {f g} hf hg m hm := by
    rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with hm | hm
    · exact hf m hm
    · exact hg m hm
  mul_mem' {f g} hf hg m hm := by
    have hm' := MvPolynomial.support_mul f g hm
    rw [Finset.mem_add] at hm'
    rcases hm' with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    rcases hf m₁ hm₁ with rfl | h1
    · rcases hg m₂ hm₂ with rfl | h2
      · exact Or.inl (zero_add 0)
      · exact Or.inr (by simpa using h2)
    · right; simp only [Finsupp.coe_add, Pi.add_apply]; omega
  algebraMap_mem' r m hm :=
    Or.inl (eq_zero_of_mem_support_C (by simpa [MvPolynomial.algebraMap_eq] using hm))

/-- Carrier type for the characteristic-two target algebra `K ⊕ K[x, y] y`. -/
abbrev XuSnashallTargetCharTwo (K : Type*) [CommSemiring K] :=
  ↥(xuSnashallTargetCharTwoSubalgebra K)

/-- Membership in `xuSnashallTargetCharTwoSubalgebra K` in terms of monomial supports. -/
theorem mem_xuSnashallTargetCharTwoSubalgebra_iff_support {K : Type*} [CommSemiring K]
    {f : MvPolynomial (Fin 2) K} :
    f ∈ xuSnashallTargetCharTwoSubalgebra K ↔ ∀ m ∈ f.support, m = 0 ∨ 1 ≤ m 1 := by
  rfl

/-- Membership in `xuSnashallTargetCharTwoSubalgebra K` holds iff no pure nonzero power `x^p`
appears in `f`. -/
theorem mem_xuSnashallTargetCharTwoSubalgebra_iff_coeff {K : Type*} [CommSemiring K]
    {f : MvPolynomial (Fin 2) K} :
    f ∈ xuSnashallTargetCharTwoSubalgebra K ↔
      ∀ p : ℕ, p ≠ 0 → f.coeff (Finsupp.single (0 : Fin 2) p) = 0 := by
  rw [mem_xuSnashallTargetCharTwoSubalgebra_iff_support]
  constructor
  · intro hf p hp
    by_contra hcoeff
    rcases hf _ (MvPolynomial.mem_support_iff.2 hcoeff) with h0 | h1
    · have h0' := DFunLike.congr_fun h0 0
      simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at h0'
      exact hp h0'
    · simp at h1
  · intro hcoeff m hm
    by_cases hm1 : 1 ≤ m 1
    · exact Or.inr hm1
    · left
      have hm10 : m 1 = 0 := by omega
      by_cases hm0 : m 0 = 0
      · rw [fin2_eq_single_zero_of_apply_one_eq_zero hm10, hm0, Finsupp.single_zero]
      · exfalso
        have hmem := hm
        rw [fin2_eq_single_zero_of_apply_one_eq_zero hm10] at hmem
        exact MvPolynomial.mem_support_iff.1 hmem (hcoeff (m 0) hm0)

/-- Direct-sum decomposition `K ⊕ K[x, y] y` characterizing membership in
`xuSnashallTargetCharTwoSubalgebra K`. -/
theorem mem_xuSnashallTargetCharTwoSubalgebra_iff_decomp {K : Type*} [CommSemiring K]
    {f : MvPolynomial (Fin 2) K} :
    f ∈ xuSnashallTargetCharTwoSubalgebra K ↔
      ∃ (c : K) (g : MvPolynomial (Fin 2) K), f = algebraMap K _ c + g * polyY K := by
  constructor
  · intro hf
    rw [mem_xuSnashallTargetCharTwoSubalgebra_iff_support] at hf
    refine ⟨f.coeff 0,
      ∑ m ∈ f.support with m ≠ 0,
        MvPolynomial.monomial (m - Finsupp.single 1 1) (f.coeff m), ?_⟩
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff f]
    rw [← Finset.sum_filter_add_sum_filter_not f.support (fun m ↦ m = 0),
      sum_filter_eq_zero_monomial]
    congr 1
    rw [Finset.sum_mul, polyY_def]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_filter] at hm
    rcases hf m hm.1 with h0 | h1
    · exact absurd h0 hm.2
    · have hle : Finsupp.single (1 : Fin 2) 1 ≤ m := by
        intro i; fin_cases i <;> simp [h1]
      rw [← pow_one (MvPolynomial.X 1 : MvPolynomial (Fin 2) K),
        ← MvPolynomial.monomial_add_single, tsub_add_cancel_of_le hle]
  · rintro ⟨c, g, rfl⟩
    refine (xuSnashallTargetCharTwoSubalgebra K).add_mem
      ((xuSnashallTargetCharTwoSubalgebra K).algebraMap_mem c) ?_
    rw [mem_xuSnashallTargetCharTwoSubalgebra_iff_support]
    intro m hm
    right
    rw [polyY_def, MvPolynomial.support_mul_X, Finset.mem_map] at hm
    rcases hm with ⟨m₀, _, rfl⟩
    simp

/-- Uniqueness of the direct-sum decomposition in `K ⊕ K[x, y] y`. -/
theorem decomp_unique_xuSnashallTargetCharTwo {K : Type*} [CommSemiring K]
    {c₁ c₂ : K} {g₁ g₂ : MvPolynomial (Fin 2) K}
    (h : algebraMap K _ c₁ + g₁ * polyY K = algebraMap K _ c₂ + g₂ * polyY K) :
    c₁ = c₂ ∧ g₁ * polyY K = g₂ * polyY K := by
  have hc : c₁ = c₂ := by
    have h0 := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff 0) h
    simpa [polyY_def, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_mul_X'] using h0
  have hg : g₁ = g₂ := by
    ext m
    have hm := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (m + Finsupp.single 1 1)) h
    have hne : m + Finsupp.single (1 : Fin 2) 1 ≠ 0 := by
      intro h0
      have h1 := DFunLike.congr_fun h0 1
      simp at h1
    simpa [polyY_def, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_of_ne_zero hne,
      MvPolynomial.coeff_mul_X] using hm
  exact ⟨hc, congrArg (· * polyY K) hg⟩

/-- Directness of `K ⊕ K[x, y] y`: constants and multiples of `y` intersect only at `0`. -/
theorem eq_zero_of_algebraMap_eq_mul_polyY {K : Type*} [CommSemiring K]
    {c : K} {g : MvPolynomial (Fin 2) K} (h : algebraMap K _ c = g * polyY K) :
    c = 0 ∧ g * polyY K = 0 := by
  have h' : algebraMap K _ c + (0 : MvPolynomial (Fin 2) K) * polyY K =
      algebraMap K _ 0 + g * polyY K := by simpa using h
  obtain ⟨hc, hg⟩ := decomp_unique_xuSnashallTargetCharTwo h'
  exact ⟨hc, by simpa using hg.symm⟩

/-- Monomial `x^p y^q` (`q ≥ 1`) as an element of `XuSnashallTargetCharTwo K`. -/
noncomputable def targetCharTwoMonomial (K : Type*) [CommSemiring K] (p q : ℕ) (hq : 1 ≤ q) :
    XuSnashallTargetCharTwo K :=
  ⟨polyX K ^ p * polyY K ^ q, by
    rw [mem_xuSnashallTargetCharTwoSubalgebra_iff_support]
    intro m hm
    rw [polyX_def, polyY_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one] at hm
    have hm' := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
    subst hm'
    right; simpa using hq⟩

/-- Definitional unfolding of `targetCharTwoMonomial`. -/
theorem targetCharTwoMonomial_def (K : Type*) [CommSemiring K] (p q : ℕ) (hq : 1 ≤ q) :
    (targetCharTwoMonomial K p q hq : MvPolynomial (Fin 2) K) = polyX K ^ p * polyY K ^ q := by
  rfl

/-- Coercion of `targetCharTwoMonomial K p q hq` to `MvPolynomial (Fin 2) K`. -/
@[simp]
theorem coe_targetCharTwoMonomial (K : Type*) [CommSemiring K] (p q : ℕ) (hq : 1 ≤ q) :
    ((targetCharTwoMonomial K p q hq : XuSnashallTargetCharTwo K) : MvPolynomial (Fin 2) K) =
      polyX K ^ p * polyY K ^ q := by
  rfl

/-- The degree-`1` generator `y` in `XuSnashallTargetCharTwo K`. -/
noncomputable def targetCharTwoY (K : Type*) [CommSemiring K] : XuSnashallTargetCharTwo K :=
  targetCharTwoMonomial K 0 1 le_rfl

/-- Definitional unfolding of `targetCharTwoY`. -/
theorem targetCharTwoY_def (K : Type*) [CommSemiring K] :
    targetCharTwoY K = targetCharTwoMonomial K 0 1 le_rfl := by
  rfl

/-- Coercion of `targetCharTwoY K` to `MvPolynomial (Fin 2) K`. -/
@[simp]
theorem coe_targetCharTwoY (K : Type*) [CommSemiring K] :
    ((targetCharTwoY K : XuSnashallTargetCharTwo K) : MvPolynomial (Fin 2) K) = polyY K := by
  simp [targetCharTwoY_def]

/-- The degree-`2` element `x * y` in `XuSnashallTargetCharTwo K`. -/
noncomputable def targetCharTwoXY (K : Type*) [CommSemiring K] : XuSnashallTargetCharTwo K :=
  targetCharTwoMonomial K 1 1 le_rfl

/-- Definitional unfolding of `targetCharTwoXY`. -/
theorem targetCharTwoXY_def (K : Type*) [CommSemiring K] :
    targetCharTwoXY K = targetCharTwoMonomial K 1 1 le_rfl := by
  rfl

/-- Coercion of `targetCharTwoXY K` to `MvPolynomial (Fin 2) K`. -/
@[simp]
theorem coe_targetCharTwoXY (K : Type*) [CommSemiring K] :
    ((targetCharTwoXY K : XuSnashallTargetCharTwo K) : MvPolynomial (Fin 2) K) =
      polyX K * polyY K := by
  simp [targetCharTwoXY_def]

/-! ### The non-characteristic-two target subalgebra `K ⊕ K[x^2, y^2] y^2` -/

/-- The `K`-subalgebra `K ⊕ K[x^2, y^2] y^2` of `MvPolynomial (Fin 2) K`, consisting of
polynomials whose non-constant monomials have even exponents in `x = X 0` and `y = X 1` and
exponent at least `2` in `y`. -/
noncomputable def xuSnashallTargetCharNeTwoSubalgebra (K : Type*) [CommSemiring K] :
    Subalgebra K (MvPolynomial (Fin 2) K) where
  carrier :=
    { f : MvPolynomial (Fin 2) K |
      ∀ m ∈ f.support, m = 0 ∨ (Even (m 0) ∧ Even (m 1) ∧ 2 ≤ m 1) }
  zero_mem' m hm := by simp at hm
  one_mem' m hm := by
    rw [← MvPolynomial.C_1] at hm
    exact Or.inl (eq_zero_of_mem_support_C hm)
  add_mem' {f g} hf hg m hm := by
    rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with hm | hm
    · exact hf m hm
    · exact hg m hm
  mul_mem' {f g} hf hg m hm := by
    have hm' := MvPolynomial.support_mul f g hm
    rw [Finset.mem_add] at hm'
    rcases hm' with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    rcases hf m₁ hm₁ with rfl | ⟨h10, h11, h1y⟩
    · rcases hg m₂ hm₂ with rfl | h2
      · exact Or.inl (zero_add 0)
      · exact Or.inr (by simpa using h2)
    · rcases hg m₂ hm₂ with rfl | ⟨h20, h21, h2y⟩
      · exact Or.inr (by simpa using ⟨h10, h11, h1y⟩)
      · right
        refine ⟨by simpa using h10.add h20, by simpa using h11.add h21, ?_⟩
        simp only [Finsupp.coe_add, Pi.add_apply]; omega
  algebraMap_mem' r m hm :=
    Or.inl (eq_zero_of_mem_support_C (by simpa [MvPolynomial.algebraMap_eq] using hm))

/-- Carrier type for the non-characteristic-two target algebra `K ⊕ K[x^2, y^2] y^2`. -/
abbrev XuSnashallTargetCharNeTwo (K : Type*) [CommSemiring K] :=
  ↥(xuSnashallTargetCharNeTwoSubalgebra K)

/-- Membership in `xuSnashallTargetCharNeTwoSubalgebra K` in terms of monomial supports. -/
theorem mem_xuSnashallTargetCharNeTwoSubalgebra_iff_support {K : Type*} [CommSemiring K]
    {f : MvPolynomial (Fin 2) K} :
    f ∈ xuSnashallTargetCharNeTwoSubalgebra K ↔
      ∀ m ∈ f.support, m = 0 ∨ (Even (m 0) ∧ Even (m 1) ∧ 2 ≤ m 1) := by
  rfl

/-- Direct-sum decomposition `K ⊕ K[x^2, y^2] y^2` characterizing membership in
`xuSnashallTargetCharNeTwoSubalgebra K`. -/
theorem mem_xuSnashallTargetCharNeTwoSubalgebra_iff_decomp {K : Type*} [CommSemiring K]
    {f : MvPolynomial (Fin 2) K} :
    f ∈ xuSnashallTargetCharNeTwoSubalgebra K ↔
      ∃ (c : K) (g : MvPolynomial (Fin 2) K),
        g ∈ Algebra.adjoin K {polyX K ^ 2, polyY K ^ 2} ∧
          f = algebraMap K _ c + g * (polyY K ^ 2) := by
  constructor
  · intro hf
    rw [mem_xuSnashallTargetCharNeTwoSubalgebra_iff_support] at hf
    let g : MvPolynomial (Fin 2) K :=
      ∑ m ∈ f.support with m ≠ 0,
        MvPolynomial.C (f.coeff m) * (polyX K ^ 2) ^ (m 0 / 2) *
          (polyY K ^ 2) ^ ((m 1 - 2) / 2)
    refine ⟨f.coeff 0, g, ?_, ?_⟩
    · refine Subalgebra.sum_mem _ fun m _ ↦
        Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_
      · rw [← MvPolynomial.algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _
      · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _
      · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _
    · conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff f]
      rw [← Finset.sum_filter_add_sum_filter_not f.support (fun m ↦ m = 0),
        sum_filter_eq_zero_monomial]
      congr 1
      dsimp [g]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_filter] at hm
      rcases hf m hm.1 with h0 | ⟨he0, he1, hy2⟩
      · exact absurd h0 hm.2
      · obtain ⟨i, hi⟩ := he0
        obtain ⟨j, hj⟩ := he1
        have hm0 : 2 * (m 0 / 2) = m 0 := by omega
        have hm1 : 2 * ((m 1 - 2) / 2) + 2 = m 1 := by omega
        rw [polyX_def, polyY_def, ← pow_mul, ← pow_mul,
          mul_assoc (MvPolynomial.C (f.coeff m) * _), ← pow_add,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          mul_assoc (MvPolynomial.C _), MvPolynomial.monomial_mul_monomial, mul_one,
          MvPolynomial.C_mul_monomial, mul_one, hm0, hm1, ← fin2_eq_add_single m]
  · rintro ⟨c, g, hg, rfl⟩
    refine (xuSnashallTargetCharNeTwoSubalgebra K).add_mem
      ((xuSnashallTargetCharNeTwoSubalgebra K).algebraMap_mem c) ?_
    rw [mem_xuSnashallTargetCharNeTwoSubalgebra_iff_support]
    intro m hm
    right
    rw [polyY_def, MvPolynomial.X_pow_eq_monomial] at hm
    have hm' := MvPolynomial.support_mul g (MvPolynomial.monomial (Finsupp.single 1 2) 1) hm
    rw [Finset.mem_add] at hm'
    rcases hm' with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    have hm₂' := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm₂)
    subst hm₂'
    obtain ⟨he0, he1⟩ := mem_support_even_of_mem_adjoin_sq hg m₁ hm₁
    refine ⟨by simpa using he0, by simpa using he1.add even_two, ?_⟩
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega

/-- Uniqueness of the direct-sum decomposition in `K ⊕ K[x^2, y^2] y^2`. -/
theorem decomp_unique_xuSnashallTargetCharNeTwo {K : Type*} [CommSemiring K]
    {c₁ c₂ : K} {g₁ g₂ : MvPolynomial (Fin 2) K}
    (h : algebraMap K _ c₁ + g₁ * (polyY K ^ 2) =
      algebraMap K _ c₂ + g₂ * (polyY K ^ 2)) :
    c₁ = c₂ ∧ g₁ * (polyY K ^ 2) = g₂ * (polyY K ^ 2) := by
  have hc : c₁ = c₂ := by
    have h0 := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff 0) h
    have hmul : ∀ g : MvPolynomial (Fin 2) K, (g * (polyY K ^ 2)).coeff 0 = 0 := by
      intro g
      rw [polyY_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
      split_ifs with hle
      · exfalso
        have h1 : (2 : ℕ) ≤ (0 : Fin 2 →₀ ℕ) 1 := by simpa using hle 1
        simp at h1
      · rfl
    simpa [MvPolynomial.algebraMap_eq, hmul g₁, hmul g₂] using h0
  have hg : g₁ = g₂ := by
    ext m
    have hm := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (m + Finsupp.single 1 2)) h
    have hne : m + Finsupp.single (1 : Fin 2) 2 ≠ 0 := by
      intro h0
      have h1 := DFunLike.congr_fun h0 1
      simp at h1
    simpa [polyY_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.algebraMap_eq,
      MvPolynomial.coeff_C_of_ne_zero hne, MvPolynomial.coeff_mul_monomial] using hm
  exact ⟨hc, congrArg (· * (polyY K ^ 2)) hg⟩

/-- Directness of `K ⊕ K[x^2, y^2] y^2`: constants and multiples of `y^2` intersect only at
`0`. -/
theorem eq_zero_of_algebraMap_eq_mul_polyY_sq {K : Type*} [CommSemiring K]
    {c : K} {g : MvPolynomial (Fin 2) K} (h : algebraMap K _ c = g * (polyY K ^ 2)) :
    c = 0 ∧ g * (polyY K ^ 2) = 0 := by
  have h' : algebraMap K _ c + (0 : MvPolynomial (Fin 2) K) * (polyY K ^ 2) =
      algebraMap K _ 0 + g * (polyY K ^ 2) := by simpa using h
  obtain ⟨hc, hg⟩ := decomp_unique_xuSnashallTargetCharNeTwo h'
  exact ⟨hc, by simpa using hg.symm⟩

/-- Monomial `x^(2i) y^(2j)` (`j ≥ 1`) as an element of `XuSnashallTargetCharNeTwo K`. -/
noncomputable def targetCharNeTwoMonomial (K : Type*) [CommSemiring K] (i j : ℕ) (hj : 1 ≤ j) :
    XuSnashallTargetCharNeTwo K :=
  ⟨polyX K ^ (2 * i) * polyY K ^ (2 * j), by
    rw [mem_xuSnashallTargetCharNeTwoSubalgebra_iff_support]
    intro m hm
    rw [polyX_def, polyY_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one] at hm
    have hm' := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
    subst hm'
    right
    refine ⟨by simp, by simp, ?_⟩
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega⟩

/-- Definitional unfolding of `targetCharNeTwoMonomial`. -/
theorem targetCharNeTwoMonomial_def (K : Type*) [CommSemiring K] (i j : ℕ) (hj : 1 ≤ j) :
    (targetCharNeTwoMonomial K i j hj : MvPolynomial (Fin 2) K) =
      polyX K ^ (2 * i) * polyY K ^ (2 * j) := by
  rfl

/-- Coercion of `targetCharNeTwoMonomial K i j hj` to `MvPolynomial (Fin 2) K`. -/
@[simp]
theorem coe_targetCharNeTwoMonomial (K : Type*) [CommSemiring K] (i j : ℕ) (hj : 1 ≤ j) :
    ((targetCharNeTwoMonomial K i j hj : XuSnashallTargetCharNeTwo K) :
      MvPolynomial (Fin 2) K) = polyX K ^ (2 * i) * polyY K ^ (2 * j) := by
  rfl

/-- The degree-`2` generator `y^2` in `XuSnashallTargetCharNeTwo K`. -/
noncomputable def targetCharNeTwoYSq (K : Type*) [CommSemiring K] : XuSnashallTargetCharNeTwo K :=
  targetCharNeTwoMonomial K 0 1 le_rfl

/-- Definitional unfolding of `targetCharNeTwoYSq`. -/
theorem targetCharNeTwoYSq_def (K : Type*) [CommSemiring K] :
    targetCharNeTwoYSq K = targetCharNeTwoMonomial K 0 1 le_rfl := by
  rfl

/-- Coercion of `targetCharNeTwoYSq K` to `MvPolynomial (Fin 2) K`. -/
@[simp]
theorem coe_targetCharNeTwoYSq (K : Type*) [CommSemiring K] :
    ((targetCharNeTwoYSq K : XuSnashallTargetCharNeTwo K) : MvPolynomial (Fin 2) K) =
      polyY K ^ 2 := by
  simp [targetCharNeTwoYSq_def]

/-- The degree-`4` element `x^2 * y^2` in `XuSnashallTargetCharNeTwo K`. -/
noncomputable def targetCharNeTwoXSqYSq (K : Type*) [CommSemiring K] :
    XuSnashallTargetCharNeTwo K :=
  targetCharNeTwoMonomial K 1 1 le_rfl

/-- Definitional unfolding of `targetCharNeTwoXSqYSq`. -/
theorem targetCharNeTwoXSqYSq_def (K : Type*) [CommSemiring K] :
    targetCharNeTwoXSqYSq K = targetCharNeTwoMonomial K 1 1 le_rfl := by
  rfl

/-- Coercion of `targetCharNeTwoXSqYSq K` to `MvPolynomial (Fin 2) K`. -/
@[simp]
theorem coe_targetCharNeTwoXSqYSq (K : Type*) [CommSemiring K] :
    ((targetCharNeTwoXSqYSq K : XuSnashallTargetCharNeTwo K) : MvPolynomial (Fin 2) K) =
      polyX K ^ 2 * polyY K ^ 2 := by
  simp [targetCharNeTwoXSqYSq_def]

/-! ### Internal `ℤ`-gradings and reducedness -/

private theorem subalgebra_coe_sum {K : Type*} [CommSemiring K]
    (S : Subalgebra K (MvPolynomial (Fin 2) K)) (s : Finset ℕ) (g : ℕ → S) :
    ((∑ i ∈ s, g i : S) : MvPolynomial (Fin 2) K) = ∑ i ∈ s, (g i : MvPolynomial (Fin 2) K) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMemClass.coe_add, ih]

private theorem zDecompose_apply_ofNat {K : Type*} [CommSemiring K]
    (S : Subalgebra K (MvPolynomial (Fin 2) K)) (𝒜 : ℤ → Submodule K S)
    (hnat : ∀ n : ℕ, 𝒜 (Int.ofNat n) =
      (MvPolynomial.homogeneousSubmodule (Fin 2) K n).comap S.val.toLinearMap)
    (hcomp : ∀ (f : S) (n : ℕ), MvPolynomial.homogeneousComponent n f.1 ∈ S)
    (f : S) (k : ℕ) :
    (((∑ i ∈ Finset.range (f.1.totalDegree + 1),
        DirectSum.of (fun j : ℤ ↦ ↥(𝒜 j)) (i : ℤ)
          ⟨⟨MvPolynomial.homogeneousComponent i f.1, hcomp f i⟩,
            (by rw [show (i : ℤ) = Int.ofNat i from rfl, hnat]
                exact MvPolynomial.homogeneousComponent_mem i f.1)⟩) (Int.ofNat k) : S) :
        MvPolynomial (Fin 2) K) =
      MvPolynomial.homogeneousComponent k f.1 := by
  rw [DirectSum.sum_apply, Submodule.coe_sum, subalgebra_coe_sum]
  dsimp only
  by_cases hk : k ∈ Finset.range (f.1.totalDegree + 1)
  · rw [Finset.sum_eq_single k]
    · simp [DirectSum.of_eq_same]
    · intro i _ hik
      have hik' : Int.ofNat k ≠ (i : ℤ) := by
        rw [Int.ofNat_eq_natCast]
        omega
      rw [DirectSum.of_eq_of_ne (i : ℤ) (Int.ofNat k) _ hik', ZeroMemClass.coe_zero,
        ZeroMemClass.coe_zero]
    · intro hnk; exact absurd hk hnk
  · have hkgt : f.1.totalDegree < k := by rw [Finset.mem_range] at hk; omega
    rw [MvPolynomial.homogeneousComponent_eq_zero k f.1 hkgt]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : Int.ofNat k ≠ (i : ℤ) := by
      rw [Finset.mem_range] at hi
      rw [Int.ofNat_eq_natCast]
      omega
    rw [DirectSum.of_eq_of_ne (i : ℤ) (Int.ofNat k) _ hik, ZeroMemClass.coe_zero,
      ZeroMemClass.coe_zero]

private theorem zDecompose_left_inv {K : Type*} [CommSemiring K]
    (S : Subalgebra K (MvPolynomial (Fin 2) K)) (𝒜 : ℤ → Submodule K S)
    (hnat : ∀ n : ℕ, 𝒜 (Int.ofNat n) =
      (MvPolynomial.homogeneousSubmodule (Fin 2) K n).comap S.val.toLinearMap)
    (hcomp : ∀ (f : S) (n : ℕ), MvPolynomial.homogeneousComponent n f.1 ∈ S) (f : S) :
    DirectSum.coeAddMonoidHom 𝒜
      (∑ i ∈ Finset.range (f.1.totalDegree + 1),
        DirectSum.of (fun j : ℤ ↦ ↥(𝒜 j)) (i : ℤ)
          ⟨⟨MvPolynomial.homogeneousComponent i f.1, hcomp f i⟩,
            (by rw [show (i : ℤ) = Int.ofNat i from rfl, hnat]
                exact MvPolynomial.homogeneousComponent_mem i f.1)⟩) = f := by
  apply Subtype.ext
  rw [map_sum, subalgebra_coe_sum]
  simp only [DirectSum.coeAddMonoidHom_of]
  exact MvPolynomial.sum_homogeneousComponent f.1

private theorem zDecompose_right_inv {K : Type*} [CommSemiring K]
    (S : Subalgebra K (MvPolynomial (Fin 2) K)) (𝒜 : ℤ → Submodule K S)
    (hnat : ∀ n : ℕ, 𝒜 (Int.ofNat n) =
      (MvPolynomial.homogeneousSubmodule (Fin 2) K n).comap S.val.toLinearMap)
    (hneg : ∀ k : ℕ, 𝒜 (Int.negSucc k) = ⊥)
    (hcomp : ∀ (f : S) (n : ℕ), MvPolynomial.homogeneousComponent n f.1 ∈ S)
    (x : ⨁ i, 𝒜 i) :
    (∑ i ∈ Finset.range ((DirectSum.coeAddMonoidHom 𝒜 x).1.totalDegree + 1),
      DirectSum.of (fun j : ℤ ↦ ↥(𝒜 j)) (i : ℤ)
        ⟨⟨MvPolynomial.homogeneousComponent i (DirectSum.coeAddMonoidHom 𝒜 x).1,
            hcomp (DirectSum.coeAddMonoidHom 𝒜 x) i⟩,
          (by rw [show (i : ℤ) = Int.ofNat i from rfl, hnat]
              exact MvPolynomial.homogeneousComponent_mem i _)⟩) = x := by
  let d : S → ⨁ i, 𝒜 i := fun f ↦
    ∑ i ∈ Finset.range (f.1.totalDegree + 1),
      DirectSum.of (fun j : ℤ ↦ ↥(𝒜 j)) (i : ℤ)
        ⟨⟨MvPolynomial.homogeneousComponent i f.1, hcomp f i⟩,
          (by rw [show (i : ℤ) = Int.ofNat i from rfl, hnat]
              exact MvPolynomial.homogeneousComponent_mem i f.1)⟩
  change d (DirectSum.coeAddMonoidHom 𝒜 x) = x
  have hsub : ∀ k : ℕ, Subsingleton (𝒜 (Int.negSucc k)) := fun k ↦ by
    rw [hneg k]; infer_instance
  have hzero : d 0 = 0 := by
    ext i : 1; cases i with
    | ofNat k =>
      apply Subtype.ext; apply Subtype.ext
      change ((d 0 (Int.ofNat k) : S) : MvPolynomial (Fin 2) K) = 0
      rw [zDecompose_apply_ofNat S 𝒜 hnat hcomp 0 k, ZeroMemClass.coe_zero, map_zero]
    | negSucc k => let := hsub k; exact Subsingleton.elim _ _
  have hadd : ∀ a b : S, d (a + b) = d a + d b := by
    intro a b; ext i : 1; cases i with
    | ofNat k =>
      apply Subtype.ext; apply Subtype.ext
      change ((d (a + b) (Int.ofNat k) : S) : MvPolynomial (Fin 2) K) =
        ((d a (Int.ofNat k) : S) : MvPolynomial (Fin 2) K) +
          ((d b (Int.ofNat k) : S) : MvPolynomial (Fin 2) K)
      rw [zDecompose_apply_ofNat S 𝒜 hnat hcomp (a + b) k,
        zDecompose_apply_ofNat S 𝒜 hnat hcomp a k,
        zDecompose_apply_ofNat S 𝒜 hnat hcomp b k, Subalgebra.coe_add, map_add]
    | negSucc k => let := hsub k; exact Subsingleton.elim _ _
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]; exact hzero
  | of i a =>
    rw [DirectSum.coeAddMonoidHom_of]; ext j : 1; cases i with
    | ofNat m =>
      cases j with
      | ofNat n =>
        apply Subtype.ext; apply Subtype.ext
        have ha_mem : (a : S).1 ∈ MvPolynomial.homogeneousSubmodule (Fin 2) K m := by
          have ha2 : (a : S) ∈ (MvPolynomial.homogeneousSubmodule (Fin 2) K m).comap
              S.val.toLinearMap :=
            hnat m ▸ a.2
          exact Submodule.mem_comap.1 ha2
        change ((d (a : S) (Int.ofNat n) : S) : MvPolynomial (Fin 2) K) = _
        rw [zDecompose_apply_ofNat S 𝒜 hnat hcomp (a : S) n,
          MvPolynomial.homogeneousComponent_of_mem ha_mem]
        by_cases hnm : n = m
        · subst hnm; simp [DirectSum.of_eq_same]
        · have hmn' : Int.ofNat n ≠ Int.ofNat m := by
            rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
            omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnm),
            DirectSum.of_eq_of_ne (β := fun i ↦ ↥(𝒜 i)) (Int.ofNat m) (Int.ofNat n) a hmn',
            ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
      | negSucc k => let := hsub k; exact Subsingleton.elim _ _
    | negSucc k =>
      let := hsub k; have ha0 : a = 0 := Subsingleton.elim a 0; subst ha0; simp [hzero]
  | add x y hx hy => rw [map_add, hadd, hx, hy]

/-- Internal `ℤ`-grading of `XuSnashallTargetCharTwo K` by total polynomial degree (supported in
nonnegative degrees). -/
noncomputable def xuSnashallTargetCharTwoGrading (K : Type*) [CommSemiring K] :
    ℤ → Submodule K (XuSnashallTargetCharTwo K)
  | Int.ofNat n =>
      (MvPolynomial.homogeneousSubmodule (Fin 2) K n).comap
        (xuSnashallTargetCharTwoSubalgebra K).val.toLinearMap
  | Int.negSucc _ => ⊥

/-- Characterization of degree-`n` homogeneous elements in `XuSnashallTargetCharTwo K` for
`n : ℕ`. -/
@[simp]
theorem mem_xuSnashallTargetCharTwoGrading_ofNat {K : Type*} [CommSemiring K] (n : ℕ)
    (f : XuSnashallTargetCharTwo K) :
    f ∈ xuSnashallTargetCharTwoGrading K (n : ℤ) ↔ MvPolynomial.IsHomogeneous f.1 n := by
  rfl

/-- Negative-degree components of `xuSnashallTargetCharTwoGrading K` are trivial. -/
@[simp]
theorem mem_xuSnashallTargetCharTwoGrading_negSucc {K : Type*} [CommSemiring K] (k : ℕ)
    (f : XuSnashallTargetCharTwo K) :
    f ∈ xuSnashallTargetCharTwoGrading K (Int.negSucc k) ↔ f = 0 := by
  change f ∈ (⊥ : Submodule K (XuSnashallTargetCharTwo K)) ↔ f = 0
  exact Submodule.mem_bot K

private theorem homogeneousComponent_mem_charTwo {K : Type*} [CommSemiring K]
    (f : XuSnashallTargetCharTwo K) (n : ℕ) :
    MvPolynomial.homogeneousComponent n f.1 ∈ xuSnashallTargetCharTwoSubalgebra K := by
  rw [mem_xuSnashallTargetCharTwoSubalgebra_iff_support]
  intro m hm
  rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at hm
  exact f.2 m hm.1

/-- `GradedAlgebra` instance on `XuSnashallTargetCharTwo K` with respect to
`xuSnashallTargetCharTwoGrading K`. -/
noncomputable instance instGradedAlgebraXuSnashallTargetCharTwo (K : Type*) [CommSemiring K] :
    GradedAlgebra (xuSnashallTargetCharTwoGrading K) where
  one_mem := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, mem_xuSnashallTargetCharTwoGrading_ofNat,
      Subalgebra.coe_one]
    exact MvPolynomial.isHomogeneous_one (Fin 2) K
  mul_mem {i j a b} ha hb := by
    cases i with
    | ofNat m =>
      cases j with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, mem_xuSnashallTargetCharTwoGrading_ofNat] at ha hb
        rw [show Int.ofNat m + Int.ofNat n = ((m + n : ℕ) : ℤ) from rfl,
          mem_xuSnashallTargetCharTwoGrading_ofNat]
        exact MvPolynomial.IsHomogeneous.mul ha hb
      | negSucc _ =>
        rw [mem_xuSnashallTargetCharTwoGrading_negSucc] at hb
        rw [hb, mul_zero]; exact (xuSnashallTargetCharTwoGrading K _).zero_mem
    | negSucc _ =>
      rw [mem_xuSnashallTargetCharTwoGrading_negSucc] at ha
      rw [ha, zero_mul]; exact (xuSnashallTargetCharTwoGrading K _).zero_mem
  decompose' f :=
    ∑ i ∈ Finset.range (f.1.totalDegree + 1),
      DirectSum.of (fun j : ℤ ↦ ↥(xuSnashallTargetCharTwoGrading K j)) (i : ℤ)
        ⟨⟨MvPolynomial.homogeneousComponent i f.1,
            by
              rw [mem_xuSnashallTargetCharTwoSubalgebra_iff_support]
              intro m hm
              rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at hm
              exact f.2 m hm.1⟩,
          by
            rw [mem_xuSnashallTargetCharTwoGrading_ofNat]
            exact MvPolynomial.homogeneousComponent_isHomogeneous i f.1⟩
  left_inv := by
    intro f
    exact zDecompose_left_inv (xuSnashallTargetCharTwoSubalgebra K)
      (xuSnashallTargetCharTwoGrading K) (fun _ ↦ rfl) homogeneousComponent_mem_charTwo f
  right_inv := by
    intro x
    exact zDecompose_right_inv (xuSnashallTargetCharTwoSubalgebra K)
      (xuSnashallTargetCharTwoGrading K) (fun _ ↦ rfl) (fun _ ↦ rfl)
      homogeneousComponent_mem_charTwo x

/-- `targetCharTwoMonomial K p q hq` is homogeneous of degree `p + q`. -/
theorem targetCharTwoMonomial_mem_grading (K : Type*) [CommSemiring K] (p q : ℕ) (hq : 1 ≤ q) :
    targetCharTwoMonomial K p q hq ∈ xuSnashallTargetCharTwoGrading K ((p + q : ℕ) : ℤ) := by
  rw [mem_xuSnashallTargetCharTwoGrading_ofNat, coe_targetCharTwoMonomial, polyX_def, polyY_def]
  exact MvPolynomial.IsHomogeneous.mul
    (MvPolynomial.isHomogeneous_X_pow 0 p) (MvPolynomial.isHomogeneous_X_pow 1 q)

/-- `targetCharTwoY K` (`y`) has degree `1` in `XuSnashallTargetCharTwo K`. -/
theorem targetCharTwoY_mem_grading_one (K : Type*) [CommSemiring K] :
    targetCharTwoY K ∈ xuSnashallTargetCharTwoGrading K 1 :=
  targetCharTwoMonomial_mem_grading K 0 1 le_rfl

/-- `targetCharTwoXY K` (`x * y`) has degree `2` in `XuSnashallTargetCharTwo K`. -/
theorem targetCharTwoXY_mem_grading_two (K : Type*) [CommSemiring K] :
    targetCharTwoXY K ∈ xuSnashallTargetCharTwoGrading K 2 :=
  targetCharTwoMonomial_mem_grading K 1 1 le_rfl

/-- Internal `ℤ`-grading of `XuSnashallTargetCharNeTwo K` by total polynomial degree (supported
in nonnegative degrees). -/
noncomputable def xuSnashallTargetCharNeTwoGrading (K : Type*) [CommSemiring K] :
    ℤ → Submodule K (XuSnashallTargetCharNeTwo K)
  | Int.ofNat n =>
      (MvPolynomial.homogeneousSubmodule (Fin 2) K n).comap
        (xuSnashallTargetCharNeTwoSubalgebra K).val.toLinearMap
  | Int.negSucc _ => ⊥

/-- Characterization of degree-`n` homogeneous elements in `XuSnashallTargetCharNeTwo K` for
`n : ℕ`. -/
@[simp]
theorem mem_xuSnashallTargetCharNeTwoGrading_ofNat {K : Type*} [CommSemiring K] (n : ℕ)
    (f : XuSnashallTargetCharNeTwo K) :
    f ∈ xuSnashallTargetCharNeTwoGrading K (n : ℤ) ↔ MvPolynomial.IsHomogeneous f.1 n := by
  rfl

/-- Negative-degree components of `xuSnashallTargetCharNeTwoGrading K` are trivial. -/
@[simp]
theorem mem_xuSnashallTargetCharNeTwoGrading_negSucc {K : Type*} [CommSemiring K] (k : ℕ)
    (f : XuSnashallTargetCharNeTwo K) :
    f ∈ xuSnashallTargetCharNeTwoGrading K (Int.negSucc k) ↔ f = 0 := by
  change f ∈ (⊥ : Submodule K (XuSnashallTargetCharNeTwo K)) ↔ f = 0
  exact Submodule.mem_bot K

private theorem homogeneousComponent_mem_charNeTwo {K : Type*} [CommSemiring K]
    (f : XuSnashallTargetCharNeTwo K) (n : ℕ) :
    MvPolynomial.homogeneousComponent n f.1 ∈ xuSnashallTargetCharNeTwoSubalgebra K := by
  rw [mem_xuSnashallTargetCharNeTwoSubalgebra_iff_support]
  intro m hm
  rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at hm
  exact f.2 m hm.1

/-- `GradedAlgebra` instance on `XuSnashallTargetCharNeTwo K` with respect to
`xuSnashallTargetCharNeTwoGrading K`. -/
noncomputable instance instGradedAlgebraXuSnashallTargetCharNeTwo (K : Type*) [CommSemiring K] :
    GradedAlgebra (xuSnashallTargetCharNeTwoGrading K) where
  one_mem := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, mem_xuSnashallTargetCharNeTwoGrading_ofNat,
      Subalgebra.coe_one]
    exact MvPolynomial.isHomogeneous_one (Fin 2) K
  mul_mem {i j a b} ha hb := by
    cases i with
    | ofNat m =>
      cases j with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, mem_xuSnashallTargetCharNeTwoGrading_ofNat] at ha hb
        rw [show Int.ofNat m + Int.ofNat n = ((m + n : ℕ) : ℤ) from rfl,
          mem_xuSnashallTargetCharNeTwoGrading_ofNat]
        exact MvPolynomial.IsHomogeneous.mul ha hb
      | negSucc _ =>
        rw [mem_xuSnashallTargetCharNeTwoGrading_negSucc] at hb
        rw [hb, mul_zero]; exact (xuSnashallTargetCharNeTwoGrading K _).zero_mem
    | negSucc _ =>
      rw [mem_xuSnashallTargetCharNeTwoGrading_negSucc] at ha
      rw [ha, zero_mul]; exact (xuSnashallTargetCharNeTwoGrading K _).zero_mem
  decompose' f :=
    ∑ i ∈ Finset.range (f.1.totalDegree + 1),
      DirectSum.of (fun j : ℤ ↦ ↥(xuSnashallTargetCharNeTwoGrading K j)) (i : ℤ)
        ⟨⟨MvPolynomial.homogeneousComponent i f.1,
            by
              rw [mem_xuSnashallTargetCharNeTwoSubalgebra_iff_support]
              intro m hm
              rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at hm
              exact f.2 m hm.1⟩,
          by
            rw [mem_xuSnashallTargetCharNeTwoGrading_ofNat]
            exact MvPolynomial.homogeneousComponent_isHomogeneous i f.1⟩
  left_inv := by
    intro f
    exact zDecompose_left_inv (xuSnashallTargetCharNeTwoSubalgebra K)
      (xuSnashallTargetCharNeTwoGrading K) (fun _ ↦ rfl) homogeneousComponent_mem_charNeTwo f
  right_inv := by
    intro x
    exact zDecompose_right_inv (xuSnashallTargetCharNeTwoSubalgebra K)
      (xuSnashallTargetCharNeTwoGrading K) (fun _ ↦ rfl) (fun _ ↦ rfl)
      homogeneousComponent_mem_charNeTwo x

/-- `targetCharNeTwoMonomial K i j hj` is homogeneous of degree `2 * i + 2 * j`. -/
theorem targetCharNeTwoMonomial_mem_grading (K : Type*) [CommSemiring K]
    (i j : ℕ) (hj : 1 ≤ j) :
    targetCharNeTwoMonomial K i j hj ∈
      xuSnashallTargetCharNeTwoGrading K ((2 * i + 2 * j : ℕ) : ℤ) := by
  rw [mem_xuSnashallTargetCharNeTwoGrading_ofNat, coe_targetCharNeTwoMonomial,
    polyX_def, polyY_def]
  exact MvPolynomial.IsHomogeneous.mul
    (MvPolynomial.isHomogeneous_X_pow 0 (2 * i)) (MvPolynomial.isHomogeneous_X_pow 1 (2 * j))

/-- `targetCharNeTwoYSq K` (`y^2`) has degree `2` in `XuSnashallTargetCharNeTwo K`. -/
theorem targetCharNeTwoYSq_mem_grading_two (K : Type*) [CommSemiring K] :
    targetCharNeTwoYSq K ∈ xuSnashallTargetCharNeTwoGrading K 2 :=
  targetCharNeTwoMonomial_mem_grading K 0 1 le_rfl

/-- `targetCharNeTwoXSqYSq K` (`x^2 * y^2`) has degree `4` in `XuSnashallTargetCharNeTwo K`. -/
theorem targetCharNeTwoXSqYSq_mem_grading_four (K : Type*) [CommSemiring K] :
    targetCharNeTwoXSqYSq K ∈ xuSnashallTargetCharNeTwoGrading K 4 :=
  targetCharNeTwoMonomial_mem_grading K 1 1 le_rfl

private theorem mvPolynomial_fin2_isReduced {K : Type*} [CommSemiring K] [IsReduced K] :
    IsReduced (MvPolynomial (Fin 2) K) := by
  refine ⟨fun P hP ↦ ?_⟩
  by_contra hP0
  have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.2 hP0
  let M : ℕ := (P.support.sup fun m ↦ m 1) + 1
  let w : (Fin 2 →₀ ℕ) → ℕ := fun m ↦ m 0 * M + m 1
  have hw_add : ∀ a b : Fin 2 →₀ ℕ, w (a + b) = w a + w b := fun a b ↦ by
    simp only [w, Finsupp.coe_add, Pi.add_apply]; ring
  obtain ⟨m₀, hm₀, hm₀_sup⟩ := Finset.exists_mem_eq_sup P.support hsupp w
  let W : ℕ := P.support.sup w
  have hw_uniq : ∀ m ∈ P.support, w m = W → m = m₀ := by
    intro m hm hwm
    have hm1 : m 1 < M := Nat.lt_succ_of_le (Finset.le_sup (f := fun d : Fin 2 →₀ ℕ ↦ d 1) hm)
    have hm₀1 : m₀ 1 < M := Nat.lt_succ_of_le (Finset.le_sup (f := fun d : Fin 2 →₀ ℕ ↦ d 1) hm₀)
    have heq : m 0 * M + m 1 = m₀ 0 * M + m₀ 1 := hwm.trans hm₀_sup
    have h0 : m 0 = m₀ 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : m 0 * M + m 1 < m₀ 0 * M + m₀ 1 := calc
          m 0 * M + m 1 < m 0 * M + M := Nat.add_lt_add_left hm1 _
          _ = (m 0 + 1) * M := by rw [Nat.add_mul, one_mul]
          _ ≤ m₀ 0 * M := Nat.mul_le_mul_right M hlt
          _ ≤ m₀ 0 * M + m₀ 1 := Nat.le_add_right _ _
        exact absurd heq (Nat.ne_of_lt hlt')
      · have hgt' : m₀ 0 * M + m₀ 1 < m 0 * M + m 1 := calc
          m₀ 0 * M + m₀ 1 < m₀ 0 * M + M := Nat.add_lt_add_left hm₀1 _
          _ = (m₀ 0 + 1) * M := by rw [Nat.add_mul, one_mul]
          _ ≤ m 0 * M := Nat.mul_le_mul_right M hgt
          _ ≤ m 0 * M + m 1 := Nat.le_add_right _ _
        exact absurd heq.symm (Nat.ne_of_lt hgt')
    have h1 : m 1 = m₀ 1 := by
      have hmul : m 0 * M = m₀ 0 * M := congrArg (· * M) h0
      omega
    ext i; fin_cases i <;> simp [h0, h1]
  have hwn : ∀ k : ℕ, w (k • m₀) = k * W := by
    intro k
    induction k with
    | zero => simp [w]
    | succ k ihk => rw [add_nsmul, one_nsmul, hw_add, ihk, ← hm₀_sup, Nat.succ_mul]
  have hpow : ∀ n : ℕ,
      (∀ d ∈ (P ^ n).support, w d ≤ n * W) ∧ (P ^ n).coeff (n • m₀) = P.coeff m₀ ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun d hd ↦ ?_, by simp⟩
      rw [pow_zero, ← MvPolynomial.C_1] at hd
      rw [eq_zero_of_mem_support_C hd]
      simp [w]
    | succ n ih =>
      refine ⟨fun d hd ↦ ?_, ?_⟩
      · rw [pow_succ] at hd
        rcases Finset.mem_add.1 (MvPolynomial.support_mul (P ^ n) P hd) with
          ⟨d₁, hd₁, d₂, hd₂, rfl⟩
        rw [hw_add, Nat.succ_mul]
        exact Nat.add_le_add (ih.1 d₁ hd₁) (Finset.le_sup (f := w) hd₂)
      · rw [pow_succ, MvPolynomial.coeff_mul, add_nsmul, one_nsmul]
        rw [Finset.sum_eq_single (n • m₀, m₀)]
        · rw [ih.2, pow_succ]
        · intro x hx hne
          rw [Finset.mem_antidiagonal] at hx
          by_cases hx1 : x.1 ∈ (P ^ n).support
          · by_cases hx2 : x.2 ∈ P.support
            · exfalso
              have hwsum : w x.1 + w x.2 = n * W + W := by
                rw [← hw_add, hx, hw_add, hwn n, ← hm₀_sup]
              have hx1le : w x.1 ≤ n * W := ih.1 x.1 hx1
              have hx2le : w x.2 ≤ W := Finset.le_sup (f := w) hx2
              have hx2eq : x.2 = m₀ := hw_uniq x.2 hx2 (by omega)
              exact hne (Prod.ext (add_right_cancel (hx2eq ▸ hx)) hx2eq)
            · rw [MvPolynomial.notMem_support_iff.1 hx2, mul_zero]
          · rw [MvPolynomial.notMem_support_iff.1 hx1, zero_mul]
        · intro hmem
          exfalso
          exact hmem (Finset.mem_antidiagonal.2 rfl)
  obtain ⟨n, hn⟩ := hP
  have hnil : IsNilpotent (P.coeff m₀) := ⟨n, by rw [← (hpow n).2, hn]; simp⟩
  exact MvPolynomial.mem_support_iff.1 hm₀ hnil.eq_zero

/-- `XuSnashallTargetCharTwo K` is reduced whenever `K` is reduced. -/
instance instIsReducedXuSnashallTargetCharTwo (K : Type*) [CommSemiring K] [IsReduced K] :
    IsReduced (XuSnashallTargetCharTwo K) := by
  have := mvPolynomial_fin2_isReduced (K := K)
  exact isReduced_of_injective (xuSnashallTargetCharTwoSubalgebra K).val Subtype.val_injective

/-- `XuSnashallTargetCharNeTwo K` is reduced whenever `K` is reduced. -/
instance instIsReducedXuSnashallTargetCharNeTwo (K : Type*) [CommSemiring K] [IsReduced K] :
    IsReduced (XuSnashallTargetCharNeTwo K) := by
  have := mvPolynomial_fin2_isReduced (K := K)
  exact isReduced_of_injective (xuSnashallTargetCharNeTwoSubalgebra K).val Subtype.val_injective

/-- `XuSnashallTargetCharTwo K` is an integral domain whenever `K` is an integral domain. -/
theorem isDomain_xuSnashallTargetCharTwo (K : Type*) [CommRing K] [IsDomain K] :
    IsDomain (XuSnashallTargetCharTwo K) :=
  inferInstance

/-- `XuSnashallTargetCharNeTwo K` is an integral domain whenever `K` is an integral domain. -/
theorem isDomain_xuSnashallTargetCharNeTwo (K : Type*) [CommRing K] [IsDomain K] :
    IsDomain (XuSnashallTargetCharNeTwo K) :=
  inferInstance

/-! ### Non-finite-generation and non-Noetherianness -/

private theorem coeff_mul_zero_eq {K : Type*} [CommSemiring K] (p q : MvPolynomial (Fin 2) K) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, 0)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    exfalso
    apply hne
    have hx1 : x.1 = 0 := by
      ext i
      have hi := DFunLike.congr_fun hx i
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hi ⊢
      omega
    have hx2 : x.2 = 0 := by simpa [hx1] using hx
    exact Prod.ext hx1 hx2
  · intro hmem
    exfalso
    exact hmem (Finset.mem_antidiagonal.2 (zero_add 0))

private theorem not_finiteType_of_coeff_mul_eq {K : Type*} [CommSemiring K] [Nontrivial K]
    (S : Subalgebra K (MvPolynomial (Fin 2) K))
    (e : ℕ → Fin 2 →₀ ℕ) (he_ne : ∀ k, e k ≠ 0)
    (hmul : ∀ (f g : S) (k : ℕ),
      (f * g).1.coeff (e k) = f.1.coeff 0 * g.1.coeff (e k) + f.1.coeff (e k) * g.1.coeff 0)
    (hbound : ∀ (g : S) (N : ℕ), (∀ m ∈ g.1.support, m 0 < N) → e N ∉ g.1.support)
    (hwit : ∀ N : ℕ, ∃ u : S, u.1.coeff (e N) = 1) :
    ¬ Algebra.FiniteType K S := by
  intro hft
  obtain ⟨s, hs⟩ := hft.out
  let N : ℕ := (s.sup fun g ↦ g.1.support.sup fun m ↦ m 0) + 1
  let T : Subalgebra K S :=
    { carrier := { f : S | f.1.coeff (e N) = 0 }
      zero_mem' := by simp
      one_mem' := by
        change (1 : MvPolynomial (Fin 2) K).coeff (e N) = 0
        rw [MvPolynomial.coeff_one, ite_eq_right_iff]
        exact fun h0 ↦ absurd h0.symm (he_ne N)
      add_mem' := fun {f g} hf hg ↦ by
        change (f.1 + g.1).coeff (e N) = 0
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, add_zero]
      mul_mem' := fun {f g} hf hg ↦ by
        change (f * g).1.coeff (e N) = 0
        rw [hmul, hf, hg, mul_zero, zero_mul, add_zero]
      algebraMap_mem' := fun r ↦ by
        change (MvPolynomial.C r : MvPolynomial (Fin 2) K).coeff (e N) = 0
        exact MvPolynomial.coeff_C_of_ne_zero (he_ne N) r }
  have hle : (⊤ : Subalgebra K S) ≤ T := by
    rw [← hs, Algebra.adjoin_le_iff]
    intro g hg
    change g.1.coeff (e N) = 0
    apply MvPolynomial.notMem_support_iff.1
    apply hbound
    intro m hm
    have h1 : m 0 ≤ g.1.support.sup (fun m' ↦ m' 0) :=
      Finset.le_sup (f := fun m' : Fin 2 →₀ ℕ ↦ m' 0) hm
    have h2 : g.1.support.sup (fun m' ↦ m' 0) ≤ s.sup (fun g' ↦ g'.1.support.sup fun m' ↦ m' 0) :=
      Finset.le_sup (f := fun g' : S ↦ g'.1.support.sup fun m' ↦ m' 0) hg
    omega
  obtain ⟨u, hu⟩ := hwit N
  have hmem : u ∈ T := hle trivial
  have h0 : u.1.coeff (e N) = 0 := hmem
  exact one_ne_zero (hu.symm.trans h0)

private theorem not_isNoetherianRing_of_coeff_mul_eq {K : Type*} [CommSemiring K] [Nontrivial K]
    (S : Subalgebra K (MvPolynomial (Fin 2) K)) (e : ℕ → Fin 2 →₀ ℕ)
    (hmul : ∀ (f g : S) (k : ℕ),
      (f * g).1.coeff (e k) = f.1.coeff 0 * g.1.coeff (e k) + f.1.coeff (e k) * g.1.coeff 0)
    (hwit : ∀ N : ℕ, ∃ u : S, u.1.coeff 0 = 0 ∧ u.1.coeff (e N) = 1 ∧
      ∀ k ≥ N + 1, u.1.coeff (e k) = 0) :
    ¬ IsNoetherianRing S := by
  intro hnoeth
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian] at hnoeth
  let I : ℕ → Ideal S := fun N ↦
    { carrier := { g : S | g.1.coeff 0 = 0 ∧ ∀ k ≥ N, g.1.coeff (e k) = 0 }
      zero_mem' := ⟨by simp, fun _ _ ↦ by simp⟩
      add_mem' := fun {a b} ha hb ↦ by
        refine ⟨?_, fun k hk ↦ ?_⟩
        · change (a.1 + b.1).coeff 0 = 0
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha.1, hb.1, add_zero]
        · change (a.1 + b.1).coeff (e k) = 0
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha.2 k hk, hb.2 k hk, add_zero]
      smul_mem' := fun f {g} hg ↦ by
        change (f * g).1.coeff 0 = 0 ∧ ∀ k ≥ N, (f * g).1.coeff (e k) = 0
        refine ⟨?_, fun k hk ↦ ?_⟩
        · rw [Subalgebra.coe_mul, coeff_mul_zero_eq, hg.1, mul_zero]
        · rw [hmul, hg.1, hg.2 k hk, mul_zero, mul_zero, add_zero] }
  let chain : ℕ →o Ideal S :=
    { toFun := I
      monotone' := fun M N hMN g hg ↦ ⟨hg.1, fun k hk ↦ hg.2 k (le_trans hMN hk)⟩ }
  obtain ⟨N, hN⟩ := hnoeth chain
  have heq : I N = I (N + 1) := hN (N + 1) (Nat.le_succ N)
  obtain ⟨u, hu0, huN, huk⟩ := hwit N
  have hu : u ∈ I (N + 1) := ⟨hu0, huk⟩
  rw [← heq] at hu
  exact one_ne_zero (huN.symm.trans (hu.2 N le_rfl))

private noncomputable def expCharTwo (k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 k + Finsupp.single 1 1

private theorem expCharTwo_ne_zero (k : ℕ) : expCharTwo k ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h 1
  simp [expCharTwo] at h1

private theorem coeff_mul_expCharTwo {K : Type*} [CommSemiring K]
    (f g : XuSnashallTargetCharTwo K) (k : ℕ) :
    (f * g).1.coeff (expCharTwo k) =
      f.1.coeff 0 * g.1.coeff (expCharTwo k) + f.1.coeff (expCharTwo k) * g.1.coeff 0 := by
  rw [Subalgebra.coe_mul, MvPolynomial.coeff_mul]
  let s₀ : Finset ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) := {(0, expCharTwo k), (expCharTwo k, 0)}
  have hsub : s₀ ⊆ Finset.antidiagonal (expCharTwo k) := by
    intro x hx
    simp only [s₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Finset.mem_antidiagonal]
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_pair fun h ↦ expCharTwo_ne_zero k (Prod.mk.inj h).1.symm
  · intro x hx hnx
    rw [Finset.mem_antidiagonal] at hx
    have hy : x.1 1 + x.2 1 = 1 := by
      have h1 := DFunLike.congr_fun hx 1
      simpa [expCharTwo] using h1
    rcases (by omega : (x.1 1 = 0 ∧ x.2 1 = 1) ∨ (x.1 1 = 1 ∧ x.2 1 = 0)) with
      ⟨hx1, _⟩ | ⟨_, hx2⟩
    · have hx1ne : x.1 ≠ 0 := fun h0 ↦ hnx (by
        have hx2' : x.2 = expCharTwo k := by simpa [h0] using hx
        simp [s₀, Prod.ext_iff, h0, hx2'])
      have hnmem : x.1 ∉ f.1.support := fun hmem ↦ by
        rcases f.2 x.1 hmem with h0 | h1
        · exact hx1ne h0
        · omega
      rw [MvPolynomial.notMem_support_iff.1 hnmem, zero_mul]
    · have hx2ne : x.2 ≠ 0 := fun h0 ↦ hnx (by
        have hx1' : x.1 = expCharTwo k := by simpa [h0] using hx
        simp [s₀, Prod.ext_iff, hx1', h0])
      have hnmem : x.2 ∉ g.1.support := fun hmem ↦ by
        rcases g.2 x.2 hmem with h0 | h1
        · exact hx2ne h0
        · omega
      rw [MvPolynomial.notMem_support_iff.1 hnmem, mul_zero]

private theorem targetCharTwoMonomial_coeff_expCharTwo {K : Type*} [CommSemiring K]
    (p k : ℕ) :
    (targetCharTwoMonomial K p 1 le_rfl : MvPolynomial (Fin 2) K).coeff (expCharTwo k) =
      if p = k then 1 else 0 := by
  rw [coe_targetCharTwoMonomial, polyX_def, polyY_def,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]
  change (MvPolynomial.monomial (expCharTwo p) (1 : K)).coeff (expCharTwo k) = _
  rw [MvPolynomial.coeff_monomial]
  by_cases hpk : p = k
  · subst hpk; simp
  · have hne : expCharTwo p ≠ expCharTwo k := fun h ↦ by
      have h0 := DFunLike.congr_fun h 0
      simp only [expCharTwo, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h0
      omega
    simp [hpk, hne]

/-- Over any nontrivial commutative semiring `K`, `XuSnashallTargetCharTwo K` is not finitely
generated as a `K`-algebra. -/
theorem not_finiteType_xuSnashallTargetCharTwo (K : Type*) [CommSemiring K] [Nontrivial K] :
    ¬ Algebra.FiniteType K (XuSnashallTargetCharTwo K) := by
  refine not_finiteType_of_coeff_mul_eq (xuSnashallTargetCharTwoSubalgebra K) expCharTwo
    expCharTwo_ne_zero coeff_mul_expCharTwo ?_ ?_
  · intro g N hbound hmem
    have hlt := hbound (expCharTwo N) hmem
    simp [expCharTwo] at hlt
  · intro N
    refine ⟨targetCharTwoMonomial K N 1 le_rfl, ?_⟩
    rw [targetCharTwoMonomial_coeff_expCharTwo, ite_eq_left_iff]
    exact fun h ↦ absurd rfl h

/-- Over any nontrivial commutative semiring `K`, `XuSnashallTargetCharTwo K` is not a
Noetherian ring. -/
theorem not_isNoetherianRing_xuSnashallTargetCharTwo (K : Type*) [CommSemiring K] [Nontrivial K] :
    ¬ IsNoetherianRing (XuSnashallTargetCharTwo K) := by
  refine not_isNoetherianRing_of_coeff_mul_eq (xuSnashallTargetCharTwoSubalgebra K) expCharTwo
    coeff_mul_expCharTwo ?_
  intro N
  refine ⟨targetCharTwoMonomial K N 1 le_rfl, ?_, ?_, ?_⟩
  · rw [coe_targetCharTwoMonomial, polyX_def, polyY_def,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
    change (MvPolynomial.monomial (expCharTwo N) (1 : K)).coeff 0 = 0
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    exact fun h ↦ absurd h (expCharTwo_ne_zero N)
  · rw [targetCharTwoMonomial_coeff_expCharTwo, ite_eq_left_iff]
    exact fun h ↦ absurd rfl h
  · intro k hk
    rw [targetCharTwoMonomial_coeff_expCharTwo, ite_eq_right_iff]
    intro h; omega

private noncomputable def expCharNeTwo (k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (2 * k) + Finsupp.single 1 2

private theorem expCharNeTwo_ne_zero (k : ℕ) : expCharNeTwo k ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h 1
  simp [expCharNeTwo] at h1

private theorem coeff_mul_expCharNeTwo {K : Type*} [CommSemiring K]
    (f g : XuSnashallTargetCharNeTwo K) (k : ℕ) :
    (f * g).1.coeff (expCharNeTwo k) =
      f.1.coeff 0 * g.1.coeff (expCharNeTwo k) + f.1.coeff (expCharNeTwo k) * g.1.coeff 0 := by
  rw [Subalgebra.coe_mul, MvPolynomial.coeff_mul]
  let s₀ : Finset ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) := {(0, expCharNeTwo k), (expCharNeTwo k, 0)}
  have hsub : s₀ ⊆ Finset.antidiagonal (expCharNeTwo k) := by
    intro x hx
    simp only [s₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Finset.mem_antidiagonal]
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_pair fun h ↦ expCharNeTwo_ne_zero k (Prod.mk.inj h).1.symm
  · intro x hx hnx
    rw [Finset.mem_antidiagonal] at hx
    have hy : x.1 1 + x.2 1 = 2 := by
      have h1 := DFunLike.congr_fun hx 1
      simpa [expCharNeTwo] using h1
    by_cases hmem1 : x.1 ∈ f.1.support
    · by_cases hmem2 : x.2 ∈ g.1.support
      · exfalso
        rcases f.2 x.1 hmem1 with h0 | ⟨_, _, h1y⟩
        · exact hnx (by
            have hx2' : x.2 = expCharNeTwo k := by simpa [h0] using hx
            simp [s₀, Prod.ext_iff, h0, hx2'])
        · rcases g.2 x.2 hmem2 with h0 | ⟨_, _, h2y⟩
          · exact hnx (by
              have hx1' : x.1 = expCharNeTwo k := by simpa [h0] using hx
              simp [s₀, Prod.ext_iff, hx1', h0])
          · omega
      · rw [MvPolynomial.notMem_support_iff.1 hmem2, mul_zero]
    · rw [MvPolynomial.notMem_support_iff.1 hmem1, zero_mul]

private theorem targetCharNeTwoMonomial_coeff_expCharNeTwo {K : Type*} [CommSemiring K]
    (i k : ℕ) :
    (targetCharNeTwoMonomial K i 1 le_rfl : MvPolynomial (Fin 2) K).coeff (expCharNeTwo k) =
      if i = k then 1 else 0 := by
  rw [coe_targetCharNeTwoMonomial, polyX_def, polyY_def, mul_one,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]
  change (MvPolynomial.monomial (expCharNeTwo i) (1 : K)).coeff (expCharNeTwo k) = _
  rw [MvPolynomial.coeff_monomial]
  by_cases hik : i = k
  · subst hik; simp
  · have hne : expCharNeTwo i ≠ expCharNeTwo k := fun h ↦ by
      have h0 := DFunLike.congr_fun h 0
      simp only [expCharNeTwo, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h0
      omega
    simp [hik, hne]

/-- Over any nontrivial commutative semiring `K`, `XuSnashallTargetCharNeTwo K` is not finitely
generated as a `K`-algebra. -/
theorem not_finiteType_xuSnashallTargetCharNeTwo (K : Type*) [CommSemiring K] [Nontrivial K] :
    ¬ Algebra.FiniteType K (XuSnashallTargetCharNeTwo K) := by
  refine not_finiteType_of_coeff_mul_eq (xuSnashallTargetCharNeTwoSubalgebra K) expCharNeTwo
    expCharNeTwo_ne_zero coeff_mul_expCharNeTwo ?_ ?_
  · intro g N hbound hmem
    have hlt := hbound (expCharNeTwo N) hmem
    simp only [expCharNeTwo, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hlt
    omega
  · intro N
    refine ⟨targetCharNeTwoMonomial K N 1 le_rfl, ?_⟩
    rw [targetCharNeTwoMonomial_coeff_expCharNeTwo, ite_eq_left_iff]
    exact fun h ↦ absurd rfl h

/-- Over any nontrivial commutative semiring `K`, `XuSnashallTargetCharNeTwo K` is not a
Noetherian ring. -/
theorem not_isNoetherianRing_xuSnashallTargetCharNeTwo (K : Type*) [CommSemiring K]
    [Nontrivial K] :
    ¬ IsNoetherianRing (XuSnashallTargetCharNeTwo K) := by
  refine not_isNoetherianRing_of_coeff_mul_eq (xuSnashallTargetCharNeTwoSubalgebra K) expCharNeTwo
    coeff_mul_expCharNeTwo ?_
  intro N
  refine ⟨targetCharNeTwoMonomial K N 1 le_rfl, ?_, ?_, ?_⟩
  · rw [coe_targetCharNeTwoMonomial, polyX_def, polyY_def, mul_one,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
    change (MvPolynomial.monomial (expCharNeTwo N) (1 : K)).coeff 0 = 0
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    exact fun h ↦ absurd h (expCharNeTwo_ne_zero N)
  · rw [targetCharNeTwoMonomial_coeff_expCharNeTwo, ite_eq_left_iff]
    exact fun h ↦ absurd rfl h
  · intro k hk
    rw [targetCharNeTwoMonomial_coeff_expCharNeTwo, ite_eq_right_iff]
    intro h; omega

end Papers.arxiv_2608_17706
