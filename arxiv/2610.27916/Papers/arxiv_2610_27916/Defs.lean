module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mircea Cimpoeas, Mehrdad Nasernejad, Ayesha
   Asloob Qureshi, "On the Fluctuations of Associated Primes and Depths of Powers of Monomial
   Ideals", arXiv:2610.27916, https://arxiv.org/abs/2610.27916. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.TrivariateDepth

import Mathlib.Tactic.FinCases

/-!
# Core Definitions, Bivariate-Section Criterion, Descent Lemma, and Trivariate Depth Dichotomy

This module formalizes the foundational definitions from Section 1 and the general trivariate
monomial ideal criteria from Section 2 of *On the Fluctuations of Associated Primes and Depths of
Powers of Monomial Ideals* (`arXiv:2610.27916`):

- Persistence property, strong persistence property (and their implication in Noetherian rings),
  fluctuation in associated primes of powers, fluctuation in depths of powers, and nearly normally
  torsion-free monomial ideals (Section 1).
- The bivariate-section depth-one criterion, specialization of
  `MvPolynomial.depth_idealOfVars_quotient_eq_one_iff_of_fin_three_decomposition`.
- The descent criterion for homogeneous `(x, y)`-degree trivariate monomial ideals.
- The trivariate depth dichotomy for powers of non-principal monomial ideals.

## Main declarations

- `Papers.arxiv_2610_27916.HasPersistenceProperty`,
  `Papers.arxiv_2610_27916.HasStrongPersistenceProperty`,
  `Papers.arxiv_2610_27916.HasStrongPersistenceProperty.hasPersistenceProperty`
- `Papers.arxiv_2610_27916.HasAssFluctuation`
- `Papers.arxiv_2610_27916.HasDepthFluctuation`
- `Papers.arxiv_2610_27916.IsNearlyNormallyTorsionFree`
- `Papers.arxiv_2610_27916.trivarExp`, `Papers.arxiv_2610_27916.trivarMon`
- `Papers.arxiv_2610_27916.bivariateSectionDepthOne`
- `Papers.arxiv_2610_27916.descentIdeal`, `Papers.arxiv_2610_27916.descentCriterion`
- `Papers.arxiv_2610_27916.depth_pow_dichotomy`

## Source correspondence

Cites `MANUSCRIPT-CNQ.tex` (`arXiv:2610.27916`):

- Section 1 (persistence property, line 130; Question 1.6, lines 207–215):
  `HasPersistenceProperty`, `HasStrongPersistenceProperty`.
- Section 1 (Definition 1.1, lines 134–141): `HasAssFluctuation`.
- Section 1 (Definition 1.2, lines 143–150): `HasDepthFluctuation`.
- Section 1 (, lines 194–202): `IsNearlyNormallyTorsionFree`.
- Section 2 (, lines 228–239): `bivariateSectionDepthOne`.
- Section 2 (, lines 250–256): `descentCriterion`.
- Section 2 (, lines 697–700): `depth_pow_dichotomy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_27916

open MvPolynomial

/-! ### 1. Core Definitions (Section 1) -/

section CoreDefs

variable {R : Type*} [CommRing R]

/-- An ideal `I` in a commutative ring `R` has the *persistence property* if
`Ass(R ⧸ I ^ k) ⊆ Ass(R ⧸ I ^ (k + 1))` for all `k ≥ 1`. -/
def HasPersistenceProperty (I : Ideal R) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    associatedPrimes R (R ⧸ I ^ k) ⊆ associatedPrimes R (R ⧸ I ^ (k + 1))

lemma hasPersistenceProperty_def (I : Ideal R) :
    HasPersistenceProperty I =
      (∀ k : ℕ, 1 ≤ k →
        associatedPrimes R (R ⧸ I ^ k) ⊆ associatedPrimes R (R ⧸ I ^ (k + 1))) := by
  rfl

@[simp]
lemma hasPersistenceProperty_iff (I : Ideal R) :
    HasPersistenceProperty I ↔
      ∀ k : ℕ, 1 ≤ k →
        associatedPrimes R (R ⧸ I ^ k) ⊆ associatedPrimes R (R ⧸ I ^ (k + 1)) := by
  rfl

/-- An ideal `I` in a commutative ring `R` has the *strong persistence property* if
`(I ^ (k + 1) :_R I) = I ^ k` for all `k ≥ 1`. -/
def HasStrongPersistenceProperty (I : Ideal R) : Prop :=
  ∀ k : ℕ, 1 ≤ k → (I ^ (k + 1)).colon (I : Set R) = I ^ k

lemma hasStrongPersistenceProperty_def (I : Ideal R) :
    HasStrongPersistenceProperty I =
      (∀ k : ℕ, 1 ≤ k → (I ^ (k + 1)).colon (I : Set R) = I ^ k) := by
  rfl

@[simp]
lemma hasStrongPersistenceProperty_iff (I : Ideal R) :
    HasStrongPersistenceProperty I ↔
      ∀ k : ℕ, 1 ≤ k → (I ^ (k + 1)).colon (I : Set R) = I ^ k := by
  rfl

/-- Over a commutative Noetherian ring `R`, the strong persistence property implies the
persistence property. -/
theorem HasStrongPersistenceProperty.hasPersistenceProperty [IsNoetherianRing R] {I : Ideal R}
    (hsp : HasStrongPersistenceProperty I) : HasPersistenceProperty I := by
  classical
  intro k hk P hP
  rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
    Submodule.isAssociatedPrime_iff] at hP ⊢
  rcases hP with ⟨hPp, f, hf⟩
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
  let J : R → Ideal R := fun g ↦ (I ^ (k + 1)).colon ({g * f} : Set R)
  have hP_le : ∀ g ∈ S, P ≤ J g := by
    intro g hg r hr
    have hrf : r * f ∈ I ^ k := by
      rwa [hf, Submodule.mem_colon_singleton, smul_eq_mul] at hr
    have hgI : g ∈ I := hS ▸ Ideal.subset_span hg
    rw [Submodule.mem_colon_singleton, smul_eq_mul,
      show r * (g * f) = g * (r * f) by ring, pow_succ']
    exact Ideal.mul_mem_mul hgI hrf
  have hex : ∃ g ∈ S, P = J g := by
    by_contra! hne
    have ha : ∀ g : S, ∃ a : R, a ∈ J g.1 ∧ a ∉ P := fun g ↦
      Set.not_subset.mp fun hsub ↦ hne g.1 g.2 (le_antisymm (hP_le g.1 g.2) hsub)
    let a : S → R := fun g ↦ Classical.choose (ha g)
    have haJ : ∀ g : S, a g ∈ J g.1 := fun g ↦ (Classical.choose_spec (ha g)).1
    have haP : ∀ g : S, a g ∉ P := fun g ↦ (Classical.choose_spec (ha g)).2
    let x : R := ∏ g ∈ S.attach, a g
    have hx_mem : ∀ g ∈ S, x ∈ J g := fun g hg ↦ by
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem a (Finset.mem_attach S ⟨g, hg⟩)
      rw [show x = a ⟨g, hg⟩ * c from hc]
      exact Ideal.mul_mem_right c _ (haJ ⟨g, hg⟩)
    have hx_colon : x * f ∈ (I ^ (k + 1)).colon (I : Set R) := by
      rw [Submodule.mem_colon]
      intro s hs
      rw [← hS] at hs
      refine Submodule.span_induction (p := fun s _ ↦ (x * f) • s ∈ I ^ (k + 1)) ?_ ?_ ?_ ?_ hs
      · intro g hg
        have hxg := hx_mem g hg
        rw [Submodule.mem_colon_singleton, smul_eq_mul] at hxg
        simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hxg
      · simp
      · intro u v _ _ hu hv; rw [smul_add]; exact Submodule.add_mem _ hu hv
      · intro c u _ hu; rw [smul_comm]; exact Submodule.smul_mem _ c hu
    rw [hsp k hk] at hx_colon
    have hxP : x ∈ P := by rwa [hf, Submodule.mem_colon_singleton, smul_eq_mul]
    obtain ⟨g, _, hgP⟩ := hPp.prod_mem_iff.mp hxP
    exact haP g hgP
  obtain ⟨g, _, hg_eq⟩ := hex
  exact ⟨hPp, g * f, hg_eq⟩

end CoreDefs

section MonomialDefs

variable {σ K : Type*} [Field K]

/-- A monomial ideal `I ⊂ K[X_i : i ∈ σ]` exhibits the *phenomenon of fluctuation in associated
primes of powers* if there exist a monomial prime ideal `P` and positive integers `1 ≤ a < b < c`
such that either `P ∈ Ass(R ⧸ I ^ a)`, `P ∉ Ass(R ⧸ I ^ b)`, `P ∈ Ass(R ⧸ I ^ c)`, or
`P ∉ Ass(R ⧸ I ^ a)`, `P ∈ Ass(R ⧸ I ^ b)`, `P ∉ Ass(R ⧸ I ^ c)`. -/
def HasAssFluctuation (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ P : Ideal (MvPolynomial σ K), IsMonomialIdeal P ∧ P.IsPrime ∧
    ∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧
      ((P ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ a) ∧
        P ∉ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b) ∧
        P ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ c)) ∨
       (P ∉ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ a) ∧
        P ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b) ∧
        P ∉ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ c)))

lemma hasAssFluctuation_def (I : Ideal (MvPolynomial σ K)) :
    HasAssFluctuation I =
      (∃ P : Ideal (MvPolynomial σ K), IsMonomialIdeal P ∧ P.IsPrime ∧
        ∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧
          ((P ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ a) ∧
            P ∉ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b) ∧
            P ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ c)) ∨
           (P ∉ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ a) ∧
            P ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b) ∧
            P ∉ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ c)))) := by
  rfl

@[simp]
lemma hasAssFluctuation_iff (I : Ideal (MvPolynomial σ K)) :
    HasAssFluctuation I ↔
      ∃ P : Ideal (MvPolynomial σ K), IsMonomialIdeal P ∧ P.IsPrime ∧
        ∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧
          ((P ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ a) ∧
            P ∉ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b) ∧
            P ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ c)) ∨
           (P ∉ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ a) ∧
            P ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b) ∧
            P ∉ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ c))) := by
  rfl

/-- A monomial ideal `I ⊂ K[X_i : i ∈ σ]` exhibits the *phenomenon of fluctuation in depths of
powers* if there exist positive integers `1 ≤ a < b < c` such that either
`depth(R ⧸ I ^ a) > depth(R ⧸ I ^ b) < depth(R ⧸ I ^ c)` or
`depth(R ⧸ I ^ a) < depth(R ⧸ I ^ b) > depth(R ⧸ I ^ c)`, where depth is taken with respect to
the homogeneous maximal ideal `idealOfVars σ K`. -/
def HasDepthFluctuation (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧
    ((Ideal.depth (idealOfVars σ K)
        (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b)) <
      Ideal.depth (idealOfVars σ K)
        (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ a)) ∧
      Ideal.depth (idealOfVars σ K)
        (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b)) <
      Ideal.depth (idealOfVars σ K)
        (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ c))) ∨
     (Ideal.depth (idealOfVars σ K)
        (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ a)) <
      Ideal.depth (idealOfVars σ K)
        (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b)) ∧
      Ideal.depth (idealOfVars σ K)
        (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ c)) <
      Ideal.depth (idealOfVars σ K)
        (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b))))

lemma hasDepthFluctuation_def (I : Ideal (MvPolynomial σ K)) :
    HasDepthFluctuation I =
      (∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧
        ((Ideal.depth (idealOfVars σ K)
            (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b)) <
          Ideal.depth (idealOfVars σ K)
            (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ a)) ∧
          Ideal.depth (idealOfVars σ K)
            (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b)) <
          Ideal.depth (idealOfVars σ K)
            (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ c))) ∨
         (Ideal.depth (idealOfVars σ K)
            (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ a)) <
          Ideal.depth (idealOfVars σ K)
            (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b)) ∧
          Ideal.depth (idealOfVars σ K)
            (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ c)) <
          Ideal.depth (idealOfVars σ K)
            (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b))))) := by
  rfl

@[simp]
lemma hasDepthFluctuation_iff (I : Ideal (MvPolynomial σ K)) :
    HasDepthFluctuation I ↔
      ∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧
        ((Ideal.depth (idealOfVars σ K)
            (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b)) <
          Ideal.depth (idealOfVars σ K)
            (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ a)) ∧
          Ideal.depth (idealOfVars σ K)
            (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b)) <
          Ideal.depth (idealOfVars σ K)
            (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ c))) ∨
         (Ideal.depth (idealOfVars σ K)
            (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ a)) <
          Ideal.depth (idealOfVars σ K)
            (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b)) ∧
          Ideal.depth (idealOfVars σ K)
            (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ c)) <
          Ideal.depth (idealOfVars σ K)
            (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ b)))) := by
  rfl

/-- A monomial ideal `I ⊂ K[X_i : i ∈ σ]` is *nearly normally torsion-free* if there exist a
monomial prime ideal `P` and an integer `m ≥ 1` such that `Ass(R ⧸ I ^ t) = Min(I)` for all
`1 ≤ t ≤ m`, and `Ass(R ⧸ I ^ t) ⊆ Min(I) ∪ {P}` for all `t ≥ m + 1`. -/
def IsNearlyNormallyTorsionFree (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ P : Ideal (MvPolynomial σ K), IsMonomialIdeal P ∧ P.IsPrime ∧
    ∃ m : ℕ, 1 ≤ m ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ m →
        associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ t) = I.minimalPrimes) ∧
      (∀ t : ℕ, m + 1 ≤ t →
        associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ t) ⊆
          insert P I.minimalPrimes)

lemma isNearlyNormallyTorsionFree_def (I : Ideal (MvPolynomial σ K)) :
    IsNearlyNormallyTorsionFree I =
      (∃ P : Ideal (MvPolynomial σ K), IsMonomialIdeal P ∧ P.IsPrime ∧
        ∃ m : ℕ, 1 ≤ m ∧
          (∀ t : ℕ, 1 ≤ t → t ≤ m →
            associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ t) = I.minimalPrimes) ∧
          (∀ t : ℕ, m + 1 ≤ t →
            associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ t) ⊆
              insert P I.minimalPrimes)) := by
  rfl

@[simp]
lemma isNearlyNormallyTorsionFree_iff (I : Ideal (MvPolynomial σ K)) :
    IsNearlyNormallyTorsionFree I ↔
      ∃ P : Ideal (MvPolynomial σ K), IsMonomialIdeal P ∧ P.IsPrime ∧
        ∃ m : ℕ, 1 ≤ m ∧
          (∀ t : ℕ, 1 ≤ t → t ≤ m →
            associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ t) = I.minimalPrimes) ∧
          (∀ t : ℕ, m + 1 ≤ t →
            associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I ^ t) ⊆
              insert P I.minimalPrimes) := by
  rfl

end MonomialDefs

/-! ### 2. Trivariate Exponent Helpers, Bivariate-Section Criterion, and Descent Lemma -/

section TrivariateHelpers

/-- The trivariate exponent vector `(e₀, e₁, e₂) : Fin 3 →₀ ℕ` corresponding to
`x ^ e₀ * y ^ e₁ * z ^ e₂`. -/
noncomputable def trivarExp (e₀ e₁ e₂ : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 e₀ + Finsupp.single 1 e₁ + Finsupp.single 2 e₂

lemma trivarExp_def (e₀ e₁ e₂ : ℕ) :
    trivarExp e₀ e₁ e₂ = Finsupp.single 0 e₀ + Finsupp.single 1 e₁ + Finsupp.single 2 e₂ := by
  rfl

@[simp]
lemma trivarExp_apply_zero (e₀ e₁ e₂ : ℕ) : trivarExp e₀ e₁ e₂ 0 = e₀ := by
  simp [trivarExp]

@[simp]
lemma trivarExp_apply_one (e₀ e₁ e₂ : ℕ) : trivarExp e₀ e₁ e₂ 1 = e₁ := by
  simp [trivarExp]

@[simp]
lemma trivarExp_apply_two (e₀ e₁ e₂ : ℕ) : trivarExp e₀ e₁ e₂ 2 = e₂ := by
  simp [trivarExp]

lemma trivarExp_add (a₀ a₁ a₂ b₀ b₁ b₂ : ℕ) :
    trivarExp a₀ a₁ a₂ + trivarExp b₀ b₁ b₂ = trivarExp (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) := by
  ext i
  fin_cases i <;> simp

lemma trivarExp_le_iff {a₀ a₁ a₂ b₀ b₁ b₂ : ℕ} :
    trivarExp a₀ a₁ a₂ ≤ trivarExp b₀ b₁ b₂ ↔ a₀ ≤ b₀ ∧ a₁ ≤ b₁ ∧ a₂ ≤ b₂ := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> simpa

lemma trivarExp_eq_iff {a₀ a₁ a₂ b₀ b₁ b₂ : ℕ} :
    trivarExp a₀ a₁ a₂ = trivarExp b₀ b₁ b₂ ↔ a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h,
      by simpa using congrArg (· 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The trivariate monomial `x ^ e₀ * y ^ e₁ * z ^ e₂` in `MvPolynomial (Fin 3) K`. -/
noncomputable def trivarMon (K : Type*) [CommSemiring K] (e₀ e₁ e₂ : ℕ) :
    MvPolynomial (Fin 3) K :=
  monomial (trivarExp e₀ e₁ e₂) (1 : K)

lemma trivarMon_def (K : Type*) [CommSemiring K] (e₀ e₁ e₂ : ℕ) :
    trivarMon K e₀ e₁ e₂ = monomial (trivarExp e₀ e₁ e₂) (1 : K) := by
  rfl

lemma trivarMon_eq_X_pow_mul (K : Type*) [CommSemiring K] (e₀ e₁ e₂ : ℕ) :
    trivarMon K e₀ e₁ e₂ =
      (X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ e₀ * X 1 ^ e₁ * X 2 ^ e₂ := by
  rw [trivarMon_def, trivarExp_def]
  simp only [X_pow_eq_monomial, monomial_mul_monomial, mul_one]

lemma trivarMon_mul (K : Type*) [CommSemiring K] (a₀ a₁ a₂ b₀ b₁ b₂ : ℕ) :
    trivarMon K a₀ a₁ a₂ * trivarMon K b₀ b₁ b₂ =
      trivarMon K (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) := by
  simp only [trivarMon_def, monomial_mul_monomial, mul_one, trivarExp_add]

lemma trivarMon_pow (K : Type*) [CommSemiring K] (e₀ e₁ e₂ n : ℕ) :
    trivarMon K e₀ e₁ e₂ ^ n = trivarMon K (n * e₀) (n * e₁) (n * e₂) := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_mul, trivarMon_def]
    have h0 : trivarExp 0 0 0 = 0 := by ext i; fin_cases i <;> simp
    rw [h0, monomial_zero']
    rfl
  | succ n ih =>
    rw [pow_succ, ih, trivarMon_mul]
    congr 1 <;> ring

end TrivariateHelpers

section Section2General

variable {K : Type*} [Field K]

/-- **Bivariate-section depth-one criterion**: for `a > i p > ⋯ > i 1 > i 0 = 0`
and nonzero monomial ideals `J j ⊂ K[y, z]` (automatically proper from the minimal-generator
hypothesis on `x ^ a`) whose minimal generators compose the minimal generators of
`I = (x ^ a) + ∑ j, x ^ (i j) J j ⊂ K[x, y, z]`, one has `depth_𝔪(R ⧸ I) = 1` iff every `J j` is
principal `(u j)` with strict divisibilities `u_p ∣ u_{p-1} ∣ ⋯ ∣ u_0`. -/
theorem bivariateSectionDepthOne {p a : ℕ} {i : Fin (p + 1) → ℕ}
    (hi0 : i 0 = 0) (hi_mono : StrictMono i) (hia : i ⟨p, Nat.lt_succ_self p⟩ < a)
    {J : Fin (p + 1) → Ideal (MvPolynomial (Fin 2) K)}
    (hJ_mon : ∀ j, IsMonomialIdeal (J j))
    (hJ_ne_bot : ∀ j, J j ≠ ⊥)
    (I : Ideal (MvPolynomial (Fin 3) K))
    (hI_eq : I = Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ a} ⊔
      ⨆ j : Fin (p + 1),
        Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ i j} *
          (J j).map (rename Fin.succ).toRingHom)
    (hG : minimalMonomialExponents I =
      insert (Finsupp.single 0 a)
        (⋃ j : Fin (p + 1), (fun α : Fin 2 →₀ ℕ ↦
          Finsupp.single 0 (i j) + Finsupp.mapDomain Fin.succ α) ''
            minimalMonomialExponents (J j))) :
    Ideal.depth (idealOfVars (Fin 3) K)
        (ModuleCat.of (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I)) = 1 ↔
      ∃ u : Fin (p + 1) → (Fin 2 →₀ ℕ),
        (∀ j, J j = Ideal.span {monomial (u j) (1 : K)}) ∧ StrictAnti u :=
  depth_idealOfVars_quotient_eq_one_iff_of_fin_three_decomposition
    hi0 hi_mono hia hJ_mon hJ_ne_bot I hI_eq hG

/-- **Trivariate depth dichotomy for powers**: for any non-principal
monomial ideal `I ⊂ K[x, y, z]` and any `t ≥ 1`, `depth_𝔪(R ⧸ I ^ t)` equals `0` when
`𝔪 ∈ Ass(R ⧸ I ^ t)` and `1` when `𝔪 ∉ Ass(R ⧸ I ^ t)`. -/
theorem depth_pow_dichotomy {I : Ideal (MvPolynomial (Fin 3) K)}
    (hI : IsMonomialIdeal I) (hnp : ¬ I.IsPrincipal) {t : ℕ} (ht : 1 ≤ t) :
    (idealOfVars (Fin 3) K ∈
        associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I ^ t) →
      Ideal.depth (idealOfVars (Fin 3) K)
        (ModuleCat.of (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I ^ t)) = 0) ∧
    (idealOfVars (Fin 3) K ∉
        associatedPrimes (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I ^ t) →
      Ideal.depth (idealOfVars (Fin 3) K)
        (ModuleCat.of (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K ⧸ I ^ t)) = 1) :=
  hI.depth_idealOfVars_quotient_pow_of_not_isPrincipal hnp ht

/-- The monomial ideal `I = (u_0, …, u_s) ⊂ K[x, y, z]` generated by
`u_i = x ^ (D - k i) * y ^ (k i) * z ^ (c i)` for `i : Fin (s + 1)`. -/
noncomputable def descentIdeal (K : Type*) [CommSemiring K] {s : ℕ} (D : ℕ)
    (k c : Fin (s + 1) → ℕ) : Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span (Set.range fun j : Fin (s + 1) ↦ trivarMon K (D - k j) (k j) (c j))

lemma descentIdeal_def (K : Type*) [CommSemiring K] {s : ℕ} (D : ℕ) (k c : Fin (s + 1) → ℕ) :
    descentIdeal K D k c =
      Ideal.span (Set.range fun j : Fin (s + 1) ↦ trivarMon K (D - k j) (k j) (c j)) := by
  rfl

lemma isMonomialIdeal_descentIdeal {s : ℕ} (D : ℕ) (k c : Fin (s + 1) → ℕ) :
    IsMonomialIdeal (descentIdeal K D k c) := by
  rw [descentIdeal_def]
  have hrange :
      Set.range (fun j : Fin (s + 1) ↦ trivarMon K (D - k j) (k j) (c j)) =
        (fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
          Set.range (fun j : Fin (s + 1) ↦ trivarExp (D - k j) (k j) (c j)) := by
    ext f
    simp [trivarMon_def]
  rw [hrange]
  exact isMonomialIdeal_span_monomial_image _

/-- **Descent criterion for `(x, y)`-equidegree trivariate monomial ideals**: let `D ≥ 1`, `0 =
k 0 < k 1 < ⋯ < k s = D`, and `c 0 = 0`. For the
monomial ideal `I = (x ^ (D - k j) * y ^ (k j) * z ^ (c j) : 0 ≤ j ≤ s) ⊂ K[x, y, z]`, one has
`𝔪 ∉ Ass(R ⧸ I)` if and only if `c` is monotone (`c 0 ≤ c 1 ≤ ⋯ ≤ c s`). -/
theorem descentCriterion {s D : ℕ} (hD : 1 ≤ D) {k c : Fin (s + 1) → ℕ}
    (hk0 : k 0 = 0) (hk_mono : StrictMono k) (hks : k ⟨s, Nat.lt_succ_self s⟩ = D)
    (hc0 : c 0 = 0) :
    idealOfVars (Fin 3) K ∉
        associatedPrimes (MvPolynomial (Fin 3) K)
          (MvPolynomial (Fin 3) K ⧸ descentIdeal K D k c) ↔
      Monotone c := by
  have hs : 1 ≤ s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    subst hs_eq
    have h0 : k 0 = D := hks
    omega
  obtain ⟨p, rfl⟩ : ∃ p, s = p + 1 := ⟨s - 1, by omega⟩
  have hk_le_D : ∀ j : Fin (p + 2), k j ≤ D := fun j ↦ by
    have hle : j ≤ ⟨p + 1, Nat.lt_succ_self (p + 1)⟩ := Fin.le_last j
    exact hks ▸ hk_mono.monotone hle
  -- Set up the bivariate-section decomposition `i j = D - k (p + 1 - j)` and `J j = (y^{k} z^{c})`.
  let idx : Fin (p + 1) → Fin (p + 2) := fun j ↦ ⟨p + 1 - j.1, by omega⟩
  let iSeq : Fin (p + 1) → ℕ := fun j ↦ D - k (idx j)
  let uExp : Fin (p + 1) → (Fin 2 →₀ ℕ) := fun j ↦
    Finsupp.single 0 (k (idx j)) + Finsupp.single 1 (c (idx j))
  let J : Fin (p + 1) → Ideal (MvPolynomial (Fin 2) K) := fun j ↦
    Ideal.span {monomial (uExp j) (1 : K)}
  have hidx_pos : ∀ j : Fin (p + 1), 0 < (idx j).1 := fun j ↦ by
    dsimp [idx]; omega
  have hidx_k_pos : ∀ j : Fin (p + 1), 0 < k (idx j) := fun j ↦ by
    have hlt : (0 : Fin (p + 2)) < idx j := by
      change (0 : ℕ) < (idx j).1
      exact hidx_pos j
    exact hk0 ▸ hk_mono hlt
  have hi0 : iSeq 0 = 0 := by
    have hlast : idx 0 = ⟨p + 1, Nat.lt_succ_self (p + 1)⟩ := Fin.ext (by simp [idx])
    simp [iSeq, hlast, hks]
  have hi_mono : StrictMono iSeq := by
    intro j₁ j₂ hlt
    have hidx_gt : idx j₂ < idx j₁ := by
      change (idx j₂).1 < (idx j₁).1
      dsimp [idx]; omega
    have hk_lt : k (idx j₂) < k (idx j₁) := hk_mono hidx_gt
    have hle1 : k (idx j₁) ≤ D := hk_le_D (idx j₁)
    dsimp [iSeq]
    omega
  have hia : iSeq ⟨p, Nat.lt_succ_self p⟩ < D := by
    have hpos := hidx_k_pos ⟨p, Nat.lt_succ_self p⟩
    have hle := hk_le_D (idx ⟨p, Nat.lt_succ_self p⟩)
    dsimp [iSeq]; omega
  have hJ_mon : ∀ j, IsMonomialIdeal (J j) := fun j ↦ by
    dsimp [J]
    rw [← Set.image_singleton (f := fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : K))]
    exact isMonomialIdeal_span_monomial_image _
  have hJ_ne_bot : ∀ j, J j ≠ ⊥ := fun j hbot ↦ by
    have hmem : monomial (uExp j) (1 : K) ∈ J j := Ideal.subset_span (Set.mem_singleton _)
    rw [hbot, Ideal.mem_bot] at hmem
    exact one_ne_zero (monomial_eq_zero.mp hmem)
  have hmin_J : ∀ j, minimalMonomialExponents (J j) = {uExp j} := fun j ↦ by
    symm
    rw [(hJ_mon j).eq_minimalMonomialExponents_iff]
    exact ⟨Set.subsingleton_singleton.isAntichain _, by simp [J]⟩
  have hlift_exp : ∀ j : Fin (p + 1),
      Finsupp.single 0 (iSeq j) + Finsupp.mapDomain Fin.succ (uExp j) =
        trivarExp (D - k (idx j)) (k (idx j)) (c (idx j)) := fun j ↦ by
    ext r
    have h01 : Finsupp.mapDomain Fin.succ (uExp j) 0 = 0 :=
      Finsupp.mapDomain_of_notMem_range _ 0 (by rintro ⟨a, ha⟩; exact Fin.succ_ne_zero a ha)
    have h11 : Finsupp.mapDomain Fin.succ (uExp j) 1 = uExp j 0 :=
      Finsupp.mapDomain_apply_of_injective (Fin.succ_injective 2) _ 0
    have h21 : Finsupp.mapDomain Fin.succ (uExp j) 2 = uExp j 1 :=
      Finsupp.mapDomain_apply_of_injective (Fin.succ_injective 2) _ 1
    fin_cases r
    · simp [iSeq, h01]
    · simp [h11, uExp]
    · simp [h21, uExp]
  have hI_eq : descentIdeal K D k c =
      Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ D} ⊔
        ⨆ j : Fin (p + 1),
          Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ iSeq j} *
            (J j).map (rename Fin.succ).toRingHom := by
    have hterm : ∀ j : Fin (p + 1),
        Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ iSeq j} *
          (J j).map (rename Fin.succ).toRingHom =
            Ideal.span {trivarMon K (D - k (idx j)) (k (idx j)) (c (idx j))} := fun j ↦ by
      dsimp [J]
      rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton]
      congr 1
      ext f
      simp only [Set.mem_singleton_iff]
      have hprod :
          (X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ iSeq j *
            (rename (R := K) Fin.succ) (monomial (uExp j) (1 : K)) =
              trivarMon K (D - k (idx j)) (k (idx j)) (c (idx j)) := by
        rw [X_pow_eq_monomial, rename_monomial, monomial_mul_monomial, mul_one,
          hlift_exp j, trivarMon_def]
      exact ⟨fun h ↦ h.trans hprod, fun h ↦ h.trans hprod.symm⟩
    simp_rw [hterm]
    rw [descentIdeal_def, ← Ideal.span_iUnion, ← Ideal.span_union]
    congr 1
    ext f
    simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨r, rfl⟩
      by_cases hr : r.1 = 0
      · left
        have hr0 : r = 0 := Fin.ext hr
        subst hr0
        rw [hk0, Nat.sub_zero, hc0, trivarMon_eq_X_pow_mul]
        simp
      · right
        refine ⟨⟨p + 1 - r.1, by omega⟩, ?_⟩
        have hidx_eq : idx ⟨p + 1 - r.1, by omega⟩ = r := Fin.ext (by dsimp [idx]; omega)
        rw [hidx_eq]
    · rintro (rfl | ⟨j, rfl⟩)
      · refine ⟨0, ?_⟩
        rw [hk0, Nat.sub_zero, hc0, trivarMon_eq_X_pow_mul]
        simp
      · exact ⟨idx j, rfl⟩
  have hgen_set :
      Set.range (fun j : Fin (p + 2) ↦ trivarExp (D - k j) (k j) (c j)) =
        insert (Finsupp.single 0 D)
          (⋃ j : Fin (p + 1), (fun α : Fin 2 →₀ ℕ ↦
            Finsupp.single 0 (iSeq j) + Finsupp.mapDomain Fin.succ α) ''
              minimalMonomialExponents (J j)) := by
    simp_rw [hmin_J, Set.image_singleton, hlift_exp]
    ext α
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, rfl⟩
      by_cases hr : r.1 = 0
      · left
        have hr0 : r = 0 := Fin.ext hr
        subst hr0
        ext q; fin_cases q <;> simp [hk0, hc0]
      · right
        refine ⟨⟨p + 1 - r.1, by omega⟩, ?_⟩
        have hidx_eq : idx ⟨p + 1 - r.1, by omega⟩ = r := Fin.ext (by dsimp [idx]; omega)
        rw [hidx_eq]
    · rintro (rfl | ⟨j, rfl⟩)
      · refine ⟨0, ?_⟩
        ext q; fin_cases q <;> simp [hk0, hc0]
      · exact ⟨idx j, rfl⟩
  have hantichain :
      IsAntichain (· ≤ ·) (Set.range fun j : Fin (p + 2) ↦ trivarExp (D - k j) (k j) (c j)) := by
    rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ hne hle
    have h0 := (trivarExp_le_iff.mp hle).1
    have h1 := (trivarExp_le_iff.mp hle).2.1
    have hle1 := hk_le_D r₁
    have hle2 := hk_le_D r₂
    have hkeq : k r₁ = k r₂ := by omega
    have hreq : r₁ = r₂ := hk_mono.injective hkeq
    exact hne (congrArg (fun j : Fin (p + 2) ↦ trivarExp (D - k j) (k j) (c j)) hreq)
  have hG : minimalMonomialExponents (descentIdeal K D k c) =
      insert (Finsupp.single 0 D)
        (⋃ j : Fin (p + 1), (fun α : Fin 2 →₀ ℕ ↦
          Finsupp.single 0 (iSeq j) + Finsupp.mapDomain Fin.succ α) ''
            minimalMonomialExponents (J j)) := by
    rw [← hgen_set]
    symm
    rw [(isMonomialIdeal_descentIdeal D k c).eq_minimalMonomialExponents_iff]
    refine ⟨hantichain, ?_⟩
    rw [descentIdeal_def]
    congr 1
    ext f
    simp [trivarMon_def]
  have hI_np : ¬ (descentIdeal K D k c).IsPrincipal := by
    intro hpr
    have hne : descentIdeal K D k c ≠ ⊥ := by
      intro hbot
      have hmem : trivarMon K (D - k 0) (k 0) (c 0) ∈ descentIdeal K D k c :=
        Ideal.subset_span ⟨0, rfl⟩
      rw [hbot, Ideal.mem_bot, trivarMon_def] at hmem
      exact one_ne_zero (monomial_eq_zero.mp hmem)
    obtain ⟨δ, hδ⟩ := (isMonomialIdeal_descentIdeal D k c).eq_span_singleton_monomial_of_isPrincipal
      hpr hne
    have hmin_sub : minimalMonomialExponents (descentIdeal K D k c) ⊆ {δ} := by
      refine IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span (by simpa using hδ)
    have h0_mem : trivarExp (D - k 0) (k 0) (c 0) ∈
        minimalMonomialExponents (descentIdeal K D k c) := by
      rw [hG, ← hgen_set]; exact ⟨0, rfl⟩
    have h1_mem : trivarExp (D - k ⟨p + 1, Nat.lt_succ_self _⟩)
        (k ⟨p + 1, Nat.lt_succ_self _⟩) (c ⟨p + 1, Nat.lt_succ_self _⟩) ∈
        minimalMonomialExponents (descentIdeal K D k c) := by
      rw [hG, ← hgen_set]; exact ⟨⟨p + 1, Nat.lt_succ_self _⟩, rfl⟩
    have heq : trivarExp (D - k 0) (k 0) (c 0) =
        trivarExp (D - k ⟨p + 1, Nat.lt_succ_self _⟩)
          (k ⟨p + 1, Nat.lt_succ_self _⟩) (c ⟨p + 1, Nat.lt_succ_self _⟩) :=
      (Set.mem_singleton_iff.mp (hmin_sub h0_mem)).trans
        (Set.mem_singleton_iff.mp (hmin_sub h1_mem)).symm
    have hk_eq := (trivarExp_eq_iff.mp heq).2.1
    rw [hk0, hks] at hk_eq
    omega
  have hI_mon := isMonomialIdeal_descentIdeal (K := K) D k c
  rw [← hI_mon.depth_idealOfVars_quotient_eq_one_iff_of_not_isPrincipal hI_np]
  rw [bivariateSectionDepthOne hi0 hi_mono hia hJ_mon hJ_ne_bot _ hI_eq hG]
  constructor
  · rintro ⟨u, hu_eq, hu_anti⟩
    have hu_is_uExp : ∀ j : Fin (p + 1), u j = uExp j := fun j ↦ by
      have hmin1 : minimalMonomialExponents (J j) = {u j} := by
        symm
        rw [(hJ_mon j).eq_minimalMonomialExponents_iff]
        exact ⟨Set.subsingleton_singleton.isAntichain _, by simpa using hu_eq j⟩
      have hset : ({u j} : Set (Fin 2 →₀ ℕ)) = {uExp j} := hmin1.symm.trans (hmin_J j)
      exact Set.singleton_eq_singleton_iff.mp hset
    intro r₁ r₂ hle
    by_cases hr₁ : r₁.1 = 0
    · have hr₁0 : r₁ = 0 := Fin.ext hr₁
      subst hr₁0
      rw [hc0]
      exact Nat.zero_le _
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have hr₂ : r₂.1 ≠ 0 := by
          have : r₁.1 < r₂.1 := hlt
          omega
        let j₁ : Fin (p + 1) := ⟨p + 1 - r₁.1, by omega⟩
        let j₂ : Fin (p + 1) := ⟨p + 1 - r₂.1, by omega⟩
        have hjlt : j₂ < j₁ := by
          change j₂.1 < j₁.1
          dsimp [j₁, j₂]
          have : r₁.1 < r₂.1 := hlt
          omega
        have hanti := hu_anti hjlt
        rw [hu_is_uExp j₁, hu_is_uExp j₂] at hanti
        have hle1 : uExp j₁ 1 ≤ uExp j₂ 1 := hanti.le 1
        have hidx1 : idx j₁ = r₁ := Fin.ext (by dsimp [idx, j₁]; omega)
        have hidx2 : idx j₂ = r₂ := Fin.ext (by dsimp [idx, j₂]; omega)
        simpa [uExp, hidx1, hidx2] using hle1
  · intro hc_mono
    refine ⟨uExp, fun j ↦ rfl, ?_⟩
    intro j₁ j₂ hjlt
    have hidx_gt : idx j₂ < idx j₁ := by
      change (idx j₂).1 < (idx j₁).1
      dsimp [idx]
      have : j₁.1 < j₂.1 := hjlt
      omega
    have hk_lt : k (idx j₂) < k (idx j₁) := hk_mono hidx_gt
    have hc_le : c (idx j₂) ≤ c (idx j₁) := hc_mono hidx_gt.le
    refine lt_of_le_of_ne ?_ ?_
    · intro q
      fin_cases q
      · simpa [uExp] using hk_lt.le
      · simpa [uExp] using hc_le
    · intro heq
      have h0 := congrArg (· (0 : Fin 2)) heq
      have hu1 : uExp j₁ 0 = k (idx j₁) := by simp [uExp]
      have hu2 : uExp j₂ 0 = k (idx j₂) := by simp [uExp]
      rw [hu1, hu2] at h0
      omega

end Section2General

end Papers.arxiv_2610_27916
