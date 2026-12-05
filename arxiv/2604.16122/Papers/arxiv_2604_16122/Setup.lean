module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Math Dicker, "Adolf Hurwitz and the
   Fundamental Theorem of Galois Theorie: The Königsberg Lectures of 1890-1891",
   arXiv:2604.16122 (v1), https://arxiv.org/abs/2604.16122v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import PaperLib.FieldTheory.Galois.HurwitzResolvent
import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Hurwitz's Galois-Theory Setup, Primitive Linear Forms, and Rational Substitutions

Foundational setup for the reconstruction of Adolf Hurwitz's 1890-1891 Königsberg lectures
and 1 July 1909 diary proof of the fundamental theorem of Galois theory.

## Main declarations

- `Papers.arxiv_2604_16122.hurwitzLinearForm`: linear combination `∑ k, a k * x (σ k)`
  associated with a weight vector `a : Fin n → ℤ` and a permutation `σ : Equiv.Perm (Fin n)`.
- `Papers.arxiv_2604_16122.exists_nat_injective_hurwitzLinearForm`: Galois's Lemma II showing
  that natural-number weights `a : Fin n → ℕ` exist for which the `n!` values `V_σ` are
  pairwise distinct (specialized to `24` distinct values when `n = 4`).
- `Papers.arxiv_2604_16122.evalRatExpr` and `Papers.arxiv_2604_16122.AdmitsSubst`:
  evaluation of rational functions in `x_0, ..., x_{n-1}` over a subfield `R ≤ L` and
  invariance under a permutation `σ : Equiv.Perm (Fin n)` with guarded denominator.
- `Papers.arxiv_2604_16122.esymm_mem_subfield_of_prod_eq_map`,
  `Papers.arxiv_2604_16122.quartic_splitting_bridge`, and
  `Papers.arxiv_2604_16122.quartic_splitting_bridge_of_distinct_roots`: connection from a
  quartic `f ∈ ℚ[X]` with four distinct roots in its splitting field `L` to the general Hurwitz
  standing hypotheses over any subfield `R ≤ L`.

## Source correspondence

- `artikel1.tex:89-123` (concrete quartic `f ∈ ℚ[x]`, four distinct roots, subfield `R ⊆ L`)
- `artikel1.tex:93-105, 233-235` (Galois's Lemma II: `n! = 24` distinct values `V_1, ..., V_24`)
- `artikel1.tex:183-186` (elementary symmetric functions in `R`, `R`-rational functions)
-/

namespace Papers.arxiv_2604_16122

public section

open scoped BigOperators

section LinearForms

/-- Hurwitz's linear combination `V_σ = ∑ k, a k * x (σ k)` for integer weights `a : Fin n → ℤ`
and permutation `σ : Equiv.Perm (Fin n)`. -/
def hurwitzLinearForm {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (a : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) : L :=
  ∑ k : Fin n, (a k : L) * x (σ k)

theorem hurwitzLinearForm_def {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (a : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    hurwitzLinearForm x a σ = ∑ k : Fin n, (a k : L) * x (σ k) := by rfl

@[simp]
theorem hurwitzLinearForm_apply {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (a : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    hurwitzLinearForm x a σ = ∑ k : Fin n, (a k : L) * x (σ k) := by rfl

/-- Galois's Lemma II (`artikel1.tex:93-105`): for pairwise distinct `x_0, ..., x_{n-1}` in a
characteristic-zero field `L`, there exist natural-number weights `a : Fin n → ℕ` such that the
`n!` linear combinations `∑ k, a k * x (σ k)` are pairwise distinct. -/
theorem exists_nat_injective_hurwitzLinearForm {n : ℕ} {L : Type*} [Field L] [CharZero L]
    {x : Fin n → L} (hx : Function.Injective x) :
    ∃ a : Fin n → ℕ,
      Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
        hurwitzLinearForm x (fun k ↦ (a k : ℤ)) σ) := by
  classical
  let pairs := Finset.univ.filter (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ p.1 ≠ p.2)
  let diffPoly (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : MvPolynomial (Fin n) L :=
    ∑ k : Fin n, MvPolynomial.X k * MvPolynomial.C (x (p.1 k) - x (p.2 k))
  let prodPoly : MvPolynomial (Fin n) L := ∏ p ∈ pairs, diffPoly p
  have hdiff_ne : ∀ p ∈ pairs, diffPoly p ≠ 0 := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hk : ∃ k : Fin n, p.1 k ≠ p.2 k := by
      by_contra h
      push Not at h
      exact hp (Equiv.ext h)
    obtain ⟨k₀, hk₀⟩ := hk
    intro h0
    have hc : (diffPoly p).coeff (Finsupp.single k₀ 1) = 0 := by simp [h0]
    simp only [diffPoly, MvPolynomial.coeff_sum] at hc
    have hterm : ∀ k : Fin n,
        (MvPolynomial.X k * MvPolynomial.C (x (p.1 k) - x (p.2 k))).coeff
          (Finsupp.single k₀ 1) =
          if k = k₀ then x (p.1 k₀) - x (p.2 k₀) else 0 := by
      intro k
      rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      by_cases hkk₀ : k = k₀
      · subst hkk₀
        simp
      · have hne : Finsupp.single k 1 ≠ Finsupp.single k₀ (1 : ℕ) :=
          fun h ↦ hkk₀ ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp h)
        simp [hkk₀, hne]
    have hsum : (∑ k : Fin n,
        (MvPolynomial.X k * MvPolynomial.C (x (p.1 k) - x (p.2 k))).coeff
          (Finsupp.single k₀ 1)) = x (p.1 k₀) - x (p.2 k₀) := by
      rw [Finset.sum_congr rfl (fun k _ ↦ hterm k)]
      simp
    rw [hsum, sub_eq_zero] at hc
    exact hk₀ (hx hc)
  have hprod_ne : prodPoly ≠ 0 := Finset.prod_ne_zero_iff.mpr hdiff_ne
  obtain ⟨a, ha⟩ := MvPolynomial.exists_nat_aeval_ne_zero prodPoly hprod_ne
  refine ⟨a, fun σ τ hστ ↦ ?_⟩
  by_contra hne
  have hmem : (σ, τ) ∈ pairs := by simp [pairs, hne]
  have hzero : MvPolynomial.eval (fun k ↦ (a k : L)) (diffPoly (σ, τ)) = 0 := by
    simp only [diffPoly, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      mul_sub, Finset.sum_sub_distrib]
    have heq : hurwitzLinearForm x (fun k ↦ (a k : ℤ)) σ =
        hurwitzLinearForm x (fun k ↦ (a k : ℤ)) τ := hστ
    simp only [hurwitzLinearForm_apply, Int.cast_natCast] at heq
    rw [sub_eq_zero]
    convert heq using 2
  have hprod0 : MvPolynomial.eval (fun k ↦ (a k : L)) prodPoly = 0 := by
    simp only [prodPoly, map_prod]
    exact Finset.prod_eq_zero hmem hzero
  exact ha hprod0

/-- Integer-weight version of Galois's Lemma II (`artikel1.tex:233-235`). -/
theorem exists_int_injective_hurwitzLinearForm {n : ℕ} {L : Type*} [Field L] [CharZero L]
    {x : Fin n → L} (hx : Function.Injective x) :
    ∃ a : Fin n → ℤ,
      Function.Injective (fun σ : Equiv.Perm (Fin n) ↦ hurwitzLinearForm x a σ) := by
  obtain ⟨a, ha⟩ := exists_nat_injective_hurwitzLinearForm hx
  exact ⟨fun k ↦ (a k : ℤ), ha⟩

/-- In degree `4` (`artikel1.tex:93-104`), natural-number weights `a : Fin 4 → ℕ` exist for
which the `24` values `hurwitzLinearForm x (fun k ↦ (a k : ℤ)) σ` (`σ ∈ S_4`) are pairwise
distinct, so their range has cardinality `24`. -/
theorem exists_nat_injective_hurwitzLinearForm_four {L : Type*} [Field L] [CharZero L]
    {x : Fin 4 → L} (hx : Function.Injective x) :
    ∃ a : Fin 4 → ℕ,
      Function.Injective (fun σ : Equiv.Perm (Fin 4) ↦
        hurwitzLinearForm x (fun k ↦ (a k : ℤ)) σ) ∧
      Nat.card (Set.range (fun σ : Equiv.Perm (Fin 4) ↦
        hurwitzLinearForm x (fun k ↦ (a k : ℤ)) σ)) = 24 := by
  obtain ⟨a, ha⟩ := exists_nat_injective_hurwitzLinearForm hx
  refine ⟨a, ha, ?_⟩
  rw [Nat.card_range_of_injective ha, Nat.card_eq_fintype_card]
  decide

end LinearForms

section RationalFunctions

/-- Value of a rational function `P / Q` (with coefficients in `R : Subfield L`) evaluated at
`y : Fin n → L`. Totalized to `0` when `Q(y) = 0`; guarded explicitly in `AdmitsSubst`. -/
noncomputable def evalRatExpr {n : ℕ} {L : Type*} [Field L] (R : Subfield L)
    (P Q : MvPolynomial (Fin n) ↥R) (y : Fin n → L) : L :=
  MvPolynomial.eval y (MvPolynomial.map R.subtype P) /
    MvPolynomial.eval y (MvPolynomial.map R.subtype Q)

theorem evalRatExpr_def {n : ℕ} {L : Type*} [Field L] (R : Subfield L)
    (P Q : MvPolynomial (Fin n) ↥R) (y : Fin n → L) :
    evalRatExpr R P Q y =
      MvPolynomial.eval y (MvPolynomial.map R.subtype P) /
        MvPolynomial.eval y (MvPolynomial.map R.subtype Q) := by rfl

@[simp]
theorem evalRatExpr_one {n : ℕ} {L : Type*} [Field L] (R : Subfield L)
    (P : MvPolynomial (Fin n) ↥R) (y : Fin n → L) :
    evalRatExpr R P 1 y = MvPolynomial.eval y (MvPolynomial.map R.subtype P) := by
  simp [evalRatExpr_def]

/-- A rational function `(P, Q)` at `x` admits the substitution `σ : Equiv.Perm (Fin n)`
when the denominator is nonzero at both `x` and `x ∘ σ`, and `P(x ∘ σ)/Q(x ∘ σ) = P(x)/Q(x)`. -/
def AdmitsSubst {n : ℕ} {L : Type*} [Field L] (R : Subfield L)
    (x : Fin n → L) (P Q : MvPolynomial (Fin n) ↥R) (σ : Equiv.Perm (Fin n)) : Prop :=
  MvPolynomial.eval x (MvPolynomial.map R.subtype Q) ≠ 0 ∧
    MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype Q) ≠ 0 ∧
    evalRatExpr R P Q (x ∘ σ) = evalRatExpr R P Q x

theorem admitsSubst_def {n : ℕ} {L : Type*} [Field L] (R : Subfield L)
    (x : Fin n → L) (P Q : MvPolynomial (Fin n) ↥R) (σ : Equiv.Perm (Fin n)) :
    AdmitsSubst R x P Q σ =
      (MvPolynomial.eval x (MvPolynomial.map R.subtype Q) ≠ 0 ∧
        MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype Q) ≠ 0 ∧
        evalRatExpr R P Q (x ∘ σ) = evalRatExpr R P Q x) := by rfl

@[simp]
theorem admitsSubst_iff {n : ℕ} {L : Type*} [Field L] (R : Subfield L)
    (x : Fin n → L) (P Q : MvPolynomial (Fin n) ↥R) (σ : Equiv.Perm (Fin n)) :
    AdmitsSubst R x P Q σ ↔
      MvPolynomial.eval x (MvPolynomial.map R.subtype Q) ≠ 0 ∧
        MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype Q) ≠ 0 ∧
        evalRatExpr R P Q (x ∘ σ) = evalRatExpr R P Q x := by rfl

theorem admitsSubst_one_iff {n : ℕ} {L : Type*} [Field L] (R : Subfield L)
    (x : Fin n → L) (P : MvPolynomial (Fin n) ↥R) (σ : Equiv.Perm (Fin n)) :
    AdmitsSubst R x P 1 σ ↔
      MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype P) =
        MvPolynomial.eval x (MvPolynomial.map R.subtype P) := by
  simp [AdmitsSubst]

end RationalFunctions

section ElementarySymmetric

/-- If `∏ i, (X - C (x i))` equals a polynomial over `R : Subfield L`, then all elementary
symmetric functions of `x` belong to `R` (`artikel1.tex:122, 183-184`). -/
theorem esymm_mem_subfield_of_prod_eq_map {n : ℕ} {L : Type*} [Field L]
    (R : Subfield L) {x : Fin n → L} {g : Polynomial ↥R}
    (hg : (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))) = g.map R.subtype)
    (k : ℕ) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R :=
  Polynomial.esymm_mem_subfield_of_prod_eq_map R hg k

/-- Concrete quartic bridge (`artikel1.tex:89-123`): given a separable quartic `f ∈ ℚ[X]`
splitting over `L` (`CharZero L`) with distinct roots `x : Fin 4 → L`, for any intermediate
subfield `R : Subfield L`, the elementary symmetric functions of `x` lie in `R` and `f` lifts
to a polynomial over `R`. -/
theorem quartic_splitting_bridge {L : Type*} [Field L] [CharZero L]
    (f : Polynomial ℚ) (hf_deg : f.natDegree = 4) (hf_sep : f.Separable)
    {x : Fin 4 → L}
    (hx_prod : f.map (algebraMap ℚ L) =
      Polynomial.C (algebraMap ℚ L f.leadingCoeff) *
        ∏ i : Fin 4, (Polynomial.X - Polynomial.C (x i))) :
    Function.Injective x ∧
      (∀ (R : Subfield L) (k : ℕ),
        MvPolynomial.eval x (MvPolynomial.esymm (Fin 4) L k) ∈ R) ∧
      (∀ R : Subfield L, ∃ fR : Polynomial ↥R,
        fR.map R.subtype = f.map (algebraMap ℚ L)) := by
  have hsepL : (f.map (algebraMap ℚ L)).Separable := hf_sep.map
  have hf_ne : f ≠ 0 := by
    intro h0
    simp [h0] at hf_deg
  have hlc_ne : algebraMap ℚ L f.leadingCoeff ≠ 0 := by
    simp [Polynomial.leadingCoeff_ne_zero.mpr hf_ne]
  have hsep_prod : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (x i))).Separable := by
    rw [hx_prod] at hsepL
    exact hsepL.of_mul_right
  have hx_inj : Function.Injective x := Polynomial.Separable.injective_of_prod_X_sub_C hsep_prod
  refine ⟨hx_inj, ?_, ?_⟩
  · intro R k
    let g : Polynomial ↥R :=
      (f * Polynomial.C (f.leadingCoeff)⁻¹).map (algebraMap ℚ ↥R)
    have hg : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (x i))) = g.map R.subtype := by
      have hmap : g.map R.subtype =
          (f * Polynomial.C (f.leadingCoeff)⁻¹).map (algebraMap ℚ L) := by
        rw [Polynomial.map_map]
        rfl
      rw [hmap, Polynomial.map_mul, Polynomial.map_C, map_inv₀, hx_prod]
      have hCinv : Polynomial.C (algebraMap ℚ L f.leadingCoeff) *
          Polynomial.C (algebraMap ℚ L f.leadingCoeff)⁻¹ = 1 := by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ hlc_ne, Polynomial.C_1]
      rw [mul_right_comm, hCinv, one_mul]
    exact esymm_mem_subfield_of_prod_eq_map R hg k
  · intro R
    refine ⟨f.map (algebraMap ℚ ↥R), ?_⟩
    rw [Polynomial.map_map]
    rfl

/-- Faithful quartic bridge from four distinct roots (`artikel1.tex:89-123`): given a quartic
`f ∈ ℚ[X]` of degree `4` admitting four pairwise distinct roots `x : Fin 4 → L` in a
characteristic-zero field `L`, `f` is separable, factors completely over `L` as
`C (lc f) * ∏ i, (X - C (x i))`, and for every intermediate subfield `R : Subfield L`, the
elementary symmetric functions of `x` lie in `R` and `f` lifts to a polynomial over `R`. -/
theorem quartic_splitting_bridge_of_distinct_roots {L : Type*} [Field L] [CharZero L]
    (f : Polynomial ℚ) (hf_deg : f.natDegree = 4) {x : Fin 4 → L}
    (hx_inj : Function.Injective x) (hx_root : ∀ i, Polynomial.aeval (x i) f = 0) :
    f.Separable ∧
      f.map (algebraMap ℚ L) =
        Polynomial.C (algebraMap ℚ L f.leadingCoeff) *
          ∏ i : Fin 4, (Polynomial.X - Polynomial.C (x i)) ∧
      (∀ (R : Subfield L) (k : ℕ),
        MvPolynomial.eval x (MvPolynomial.esymm (Fin 4) L k) ∈ R) ∧
      (∀ R : Subfield L, ∃ fR : Polynomial ↥R,
        fR.map R.subtype = f.map (algebraMap ℚ L)) := by
  have hf_ne : f ≠ 0 := by
    intro h0
    simp [h0] at hf_deg
  have hf_sep : f.Separable :=
    Polynomial.separable_of_distinct_roots_natDegree_eq f hf_ne hf_deg hx_inj hx_root
  have hx_prod : f.map (algebraMap ℚ L) =
      Polynomial.C (algebraMap ℚ L f.leadingCoeff) *
        ∏ i : Fin 4, (Polynomial.X - Polynomial.C (x i)) :=
    Polynomial.map_eq_prod_of_distinct_roots_natDegree_eq f hf_deg hx_inj hx_root
  obtain ⟨_, hesymm, hlift⟩ := quartic_splitting_bridge f hf_deg hf_sep hx_prod
  exact ⟨hf_sep, hx_prod, hesymm, hlift⟩

end ElementarySymmetric

end

end Papers.arxiv_2604_16122
