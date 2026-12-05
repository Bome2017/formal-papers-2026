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

public import Papers.arxiv_2604_16122.Setup
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Hurwitz's Subgroup-Invariant Polynomial and Concrete Quartic Non-Vacuity Witness

Formalization of Adolf Hurwitz's 1 July 1909 diary construction of an `R`-rational polynomial
whose invariance subgroup is an arbitrary prescribed subgroup `T ≤ S_n`, together with a
concrete biquadratic degree-4 splitting-field witness satisfying all standing hypotheses.

## Main declarations

- `Papers.arxiv_2604_16122.hurwitzSubgroupPoly`,
  `Papers.arxiv_2604_16122.hurwitzSubgroupShiftedPoly`, and
  `Papers.arxiv_2604_16122.hurwitzSubgroupDiffPoly`: the univariate polynomials
  `ψ(t) = ∏ τ ∈ T, (t - V_τ)`, `ψ_s(t) = ∏ τ ∈ T, (t - V_{sτ})`, and `θ_s(t) = ψ_s(t) - ψ(t)`.
- `Papers.arxiv_2604_16122.hurwitzSubgroupShiftedPoly_eq_iff` and
  `Papers.arxiv_2604_16122.exists_nat_hurwitzSubgroupDiffPoly_ne_zero`: exact invariance
  criterion `ψ_s = ψ ↔ s ∈ T` and existence of `m₀ : ℕ` avoiding all roots of `θ_s` (`s ∉ T`).
- `Papers.arxiv_2604_16122.hurwitzSubgroupInvariantMvPoly` and
  `Papers.arxiv_2604_16122.exists_invariant_poly_exact_subgroup`: multivariate polynomial
  `φ ∈ R[x_0, ..., x_{n-1}]` admitting a substitution `s` if and only if `s ∈ T`.
- `Papers.arxiv_2604_16122.nonVacuityQuarticPoly`,
  `Papers.arxiv_2604_16122.nonVacuityQuarticField`,
  `Papers.arxiv_2604_16122.nonVacuityQuarticRoots`,
  `Papers.arxiv_2604_16122.nonVacuityQuarticSubfield`, and
  `Papers.arxiv_2604_16122.nonVacuity_quartic_biquadratic`: concrete biquadratic witness
  `(X^2 - 2)(X^2 - 3) ∈ ℚ[X]` over `ℚ(√2, √3)` with proper intermediate subfield `ℚ(√2)`.

## Source correspondence

- `artikel1.tex:439-471` (Footnote 3: Hurwitz's subgroup-invariant rational function)
- `artikel1.tex:89-123` (Concrete degree-4 splitting field and intermediate rationality domain)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_16122

public section

open scoped BigOperators

section HurwitzInvariant

/-- Finite set of elements belonging to `T : Subgroup (Equiv.Perm (Fin n))`. -/
noncomputable def hurwitzSubgroupSupport {n : ℕ} (T : Subgroup (Equiv.Perm (Fin n))) :
    Finset (Equiv.Perm (Fin n)) :=
  let _ := Classical.decPred (· ∈ T)
  Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ ∈ T)

theorem hurwitzSubgroupSupport_def {n : ℕ} (T : Subgroup (Equiv.Perm (Fin n))) :
    hurwitzSubgroupSupport T =
      let _ := Classical.decPred (· ∈ T)
      Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ ∈ T) := by
  rfl

@[simp]
theorem mem_hurwitzSubgroupSupport {n : ℕ} {T : Subgroup (Equiv.Perm (Fin n))}
    {τ : Equiv.Perm (Fin n)} : τ ∈ hurwitzSubgroupSupport T ↔ τ ∈ T := by
  rw [hurwitzSubgroupSupport_def]
  simp

/-- Hurwitz's univariate subgroup polynomial `ψ(t) = ∏ τ ∈ T, (t - V_τ)` where `V_τ` is the
linear form `hurwitzLinearForm x a τ`. -/
noncomputable def hurwitzSubgroupPoly {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (a : Fin n → ℤ) (T : Subgroup (Equiv.Perm (Fin n))) : Polynomial L :=
  ∏ τ ∈ hurwitzSubgroupSupport T, (Polynomial.X - Polynomial.C (hurwitzLinearForm x a τ))

theorem hurwitzSubgroupPoly_def {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (a : Fin n → ℤ) (T : Subgroup (Equiv.Perm (Fin n))) :
    hurwitzSubgroupPoly x a T =
      ∏ τ ∈ hurwitzSubgroupSupport T,
        (Polynomial.X - Polynomial.C (hurwitzLinearForm x a τ)) := by
  rfl

theorem hurwitzSubgroupPoly_eval {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (a : Fin n → ℤ) (T : Subgroup (Equiv.Perm (Fin n))) (t : L) :
    (hurwitzSubgroupPoly x a T).eval t =
      ∏ τ ∈ hurwitzSubgroupSupport T, (t - hurwitzLinearForm x a τ) := by
  rw [hurwitzSubgroupPoly_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- Hurwitz's shifted subgroup polynomial `ψ_s(t) = ∏ τ ∈ T, (t - V_{sτ})`. -/
noncomputable def hurwitzSubgroupShiftedPoly {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (a : Fin n → ℤ) (T : Subgroup (Equiv.Perm (Fin n)))
    (s : Equiv.Perm (Fin n)) : Polynomial L :=
  ∏ τ ∈ hurwitzSubgroupSupport T,
    (Polynomial.X - Polynomial.C (hurwitzLinearForm x a (s * τ)))

theorem hurwitzSubgroupShiftedPoly_def {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (a : Fin n → ℤ) (T : Subgroup (Equiv.Perm (Fin n)))
    (s : Equiv.Perm (Fin n)) :
    hurwitzSubgroupShiftedPoly x a T s =
      ∏ τ ∈ hurwitzSubgroupSupport T,
        (Polynomial.X - Polynomial.C (hurwitzLinearForm x a (s * τ))) := by
  rfl

@[simp]
theorem hurwitzSubgroupShiftedPoly_one {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (a : Fin n → ℤ) (T : Subgroup (Equiv.Perm (Fin n))) :
    hurwitzSubgroupShiftedPoly x a T 1 = hurwitzSubgroupPoly x a T := by
  simp [hurwitzSubgroupShiftedPoly_def, hurwitzSubgroupPoly_def]

theorem hurwitzSubgroupShiftedPoly_eval {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (a : Fin n → ℤ) (T : Subgroup (Equiv.Perm (Fin n)))
    (s : Equiv.Perm (Fin n)) (t : L) :
    (hurwitzSubgroupShiftedPoly x a T s).eval t =
      ∏ τ ∈ hurwitzSubgroupSupport T, (t - hurwitzLinearForm x a (s * τ)) := by
  rw [hurwitzSubgroupShiftedPoly_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- Difference polynomial `θ_s(t) = ψ_s(t) - ψ(t)` used to separate cosets outside `T`. -/
noncomputable def hurwitzSubgroupDiffPoly {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (a : Fin n → ℤ) (T : Subgroup (Equiv.Perm (Fin n)))
    (s : Equiv.Perm (Fin n)) : Polynomial L :=
  hurwitzSubgroupShiftedPoly x a T s - hurwitzSubgroupPoly x a T

theorem hurwitzSubgroupDiffPoly_def {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (a : Fin n → ℤ) (T : Subgroup (Equiv.Perm (Fin n)))
    (s : Equiv.Perm (Fin n)) :
    hurwitzSubgroupDiffPoly x a T s =
      hurwitzSubgroupShiftedPoly x a T s - hurwitzSubgroupPoly x a T := by rfl

theorem hurwitzSubgroupDiffPoly_eval {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (a : Fin n → ℤ) (T : Subgroup (Equiv.Perm (Fin n)))
    (s : Equiv.Perm (Fin n)) (t : L) :
    (hurwitzSubgroupDiffPoly x a T s).eval t =
      (hurwitzSubgroupShiftedPoly x a T s).eval t - (hurwitzSubgroupPoly x a T).eval t := by
  simp [hurwitzSubgroupDiffPoly_def]

/-- When all `n!` linear forms `V_σ` are pairwise distinct, the shifted polynomial `ψ_s`
equals `ψ` if and only if `s ∈ T`. -/
theorem hurwitzSubgroupShiftedPoly_eq_iff {n : ℕ} {L : Type*} [Field L]
    {x : Fin n → L} {a : Fin n → ℤ}
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (T : Subgroup (Equiv.Perm (Fin n))) (s : Equiv.Perm (Fin n)) :
    hurwitzSubgroupShiftedPoly x a T s = hurwitzSubgroupPoly x a T ↔ s ∈ T := by
  constructor
  · intro heq
    have heval : (hurwitzSubgroupPoly x a T).eval (hurwitzLinearForm x a s) =
        (hurwitzSubgroupShiftedPoly x a T s).eval (hurwitzLinearForm x a s) := by
      rw [heq]
    have hzero : (hurwitzSubgroupShiftedPoly x a T s).eval (hurwitzLinearForm x a s) = 0 := by
      rw [hurwitzSubgroupShiftedPoly_eval]
      refine Finset.prod_eq_zero (mem_hurwitzSubgroupSupport.mpr T.one_mem) ?_
      simp
    rw [hzero, hurwitzSubgroupPoly_eval, Finset.prod_eq_zero_iff] at heval
    obtain ⟨τ, hτmem, hτ⟩ := heval
    rw [sub_eq_zero] at hτ
    rw [ha_inj hτ]
    exact mem_hurwitzSubgroupSupport.mp hτmem
  · intro hs
    rw [hurwitzSubgroupShiftedPoly_def, hurwitzSubgroupPoly_def]
    refine Finset.prod_bij (fun τ _ ↦ s * τ)
      (fun τ hτ ↦ mem_hurwitzSubgroupSupport.mpr
        (T.mul_mem hs (mem_hurwitzSubgroupSupport.mp hτ)))
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun τ hτ ↦ ⟨s⁻¹ * τ,
        mem_hurwitzSubgroupSupport.mpr
          (T.mul_mem (T.inv_mem hs) (mem_hurwitzSubgroupSupport.mp hτ)),
        by simp⟩)
      (fun _ _ ↦ rfl)

/-- In characteristic zero, when the `n!` values `V_σ` are pairwise distinct, there exists a
natural number `m₀` at which every difference polynomial `θ_s` (`s ∉ T`) is nonzero. -/
theorem exists_nat_hurwitzSubgroupDiffPoly_ne_zero {n : ℕ} {L : Type*} [Field L] [CharZero L]
    {x : Fin n → L} {a : Fin n → ℤ}
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (T : Subgroup (Equiv.Perm (Fin n))) :
    ∃ m₀ : ℕ, ∀ s : Equiv.Perm (Fin n), s ∉ T →
      (hurwitzSubgroupDiffPoly x a T s).eval (m₀ : L) ≠ 0 := by
  classical
  let outside := Finset.univ.filter (fun s : Equiv.Perm (Fin n) ↦ s ∉ T)
  let P : Polynomial L := ∏ s ∈ outside, hurwitzSubgroupDiffPoly x a T s
  have hdiff_ne : ∀ s ∈ outside, hurwitzSubgroupDiffPoly x a T s ≠ 0 := by
    intro s hs
    simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [hurwitzSubgroupDiffPoly_def, sub_ne_zero]
    exact (hurwitzSubgroupShiftedPoly_eq_iff ha_inj T s).not.mpr hs
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hdiff_ne
  have hm₀ : ∃ m₀ : ℕ, P.eval (m₀ : L) ≠ 0 := by
    by_contra h
    push Not at h
    have hinf : (Set.range (Nat.cast : ℕ → L)).Infinite :=
      Set.infinite_range_of_injective Nat.cast_injective
    have hsub : Set.range (Nat.cast : ℕ → L) ⊆ ↑P.roots.toFinset := by
      rintro _ ⟨m, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (h m))
    exact hinf (P.roots.toFinset.finite_toSet.subset hsub)
  obtain ⟨m₀, hm₀⟩ := hm₀
  refine ⟨m₀, fun s hs hzero ↦ hm₀ ?_⟩
  have hmem : s ∈ outside := by simp [outside, hs]
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hmem hzero

/-- Multivariate polynomial over `R` defined by `∏ τ ∈ T, (m₀ - ∑ k, a_k X_{τ(k)})`, whose
evaluation at `x ∘ s` equals `ψ_s(m₀)`. -/
noncomputable def hurwitzSubgroupInvariantMvPoly {n : ℕ} {L : Type*} [Field L]
    (R : Subfield L) (a : Fin n → ℤ) (T : Subgroup (Equiv.Perm (Fin n))) (m₀ : ℕ) :
    MvPolynomial (Fin n) ↥R :=
  ∏ τ ∈ hurwitzSubgroupSupport T,
    (MvPolynomial.C (m₀ : ↥R) -
      ∑ k : Fin n, MvPolynomial.C (a k : ↥R) * MvPolynomial.X (τ k))

theorem hurwitzSubgroupInvariantMvPoly_def {n : ℕ} {L : Type*} [Field L]
    (R : Subfield L) (a : Fin n → ℤ) (T : Subgroup (Equiv.Perm (Fin n))) (m₀ : ℕ) :
    hurwitzSubgroupInvariantMvPoly R a T m₀ =
      ∏ τ ∈ hurwitzSubgroupSupport T,
        (MvPolynomial.C (m₀ : ↥R) -
          ∑ k : Fin n, MvPolynomial.C (a k : ↥R) * MvPolynomial.X (τ k)) := by rfl

/-- Evaluating the invariant multivariate polynomial at `x ∘ s` equals `ψ_s(m₀)`. -/
theorem hurwitzSubgroupInvariantMvPoly_eval {n : ℕ} {L : Type*} [Field L]
    (R : Subfield L) {x : Fin n → L} (a : Fin n → ℤ)
    (T : Subgroup (Equiv.Perm (Fin n))) (m₀ : ℕ) (s : Equiv.Perm (Fin n)) :
    MvPolynomial.eval (x ∘ s)
        (MvPolynomial.map R.subtype (hurwitzSubgroupInvariantMvPoly R a T m₀)) =
      (hurwitzSubgroupShiftedPoly x a T s).eval (m₀ : L) := by
  rw [hurwitzSubgroupInvariantMvPoly_def, hurwitzSubgroupShiftedPoly_eval]
  simp only [map_prod, map_sub, map_sum, map_mul, MvPolynomial.map_X,
    MvPolynomial.eval_X, map_natCast, map_intCast, Function.comp_apply]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  congr 1
  rw [hurwitzLinearForm_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Equiv.Perm.mul_apply]

/-- Evaluating the invariant multivariate polynomial at `x` equals `ψ(m₀)`. -/
theorem hurwitzSubgroupInvariantMvPoly_eval_one {n : ℕ} {L : Type*} [Field L]
    (R : Subfield L) {x : Fin n → L} (a : Fin n → ℤ)
    (T : Subgroup (Equiv.Perm (Fin n))) (m₀ : ℕ) :
    MvPolynomial.eval x
        (MvPolynomial.map R.subtype (hurwitzSubgroupInvariantMvPoly R a T m₀)) =
      (hurwitzSubgroupPoly x a T).eval (m₀ : L) := by
  have h := hurwitzSubgroupInvariantMvPoly_eval R a T m₀ (x := x) 1
  simpa using h

/-- Hurwitz's 1909 subgroup-invariant polynomial theorem: given integer weights `a` making
`hurwitzLinearForm x a` injective on `S_n`, for any subfield `R ≤ L` and any subgroup
`T ≤ S_n`, there exists `φ ∈ R[x_0, ..., x_{n-1}]` admitting `s` if and only if `s ∈ T`. -/
theorem exists_invariant_poly_exact_subgroup {n : ℕ} {L : Type*} [Field L] [CharZero L]
    (R : Subfield L) {x : Fin n → L} {a : Fin n → ℤ}
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (T : Subgroup (Equiv.Perm (Fin n))) :
    ∃ φ : MvPolynomial (Fin n) ↥R,
      ∀ s : Equiv.Perm (Fin n), AdmitsSubst R x φ 1 s ↔ s ∈ T := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_hurwitzSubgroupDiffPoly_ne_zero ha_inj T
  refine ⟨hurwitzSubgroupInvariantMvPoly R a T m₀, fun s ↦ ?_⟩
  rw [admitsSubst_one_iff, hurwitzSubgroupInvariantMvPoly_eval,
    hurwitzSubgroupInvariantMvPoly_eval_one]
  constructor
  · intro heq
    by_contra hs
    apply hm₀ s hs
    rw [hurwitzSubgroupDiffPoly_eval, heq, sub_self]
  · intro hs
    rw [(hurwitzSubgroupShiftedPoly_eq_iff ha_inj T s).mpr hs]

/-- Variant of `exists_invariant_poly_exact_subgroup` assuming only pairwise distinctness of
`x_0, ..., x_{n-1}` (selecting `a` via Galois's Lemma II). -/
theorem exists_invariant_poly_exact_subgroup_of_injective {n : ℕ} {L : Type*} [Field L]
    [CharZero L] (R : Subfield L) {x : Fin n → L} (hx : Function.Injective x)
    (T : Subgroup (Equiv.Perm (Fin n))) :
    ∃ φ : MvPolynomial (Fin n) ↥R,
      ∀ s : Equiv.Perm (Fin n), AdmitsSubst R x φ 1 s ↔ s ∈ T := by
  obtain ⟨a, ha_inj⟩ := exists_int_injective_hurwitzLinearForm hx
  exact exists_invariant_poly_exact_subgroup R ha_inj T

end HurwitzInvariant

section NonVacuityWitness

/-- Concrete biquadratic quartic `f(X) = (X^2 - 2)(X^2 - 3) ∈ ℚ[X]`. -/
noncomputable def nonVacuityQuarticPoly : Polynomial ℚ :=
  (Polynomial.X ^ 2 - Polynomial.C 2) * (Polynomial.X ^ 2 - Polynomial.C 3)

theorem nonVacuityQuarticPoly_def :
    nonVacuityQuarticPoly =
      (Polynomial.X ^ 2 - Polynomial.C 2) * (Polynomial.X ^ 2 - Polynomial.C 3) := by rfl

/-- True splitting field `L = ℚ(√2, √3) ⊆ ℝ` of `(X^2 - 2)(X^2 - 3)`. -/
abbrev nonVacuityQuarticField : Type :=
  ↥(IntermediateField.adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ) : IntermediateField ℚ ℝ)

/-- Four roots `(√2, -√2, √3, -√3)` inside `nonVacuityQuarticField`. -/
noncomputable def nonVacuityQuarticRoots : Fin 4 → nonVacuityQuarticField
  | ⟨0, _⟩ => ⟨Real.sqrt 2, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  | ⟨1, _⟩ => ⟨-Real.sqrt 2, (IntermediateField.adjoin ℚ _).neg_mem
      (IntermediateField.subset_adjoin ℚ _ (by simp))⟩
  | ⟨2, _⟩ => ⟨Real.sqrt 3, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  | ⟨3, _⟩ => ⟨-Real.sqrt 3, (IntermediateField.adjoin ℚ _).neg_mem
      (IntermediateField.subset_adjoin ℚ _ (by simp))⟩

theorem nonVacuityQuarticRoots_def :
    nonVacuityQuarticRoots = fun i : Fin 4 ↦ match i with
      | ⟨0, _⟩ => ⟨Real.sqrt 2, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
      | ⟨1, _⟩ => ⟨-Real.sqrt 2, (IntermediateField.adjoin ℚ _).neg_mem
          (IntermediateField.subset_adjoin ℚ _ (by simp))⟩
      | ⟨2, _⟩ => ⟨Real.sqrt 3, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
      | ⟨3, _⟩ => ⟨-Real.sqrt 3, (IntermediateField.adjoin ℚ _).neg_mem
          (IntermediateField.subset_adjoin ℚ _ (by simp))⟩ := by rfl

@[simp]
theorem nonVacuityQuarticRoots_val_zero :
    (nonVacuityQuarticRoots 0 : ℝ) = Real.sqrt 2 := by rfl

@[simp]
theorem nonVacuityQuarticRoots_val_one :
    (nonVacuityQuarticRoots 1 : ℝ) = -Real.sqrt 2 := by rfl

@[simp]
theorem nonVacuityQuarticRoots_val_two :
    (nonVacuityQuarticRoots 2 : ℝ) = Real.sqrt 3 := by rfl

@[simp]
theorem nonVacuityQuarticRoots_val_three :
    (nonVacuityQuarticRoots 3 : ℝ) = -Real.sqrt 3 := by rfl

/-- Coercion of `nonVacuityQuarticRoots` to `ℝ` equals `![√2, -√2, √3, -√3]`. -/
theorem nonVacuityQuarticRoots_coe :
    (fun i ↦ (nonVacuityQuarticRoots i : ℝ)) =
      ![Real.sqrt 2, -Real.sqrt 2, Real.sqrt 3, -Real.sqrt 3] := by
  ext i
  fin_cases i <;> rfl

/-- Proper intermediate subfield `R = ℚ(√2)` inside `L = ℚ(√2, √3)`. -/
noncomputable def nonVacuityQuarticSubfield : Subfield nonVacuityQuarticField :=
  (IntermediateField.adjoin ℚ ({nonVacuityQuarticRoots 0} : Set nonVacuityQuarticField) :
    IntermediateField ℚ nonVacuityQuarticField).toSubfield

theorem nonVacuityQuarticSubfield_def :
    nonVacuityQuarticSubfield =
      (IntermediateField.adjoin ℚ
          ({nonVacuityQuarticRoots 0} : Set nonVacuityQuarticField) :
        IntermediateField ℚ nonVacuityQuarticField).toSubfield := by rfl

/-- The quartic `(X^2 - 2)(X^2 - 3)` has degree `4`. -/
theorem nonVacuityQuarticPoly_natDegree : nonVacuityQuarticPoly.natDegree = 4 := by
  rw [nonVacuityQuarticPoly_def]
  have h1 : (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).Monic :=
    Polynomial.monic_X_pow_sub_C 2 (by decide)
  have h2 : (Polynomial.X ^ 2 - Polynomial.C (3 : ℚ)).Monic :=
    Polynomial.monic_X_pow_sub_C 3 (by decide)
  rw [Polynomial.natDegree_mul h1.ne_zero h2.ne_zero,
    Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_X_pow_sub_C]

/-- The quartic `(X^2 - 2)(X^2 - 3) ∈ ℚ[X]` is separable. -/
theorem nonVacuityQuarticPoly_separable : nonVacuityQuarticPoly.Separable := by
  rw [nonVacuityQuarticPoly_def]
  have h1 : (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).Separable :=
    Polynomial.separable_X_pow_sub_C 2 (by norm_num) (by norm_num)
  have h2 : (Polynomial.X ^ 2 - Polynomial.C (3 : ℚ)).Separable :=
    Polynomial.separable_X_pow_sub_C 3 (by norm_num) (by norm_num)
  have hcop : IsCoprime
      (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ))
      (Polynomial.X ^ 2 - Polynomial.C (3 : ℚ)) := by
    refine ⟨1, -1, ?_⟩
    have hdiff : Polynomial.C (3 : ℚ) - Polynomial.C (2 : ℚ) = 1 := by
      rw [← Polynomial.C_sub]
      norm_num
    linear_combination hdiff
  exact h1.mul h2 hcop

private lemma nonVacuity_zero_sq : nonVacuityQuarticRoots 0 ^ 2 = algebraMap ℚ _ 2 := by
  apply Subtype.ext
  push_cast
  simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma nonVacuity_two_sq : nonVacuityQuarticRoots 2 ^ 2 = algebraMap ℚ _ 3 := by
  apply Subtype.ext
  push_cast
  simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma nonVacuity_one_eq_neg :
    nonVacuityQuarticRoots 1 = -nonVacuityQuarticRoots 0 := by
  apply Subtype.ext
  simp

private lemma nonVacuity_three_eq_neg :
    nonVacuityQuarticRoots 3 = -nonVacuityQuarticRoots 2 := by
  apply Subtype.ext
  simp

/-- Factorization of `(X^2 - 2)(X^2 - 3)` into linear factors over `ℚ(√2, √3)`. -/
theorem nonVacuityQuarticPoly_map_eq_prod :
    nonVacuityQuarticPoly.map (algebraMap ℚ nonVacuityQuarticField) =
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C (nonVacuityQuarticRoots i)) := by
  rw [nonVacuityQuarticPoly_def, Fin.prod_univ_four, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_C, nonVacuity_one_eq_neg, nonVacuity_three_eq_neg]
  have hf1 :
      (Polynomial.X - Polynomial.C (nonVacuityQuarticRoots 0)) *
          (Polynomial.X - Polynomial.C (-nonVacuityQuarticRoots 0)) =
        Polynomial.X ^ 2 - Polynomial.C (algebraMap ℚ nonVacuityQuarticField 2) := by
    rw [← nonVacuity_zero_sq, Polynomial.C_neg, sub_neg_eq_add, Polynomial.C_pow]
    ring
  have hf2 :
      (Polynomial.X - Polynomial.C (nonVacuityQuarticRoots 2)) *
          (Polynomial.X - Polynomial.C (-nonVacuityQuarticRoots 2)) =
        Polynomial.X ^ 2 - Polynomial.C (algebraMap ℚ nonVacuityQuarticField 3) := by
    rw [← nonVacuity_two_sq, Polynomial.C_neg, sub_neg_eq_add, Polynomial.C_pow]
    ring
  rw [← hf1, ← hf2]
  ring

/-- The four roots generate all of `nonVacuityQuarticField` over `ℚ`. -/
theorem nonVacuityQuartic_adjoin_eq_top :
    IntermediateField.adjoin ℚ (Set.range nonVacuityQuarticRoots) = ⊤ := by
  let K : IntermediateField ℚ ℝ :=
    IntermediateField.adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ)
  let M : IntermediateField ℚ nonVacuityQuarticField :=
    IntermediateField.adjoin ℚ (Set.range nonVacuityQuarticRoots)
  have hK_le : K ≤ M.map K.val := by
    rw [IntermediateField.adjoin_le_iff]
    intro r hr
    rw [IntermediateField.adjoin_map]
    refine IntermediateField.subset_adjoin ℚ _ ?_
    rcases hr with rfl | rfl
    · exact ⟨nonVacuityQuarticRoots 0, ⟨0, rfl⟩, rfl⟩
    · exact ⟨nonVacuityQuarticRoots 2, ⟨2, rfl⟩, rfl⟩
  rw [eq_top_iff]
  intro z _
  have hz : K.val z ∈ M.map K.val := hK_le z.2
  rw [IntermediateField.mem_map] at hz
  obtain ⟨w, hw, hwz⟩ := hz
  have heq : w = z := Subtype.ext hwz
  rwa [← heq]

/-- `nonVacuityQuarticField` is a splitting field of `(X^2 - 2)(X^2 - 3)` over `ℚ`. -/
theorem nonVacuityQuartic_isSplittingField :
    Polynomial.IsSplittingField ℚ nonVacuityQuarticField nonVacuityQuarticPoly := by
  have hsplits : (nonVacuityQuarticPoly.map (algebraMap ℚ nonVacuityQuarticField)).Splits := by
    rw [nonVacuityQuarticPoly_map_eq_prod]
    exact Polynomial.Splits.prod (fun i _ ↦ Polynomial.Splits.X_sub_C _)
  have hf_ne : nonVacuityQuarticPoly ≠ 0 := by
    intro h0
    have hdeg := nonVacuityQuarticPoly_natDegree
    simp [h0] at hdeg
  have hrootSet :
      nonVacuityQuarticPoly.rootSet nonVacuityQuarticField =
        Set.range nonVacuityQuarticRoots := by
    ext z
    rw [Polynomial.mem_rootSet_of_ne hf_ne, Polynomial.aeval_def,
      ← Polynomial.eval_map, nonVacuityQuarticPoly_map_eq_prod,
      Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  refine ⟨hsplits, ?_⟩
  rw [hrootSet, eq_top_iff]
  intro z _
  have hmem : z ∈ IntermediateField.adjoin ℚ (Set.range nonVacuityQuarticRoots) := by
    rw [nonVacuityQuartic_adjoin_eq_top]
    trivial
  have halg : ∀ y ∈ Set.range nonVacuityQuarticRoots, IsIntegral ℚ y := by
    rintro _ ⟨i, rfl⟩
    refine ⟨nonVacuityQuarticPoly, ?_, ?_⟩
    · rw [nonVacuityQuarticPoly_def]
      exact (Polynomial.monic_X_pow_sub_C 2 (by decide)).mul
        (Polynomial.monic_X_pow_sub_C 3 (by decide))
    · rw [← Polynomial.eval_map, nonVacuityQuarticPoly_map_eq_prod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hsub := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (fun y hy ↦ (halg y hy).isAlgebraic)
  change z ∈ (IntermediateField.adjoin ℚ (Set.range nonVacuityQuarticRoots)).toSubalgebra at hmem
  rwa [hsub] at hmem

/-- The intermediate subfield `R = ℚ(√2)` is strictly larger than `ℚ`. -/
theorem nonVacuityQuarticSubfield_ne_bot : nonVacuityQuarticSubfield ≠ ⊥ := by
  intro hbot
  have hx0_mem : nonVacuityQuarticRoots 0 ∈ nonVacuityQuarticSubfield := by
    rw [nonVacuityQuarticSubfield_def]
    exact IntermediateField.subset_adjoin ℚ _ rfl
  rw [hbot] at hx0_mem
  have hmem_range : nonVacuityQuarticRoots 0 ∈ (algebraMap ℚ nonVacuityQuarticField).fieldRange :=
    (bot_le : ⊥ ≤ (algebraMap ℚ nonVacuityQuarticField).fieldRange) hx0_mem
  rw [RingHom.mem_fieldRange] at hmem_range
  obtain ⟨q, hq⟩ := hmem_range
  have hreal : (q : ℝ) = Real.sqrt 2 := by
    have h := congrArg (fun z : nonVacuityQuarticField ↦ (z : ℝ)) hq
    simpa [IsScalarTower.algebraMap_apply ℚ nonVacuityQuarticField ℝ] using h
  exact irrational_sqrt_two ⟨q, hreal⟩

private noncomputable def qSqrtTwoSubfield : IntermediateField ℚ nonVacuityQuarticField where
  carrier := {z : nonVacuityQuarticField |
    ∃ a b : ℚ, (z : ℝ) = (a : ℝ) + (b : ℝ) * Real.sqrt 2}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    push_cast
    rw [h₁, h₂]
    ring
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩
    refine ⟨a₁ * a₂ + 2 * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
    push_cast
    rw [h₁, h₂]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    linear_combination (b₁ : ℝ) * (b₂ : ℝ) * hsq
  inv_mem' := by
    rintro z ⟨a, b, hz⟩
    by_cases hz0 : z = 0
    · subst hz0
      exact ⟨0, 0, by simp⟩
    · have hzR : (z : ℝ) ≠ 0 := fun h ↦ hz0 (Subtype.ext h)
      have hden : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
        intro hd
        have hconj : (a : ℝ) - (b : ℝ) * Real.sqrt 2 = 0 := by
          have hmul : ((a : ℝ) + (b : ℝ) * Real.sqrt 2) *
              ((a : ℝ) - (b : ℝ) * Real.sqrt 2) = 0 := by
            have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
            have hdR : (a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2 = 0 := by exact_mod_cast hd
            linear_combination hdR - (b : ℝ) ^ 2 * hsq
          rw [← hz] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left hzR
        have hb0 : b = 0 := by
          by_contra hb
          have hq : ((a / b : ℚ) : ℝ) = Real.sqrt 2 := by
            push_cast
            have hbR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
            field_simp [hbR]
            linarith
          exact irrational_sqrt_two ⟨a / b, hq⟩
        have ha0 : a = 0 := by
          have : (a : ℝ) = 0 := by simpa [hb0] using hconj
          exact Rat.cast_eq_zero.mp this
        apply hzR
        simp [hz, ha0, hb0]
      refine ⟨a / (a ^ 2 - 2 * b ^ 2), -b / (a ^ 2 - 2 * b ^ 2), ?_⟩
      have hdenR : (a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hden
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      push_cast
      rw [hz]
      refine inv_eq_of_mul_eq_one_right ?_
      rw [show (a : ℝ) / ((a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2) +
            -(b : ℝ) / ((a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2) * Real.sqrt 2 =
          ((a : ℝ) - (b : ℝ) * Real.sqrt 2) / ((a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2) by ring]
      rw [mul_div_assoc', div_eq_one_iff_eq hdenR]
      linear_combination -(b : ℝ) ^ 2 * hsq
  algebraMap_mem' q := ⟨q, 0, by simp⟩

/-- The intermediate subfield `R = ℚ(√2)` is strictly smaller than `L = ℚ(√2, √3)`. -/
theorem nonVacuityQuarticSubfield_ne_top : nonVacuityQuarticSubfield ≠ ⊤ := by
  intro htop
  have hx2_mem : nonVacuityQuarticRoots 2 ∈ nonVacuityQuarticSubfield := by
    rw [htop]
    trivial
  have hle : nonVacuityQuarticSubfield ≤ qSqrtTwoSubfield.toSubfield := by
    rw [nonVacuityQuarticSubfield_def]
    have hadj : IntermediateField.adjoin ℚ {nonVacuityQuarticRoots 0} ≤ qSqrtTwoSubfield := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨0, 1, by simp⟩
    exact hadj
  obtain ⟨a, b, hab⟩ := hle hx2_mem
  rw [nonVacuityQuarticRoots_val_two] at hab
  by_cases ha : a = 0
  · subst ha
    have hsq : (2 * b : ℚ) ^ 2 = 6 := by
      have hR : ((2 * b : ℚ) : ℝ) ^ 2 = 6 := by
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        have hsq' : Real.sqrt 3 ^ 2 = ((b : ℝ) * Real.sqrt 2) ^ 2 := by
          rw [hab]; simp
        calc
          ((2 * b : ℚ) : ℝ) ^ 2 = 2 * ((b : ℝ) ^ 2 * 2) := by push_cast; ring
          _ = 2 * ((b : ℝ) ^ 2 * Real.sqrt 2 ^ 2) := by rw [h2]
          _ = 2 * ((b : ℝ) * Real.sqrt 2) ^ 2 := by ring
          _ = 2 * Real.sqrt 3 ^ 2 := by rw [← hsq']
          _ = 6 := by rw [h3]; norm_num
      exact_mod_cast hR
    have h6 : Irrational (Real.sqrt 6) := by
      rw [irrational_sqrt_ofNat_iff]
      rintro ⟨k, hk⟩
      have hk4 : k ≤ 3 := by nlinarith
      interval_cases k <;> omega
    refine h6 ⟨|2 * b|, ?_⟩
    push_cast
    rw [← Real.sqrt_sq (abs_nonneg (2 * (b : ℝ))), sq_abs]
    congr 1
    exact_mod_cast hsq
  · by_cases hb : b = 0
    · subst hb
      have hsq : a ^ 2 = 3 := by
        have hR : ((a : ℝ)) ^ 2 = 3 := by
          have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
          have hsq' : Real.sqrt 3 ^ 2 = (a : ℝ) ^ 2 := by
            rw [hab]; simp
          linarith
        exact_mod_cast hR
      have h3 : Irrational (Real.sqrt 3) := by
        rw [irrational_sqrt_ofNat_iff]
        rintro ⟨k, hk⟩
        have hk2 : k ≤ 2 := by nlinarith
        interval_cases k <;> omega
      refine h3 ⟨|a|, ?_⟩
      push_cast
      rw [← Real.sqrt_sq (abs_nonneg (a : ℝ)), sq_abs]
      congr 1
      exact_mod_cast hsq
    · have hq : (((3 - a ^ 2 - 2 * b ^ 2) / (2 * a * b) : ℚ) : ℝ) = Real.sqrt 2 := by
        have haR : (a : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ha
        have hbR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        have hsq : Real.sqrt 3 ^ 2 = ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ^ 2 := by rw [hab]
        have hdenR : (2 : ℝ) * (a : ℝ) * (b : ℝ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) haR) hbR
        push_cast
        rw [div_eq_iff hdenR]
        linear_combination hsq - h3 + (b : ℝ) ^ 2 * h2
      exact irrational_sqrt_two ⟨(3 - a ^ 2 - 2 * b ^ 2) / (2 * a * b), hq⟩

/-- Concrete non-vacuity theorem: the biquadratic quartic `f = (X^2 - 2)(X^2 - 3) ∈ ℚ[X]`,
its splitting field `L = ℚ(√2, √3)`, its four roots `x`, and the proper nontrivial
intermediate subfield `R = ℚ(√2)` satisfy every standing hypothesis of Hurwitz's setup. -/
theorem nonVacuity_quartic_biquadratic :
    nonVacuityQuarticPoly.natDegree = 4 ∧
      nonVacuityQuarticPoly.Separable ∧
      nonVacuityQuarticPoly.map (algebraMap ℚ nonVacuityQuarticField) =
        ∏ i : Fin 4, (Polynomial.X - Polynomial.C (nonVacuityQuarticRoots i)) ∧
      Polynomial.IsSplittingField ℚ nonVacuityQuarticField nonVacuityQuarticPoly ∧
      IntermediateField.adjoin ℚ (Set.range nonVacuityQuarticRoots) = ⊤ ∧
      Function.Injective nonVacuityQuarticRoots ∧
      (∀ k : ℕ,
        MvPolynomial.eval nonVacuityQuarticRoots
            (MvPolynomial.esymm (Fin 4) nonVacuityQuarticField k) ∈
          nonVacuityQuarticSubfield) ∧
      nonVacuityQuarticSubfield ≠ ⊥ ∧
      nonVacuityQuarticSubfield ≠ ⊤ ∧
      (∃ a : Fin 4 → ℕ,
        Function.Injective (fun σ : Equiv.Perm (Fin 4) ↦
          hurwitzLinearForm nonVacuityQuarticRoots (fun k ↦ (a k : ℤ)) σ)) := by
  have hf_deg := nonVacuityQuarticPoly_natDegree
  have hf_sep := nonVacuityQuarticPoly_separable
  have hx_prod := nonVacuityQuarticPoly_map_eq_prod
  have hf_lc : nonVacuityQuarticPoly.leadingCoeff = 1 := by
    rw [nonVacuityQuarticPoly_def]
    have h1 : (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).Monic :=
      Polynomial.monic_X_pow_sub_C 2 (by decide)
    have h2 : (Polynomial.X ^ 2 - Polynomial.C (3 : ℚ)).Monic :=
      Polynomial.monic_X_pow_sub_C 3 (by decide)
    exact (h1.mul h2).leadingCoeff
  have hx_prod' :
      nonVacuityQuarticPoly.map (algebraMap ℚ nonVacuityQuarticField) =
        Polynomial.C (algebraMap ℚ nonVacuityQuarticField nonVacuityQuarticPoly.leadingCoeff) *
          ∏ i : Fin 4, (Polynomial.X - Polynomial.C (nonVacuityQuarticRoots i)) := by
    rw [hf_lc, map_one, Polynomial.C_1, one_mul, hx_prod]
  obtain ⟨hx_inj, hesymm, _⟩ :=
    quartic_splitting_bridge nonVacuityQuarticPoly hf_deg hf_sep hx_prod'
  exact ⟨hf_deg, hf_sep, hx_prod, nonVacuityQuartic_isSplittingField,
    nonVacuityQuartic_adjoin_eq_top, hx_inj,
    hesymm nonVacuityQuarticSubfield, nonVacuityQuarticSubfield_ne_bot,
    nonVacuityQuarticSubfield_ne_top, exists_nat_injective_hurwitzLinearForm hx_inj⟩

end NonVacuityWitness

end

end Papers.arxiv_2604_16122
