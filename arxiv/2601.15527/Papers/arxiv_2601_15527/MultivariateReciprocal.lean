module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Palindromicity
   of multivariate Eulerian polynomials", arXiv:2601.15527, https://arxiv.org/abs/2601.15527.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_15527/README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Papers.arxiv_2601_15527.Defs
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Multivariate Reciprocals, Monomialmaximality, and Completeness

This module formalizes multivariate reciprocals, ghost-variable invariance, Eulerian and reciprocal
monomialmaximality, completeness of Eulerian polynomials, and the 3-variable non-mirrorpalindromic
counterexample from Alejandro González Nevado, *Palindromicity of multivariate Eulerian
polynomials* (`arXiv:2601.15527v1`, `main.tex`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_15527.isStrictlyInAllVars_iff_not_exists_ssubset_range`,
  `eval_mvReciprocal_units`, `eval_mvReciprocal_inv`, `isValidCofactorExponent_iff`,
  `cofactorExponent_unique_minDegree`, `uniqueAlgEquiv_mvReciprocal`.
- `Papers.arxiv_2601_15527.cofactorMonomial_rename_of_injective`,
  `mvReciprocal_rename_of_injective`, `isMonomialMaximal_activeEulerianPoly`,
  `isMonomialMaximal_multivariateEulerianPoly`, `isMonomialMaximal_mvReciprocal`,
  `mvReciprocal_mvReciprocal`.
- `Papers.arxiv_2601_15527.exists_perm_activeDescentTopSet_eq`,
  `isCompleteMultiaffine_activeEulerianPoly`, `counterexamplePoly`,
  `mvReciprocal_counterexamplePoly_ne_rename_perm`, `not_isMirrorPalindromic_counterexamplePoly`.

## Source correspondence

- `main.tex:201-247`, `\label{reciprocal}`: Section 3 reciprocals, cofactor uniqueness,
  monomialmaximality, and ghost-variable invariance.
- `main.tex:404-416`: Section 9 Eulerian completeness and 3-variable counterexample.
-/

public section

namespace Papers.arxiv_2601_15527
open Polynomial MvPolynomial Equiv

/-! ### Section 3: Strictly appearing variables and multivariate reciprocals -/

/-- Strictly appearing in all variables iff outside every proper variable-subset rename range. -/
theorem isStrictlyInAllVars_iff_not_exists_ssubset_range {σ R : Type*} [Fintype σ]
    [CommSemiring R] (A : MvPolynomial σ R) :
    IsStrictlyInAllVars A ↔
      ¬ ∃ s : Finset σ, s ⊂ Finset.univ ∧ A ∈ (MvPolynomial.rename ((↑) : s → σ)).range := by
  classical
  rw [isStrictlyInAllVars_iff]
  refine ⟨fun hvars ⟨s, hs, hmem⟩ ↦ hs.not_subset (hvars ▸ Finset.coe_subset.mp
    ((MvPolynomial.coe_vars_subset_iff (p := A) (s := (s : Set σ))).mpr hmem)),
    fun hnot ↦ by_contra fun hne ↦ hnot ⟨A.vars,
      ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩,
      (MvPolynomial.coe_vars_subset_iff (p := A) (s := (A.vars : Set σ))).mp Set.Subset.rfl⟩⟩

/-- Evaluating $\mathrm{rec}(A)$ at a tuple of units $u_i$ equals $m_A(u) \cdot A(u^{-1})$. -/
theorem eval_mvReciprocal_units {σ R : Type*} [CommSemiring R] (A : MvPolynomial σ R)
    (u : σ → Rˣ) : MvPolynomial.eval (fun i ↦ (u i : R)) (mvReciprocal A) =
      MvPolynomial.eval (fun i ↦ (u i : R)) (cofactorMonomial A) *
        MvPolynomial.eval (fun i ↦ (((u i)⁻¹ : Rˣ) : R)) A := by
  classical
  have hA : MvPolynomial.eval (fun i ↦ (((u i)⁻¹ : Rˣ) : R)) A =
      ∑ d ∈ A.support, A.coeff d * (d.prod fun i k ↦ (((u i)⁻¹ : Rˣ) : R) ^ k) := by
    conv_lhs => rw [MvPolynomial.as_sum A]
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ MvPolynomial.eval_monomial
  rw [mvReciprocal_def, cofactorMonomial_def, map_sum, MvPolynomial.eval_monomial, one_mul,
    hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [MvPolynomial.eval_monomial]
  have hprod : (cofactorExponent A).prod (fun i k ↦ (u i : R) ^ k) =
      ((cofactorExponent A - d).prod fun i k ↦ (u i : R) ^ k) *
        (d.prod fun i k ↦ (u i : R) ^ k) := by
    conv_lhs => rw [show cofactorExponent A = cofactorExponent A - d + d from
      Finsupp.ext fun i ↦ (Nat.sub_add_cancel (le_cofactorExponent_of_mem_support hd i)).symm]
    exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
  have hcancel : (d.prod fun i k ↦ (u i : R) ^ k) *
      (d.prod fun i k ↦ (((u i)⁻¹ : Rˣ) : R) ^ k) = 1 := by
    rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun _ _ ↦ by rw [← mul_pow, Units.mul_inv, one_pow]
  rw [← mul_one ((cofactorExponent A - d).prod _), ← hcancel,
    ← mul_assoc ((cofactorExponent A - d).prod _), ← hprod]; ring

/-- Over a semifield, $\mathrm{rec}(A)(x) = m_A(x) A(x^{-1})$ on $(K \setminus \{0\})^\sigma$. -/
theorem eval_mvReciprocal_inv {σ K : Type*} [Semifield K] (A : MvPolynomial σ K) {x : σ → K}
    (hx : ∀ i, x i ≠ 0) : MvPolynomial.eval x (mvReciprocal A) =
      MvPolynomial.eval x (cofactorMonomial A) * MvPolynomial.eval (fun i ↦ (x i)⁻¹) A := by
  simpa using eval_mvReciprocal_units A (fun i ↦ Units.mk0 (x i) (hx i))

/-- Predicate that $\mathbf{x}^e A(\mathbf{x}^{-1})$ agrees with a polynomial on
$(\mathbb{R} \setminus \{0\})^\sigma$. -/
def IsValidCofactorExponent {σ : Type*} (A : MvPolynomial σ ℝ) (e : σ →₀ ℕ) : Prop :=
  ∃ B : MvPolynomial σ ℝ, ∀ x : σ → ℝ, (∀ i, x i ≠ 0) →
    MvPolynomial.eval x B =
      MvPolynomial.eval x (MvPolynomial.monomial e 1) * MvPolynomial.eval (fun i ↦ (x i)⁻¹) A
theorem isValidCofactorExponent_def {σ : Type*} (A : MvPolynomial σ ℝ) (e : σ →₀ ℕ) :
    IsValidCofactorExponent A e = (∃ B : MvPolynomial σ ℝ, ∀ x : σ → ℝ, (∀ i, x i ≠ 0) →
      MvPolynomial.eval x B = MvPolynomial.eval x (MvPolynomial.monomial e 1) *
        MvPolynomial.eval (fun i ↦ (x i)⁻¹) A) := by rfl

private lemma eq_of_eval_eq_on_ne_zero {σ : Type*} {P Q : MvPolynomial σ ℝ}
    (h : ∀ x : σ → ℝ, (∀ i, x i ≠ 0) → MvPolynomial.eval x P = MvPolynomial.eval x Q) : P = Q := by
  have hinf : ({r : ℝ | r ≠ 0}).Infinite :=
    (Set.infinite_range_of_injective (f := fun m : ℕ ↦ (m + 1 : ℝ)) fun a b hab ↦
      Nat.succ.inj (Nat.cast_injective (by simpa using hab : ((a + 1 : ℕ) : ℝ) = (b + 1 : ℕ)))).mono
      (by rintro _ ⟨m, rfl⟩; exact Nat.cast_add_one_ne_zero m)
  exact MvPolynomial.funext_set (fun _ ↦ {r : ℝ | r ≠ 0}) (fun _ ↦ hinf) fun x hx ↦
    h x fun i ↦ hx i trivial

/-- Valid cofactor exponents are characterized by `cofactorExponent A ≤ e`. -/
@[simp] theorem isValidCofactorExponent_iff {σ : Type*} (A : MvPolynomial σ ℝ) (e : σ →₀ ℕ) :
    IsValidCofactorExponent A e ↔ cofactorExponent A ≤ e := by
  constructor
  · rintro ⟨B, hB⟩
    have hpoly : MvPolynomial.monomial (cofactorExponent A) 1 * B =
        MvPolynomial.monomial e 1 * mvReciprocal A := eq_of_eval_eq_on_ne_zero fun x hx ↦ by
      rw [map_mul, map_mul, hB x hx, eval_mvReciprocal_inv A hx, cofactorMonomial_def]; ring
    rw [cofactorExponent_def]; refine Finset.sup_le fun d hd ↦ ?_; dsimp only [id]
    have hle_c := le_cofactorExponent_of_mem_support hd
    let m : σ →₀ ℕ := e + (cofactorExponent A - d)
    have hem : e ≤ m := fun _ ↦ Nat.le_add_right _ _
    have hsub_le : cofactorExponent A - d ≤ cofactorExponent A := fun _ ↦ Nat.sub_le _ _
    have hQ : (MvPolynomial.monomial e 1 * mvReciprocal A).coeff m = A.coeff d := by
      rw [MvPolynomial.coeff_monomial_mul', ite_eq_left_iff.mpr fun h ↦ absurd hem h, one_mul,
        show m - e = cofactorExponent A - d from Finsupp.ext fun i ↦ by simp [m],
        coeff_mvReciprocal, ite_eq_left_iff.mpr fun h ↦ absurd hsub_le h,
        show cofactorExponent A - (cofactorExponent A - d) = d from
          Finsupp.ext fun i ↦ Nat.sub_sub_self (hle_c i)]
    have hP_ne : (MvPolynomial.monomial (cofactorExponent A) 1 * B).coeff m ≠ 0 :=
      hpoly.symm ▸ hQ.symm ▸ MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_monomial_mul'] at hP_ne
    have hcm : cofactorExponent A ≤ m := by by_contra hnot; simp [hnot] at hP_ne
    intro i; have hi := hcm i; have hdi := hle_c i
    simp only [m, Finsupp.add_apply, Finsupp.tsub_apply] at hi; omega
  · intro he
    refine ⟨MvPolynomial.monomial (e - cofactorExponent A) 1 * mvReciprocal A, fun x hx ↦ ?_⟩
    rw [map_mul, eval_mvReciprocal_inv A hx, cofactorMonomial_def, ← mul_assoc, ← map_mul,
      MvPolynomial.monomial_mul_monomial, one_mul,
      show e - cofactorExponent A + cofactorExponent A = e from
        Finsupp.ext fun i ↦ Nat.sub_add_cancel (he i)]

/-- `cofactorExponent A` is the unique valid cofactor exponent of minimum total degree. -/
theorem cofactorExponent_unique_minDegree {σ : Type*} (A : MvPolynomial σ ℝ) (e : σ →₀ ℕ) :
    (IsValidCofactorExponent A e ∧ ∀ e' : σ →₀ ℕ, IsValidCofactorExponent A e' →
      (e.sum fun _ k ↦ k) ≤ (e'.sum fun _ k ↦ k)) ↔ e = cofactorExponent A := by
  classical
  simp only [isValidCofactorExponent_iff]; constructor
  · rintro ⟨hle, hmin⟩
    have hsum_le := hmin (cofactorExponent A) le_rfl
    let S : Finset σ := (cofactorExponent A).support ∪ e.support
    rw [Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun _ _ ↦ rfl),
      Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ ↦ rfl)] at hsum_le
    have heq_on : ∀ i ∈ S, cofactorExponent A i = e i :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp
        (le_antisymm (Finset.sum_le_sum fun i _ ↦ hle i) hsum_le)
    refine Finsupp.ext fun i ↦ ?_
    by_cases hi : i ∈ S
    · exact (heq_on i hi).symm
    · simp only [S, Finsupp.mem_support_iff, Finset.mem_union, not_or, not_not] at hi
      rw [hi.2, hi.1]
  · rintro rfl; refine ⟨le_rfl, fun e' he' ↦ ?_⟩
    let S : Finset σ := (cofactorExponent A).support ∪ e'.support
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_union_left : _ ⊆ S) _ (fun _ _ ↦ rfl),
      Finsupp.sum_of_support_subset _ (Finset.subset_union_right : _ ⊆ S) _ (fun _ _ ↦ rfl)]
    exact Finset.sum_le_sum fun i _ ↦ he' i

private lemma coeff_uniqueAlgEquiv {σ R : Type*} [Unique σ] [CommSemiring R]
    (B : MvPolynomial σ R) (k : ℕ) :
    (MvPolynomial.uniqueAlgEquiv R σ B).coeff k = B.coeff (Finsupp.single default k) := by
  have hsingle : ∀ d : σ →₀ ℕ, d = Finsupp.single default (d default) := fun d ↦
    Finsupp.ext fun i ↦ by rw [Subsingleton.elim i default, Finsupp.single_eq_same]
  conv_lhs => rw [MvPolynomial.as_sum B, map_sum]
  change (Polynomial.lcoeff R k) _ = _; rw [map_sum]
  simp only [Polynomial.lcoeff_apply, MvPolynomial.uniqueAlgEquiv_monomial,
    Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single (Finsupp.single default k)]
  · simp
  · intro d _ hne
    have hdk : d default ≠ k := fun heq ↦ hne ((hsingle d).trans (by rw [heq]))
    rw [Finsupp.single_apply]
    simp [hdk]
  · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]

/-- Univariate compatibility: for `[Unique σ]`, `mvReciprocal` maps to `Polynomial.reverse`. -/
theorem uniqueAlgEquiv_mvReciprocal {σ : Type*} [Unique σ] (R : Type*) [CommSemiring R]
    (A : MvPolynomial σ R) : MvPolynomial.uniqueAlgEquiv R σ (mvReciprocal A) =
      (MvPolynomial.uniqueAlgEquiv R σ A).reverse := by
  let p : R[X] := MvPolynomial.uniqueAlgEquiv R σ A
  have hdeg : cofactorExponent A default = p.natDegree := by
    refine le_antisymm ?_ ?_
    · rw [cofactorExponent_apply, MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun d hd ↦ Polynomial.le_natDegree_of_ne_zero ?_
      rw [show p.coeff (d default) = A.coeff (Finsupp.single default (d default)) from
        coeff_uniqueAlgEquiv A (d default), show Finsupp.single default (d default) = d from
        Finsupp.ext fun i ↦ by rw [Subsingleton.elim i default, Finsupp.single_eq_same]]
      exact MvPolynomial.mem_support_iff.mp hd
    · by_cases hp0 : p = 0
      · simp [hp0]
      · have hne : A.coeff (Finsupp.single default p.natDegree) ≠ 0 := by
          rw [← coeff_uniqueAlgEquiv A p.natDegree, ← Polynomial.leadingCoeff]
          exact Polynomial.leadingCoeff_ne_zero.mpr hp0
        simpa using
          le_cofactorExponent_of_mem_support (MvPolynomial.mem_support_iff.mpr hne) default
  ext k; rw [coeff_uniqueAlgEquiv, coeff_mvReciprocal, Polynomial.coeff_reverse]
  have hle_iff : Finsupp.single default k ≤ cofactorExponent A ↔ k ≤ p.natDegree :=
    ⟨fun h ↦ by simpa [hdeg] using h default, fun hk i ↦ by
      rw [Subsingleton.elim i default, Finsupp.single_eq_same, hdeg]; exact hk⟩
  split_ifs with hle
  · rw [Polynomial.revAt_le (hle_iff.mp hle), coeff_uniqueAlgEquiv]
    refine congrArg A.coeff (Finsupp.ext fun i ↦ ?_)
    rw [Subsingleton.elim i default, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_same, hdeg]
  · have hlt : p.natDegree < k := Nat.lt_of_not_ge (mt hle_iff.mpr hle)
    rw [Polynomial.revAt_eq_self_of_lt hlt, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
/-- Univariate compatibility specialized to `MvPolynomial PUnit R`. -/
theorem uniqueAlgEquiv_pUnit_mvReciprocal (R : Type*) [CommSemiring R]
    (A : MvPolynomial PUnit R) : MvPolynomial.uniqueAlgEquiv R PUnit (mvReciprocal A) =
      (MvPolynomial.uniqueAlgEquiv R PUnit A).reverse :=
  uniqueAlgEquiv_mvReciprocal R A

/-! ### Section 3: Ghost variables and invariance under injective renamings -/

/-- Injectively renaming variables maps `cofactorExponent A` via `Finsupp.mapDomain`. -/
theorem cofactorExponent_rename_of_injective {σ τ R : Type*} [CommSemiring R] {f : σ → τ}
    (hf : Function.Injective f) (A : MvPolynomial σ R) :
    cofactorExponent (MvPolynomial.rename f A) = (cofactorExponent A).mapDomain f := by
  classical
  refine Finsupp.ext fun j ↦ ?_
  by_cases hj : j ∈ Set.range f
  · rcases hj with ⟨i, rfl⟩
    rw [Finsupp.mapDomain_apply_of_injective hf, cofactorExponent_apply, cofactorExponent_apply,
      MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup,
      MvPolynomial.support_rename_of_injective hf, Finset.sup_image]
    exact Finset.sup_congr rfl fun d _ ↦ Finsupp.mapDomain_apply_of_injective hf d i
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hj, cofactorExponent_apply,
      MvPolynomial.degreeOf_eq_sup, MvPolynomial.support_rename_of_injective hf, Finset.sup_image]
    refine le_antisymm (Finset.sup_le fun d _ ↦ ?_) (Nat.zero_le _)
    change d.mapDomain f j ≤ 0; rw [Finsupp.mapDomain_of_notMem_range _ _ hj]
/-- Adding ghost variables via an injective map $f$ commutes with `cofactorMonomial`. -/
theorem cofactorMonomial_rename_of_injective {σ τ R : Type*} [CommSemiring R] {f : σ → τ}
    (hf : Function.Injective f) (A : MvPolynomial σ R) :
    cofactorMonomial (MvPolynomial.rename f A) = MvPolynomial.rename f (cofactorMonomial A) := by
  rw [cofactorMonomial_def, cofactorMonomial_def, cofactorExponent_rename_of_injective hf,
    MvPolynomial.rename_monomial]
/-- Adding ghost variables via an injective map $f$ commutes with `mvReciprocal`. -/
theorem mvReciprocal_rename_of_injective {σ τ R : Type*} [CommSemiring R] {f : σ → τ}
    (hf : Function.Injective f) (A : MvPolynomial σ R) :
    mvReciprocal (MvPolynomial.rename f A) = MvPolynomial.rename f (mvReciprocal A) := by
  classical
  rw [mvReciprocal_def, mvReciprocal_def, MvPolynomial.support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h ↦ Finsupp.mapDomain_injective hf h, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hsub : cofactorExponent (MvPolynomial.rename f A) - d.mapDomain f =
      (cofactorExponent A - d).mapDomain f := by
    rw [cofactorExponent_rename_of_injective hf]; refine Finsupp.ext fun j ↦ ?_
    by_cases hj : j ∈ Set.range f
    · rcases hj with ⟨i, rfl⟩; simp [Finsupp.mapDomain_apply_of_injective hf]
    · simp [Finsupp.mapDomain_of_notMem_range _ _ hj]
  rw [hsub, MvPolynomial.coeff_rename_mapDomain f hf, MvPolynomial.rename_monomial]
/-- Cofactor monomial of `multivariateEulerianPoly R n` via `Fin.succ` rename. -/
theorem cofactorMonomial_multivariateEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    cofactorMonomial (multivariateEulerianPoly R n) =
      MvPolynomial.rename Fin.succ (cofactorMonomial (activeEulerianPoly R n)) := by
  rw [← rename_succ_activeEulerianPoly R n]
  exact cofactorMonomial_rename_of_injective (Fin.succ_injective n) (activeEulerianPoly R n)
/-- Reciprocal of `multivariateEulerianPoly R n` via `Fin.succ` rename. -/
theorem mvReciprocal_multivariateEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    mvReciprocal (multivariateEulerianPoly R n) =
      MvPolynomial.rename Fin.succ (mvReciprocal (activeEulerianPoly R n)) := by
  rw [← rename_succ_activeEulerianPoly R n]
  exact mvReciprocal_rename_of_injective (Fin.succ_injective n) (activeEulerianPoly R n)

/-! ### Section 3: Eulerian coefficients and monomialmaximality -/

/-- Order-preserving $1$-based active-variable embedding `Fin n ↪ ℕ` sending `j` to `j.val + 2`. -/
def shiftTwoEmb (n : ℕ) : Fin n ↪ ℕ :=
  ⟨fun j ↦ j.val + 2, fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)⟩
theorem shiftTwoEmb_def (n : ℕ) :
    shiftTwoEmb n = ⟨fun j ↦ j.val + 2, fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)⟩ := by rfl
@[simp] theorem shiftTwoEmb_apply (n : ℕ) (j : Fin n) : shiftTwoEmb n j = j.val + 2 := by rfl
@[simp] theorem map_shiftTwoEmb_activeDescentTopSet {n : ℕ} (σ : Perm (Fin (n + 1))) :
    (activeDescentTopSet σ).map (shiftTwoEmb n) = descentTopNatSet σ := by
  rw [descentTopNatSet_def, ← map_succEmb_activeDescentTopSet σ, Finset.map_map]
  congr 1; ext j; simp [Nat.add_assoc]

/-- Coefficient of $\prod_{j \in S} x_{j+2}$ in `activeEulerianPoly R n` as a permutation count. -/
theorem coeff_finsetExponent_activeEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ)
    (S : Finset (Fin n)) : (activeEulerianPoly R n).coeff (finsetExponent S) =
      ((Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ activeDescentTopSet σ = S).card : R) := by
  rw [activeEulerianPoly_def, MvPolynomial.coeff_sum]
  simp only [coeff_setMonomial, finsetExponent_injective.eq_iff]; simp [Finset.sum_boole]
/-- Coefficient of $\prod_{j \in S} x_{j+2}$ in `activeEulerianPoly R n` via `exactDescentSet`. -/
theorem coeff_finsetExponent_activeEulerianPoly_eq_card_exactDescentSet (R : Type*)
    [CommSemiring R] (n : ℕ) (S : Finset (Fin n)) :
    (activeEulerianPoly R n).coeff (finsetExponent S) =
      ((exactDescentSet n (S.map (shiftTwoEmb n))).card : R) := by
  rw [coeff_finsetExponent_activeEulerianPoly, exactDescentSet_def]; congr 2; ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← map_shiftTwoEmb_activeDescentTopSet]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Finset.map_injective (shiftTwoEmb n) h⟩
/-- Coefficient of $\prod_{i \in T} x_{i+1}$ in `multivariateEulerianPoly R n`. -/
theorem coeff_finsetExponent_multivariateEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ)
    (T : Finset (Fin (n + 1))) : (multivariateEulerianPoly R n).coeff (finsetExponent T) =
      ((Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ σ.descentTopSet = T).card : R) := by
  rw [multivariateEulerianPoly_def, MvPolynomial.coeff_sum]
  simp only [coeff_setMonomial, finsetExponent_injective.eq_iff]; simp [Finset.sum_boole]
/-- `activeEulerianPoly R n` is multiaffine (`IsMultilinear`). -/
theorem isMultilinear_activeEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    IsMultilinear (activeEulerianPoly R n) := by
  rw [activeEulerianPoly_def]
  exact isMultilinear_sum _ _ fun σ _ ↦
    isMultilinear_setMonomial R (activeDescentTopSet σ)
/-- `multivariateEulerianPoly R n` is multiaffine (`IsMultilinear`). -/
theorem isMultilinear_multivariateEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    IsMultilinear (multivariateEulerianPoly R n) := by
  rw [multivariateEulerianPoly_def]
  exact isMultilinear_sum _ _ fun σ _ ↦ isMultilinear_setMonomial R σ.descentTopSet

private lemma strictMono_id_le_fin {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) :
    ∀ k : ℕ, (hk : k < m) → k ≤ (f ⟨k, hk⟩).val
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    have hprev := strictMono_id_le_fin hf k (Nat.lt_of_succ_lt hk)
    have hstep : (f ⟨k, Nat.lt_of_succ_lt hk⟩).val < (f ⟨k + 1, hk⟩).val :=
      hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    omega
private lemma perm_eq_one_of_strictMono {m : ℕ} {τ : Perm (Fin m)} (hτ : StrictMono τ) : τ = 1 := by
  have hsymm : StrictMono τ.symm := fun a b hab ↦ by_contra fun hnot ↦ by
    rcases lt_or_eq_of_le (le_of_not_gt hnot) with hlt | heq
    · exact lt_asymm hab (by simpa using hτ hlt)
    · exact ne_of_lt hab (τ.symm.injective heq).symm
  ext i
  have h1 : i.val ≤ (τ i).val := by simpa only [Fin.eta] using strictMono_id_le_fin hτ i.val i.isLt
  have h2 : (τ i).val ≤ i.val := by
    simpa only [Fin.eta, Equiv.symm_apply_apply] using
      strictMono_id_le_fin hsymm (τ i).val (τ i).isLt
  simpa using Nat.le_antisymm h2 h1

/-- `Fin.revPerm` uniquely realizes active descent-top set `Finset.univ`. -/
@[simp] theorem activeDescentTopSet_eq_univ_iff {n : ℕ} {σ : Perm (Fin (n + 1))} :
    activeDescentTopSet σ = Finset.univ ↔ σ = Fin.revPerm := by
  constructor
  · intro huniv
    have hcard : σ.descentCount = n := by
      rw [← card_activeDescentTopSet, huniv, Finset.card_univ, Fintype.card_fin]
    rw [σ.descentCount_succ_eq_card_filter] at hcard
    have hsub : (Finset.univ.filter fun j : Fin n ↦ σ j.succ < σ j.castSucc) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [hcard])
    have hall : ∀ k : Fin n, σ k.succ < σ k.castSucc := fun k ↦ by
      have hk : k ∈ Finset.univ.filter (fun j : Fin n ↦ σ j.succ < σ j.castSucc) := by simp [hsub]
      exact (Finset.mem_filter.mp hk).2
    let τ : Perm (Fin (n + 1)) := σ * Fin.revPerm
    have hmono : StrictMono τ := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
      simp only [τ, Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply, Fin.rev_castSucc,
        Fin.rev_succ]; exact hall j.rev
    have hτ1 : σ * Fin.revPerm = 1 := perm_eq_one_of_strictMono hmono
    have hinv : σ * Fin.revPerm * Fin.revPerm = σ := by ext i; simp
    rw [← hinv, hτ1, one_mul]
  · rintro rfl; ext j
    simp only [mem_activeDescentTopSet_iff, Finset.mem_univ, iff_true, Perm.mem_descentTopSet_iff]
    refine ⟨(j.succ).rev, by simp only [Fin.val_rev, Fin.val_succ]; omega, by simp, ?_⟩
    simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.lt_def, Fin.val_rev, Fin.val_succ]; omega
/-- The maximal multiaffine monomial in `activeEulerianPoly R n` has coefficient $1$. -/
@[simp] theorem coeff_finsetExponent_univ_activeEulerianPoly (R : Type*) [CommSemiring R]
    (n : ℕ) : (activeEulerianPoly R n).coeff (finsetExponent Finset.univ) = 1 := by
  rw [coeff_finsetExponent_activeEulerianPoly, show (Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦
    activeDescentTopSet σ = Finset.univ) = {Fin.revPerm} by ext σ; simp, Finset.card_singleton,
    Nat.cast_one]
/-- Over a nontrivial commutative semiring, all $n$ variables of `activeEulerianPoly R n` appear. -/
@[simp] theorem vars_activeEulerianPoly (R : Type*) [CommSemiring R] [Nontrivial R] (n : ℕ) :
    (activeEulerianPoly R n).vars = Finset.univ := by
  ext j; simp only [Finset.mem_univ, iff_true, MvPolynomial.mem_vars_iff_mem_support]
  exact ⟨finsetExponent Finset.univ, MvPolynomial.mem_support_iff.mpr
    (by rw [coeff_finsetExponent_univ_activeEulerianPoly]; exact one_ne_zero), by simp⟩
/-- `activeEulerianPoly R n` is strictly in all $n$ of its variables. -/
theorem isStrictlyInAllVars_activeEulerianPoly (R : Type*) [CommSemiring R] [Nontrivial R]
    (n : ℕ) : IsStrictlyInAllVars (activeEulerianPoly R n) := by
  rw [isStrictlyInAllVars_iff, vars_activeEulerianPoly]
/-- Active-variable Eulerian polynomials $A_n(x_2, \dots, x_{n+1})$ are monomialmaximal. -/
theorem isMonomialMaximal_activeEulerianPoly (R : Type*) [CommSemiring R] [Nontrivial R]
    (n : ℕ) : IsMonomialMaximal (activeEulerianPoly R n) := by
  rw [isMonomialMaximal_iff, vars_activeEulerianPoly, coeff_finsetExponent_univ_activeEulerianPoly]
  exact ⟨isMultilinear_activeEulerianPoly R n, one_ne_zero⟩

private lemma finsetExponent_mapDomain {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    (S : Finset σ) : (finsetExponent S).mapDomain f = finsetExponent (S.map ⟨f, hf⟩) := by
  classical
  refine Finsupp.ext fun j ↦ ?_
  by_cases hj : j ∈ Set.range f
  · rcases hj with ⟨i, rfl⟩
    rw [Finsupp.mapDomain_apply_of_injective hf, finsetExponent_apply, finsetExponent_apply]; simp
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hj, finsetExponent_apply,
      ite_eq_right_iff.mpr fun hmem ↦ ?_]
    rcases Finset.mem_map.mp hmem with ⟨i, _, rfl⟩; exact absurd ⟨i, rfl⟩ hj

/-- Monomialmaximality is preserved under injective variable embeddings (ghost variables). -/
theorem IsMonomialMaximal.rename_of_injective {σ τ R : Type*} [CommSemiring R] {f : σ → τ}
    (hf : Function.Injective f) {A : MvPolynomial σ R} (hA : IsMonomialMaximal A) :
    (MvPolynomial.rename f A).vars = A.vars.map ⟨f, hf⟩ ∧
      IsMonomialMaximal (MvPolynomial.rename f A) := by
  classical
  rcases isMonomialMaximal_iff.mp hA with ⟨hml, htop⟩
  have hml_ren : IsMultilinear (MvPolynomial.rename f A) := by
    rw [isMultilinear_iff] at hml ⊢; intro m hm j
    rw [MvPolynomial.support_rename_of_injective hf, Finset.mem_image] at hm
    rcases hm with ⟨d, hd, rfl⟩
    by_cases hj : j ∈ Set.range f
    · rcases hj with ⟨i, rfl⟩; rw [Finsupp.mapDomain_apply_of_injective hf]; exact hml d hd i
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hj]; exact Nat.zero_le 1
  have hcoeff : (MvPolynomial.rename f A).coeff (finsetExponent (A.vars.map ⟨f, hf⟩)) =
      A.coeff (finsetExponent A.vars) := by
    rw [← finsetExponent_mapDomain hf, MvPolynomial.coeff_rename_mapDomain f hf]
  have hvars : (MvPolynomial.rename f A).vars = A.vars.map ⟨f, hf⟩ := by
    refine le_antisymm (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · rcases Finset.mem_image.mp (MvPolynomial.vars_rename f A hj) with ⟨i, hi, rfl⟩
      exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
    · refine (MvPolynomial.mem_vars_iff_mem_support j).mpr
        ⟨finsetExponent (A.vars.map ⟨f, hf⟩), ?_, (support_finsetExponent _).symm ▸ hj⟩
      rw [MvPolynomial.mem_support_iff, hcoeff]; exact htop
  exact ⟨hvars, isMonomialMaximal_iff.mpr ⟨hml_ren, by rwa [hvars, hcoeff]⟩⟩
/-- Strictly appearing variables of `multivariateEulerianPoly R n` are `Fin.succ j`. -/
@[simp] theorem vars_multivariateEulerianPoly (R : Type*) [CommSemiring R] [Nontrivial R] (n : ℕ) :
    (multivariateEulerianPoly R n).vars = Finset.univ.map (Fin.succEmb n) := by
  rw [← rename_succ_activeEulerianPoly R n]
  simpa [vars_activeEulerianPoly, Fin.succEmb] using
    ((isMonomialMaximal_activeEulerianPoly R n).rename_of_injective (Fin.succ_injective n)).1
/-- Multivariate Eulerian polynomials $A_n(x_1, \dots, x_{n+1})$ are monomialmaximal. -/
theorem isMonomialMaximal_multivariateEulerianPoly (R : Type*) [CommSemiring R] [Nontrivial R]
    (n : ℕ) : IsMonomialMaximal (multivariateEulerianPoly R n) := by
  rw [← rename_succ_activeEulerianPoly R n]
  exact ((isMonomialMaximal_activeEulerianPoly R n).rename_of_injective (Fin.succ_injective n)).2

/-! ### Section 3: Multiaffine monomialmaximal reciprocals -/

/-- The multivariate reciprocal of any multiaffine polynomial is multiaffine. -/
theorem isMultilinear_mvReciprocal {σ R : Type*} [CommSemiring R] {A : MvPolynomial σ R}
    (hml : IsMultilinear A) : IsMultilinear (mvReciprocal A) := by
  rw [isMultilinear_iff] at hml ⊢; intro m hm i
  rw [MvPolynomial.mem_support_iff, coeff_mvReciprocal] at hm
  split_ifs at hm with hle
  · refine (hle i).trans ?_
    rw [cofactorExponent_apply, MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun d hd ↦ hml d hd i
  · exact absurd rfl hm
/-- For a monomialmaximal polynomial $A$, its cofactor exponent equals `finsetExponent A.vars`. -/
theorem cofactorExponent_eq_finsetExponent_vars {σ R : Type*} [CommSemiring R]
    {A : MvPolynomial σ R} (hmax : IsMonomialMaximal A) :
    cofactorExponent A = finsetExponent A.vars := by
  classical
  rcases isMonomialMaximal_iff.mp hmax with ⟨hml, htop⟩
  refine le_antisymm ?_ (le_cofactorExponent_of_mem_support (MvPolynomial.mem_support_iff.mpr htop))
  rw [cofactorExponent_def]; refine Finset.sup_le fun d hd i ↦ ?_
  rw [finsetExponent_apply]; split_ifs with hi
  · exact isMultilinear_iff.mp hml d hd i
  · by_contra hne
    exact hi ((MvPolynomial.mem_vars_iff_mem_support i).mpr
      ⟨d, hd, Finsupp.mem_support_iff.mpr (by dsimp only [id] at hne; omega)⟩)
/-- Coefficient of $\mathbf{x}^S$ in $\mathrm{rec}(A)$ for monomialmaximal $A$ and
$S \subseteq \mathrm{vars}(A)$. -/
theorem coeff_finsetExponent_mvReciprocal_of_isMonomialMaximal {σ R : Type*} [CommSemiring R]
    [DecidableEq σ] {A : MvPolynomial σ R} (hmax : IsMonomialMaximal A) {S : Finset σ}
    (hS : S ⊆ A.vars) :
    (mvReciprocal A).coeff (finsetExponent S) = A.coeff (finsetExponent (A.vars \ S)) := by
  have hle : finsetExponent S ≤ finsetExponent A.vars := fun i ↦
    if hiS : i ∈ S then by simp [finsetExponent_apply, hiS, hS hiS]
    else by simp [finsetExponent_apply, hiS]
  have hsub : finsetExponent A.vars - finsetExponent S = finsetExponent (A.vars \ S) :=
    Finsupp.ext fun i ↦ by by_cases hiA : i ∈ A.vars <;> by_cases hiS : i ∈ S <;> simp [hiA, hiS]
  rw [coeff_mvReciprocal, cofactorExponent_eq_finsetExponent_vars hmax,
    ite_eq_left_iff.mpr fun h ↦ absurd hle h, hsub]
/-- Evaluating $\mathrm{rec}(A)$ at $0$ yields `A.coeff (finsetExponent A.vars)`. -/
theorem eval_zero_mvReciprocal_of_isMonomialMaximal {σ R : Type*} [CommSemiring R]
    {A : MvPolynomial σ R} (hmax : IsMonomialMaximal A) :
    MvPolynomial.eval 0 (mvReciprocal A) = A.coeff (finsetExponent A.vars) := by
  classical
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, ← finsetExponent_empty,
    coeff_finsetExponent_mvReciprocal_of_isMonomialMaximal hmax (Finset.empty_subset _),
    Finset.sdiff_empty]
/-- For a monomialmaximal polynomial $A$, $\mathrm{rec}(A)(\mathbf{0}) \neq 0$. -/
theorem eval_zero_mvReciprocal_ne_zero {σ R : Type*} [CommSemiring R] {A : MvPolynomial σ R}
    (hmax : IsMonomialMaximal A) : MvPolynomial.eval 0 (mvReciprocal A) ≠ 0 :=
  eval_zero_mvReciprocal_of_isMonomialMaximal hmax ▸ (isMonomialMaximal_iff.mp hmax).2

/-- If $A$ is monomialmaximal with $A(\mathbf{0}) \neq 0$, then
$\mathrm{vars}(\mathrm{rec}(A)) = \mathrm{vars}(A)$. -/
theorem vars_mvReciprocal_of_isMonomialMaximal {σ R : Type*} [CommSemiring R]
    {A : MvPolynomial σ R} (hmax : IsMonomialMaximal A) (h0 : MvPolynomial.eval 0 A ≠ 0) :
    (mvReciprocal A).vars = A.vars := by
  classical
  have hcof := cofactorExponent_eq_finsetExponent_vars hmax
  have htop_rec : (mvReciprocal A).coeff (finsetExponent A.vars) = MvPolynomial.eval 0 A := by
    rw [coeff_finsetExponent_mvReciprocal_of_isMonomialMaximal hmax Finset.Subset.rfl, sdiff_self,
      Finset.bot_eq_empty, finsetExponent_empty, MvPolynomial.eval_zero,
      MvPolynomial.constantCoeff_eq]
  refine le_antisymm (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · rcases (MvPolynomial.mem_vars_iff_mem_support i).mp hi with ⟨m, hm, hmi⟩
    rw [MvPolynomial.mem_support_iff, coeff_mvReciprocal, hcof] at hm
    split_ifs at hm with hle
    · have hpos := lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)) (hle i)
      by_contra hnot; simp [hnot] at hpos
    · exact absurd rfl hm
  · exact (MvPolynomial.mem_vars_iff_mem_support i).mpr
      ⟨finsetExponent A.vars, MvPolynomial.mem_support_iff.mpr (htop_rec ▸ h0),
        (support_finsetExponent _).symm ▸ hi⟩
/-- If $A$ is monomialmaximal and $A(\mathbf{0}) \neq 0$, then $\mathrm{rec}(A)$ is
monomialmaximal. -/
theorem isMonomialMaximal_mvReciprocal {σ R : Type*} [CommSemiring R] {A : MvPolynomial σ R}
    (hmax : IsMonomialMaximal A) (h0 : MvPolynomial.eval 0 A ≠ 0) :
    IsMonomialMaximal (mvReciprocal A) := by
  classical
  rw [isMonomialMaximal_iff, vars_mvReciprocal_of_isMonomialMaximal hmax h0,
    coeff_finsetExponent_mvReciprocal_of_isMonomialMaximal hmax Finset.Subset.rfl, sdiff_self,
    Finset.bot_eq_empty, finsetExponent_empty, ← MvPolynomial.constantCoeff_eq,
    ← MvPolynomial.eval_zero]
  exact ⟨isMultilinear_mvReciprocal (isMonomialMaximal_iff.mp hmax).1, h0⟩
/-- Involution: $\mathrm{rec}(\mathrm{rec}(A)) = A$ for monomialmaximal $A$ with
$A(\mathbf{0}) \neq 0$. -/
theorem mvReciprocal_mvReciprocal {σ R : Type*} [CommSemiring R] {A : MvPolynomial σ R}
    (hmax : IsMonomialMaximal A) (h0 : MvPolynomial.eval 0 A ≠ 0) :
    mvReciprocal (mvReciprocal A) = A := by
  have hcof_rec : cofactorExponent (mvReciprocal A) = cofactorExponent A := by
    rw [cofactorExponent_eq_finsetExponent_vars (isMonomialMaximal_mvReciprocal hmax h0),
      vars_mvReciprocal_of_isMonomialMaximal hmax h0,
      ← cofactorExponent_eq_finsetExponent_vars hmax]
  ext m; rw [coeff_mvReciprocal, hcof_rec]; split_ifs with hm
  · have hle : cofactorExponent A - m ≤ cofactorExponent A := fun _ ↦ Nat.sub_le _ _
    rw [coeff_mvReciprocal, ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      show cofactorExponent A - (cofactorExponent A - m) = m from
        Finsupp.ext fun i ↦ Nat.sub_sub_self (hm i)]
  · symm; by_contra hne
    exact hm (le_cofactorExponent_of_mem_support (MvPolynomial.mem_support_iff.mpr hne))
/-- Over $\mathbb{R}$, $\mathrm{rec}(A)$ is multiaffine and monomialmaximal with
$\mathrm{rec}(A)(\mathbf{0}) \neq 0$. -/
theorem isMonomialMaximal_mvReciprocal_and_eval_zero_ne_zero {σ : Type*} {A : MvPolynomial σ ℝ}
    (hmax : IsMonomialMaximal A) (h0 : MvPolynomial.eval 0 A ≠ 0) :
    IsMultilinear (mvReciprocal A) ∧ IsMonomialMaximal (mvReciprocal A) ∧
      MvPolynomial.eval 0 (mvReciprocal A) ≠ 0 :=
  ⟨isMultilinear_mvReciprocal (isMonomialMaximal_iff.mp hmax).1,
    isMonomialMaximal_mvReciprocal hmax h0, eval_zero_mvReciprocal_ne_zero hmax⟩

/-! ### Section 9: Completeness, Eulerian completeness, and counterexample -/

/-- Complete multiaffine polynomials over finite $\sigma$ are strictly in all variables,
monomialmaximal, and degree-complete. -/
theorem IsCompleteMultiaffine.strictlyInAllVars_and_monomialMaximal_and_degreeComplete
    {σ R : Type*} [Fintype σ] [CommSemiring R] {p : MvPolynomial σ R}
    (hp : IsCompleteMultiaffine p) :
    IsStrictlyInAllVars p ∧ IsMonomialMaximal p ∧ IsDegreeCompleteMultiaffine p := by
  classical
  rcases isCompleteMultiaffine_iff.mp hp with ⟨hml, hall⟩
  have hvars : p.vars = Finset.univ := by
    ext i; simp only [Finset.mem_univ, iff_true, MvPolynomial.mem_vars_iff_mem_support]
    exact ⟨finsetExponent Finset.univ, MvPolynomial.mem_support_iff.mpr (hall Finset.univ), by simp⟩
  have hstrict : IsStrictlyInAllVars p := isStrictlyInAllVars_iff.mpr hvars
  refine ⟨hstrict, isMonomialMaximal_iff.mpr ⟨hml, hvars ▸ hall Finset.univ⟩,
    isDegreeCompleteMultiaffine_iff.mpr ⟨hml, hstrict, fun k hk ↦ ?_⟩⟩
  obtain ⟨S, -, hScard⟩ :=
    Finset.exists_subset_card_eq (by simpa using (Finset.mem_Icc.mp hk).2 : k ≤ Finset.univ.card)
  refine ⟨finsetExponent S, MvPolynomial.mem_support_iff.mpr (hall S), ?_⟩
  rw [Finsupp.sum, support_finsetExponent,
    Finset.sum_congr rfl (fun x hx ↦ show finsetExponent S x = 1 by simp [hx])]; simp [hScard]

/-- Explicit word $(i_d, \dots, i_1, 1, j_1, \dots, j_s)$ realizing active descent-top set $S$. -/
theorem exists_perm_activeDescentTopSet_eq {n : ℕ} (S : Finset (Fin n)) :
    ∃ σ : Perm (Fin (n + 1)), activeDescentTopSet σ = S := by
  let decS : List (Fin (n + 1)) := ((S.sort (· ≤ ·)).map Fin.succ).reverse
  let incCompl : List (Fin (n + 1)) := (Sᶜ.sort (· ≤ ·)).map Fin.succ
  let w : List (Fin (n + 1)) := decS ++ (0 :: incCompl)
  have hsort_lt : ∀ T : Finset (Fin n), (T.sort (· ≤ ·)).Pairwise (· < ·) := fun T ↦
    List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp (T.pairwise_sort (· ≤ ·)) a b ha hb hab)
      (List.pairwise_iff_getElem.mp (T.sort_nodup (· ≤ ·)) a b ha hb hab)
  have hdecS_gt : decS.Pairwise (· > ·) := by
    simpa [decS, List.pairwise_reverse] using
      List.Pairwise.map Fin.succ (fun _ _ hab ↦ Fin.succ_lt_succ_iff.mpr hab) (hsort_lt S)
  have hincCompl_lt : incCompl.Pairwise (· < ·) :=
    List.Pairwise.map Fin.succ (fun _ _ hab ↦ Fin.succ_lt_succ_iff.mpr hab) (hsort_lt Sᶜ)
  have hdecS_mem : ∀ j : Fin n, j.succ ∈ decS ↔ j ∈ S := fun j ↦ by
    simp [decS, (Fin.succ_injective n).eq_iff]
  have hincCompl_mem : ∀ j : Fin n, j.succ ∈ incCompl ↔ j ∉ S := fun j ↦ by
    simp [incCompl, (Fin.succ_injective n).eq_iff]
  have hw_nodup : w.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr ((S.sort_nodup (· ≤ ·)).map (Fin.succ_injective n)),
      List.nodup_cons.mpr ⟨by simp [incCompl],
        (Sᶜ.sort_nodup (· ≤ ·)).map (Fin.succ_injective n)⟩, fun x hx y hy hxy ↦ ?_⟩
    subst hxy; rcases List.mem_map.mp (List.mem_reverse.mp hx) with ⟨j, hjS, rfl⟩
    rw [Finset.mem_sort] at hjS
    exact (List.mem_cons.mp hy).elim (Fin.succ_ne_zero j) (fun hc ↦ (hincCompl_mem j).mp hc hjS)
  have hw_mem : ∀ x : Fin (n + 1), x ∈ w := Fin.cases (by simp [w]) fun j ↦
    if hj : j ∈ S then List.mem_append_left _ ((hdecS_mem j).mpr hj)
    else List.mem_append_right _ (List.mem_cons_of_mem _ ((hincCompl_mem j).mpr hj))
  have hw_perm : w.Perm (List.finRange (n + 1)) := List.perm_iff_count.mpr fun x ↦ by
    rw [hw_nodup.count, (List.nodup_finRange (n + 1)).count]; simp [hw_mem x, List.mem_finRange]
  refine ⟨Perm.ofWord w hw_perm, ?_⟩; ext j
  rw [mem_activeDescentTopSet_iff, Perm.mem_descentTopSet_iff_toWord,
    Perm.toWord_ofWord w hw_perm, List.isDescentTop_def]; constructor
  · rintro ⟨k, hk, hwk, hlt⟩
    by_cases hk_dec : k < decS.length
    · rw [List.getElem_append_left hk_dec] at hwk
      exact (hdecS_mem j).mp (hwk ▸ List.getElem_mem hk_dec)
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hk_dec) with rfl | hk_gt
      · simp [w] at hwk; exact absurd hwk.symm (Fin.succ_ne_zero j)
      · let m : ℕ := k - (decS.length + 1)
        have hm1 : m + 1 < incCompl.length := by
          simp only [w, List.length_append, List.length_cons] at hk; omega
        have hwk_m : w[k] = incCompl[m]'(Nat.lt_of_succ_lt hm1) := by
          rw [List.getElem_append_right (Nat.le_of_not_lt hk_dec)]
          simp [show k - decS.length = m + 1 by omega]
        have hwk1_m : w[k + 1] = incCompl[m + 1]'hm1 := by
          rw [List.getElem_append_right (by omega : decS.length ≤ k + 1)]
          simp [show k + 1 - decS.length = m + 2 by omega]
        rw [hwk_m, hwk1_m] at hlt
        exact absurd hlt (not_lt_of_gt (List.pairwise_iff_getElem.mp hincCompl_lt m (m + 1)
          (Nat.lt_of_succ_lt hm1) hm1 (Nat.lt_succ_self m)))
  · intro hjS
    obtain ⟨k, hk_dec, hdk⟩ := List.mem_iff_getElem.mp ((hdecS_mem j).mpr hjS)
    have hk_len : k + 1 < w.length := by simp only [w, List.length_append, List.length_cons]; omega
    refine ⟨k, hk_len, by rw [List.getElem_append_left hk_dec, hdk], ?_⟩
    rw [List.getElem_append_left hk_dec]
    by_cases hk1 : k + 1 < decS.length
    · rw [List.getElem_append_left hk1]
      exact List.pairwise_iff_getElem.mp hdecS_gt k (k + 1) hk_dec hk1 (Nat.lt_succ_self k)
    · rw [show w[k + 1] = 0 by simp [w, show k + 1 = decS.length by omega], hdk]
      exact Fin.succ_pos j
/-- Every $S \subseteq \mathrm{Fin}\,n$ occurs as the active descent-top set of some permutation. -/
theorem card_filter_activeDescentTopSet_pos {n : ℕ} (S : Finset (Fin n)) :
    0 < (Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ activeDescentTopSet σ = S).card := by
  obtain ⟨σ, hσ⟩ := exists_perm_activeDescentTopSet_eq S
  exact Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩⟩
/-- Over characteristic zero, `activeEulerianPoly R n` is complete (`IsCompleteMultiaffine`). -/
theorem isCompleteMultiaffine_activeEulerianPoly (R : Type*) [CommSemiring R] [CharZero R]
    (n : ℕ) : IsCompleteMultiaffine (activeEulerianPoly R n) :=
  isCompleteMultiaffine_iff.mpr ⟨isMultilinear_activeEulerianPoly R n, fun S ↦ by
    rw [coeff_finsetExponent_activeEulerianPoly]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_filter_activeDescentTopSet_pos S))⟩
/-- Over characteristic zero, `activeEulerianPoly R n` is degree-complete. -/
theorem isDegreeCompleteMultiaffine_activeEulerianPoly (R : Type*) [CommSemiring R] [CharZero R]
    (n : ℕ) : IsDegreeCompleteMultiaffine (activeEulerianPoly R n) :=
  (isCompleteMultiaffine_activeEulerianPoly R n
    |>.strictlyInAllVars_and_monomialMaximal_and_degreeComplete).2.2
/-- Every multiaffine monomial in the active variables of `multivariateEulerianPoly R n` is
nonzero over characteristic zero. -/
theorem coeff_finsetExponent_multivariateEulerianPoly_ne_zero (R : Type*) [CommSemiring R]
    [CharZero R] (n : ℕ) {T : Finset (Fin (n + 1))}
    (hT : T ⊆ (multivariateEulerianPoly R n).vars) :
    (multivariateEulerianPoly R n).coeff (finsetExponent T) ≠ 0 := by
  rw [vars_multivariateEulerianPoly] at hT
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.succ ∈ T
  have hTS : S.map (Fin.succEmb n) = T := by
    ext i; refine Fin.cases ?_ (fun j ↦ by simp [S]) i
    simp only [Finset.mem_map, Fin.coe_succEmb, Fin.succ_ne_zero, and_false, exists_false,
      false_iff]
    intro h0; have hmem := hT h0; simp at hmem
  rw [← rename_succ_activeEulerianPoly R n, ← hTS,
    ← show (finsetExponent S).mapDomain Fin.succ = finsetExponent (S.map (Fin.succEmb n)) from
      finsetExponent_mapDomain (Fin.succ_injective n) S,
    MvPolynomial.coeff_rename_mapDomain Fin.succ (Fin.succ_injective n)]
  exact (isCompleteMultiaffine_iff.mp (isCompleteMultiaffine_activeEulerianPoly R n)).2 S

/-! ### Section 9: Three-variable counterexample -/

/-- Counterexample $1 + 2x_1 + x_2 + x_3 + 3x_2 x_3 + x_1 x_2 + x_1 x_3 + x_1 x_2 x_3$. -/
noncomputable def counterexamplePoly : MvPolynomial (Fin 3) ℝ :=
  1 + 2 * X 0 + X 1 + X 2 + 3 * X 1 * X 2 + X 0 * X 1 + X 0 * X 2 + X 0 * X 1 * X 2
theorem counterexamplePoly_def : counterexamplePoly =
    (1 + 2 * X 0 + X 1 + X 2 + 3 * X 1 * X 2 + X 0 * X 1 + X 0 * X 2 + X 0 * X 1 * X 2 :
      MvPolynomial (Fin 3) ℝ) := by rfl
private def ceCoeff (S : Finset (Fin 3)) : ℕ :=
  if S = {0} then 2 else if S = {1, 2} then 3 else 1
private lemma counterexamplePoly_eq_sum : counterexamplePoly =
    ∑ S : Finset (Fin 3), MvPolynomial.C (ceCoeff S : ℝ) * setMonomial ℝ S := by
  let L : List (Finset (Fin 3)) := [∅, {0}, {1}, {2}, {1, 2}, {0, 1}, {0, 2}, {0, 1, 2}]
  rw [show (Finset.univ : Finset (Finset (Fin 3))) = L.toFinset by decide,
    List.sum_toFinset _ (by decide : L.Nodup), counterexamplePoly_def]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show ceCoeff ∅ = 1 by decide, show ceCoeff {0} = 2 by decide, show ceCoeff {1} = 1 by decide,
    show ceCoeff {2} = 1 by decide, show ceCoeff {1, 2} = 3 by decide,
    show ceCoeff {0, 1} = 1 by decide, show ceCoeff {0, 2} = 1 by decide,
    show ceCoeff {0, 1, 2} = 1 by decide, Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat,
    setMonomial_def, Finset.prod_empty, Finset.prod_singleton,
    Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))]; ring
/-- `counterexamplePoly` is multiaffine (`IsMultilinear`). -/
theorem isMultilinear_counterexamplePoly : IsMultilinear counterexamplePoly := by
  rw [counterexamplePoly_eq_sum]
  exact isMultilinear_sum _ _ fun S _ ↦
    (isMultilinear_setMonomial ℝ S).mul_C_left (ceCoeff S : ℝ)
/-- `counterexamplePoly` is a complete multiaffine polynomial. -/
theorem isCompleteMultiaffine_counterexamplePoly : IsCompleteMultiaffine counterexamplePoly := by
  rw [isCompleteMultiaffine_iff]; refine ⟨isMultilinear_counterexamplePoly, fun S ↦ ?_⟩
  rw [counterexamplePoly_eq_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, coeff_setMonomial, finsetExponent_injective.eq_iff,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  dsimp [ceCoeff]; split_ifs <;> norm_num
/-- `counterexamplePoly` is strictly in all three variables. -/
theorem isStrictlyInAllVars_counterexamplePoly : IsStrictlyInAllVars counterexamplePoly :=
  isCompleteMultiaffine_counterexamplePoly
    |>.strictlyInAllVars_and_monomialMaximal_and_degreeComplete.1
/-- `counterexamplePoly` is monomialmaximal. -/
theorem isMonomialMaximal_counterexamplePoly : IsMonomialMaximal counterexamplePoly :=
  isCompleteMultiaffine_counterexamplePoly
    |>.strictlyInAllVars_and_monomialMaximal_and_degreeComplete.2.1
/-- `counterexamplePoly` is degree-complete. -/
theorem isDegreeCompleteMultiaffine_counterexamplePoly :
    IsDegreeCompleteMultiaffine counterexamplePoly :=
  isCompleteMultiaffine_counterexamplePoly
    |>.strictlyInAllVars_and_monomialMaximal_and_degreeComplete.2.2
/-- Explicit reciprocal formula for `counterexamplePoly`. -/
theorem mvReciprocal_counterexamplePoly : mvReciprocal counterexamplePoly =
    X 0 * X 1 * X 2 + 2 * X 1 * X 2 + X 0 * X 2 + X 0 * X 1 + 3 * X 0 + X 2 + X 1 + 1 := by
  refine eq_of_eval_eq_on_ne_zero fun x hx ↦ ?_
  have hcof : cofactorMonomial counterexamplePoly = X 0 * X 1 * X 2 := by
    rw [cofactorMonomial_def, cofactorExponent_eq_finsetExponent_vars
      isMonomialMaximal_counterexamplePoly,
      isStrictlyInAllVars_iff.mp isStrictlyInAllVars_counterexamplePoly,
      ← setMonomial_eq_monomial, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide,
      setMonomial_def, Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.prod_singleton, mul_assoc]
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
  rw [eval_mvReciprocal_inv counterexamplePoly hx, hcof, counterexamplePoly_def]
  simp only [map_add, map_mul, map_one, map_ofNat, MvPolynomial.eval_X]; field_simp
/-- No variable permutation transforms `counterexamplePoly` into its reciprocal. -/
theorem mvReciprocal_counterexamplePoly_ne_rename_perm (π : Perm (Fin 3)) :
    mvReciprocal counterexamplePoly ≠ MvPolynomial.rename π counterexamplePoly := by
  intro h
  let v : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hev := congr_arg (MvPolynomial.eval v) h
  rw [mvReciprocal_counterexamplePoly, MvPolynomial.eval_rename, counterexamplePoly_def] at hev
  simp only [map_add, map_mul, map_one, map_ofNat, MvPolynomial.eval_X, Function.comp_apply,
    v] at hev
  have hpi : ∀ i : Fin 3, (π i = 0) ↔ (i = π.symm 0) := fun _ ↦
    ⟨fun h0 ↦ by rw [← h0, Equiv.symm_apply_apply], fun h0 ↦ by rw [h0, Equiv.apply_symm_apply]⟩
  simp only [hpi] at hev
  generalize π.symm 0 = j at hev; fin_cases j <;> norm_num at hev
/-- `counterexamplePoly` is not mirrorpalindromic (`¬ IsMirrorPalindromic counterexamplePoly`). -/
theorem not_isMirrorPalindromic_counterexamplePoly :
    ¬ IsMirrorPalindromic counterexamplePoly := by
  rw [isMirrorPalindromic_iff]
  exact mvReciprocal_counterexamplePoly_ne_rename_perm Fin.revPerm

end Papers.arxiv_2601_15527
