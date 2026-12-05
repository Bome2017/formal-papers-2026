module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adway Girish, Andreina Patrizia Motter, and Emre Telatar, "Tail Exponents of Conditional Guesswork
via the Method of Types", arXiv:2608.17949 (v1), https://arxiv.org/abs/2608.17949. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_17949.EmpiricalTypes
public import Papers.arxiv_2608_17949.InformationMeasures

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Method of Types: Type Classes, Csiszár–Körner Bounds, and Support-Preserving Approximations

Empirical $n$-types, type classes, conditional empirical types, conditional type classes, exact
i.i.d. and conditionally independent sequence probability identities under sharp support
containment, exponential upper bounds, elementary Csiszár–Körner polynomial-factor lower bounds,
support-preserving $n$-type and conditional $n$-type approximation lemmas, and uniform convergence
of base-2 entropy, cross-entropy, and KL divergence along type approximations for
Girish–Motter–Telatar (`arXiv:2608.17949v1`, Section 2.2 and Section 3).

All results are proved under standard Lean axioms. Empirical symbol counts `empiricalCount`,
empirical $n$-types `empiricalType`, and joint empirical $n$-types `empiricalJointType` are
imported from `Papers.arxiv_2608_17949.EmpiricalTypes` on the canonical `PMF` carrier.

## Main declarations

- **Unconditional types**: `nTypes`, `card_nTypes_le`, `typeClass`,
  `prod_comp_eq_prod_pow_empiricalCount`, `mul_toReal_empiricalType_apply`,
  `toReal_pi_const_eq_rpow_pmfCrossEntropy2_of_support`, `pi_const_eq_zero_of_not_suppLe`,
  `toReal_pi_const_eq_rpow_pmfCrossEntropy2`, `sum_toReal_pi_typeClass`,
  `card_typeClass_le_rpow_pmfEntropy2`, `sum_toReal_pi_typeClass_le_rpow_pmfKLDiv2`,
  `card_typeClass_ge_div_rpow_pmfEntropy2`, `sum_toReal_pi_typeClass_ge_div_rpow_pmfKLDiv2`.
- **Conditional types**: `condEmpiricalType`, `nCondTypes`, `condTypeClass`,
  `card_nCondTypes_le`, `toReal_pi_cond_eq_rpow_condCrossEntropy2_of_support`,
  `pi_cond_eq_zero_of_not_condSuppLe`, `sum_toReal_pi_condTypeClass`,
  `card_condTypeClass_le_rpow_condEntropy2`, `sum_toReal_pi_condTypeClass_le_rpow_condKLDiv2`,
  `card_condTypeClass_ge_div_rpow_condEntropy2`,
  `sum_toReal_pi_condTypeClass_ge_div_rpow_condKLDiv2`.
- **Approximations & convergence**: `exists_nType_approx`, `exists_condType_approx`,
  `tendsto_pmfEntropy2_of_tendsto_toReal`, `tendsto_pmfCrossEntropy2_of_tendsto_toReal`,
  `tendsto_pmfKLDiv2_of_tendsto_toReal`, `abs_condCrossEntropy2_sub_le`,
  `tendsto_condEntropy2_approx`, `tendsto_condCrossEntropy2_approx`, `tendsto_condKLDiv2_approx`.

## Source correspondence

In `main.tex` (`arXiv:2608.17949v1`):
- Section 2.2 (Method of types, lines 307–337): unconditional and conditional $n$-types, type
  classes, exact sequence probabilities, polynomial type-counting bounds, and Csiszár–Körner
  exponential upper and lower bounds on type-class cardinalities and probabilities.
- Section 3 (asymptotic converse and achievability steps in `\label{prop: exponent}`, and
  `\label{thm: cond_exponent}`): support-preserving type
  approximation and uniform convergence of entropy, cross-entropy, and KL divergence.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Nat Topology
open Filter InformationTheory

namespace Papers.arxiv_2608_17949

/-! ### 1. Unconditional $n$-Types, Type Classes, Exact Probabilities, and Csiszár–Körner Bounds -/

section UnconditionalTypes

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- Reindexing a product along a sequence `x : Fin n → α` by empirical counts:
$\prod_{i=1}^n f(x_i) = \prod_{a \in \alpha} f(a)^{N(a \mid x)}$. -/
theorem prod_comp_eq_prod_pow_empiricalCount {M : Type*} [CommMonoid M] (f : α → M)
    (x : Fin n → α) : (∏ i : Fin n, f (x i)) = ∏ a : α, f a ^ empiricalCount x a := by
  rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset α)) (g := x)
    (fun i _ ↦ Finset.mem_univ (x i))]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Finset.prod_congr rfl (g := fun _ ↦ f a) fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
    Finset.prod_const, empiricalCount_def]

variable [NeZero n]

/-- Multiplying `(empiricalType x a).toReal` by `n` recovers `empiricalCount x a`. -/
theorem mul_toReal_empiricalType_apply (x : Fin n → α) (a : α) :
    (n : ℝ) * (empiricalType x a).toReal = (empiricalCount x a : ℝ) := by
  rw [toReal_empiricalType_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- An empirical type assigns probability zero to `a` iff `a` has empirical count zero. -/
theorem empiricalType_apply_eq_zero_iff (x : Fin n → α) (a : α) :
    empiricalType x a = 0 ↔ empiricalCount x a = 0 := by
  rw [empiricalType_apply, ENNReal.div_eq_zero_iff, Nat.cast_eq_zero]
  exact or_iff_left (ENNReal.natCast_ne_top n)

/-- An empirical type assigns nonzero probability to `a` iff `a` occurs at least once. -/
theorem empiricalType_apply_ne_zero_iff (x : Fin n → α) (a : α) :
    empiricalType x a ≠ 0 ↔ 0 < empiricalCount x a := by
  rw [ne_eq, empiricalType_apply_eq_zero_iff, Nat.pos_iff_ne_zero]

variable (n α) in
/-- Finite set $\mathcal{P}_n(\alpha)$ of all $n$-types on `α`, i.e., empirical distributions of
sequences `x : Fin n → α`. -/
def nTypes : Finset (PMF α) := by
  classical exact Finset.univ.image (empiricalType (n := n) (α := α))

variable (n α) in
/-- Definitional unfolding of `nTypes`. -/
lemma nTypes_def :
    nTypes n α = by classical exact Finset.univ.image (empiricalType (n := n) (α := α)) := by rfl

/-- A distribution `Q : PMF α` belongs to `nTypes n α` iff it is the empirical type of some
sequence `x : Fin n → α`. -/
@[simp, grind =] lemma mem_nTypes_iff {Q : PMF α} :
    Q ∈ nTypes n α ↔ ∃ x : Fin n → α, empiricalType x = Q := by
  classical simp [nTypes_def]

/-- The empirical type of any sequence `x : Fin n → α` belongs to `nTypes n α`. -/
theorem empiricalType_mem_nTypes (x : Fin n → α) : empiricalType x ∈ nTypes n α :=
  mem_nTypes_iff.mpr ⟨x, rfl⟩

variable (n α) in
/-- **Polynomial upper bound on the number of $n$-types**:
$|\mathcal{P}_n(\alpha)| \le (n + 1)^{|\alpha|}$. -/
theorem card_nTypes_le : (nTypes n α).card ≤ (n + 1) ^ Fintype.card α := by
  rw [nTypes_def]
  convert card_range_empiricalType_le (n := n) (α := α)

/-- Type class $T_n(Q) = \{x \in \alpha^n : Q_x = Q\}$ of all $n$-length sequences with empirical
type `Q : PMF α`. -/
def typeClass (Q : PMF α) : Finset (Fin n → α) := by
  classical exact Finset.univ.filter (fun x : Fin n → α ↦ empiricalType x = Q)

/-- Definitional unfolding of `typeClass`. -/
lemma typeClass_def (Q : PMF α) :
    typeClass (n := n) Q =
      by classical exact Finset.univ.filter (fun x : Fin n → α ↦ empiricalType x = Q) := by rfl

/-- Membership in `typeClass Q` is equivalent to `empiricalType x = Q`. -/
@[simp, grind =] lemma mem_typeClass_iff {Q : PMF α} {x : Fin n → α} :
    x ∈ typeClass (n := n) Q ↔ empiricalType x = Q := by
  classical simp [typeClass_def]

/-- The type class `typeClass Q` is nonempty iff `Q ∈ nTypes n α`. -/
theorem typeClass_nonempty_iff_mem_nTypes {Q : PMF α} :
    (typeClass (n := n) Q).Nonempty ↔ Q ∈ nTypes n α := by
  simp [Finset.Nonempty, mem_typeClass_iff, mem_nTypes_iff]

/-- Every sequence `x : Fin n → α` belongs to the type class of its own empirical type. -/
theorem self_mem_typeClass (x : Fin n → α) : x ∈ typeClass (n := n) (empiricalType x) :=
  mem_typeClass_iff.mpr rfl

/-- **Support-generalized exact i.i.d. sequence probability formula**: if
$\mathrm{supp}(Q_x) \subseteq \mathrm{supp}(P)$, then $P^n(x) = 2^{-n H(Q_x \Vert P)}$. -/
theorem toReal_pi_const_eq_rpow_pmfCrossEntropy2_of_support {P : PMF α} {x : Fin n → α}
    (hsupp : SuppLe (empiricalType x) P) :
    (PMF.pi (fun _ : Fin n ↦ P) x).toReal =
      (2 : ℝ) ^ (-(n : ℝ) * pmfCrossEntropy2 (empiricalType x) P) := by
  rw [PMF.pi_apply, ENNReal.toReal_prod,
    prod_comp_eq_prod_pow_empiricalCount (fun a ↦ (P a).toReal) x, pmfCrossEntropy2_def,
    neg_mul_neg, Finset.mul_sum, Real.rpow_sum_of_pos zero_lt_two]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  by_cases hcount : empiricalCount x a = 0
  · simp [hcount]
  · have hemp : empiricalType x a ≠ 0 :=
      (empiricalType_apply_ne_zero_iff x a).mpr (Nat.pos_of_ne_zero hcount)
    have hPa_ne : P a ≠ 0 := fun h ↦ hemp (hsupp a h)
    have hPa : 0 < (P a).toReal := ENNReal.toReal_pos hPa_ne (P.apply_ne_top a)
    rw [← mul_assoc, mul_toReal_empiricalType_apply, mul_comm (empiricalCount x a : ℝ),
      Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two one_lt_two.ne' hPa, Real.rpow_natCast]

/-- If $\mathrm{supp}(Q_x) \not\subseteq \mathrm{supp}(P)$, then the i.i.d. probability $P^n(x)$
vanishes. -/
theorem pi_const_eq_zero_of_not_suppLe {P : PMF α} {x : Fin n → α}
    (hsupp : ¬ SuppLe (empiricalType x) P) :
    PMF.pi (fun _ : Fin n ↦ P) x = 0 := by
  rw [SuppLe_def] at hsupp
  push Not at hsupp
  obtain ⟨a, hPa, hemp⟩ := hsupp
  obtain ⟨i, hi⟩ := (empiricalCount_pos_iff x a).mp ((empiricalType_apply_ne_zero_iff x a).mp hemp)
  rw [PMF.pi_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, hPa])

/-- **Exact i.i.d. sequence probability formula** for full-support `P : PMF α`:
$P^n(x) = 2^{-n H(Q_x \Vert P)}$. -/
theorem toReal_pi_const_eq_rpow_pmfCrossEntropy2 {P : PMF α} (hP : ∀ a, P a ≠ 0)
    (x : Fin n → α) :
    (PMF.pi (fun _ : Fin n ↦ P) x).toReal =
      (2 : ℝ) ^ (-(n : ℝ) * pmfCrossEntropy2 (empiricalType x) P) :=
  toReal_pi_const_eq_rpow_pmfCrossEntropy2_of_support (SuppLe_of_fullSupport hP)

/-- For `SuppLe Q P` and `x ∈ typeClass Q`, $P^n(x) = 2^{-n H(Q \Vert P)}$. -/
theorem toReal_pi_const_of_mem_typeClass {P Q : PMF α} (hQP : SuppLe Q P) {x : Fin n → α}
    (hx : x ∈ typeClass (n := n) Q) :
    (PMF.pi (fun _ : Fin n ↦ P) x).toReal = (2 : ℝ) ^ (-(n : ℝ) * pmfCrossEntropy2 Q P) := by
  have hx' : empiricalType x = Q := mem_typeClass_iff.mp hx
  rw [← hx']
  exact toReal_pi_const_eq_rpow_pmfCrossEntropy2_of_support (hx'.symm ▸ hQP)

/-- **Exact type-class probability formula** under `SuppLe Q P`:
$\sum_{x \in T_n(Q)} P^n(x) = |T_n(Q)| \, 2^{-n H(Q \Vert P)}$. -/
theorem sum_toReal_pi_typeClass {P Q : PMF α} (hQP : SuppLe Q P) :
    ∑ x ∈ typeClass (n := n) Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal =
      ((typeClass (n := n) Q).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * pmfCrossEntropy2 Q P) := by
  rw [Finset.sum_congr rfl fun x hx ↦ toReal_pi_const_of_mem_typeClass hQP hx, Finset.sum_const,
    nsmul_eq_mul]

/-- **Exponential upper bound on the cardinality of a type class**:
$|T_n(Q)| \le 2^{n H(Q)}$. -/
theorem card_typeClass_le_rpow_pmfEntropy2 (Q : PMF α) :
    ((typeClass (n := n) Q).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * pmfEntropy2 Q) := by
  have hsum_le : ((typeClass (n := n) Q).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * pmfEntropy2 Q) ≤ 1 := by
    rw [← pmfCrossEntropy2_self, ← sum_toReal_pi_typeClass (SuppLe_refl Q)]
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
      (PMF.pi (fun _ : Fin n ↦ Q)).sum_toReal_eq_one
  have hmul := mul_le_mul_of_nonneg_right hsum_le
    (Real.rpow_pos_of_pos zero_lt_two ((n : ℝ) * pmfEntropy2 Q)).le
  rwa [one_mul, mul_assoc, ← Real.rpow_add zero_lt_two, neg_mul, neg_add_cancel, Real.rpow_zero,
    mul_one] at hmul

/-- **Exponential upper bound on the probability of a type class** under `SuppLe Q P`:
$P^n(T_n(Q)) \le 2^{-n D(Q \Vert P)}$. -/
theorem sum_toReal_pi_typeClass_le_rpow_pmfKLDiv2 {P Q : PMF α} (hQP : SuppLe Q P) :
    ∑ x ∈ typeClass (n := n) Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal ≤
      (2 : ℝ) ^ (-(n : ℝ) * pmfKLDiv2 Q P) := by
  rw [sum_toReal_pi_typeClass hQP]
  refine (mul_le_mul_of_nonneg_right (card_typeClass_le_rpow_pmfEntropy2 Q)
    (Real.rpow_pos_of_pos zero_lt_two _).le).trans_eq ?_
  rw [← Real.rpow_add zero_lt_two, pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2_of_support hQP]
  ring_nf

/-! #### Elementary Csiszár–Körner polynomial lower bounds -/

omit [Fintype α] [NeZero n] in
private lemma empiricalCount_comp_perm (x : Fin n → α) (σ : Equiv.Perm (Fin n)) (a : α) :
    empiricalCount (x ∘ σ) a = empiricalCount x a := by
  rw [empiricalCount_def, empiricalCount_def]
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h) (fun j hj ↦ ?_)
  refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply j⟩
  simpa [Function.comp_apply] using (Finset.mem_filter.mp hj).2

private lemma exists_perm_comp_eq_of_empiricalType_eq {x y : Fin n → α}
    (hxy : empiricalType x = empiricalType y) :
    ∃ τ : Equiv.Perm (Fin n), x ∘ τ = y := by
  have hcnt : ∀ a : α, Fintype.card {i : Fin n // y i = a} =
      Fintype.card {i : Fin n // x i = a} := fun a ↦ by
    simp only [Fintype.card_subtype]
    simpa only [empiricalCount_def] using ((empiricalType_eq_iff x y).mp hxy a).symm
  let g : ∀ a : α, {i : Fin n // y i = a} ≃ {i : Fin n // x i = a} :=
    fun a ↦ Fintype.equivOfCardEq (hcnt a)
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv y).symm.trans ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv x))
  exact ⟨τ, funext fun i ↦ (g (y i) ⟨i, rfl⟩).2⟩

omit [NeZero n] in
private lemma card_perm_comp_eq_self (x : Fin n → α) :
    (Finset.univ.filter (fun ρ : Equiv.Perm (Fin n) ↦ x ∘ ρ = x)).card =
      ∏ a : α, (empiricalCount x a)! := by
  let e : {ρ : Equiv.Perm (Fin n) // x ∘ ρ = x} ≃
      ∀ a : α, Equiv.Perm {i : Fin n // x i = a} :=
    { toFun := fun ⟨ρ, hρ⟩ a ↦
        { toFun := fun ⟨i, hi⟩ ↦
            ⟨ρ i, by simpa [Function.comp_apply] using (congrFun hρ i).trans hi⟩
          invFun := fun ⟨i, hi⟩ ↦
            ⟨ρ.symm i, by
              have h : x (ρ (ρ.symm i)) = x (ρ.symm i) := congrFun hρ (ρ.symm i)
              rw [Equiv.apply_symm_apply] at h
              exact h.symm.trans hi⟩
          left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (ρ.symm_apply_apply i)
          right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (ρ.apply_symm_apply i) }
      invFun := fun π ↦
        ⟨(Equiv.sigmaFiberEquiv x).symm.trans
            ((Equiv.sigmaCongrRight π).trans (Equiv.sigmaFiberEquiv x)),
          funext fun i ↦ (π (x i) ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨ρ, _⟩ ↦ by ext i; rfl
      right_inv := fun π ↦ by ext a ⟨i, hi⟩; subst hi; rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl fun a _ ↦ by
    rw [Fintype.card_perm, Fintype.card_subtype, empiricalCount_def]

private lemma card_typeClass_mul_prod_factorial (x : Fin n → α) :
    (typeClass (n := n) (empiricalType x)).card * ∏ a : α, (empiricalCount x a)! = n ! := by
  classical
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      x ∘ σ ∈ typeClass (n := n) (empiricalType x) := fun σ _ ↦
    mem_typeClass_iff.mpr ((empiricalType_eq_iff (x ∘ σ) x).mpr (empiricalCount_comp_perm x σ))
  have hfib : ∀ y ∈ typeClass (n := n) (empiricalType x),
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ : Equiv.Perm (Fin n) ↦ x ∘ σ = y)).card =
        ∏ a : α, (empiricalCount x a)! := fun y hy ↦ by
    obtain ⟨τ, hτ⟩ := exists_perm_comp_eq_of_empiricalType_eq (mem_typeClass_iff.mp hy).symm
    rw [← card_perm_comp_eq_self x]
    refine Finset.card_bij (fun (σ : Equiv.Perm (Fin n)) _ ↦ τ.symm.trans σ)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩)
      (fun σ₁ _ σ₂ _ h ↦ Equiv.ext fun i ↦ by
        have h' := congrArg (fun ρ : Equiv.Perm (Fin n) ↦ ρ (τ i)) h
        simpa using h')
      (fun ρ hρ ↦ ⟨τ.trans ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩, by
        ext i; simp⟩)
    · have h1 : y (τ.symm i) = x i := by
        simpa [Function.comp_apply] using (congrFun hτ (τ.symm i)).symm
      exact (congrFun (Finset.mem_filter.mp hσ).2 (τ.symm i)).trans h1
    · calc x (ρ (τ i)) = x (τ i) := congrFun (Finset.mem_filter.mp hρ).2 (τ i)
        _ = y i := congrFun hτ i
  have hcard : n ! = ∑ y ∈ typeClass (n := n) (empiricalType x),
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ : Equiv.Perm (Fin n) ↦ x ∘ σ = y)).card := by
    rw [← Finset.card_eq_sum_card_fiberwise hmaps, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
  rw [hcard, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

private lemma factorial_mul_pow_le (k m : ℕ) : k ! * k ^ m ≤ m ! * k ^ k := by
  rcases le_total k m with hkm | hmk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have haux : ∀ d : ℕ, k ! * k ^ d ≤ (k + d)! := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        calc k ! * k ^ (d + 1) = (k ! * k ^ d) * k := by rw [pow_succ, mul_assoc]
          _ ≤ (k + d)! * (k + d + 1) := Nat.mul_le_mul ih (by omega)
          _ = (k + (d + 1))! := by rw [← Nat.add_assoc, mul_comm, Nat.factorial_succ]
    calc k ! * k ^ (k + d) = (k ! * k ^ d) * k ^ k := by rw [pow_add]; ring
      _ ≤ (k + d)! * k ^ k := Nat.mul_le_mul_right _ (haux d)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    have haux : ∀ d : ℕ, (m + d)! ≤ m ! * (m + d) ^ d := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        calc (m + (d + 1))! = (m + d + 1) * (m + d)! := by rw [← Nat.add_assoc, Nat.factorial_succ]
          _ ≤ (m + d + 1) * (m ! * (m + d) ^ d) := Nat.mul_le_mul_left _ ih
          _ ≤ (m + d + 1) * (m ! * (m + d + 1) ^ d) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))
          _ = m ! * (m + (d + 1)) ^ (d + 1) := by rw [← Nat.add_assoc, pow_succ]; ring
    calc (m + d)! * (m + d) ^ m ≤ (m ! * (m + d) ^ d) * (m + d) ^ m :=
        Nat.mul_le_mul_right _ (haux d)
      _ = m ! * (m + d) ^ (m + d) := by rw [pow_add]; ring

private lemma sum_toReal_pi_typeClass_le_self {Q Q' : PMF α} (hQ : Q ∈ nTypes n α)
    (hQ' : Q' ∈ nTypes n α) :
    ∑ x' ∈ typeClass (n := n) Q', (PMF.pi (fun _ : Fin n ↦ Q) x').toReal ≤
      ∑ x ∈ typeClass (n := n) Q, (PMF.pi (fun _ : Fin n ↦ Q) x).toReal := by
  obtain ⟨x, rfl⟩ := mem_nTypes_iff.mp hQ
  obtain ⟨x', rfl⟩ := mem_nTypes_iff.mp hQ'
  set cx := (typeClass (n := n) (empiricalType x)).card
  set cx' := (typeClass (n := n) (empiricalType x')).card
  have hprod_le :
      (∏ a : α, (empiricalCount x a)!) * (∏ a : α, (empiricalCount x a) ^ (empiricalCount x' a)) ≤
        (∏ a : α, (empiricalCount x' a)!) *
          (∏ a : α, (empiricalCount x a) ^ (empiricalCount x a)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun a _ ↦ factorial_mul_pow_le _ _
  have hnat : cx' * ∏ a : α, (empiricalCount x a) ^ (empiricalCount x' a) ≤
      cx * ∏ a : α, (empiricalCount x a) ^ (empiricalCount x a) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos n)
    calc n ! * (cx' * ∏ a : α, (empiricalCount x a) ^ (empiricalCount x' a))
        = (cx * cx') * ((∏ a : α, (empiricalCount x a)!) *
            ∏ a : α, (empiricalCount x a) ^ (empiricalCount x' a)) := by
          rw [← card_typeClass_mul_prod_factorial x]; ring
      _ ≤ (cx * cx') * ((∏ a : α, (empiricalCount x' a)!) *
            ∏ a : α, (empiricalCount x a) ^ (empiricalCount x a)) := Nat.mul_le_mul_left _ hprod_le
      _ = n ! * (cx * ∏ a : α, (empiricalCount x a) ^ (empiricalCount x a)) := by
          rw [← card_typeClass_mul_prod_factorial x']; ring
  have hpow_div : ∀ y : Fin n → α,
      (∏ a : α, (empiricalCount x a : ℝ) ^ (empiricalCount y a)) / (n : ℝ) ^ n =
        ∏ a : α, ((empiricalCount x a : ℝ) / (n : ℝ)) ^ (empiricalCount y a) := fun y ↦ by
    have hden : (n : ℝ) ^ n = ∏ a : α, (n : ℝ) ^ (empiricalCount y a) := by
      rw [Finset.prod_pow_eq_pow_sum, sum_empiricalCount]
    rw [hden, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ (div_pow _ _ _).symm
  have hreal : (cx' : ℝ) * (∏ a : α, ((empiricalCount x a : ℝ) / (n : ℝ)) ^ (empiricalCount x' a)) ≤
      (cx : ℝ) * (∏ a : α, ((empiricalCount x a : ℝ) / (n : ℝ)) ^ (empiricalCount x a)) := by
    have hnat_r : (cx' : ℝ) * ∏ a : α, (empiricalCount x a : ℝ) ^ (empiricalCount x' a) ≤
        (cx : ℝ) * ∏ a : α, (empiricalCount x a : ℝ) ^ (empiricalCount x a) := by
      exact_mod_cast hnat
    have hcast := div_le_div_of_nonneg_right (c := (n : ℝ) ^ n) hnat_r
      (pow_nonneg (Nat.cast_nonneg n) n)
    simpa only [mul_div_assoc, hpow_div] using hcast
  have hsum_eq : ∀ y : Fin n → α,
      ∑ z ∈ typeClass (n := n) (empiricalType y),
          (PMF.pi (fun _ : Fin n ↦ empiricalType x) z).toReal =
        ((typeClass (n := n) (empiricalType y)).card : ℝ) *
          ∏ a : α, ((empiricalCount x a : ℝ) / (n : ℝ)) ^ (empiricalCount y a) := fun y ↦ by
    rw [Finset.sum_congr rfl fun z hz ↦ ?_, Finset.sum_const, nsmul_eq_mul]
    have hcnt := (empiricalType_eq_iff z y).mp (mem_typeClass_iff.mp hz)
    rw [PMF.pi_apply, ENNReal.toReal_prod,
      prod_comp_eq_prod_pow_empiricalCount (fun a ↦ (empiricalType x a).toReal) z]
    exact Finset.prod_congr rfl fun a _ ↦ by rw [toReal_empiricalType_apply, hcnt a]
  rw [hsum_eq x', hsum_eq x]
  exact hreal

/-- **Csiszár–Körner polynomial lower bound on the cardinality of a type class**: for any
$Q \in \mathcal{P}_n(\alpha)$,
$|T_n(Q)| \ge (n + 1)^{-|\alpha|} \, 2^{n H(Q)}$. -/
theorem card_typeClass_ge_div_rpow_pmfEntropy2 {Q : PMF α} (hQ : Q ∈ nTypes n α) :
    (2 : ℝ) ^ ((n : ℝ) * pmfEntropy2 Q) / ((n + 1 : ℝ) ^ Fintype.card α) ≤
      ((typeClass (n := n) Q).card : ℝ) := by
  classical
  have hpart :
      ∑ Q' ∈ nTypes n α,
          ∑ x' ∈ typeClass (n := n) Q', (PMF.pi (fun _ : Fin n ↦ Q) x').toReal = 1 := by
    rw [← (PMF.pi (fun _ : Fin n ↦ Q)).sum_toReal_eq_one,
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := nTypes n α)
        (g := empiricalType) (fun x' _ ↦ empiricalType_mem_nTypes x')]
    refine Finset.sum_congr rfl fun Q' _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x'; simp [mem_typeClass_iff]
  have hcard : ((nTypes n α).card : ℝ) ≤ (n + 1 : ℝ) ^ Fintype.card α := by
    exact_mod_cast card_nTypes_le n α
  have h1_le : (1 : ℝ) ≤ ((n + 1 : ℝ) ^ Fintype.card α) *
      (((typeClass (n := n) Q).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * pmfEntropy2 Q)) := calc
    (1 : ℝ) = ∑ Q' ∈ nTypes n α,
        ∑ x' ∈ typeClass (n := n) Q', (PMF.pi (fun _ : Fin n ↦ Q) x').toReal := hpart.symm
    _ ≤ ∑ _Q' ∈ nTypes n α,
        ∑ x ∈ typeClass (n := n) Q, (PMF.pi (fun _ : Fin n ↦ Q) x).toReal :=
      Finset.sum_le_sum fun Q' hQ' ↦ sum_toReal_pi_typeClass_le_self hQ hQ'
    _ = ((nTypes n α).card : ℝ) *
        (((typeClass (n := n) Q).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * pmfEntropy2 Q)) := by
      rw [Finset.sum_const, nsmul_eq_mul, sum_toReal_pi_typeClass (SuppLe_refl Q),
        pmfCrossEntropy2_self]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos zero_lt_two _).le)
  have hmul := mul_le_mul_of_nonneg_right h1_le
    (Real.rpow_pos_of_pos zero_lt_two ((n : ℝ) * pmfEntropy2 Q)).le
  rw [one_mul, mul_assoc, mul_assoc, ← Real.rpow_add zero_lt_two, neg_mul, neg_add_cancel,
    Real.rpow_zero, mul_one] at hmul
  exact (div_le_iff₀ (pow_pos (by positivity) _)).mpr (by linarith)

/-- **Csiszár–Körner polynomial lower bound on the probability of a type class**: for any
$Q \in \mathcal{P}_n(\alpha)$ with `SuppLe Q P`,
$P^n(T_n(Q)) \ge (n + 1)^{-|\alpha|} \, 2^{-n D(Q \Vert P)}$. -/
theorem sum_toReal_pi_typeClass_ge_div_rpow_pmfKLDiv2 {P Q : PMF α} (hQ : Q ∈ nTypes n α)
    (hQP : SuppLe Q P) :
    (2 : ℝ) ^ (-(n : ℝ) * pmfKLDiv2 Q P) / ((n + 1 : ℝ) ^ Fintype.card α) ≤
      ∑ x ∈ typeClass (n := n) Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal := by
  rw [sum_toReal_pi_typeClass hQP]
  have hmul := mul_le_mul_of_nonneg_right (card_typeClass_ge_div_rpow_pmfEntropy2 hQ)
    (Real.rpow_pos_of_pos zero_lt_two (-(n : ℝ) * pmfCrossEntropy2 Q P)).le
  refine le_trans ?_ hmul
  rw [div_mul_eq_mul_div, ← Real.rpow_add zero_lt_two,
    pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2_of_support hQP]
  have hexp : (n : ℝ) * pmfEntropy2 Q + -(n : ℝ) * (pmfEntropy2 Q + pmfKLDiv2 Q P) =
      -(n : ℝ) * pmfKLDiv2 Q P := by ring
  rw [hexp]

end UnconditionalTypes

/-! ### 2. Conditional Types, Conditional Type Classes, Exact Probabilities, and Bounds -/

section ConditionalTypes

variable {n : ℕ} [NeZero n] {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Conditional type class $T_n(V)(y) = \{x \in \alpha^n : Q_{xy} = Q_y V\}$ of sequences
`x : Fin n → α` having joint empirical type `jointOfCondPMF (empiricalType y) V` with `y`. -/
def condTypeClass (V : β → PMF α) (y : Fin n → β) : Finset (Fin n → α) := by
  classical
  exact Finset.univ.filter
    (fun x : Fin n → α ↦ empiricalJointType x y = jointOfCondPMF (empiricalType y) V)

/-- Definitional unfolding of `condTypeClass`. -/
lemma condTypeClass_def (V : β → PMF α) (y : Fin n → β) :
    condTypeClass V y = by
      classical
      exact Finset.univ.filter
        (fun x : Fin n → α ↦ empiricalJointType x y = jointOfCondPMF (empiricalType y) V) := by rfl

/-- Membership in `condTypeClass V y` is equivalent to
`empiricalJointType x y = jointOfCondPMF (empiricalType y) V`. -/
@[simp, grind =] lemma mem_condTypeClass_iff {V : β → PMF α} {y : Fin n → β} {x : Fin n → α} :
    x ∈ condTypeClass V y ↔ empiricalJointType x y = jointOfCondPMF (empiricalType y) V := by
  classical simp [condTypeClass_def]

/-- Exact conditionally independent probability for `x ∈ condTypeClass V y` under
`CondSuppLe V W (empiricalType y)`. -/
theorem toReal_pi_cond_of_mem_condTypeClass {V W : β → PMF α} {x : Fin n → α} {y : Fin n → β}
    (hx : x ∈ condTypeClass V y) (hsupp : CondSuppLe V W (empiricalType y)) :
    (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal =
      (2 : ℝ) ^ (-(n : ℝ) * condCrossEntropy2 V W (empiricalType y)) := by
  have hprod := prod_comp_eq_prod_pow_empiricalCount
    (fun p : α × β ↦ (W p.2 p.1).toReal) (fun i ↦ (x i, y i))
  have hsum_eq : -(n : ℝ) * condCrossEntropy2 V W (empiricalType y) =
      ∑ p : α × β,
        (n : ℝ) * (empiricalJointType x y p).toReal * Real.logb 2 (W p.2 p.1).toReal := by
    rw [mem_condTypeClass_iff.mp hx, Fintype.sum_prod_type_right, condCrossEntropy2_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pmfCrossEntropy2_def, mul_neg, neg_mul_neg, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [toReal_jointOfCondPMF_apply]; ring
  rw [PMF.pi_apply, ENNReal.toReal_prod, hprod, hsum_eq, Real.rpow_sum_of_pos zero_lt_two]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  by_cases hcount : empiricalCount (fun i ↦ (x i, y i)) p = 0
  · simp [hcount]
  · have hemp : empiricalJointType x y p ≠ 0 := by
      rw [empiricalJointType_def]
      exact (empiricalType_apply_ne_zero_iff (fun i ↦ (x i, y i)) p).mpr (Nat.pos_of_ne_zero hcount)
    rw [mem_condTypeClass_iff.mp hx, jointOfCondPMF_apply] at hemp
    have hyb : empiricalType y p.2 ≠ 0 := left_ne_zero_of_mul hemp
    have hVp : V p.2 p.1 ≠ 0 := right_ne_zero_of_mul hemp
    have hWp_ne : W p.2 p.1 ≠ 0 := fun h ↦ hVp (hsupp p.2 hyb p.1 h)
    have hWp : 0 < (W p.2 p.1).toReal := ENNReal.toReal_pos hWp_ne ((W p.2).apply_ne_top p.1)
    rw [empiricalJointType_def, mul_toReal_empiricalType_apply,
      mul_comm (empiricalCount (fun i ↦ (x i, y i)) p : ℝ), Real.rpow_mul zero_le_two,
      Real.rpow_logb zero_lt_two one_lt_two.ne' hWp, Real.rpow_natCast]

/-- **Exact conditional type-class probability formula** under `CondSuppLe V W (empiricalType y)`:
$\sum_{x \in T_n(V)(y)} \prod_{i=1}^n W(x_i \mid y_i) =
|T_n(V)(y)| \, 2^{-n H(V \Vert W \mid Q_y)}$. -/
theorem sum_toReal_pi_condTypeClass {V W : β → PMF α} {y : Fin n → β}
    (hsupp : CondSuppLe V W (empiricalType y)) :
    ∑ x ∈ condTypeClass V y, (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal =
      ((condTypeClass V y).card : ℝ) *
        (2 : ℝ) ^ (-(n : ℝ) * condCrossEntropy2 V W (empiricalType y)) := by
  rw [Finset.sum_congr rfl fun x hx ↦ toReal_pi_cond_of_mem_condTypeClass hx hsupp,
    Finset.sum_const, nsmul_eq_mul]

section FiberDecomposition

omit [NeZero n] [Fintype α] [Fintype β] [DecidableEq α] in
private def fiberEquiv (y : Fin n → β) (b : β) :
    Fin (empiricalCount y b) ≃ {i : Fin n // y i = b} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_subtype, empiricalCount_def])

omit [NeZero n] [Fintype α] [Fintype β] [DecidableEq α] in
private lemma fiberDecomp_right_inv_aux (y : Fin n → β)
    (f : ∀ b : {b : β // 0 < empiricalCount y b}, Fin (empiricalCount y b.1) → α)
    (b₁ b₂ : {b : β // 0 < empiricalCount y b}) (j₁ : Fin (empiricalCount y b₁.1))
    (j₂ : Fin (empiricalCount y b₂.1)) (hb : b₁ = b₂)
    (hj : (fiberEquiv y b₁.1 j₁).1 = (fiberEquiv y b₂.1 j₂).1) : f b₁ j₁ = f b₂ j₂ := by
  subst hb
  have : j₁ = j₂ := (fiberEquiv y b₁.1).injective (Subtype.ext hj)
  subst this; rfl

omit [NeZero n] [Fintype α] [Fintype β] [DecidableEq α] in
private def fiberDecomp (y : Fin n → β) :
    (Fin n → α) ≃ (∀ b : {b : β // 0 < empiricalCount y b}, Fin (empiricalCount y b.1) → α) :=
  { toFun := fun x b j ↦ x (fiberEquiv y b.1 j).1
    invFun := fun f i ↦
      f ⟨y i, (empiricalCount_pos_iff y (y i)).mpr ⟨i, rfl⟩⟩ ((fiberEquiv y (y i)).symm ⟨i, rfl⟩)
    left_inv := fun x ↦ funext fun i ↦ by simp
    right_inv := fun f ↦ funext fun ⟨b, hb⟩ ↦ funext fun j ↦
      fiberDecomp_right_inv_aux y f _ ⟨b, hb⟩ _ j (Subtype.ext (fiberEquiv y b j).2) (by simp) }

omit [Fintype α] [Fintype β] [NeZero n] in
private lemma empiricalCount_fiberDecomp (y : Fin n → β) (x : Fin n → α)
    (b : {b : β // 0 < empiricalCount y b}) (a : α) :
    empiricalCount (fiberDecomp y x b) a = empiricalCount (fun i ↦ (x i, y i)) (a, b.1) := by
  change (Finset.univ.filter (fun j : Fin (empiricalCount y b.1) ↦
      fiberDecomp y x b j = a)).card =
    (Finset.univ.filter (fun i : Fin n ↦ (x i, y i) = (a, b.1))).card
  refine Finset.card_bij (fun j _ ↦ (fiberEquiv y b.1 j).1)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Prod.ext (Finset.mem_filter.mp hj).2 (fiberEquiv y b.1 j).2⟩)
    (fun j₁ _ j₂ _ h ↦ (fiberEquiv y b.1).injective (Subtype.ext h))
    (fun i hi ↦ ?_)
  have hip : (x i, y i) = (a, b.1) := (Finset.mem_filter.mp hi).2
  have hxa : x i = a := congrArg Prod.fst hip
  have hyb : y i = b.1 := congrArg Prod.snd hip
  refine ⟨(fiberEquiv y b.1).symm ⟨i, hyb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · change x (fiberEquiv y b.1 ((fiberEquiv y b.1).symm ⟨i, hyb⟩)).1 = a
    simp [hxa]
  · simp

private lemma empiricalType_fiberDecomp_apply (y : Fin n → β) (x : Fin n → α)
    (b : {b : β // 0 < empiricalCount y b}) [NeZero (empiricalCount y b.1)] (a : α) :
    empiricalType (fiberDecomp y x b) a =
      empiricalJointType x y (a, b.1) / empiricalType y b.1 := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  rw [empiricalType_apply, empiricalCount_fiberDecomp, empiricalJointType_apply,
    empiricalType_apply, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hnt)) (Or.inl (ENNReal.inv_ne_top.mpr hn0)),
    inv_inv, mul_mul_mul_comm, ENNReal.mul_inv_cancel hn0 hnt, one_mul]

private lemma mem_condTypeClass_iff_fiberDecomp (V : β → PMF α) (y : Fin n → β) (x : Fin n → α) :
    x ∈ condTypeClass V y ↔
      ∀ b : {b : β // 0 < empiricalCount y b},
        have : NeZero (empiricalCount y b.1) := ⟨b.2.ne'⟩
        fiberDecomp y x b ∈ typeClass (n := empiricalCount y b.1) (V b.1) := by
  rw [mem_condTypeClass_iff]
  constructor
  · intro h b
    have : NeZero (empiricalCount y b.1) := ⟨b.2.ne'⟩
    rw [mem_typeClass_iff]
    ext a
    rw [empiricalType_fiberDecomp_apply, h, jointOfCondPMF_apply]
    have hyb : empiricalType y b.1 ≠ 0 := (empiricalType_apply_ne_zero_iff y b.1).mpr b.2
    rw [mul_comm, ENNReal.mul_div_cancel_right hyb ((empiricalType y).apply_ne_top b.1)]
  · intro h
    ext ⟨a, b⟩
    rw [jointOfCondPMF_apply]
    by_cases hb : empiricalCount y b = 0
    · have hyb : empiricalType y b = 0 := (empiricalType_apply_eq_zero_iff y b).mpr hb
      have hcnt0 : empiricalCount (fun i ↦ (x i, y i)) (a, b) = 0 := by
        by_contra hne
        obtain ⟨i, hi⟩ := (empiricalCount_pos_iff (fun i ↦ (x i, y i)) (a, b)).mp
          (Nat.pos_of_ne_zero hne)
        have hpos : 0 < empiricalCount y b :=
          (empiricalCount_pos_iff y b).mpr ⟨i, congrArg Prod.snd hi⟩
        omega
      simp [hyb, empiricalJointType_apply, hcnt0]
    · have hbpos : 0 < empiricalCount y b := Nat.pos_of_ne_zero hb
      have : NeZero (empiricalCount y b) := ⟨hbpos.ne'⟩
      have htype : empiricalType (fiberDecomp y x ⟨b, hbpos⟩) = V b :=
        mem_typeClass_iff.mp (h ⟨b, hbpos⟩)
      have happ := congrFun (congrArg DFunLike.coe htype) a
      rw [empiricalType_fiberDecomp_apply y x ⟨b, hbpos⟩ a] at happ
      have hyb : empiricalType y b ≠ 0 := (empiricalType_apply_ne_zero_iff y b).mpr hbpos
      rw [← happ, ENNReal.mul_div_cancel hyb ((empiricalType y).apply_ne_top b)]

private lemma card_condTypeClass_eq_prod (V : β → PMF α) (y : Fin n → β) :
    (condTypeClass V y).card =
      ∏ b : {b : β // 0 < empiricalCount y b},
        (have : NeZero (empiricalCount y b.1) := ⟨b.2.ne'⟩
         (typeClass (n := empiricalCount y b.1) (V b.1)).card) := by
  classical
  let T : ∀ b : {b : β // 0 < empiricalCount y b}, Finset (Fin (empiricalCount y b.1) → α) :=
    fun b ↦
      have : NeZero (empiricalCount y b.1) := ⟨b.2.ne'⟩
      typeClass (n := empiricalCount y b.1) (V b.1)
  have hcard : (condTypeClass V y).card = (Fintype.piFinset T).card := by
    refine Finset.card_bij (fun x _ ↦ fiberDecomp y x)
      (fun x hx ↦ Fintype.mem_piFinset.mpr fun b ↦
        (mem_condTypeClass_iff_fiberDecomp V y x).mp hx b)
      (fun x₁ _ x₂ _ h ↦ (fiberDecomp y).injective h)
      (fun f hf ↦ ⟨(fiberDecomp y).symm f, ?_, (fiberDecomp y).apply_symm_apply f⟩)
    rw [mem_condTypeClass_iff_fiberDecomp]
    intro b
    simpa only [Equiv.apply_symm_apply] using Fintype.mem_piFinset.mp hf b
  rw [hcard, Fintype.card_piFinset]

end FiberDecomposition

section WithNonempty

variable [Nonempty α]

/-- Conditional empirical type $Q_{x \mid y} : \beta \to \mathrm{PMF}\,\alpha$ extracted from the
joint empirical type `empiricalJointType x y`. -/
def condEmpiricalType (x : Fin n → α) (y : Fin n → β) : β → PMF α :=
  condXGivenYPMF (empiricalJointType x y)

/-- Definitional unfolding of `condEmpiricalType`. -/
lemma condEmpiricalType_def (x : Fin n → α) (y : Fin n → β) :
    condEmpiricalType x y = condXGivenYPMF (empiricalJointType x y) := by rfl

/-- Reassembling `empiricalType y` and `condEmpiricalType x y` via `jointOfCondPMF` recovers
`empiricalJointType x y`. -/
@[simp, grind =] theorem jointOfCondPMF_empiricalType_condEmpiricalType (x : Fin n → α)
    (y : Fin n → β) :
    jointOfCondPMF (empiricalType y) (condEmpiricalType x y) = empiricalJointType x y := by
  rw [← map_snd_empiricalJointType x y, condEmpiricalType_def, jointOfCondPMF_snd_condXGivenYPMF]

/-- Every sequence `x : Fin n → α` belongs to the conditional type class of `condEmpiricalType x y`
given `y`. -/
theorem self_mem_condTypeClass (x : Fin n → α) (y : Fin n → β) :
    x ∈ condTypeClass (condEmpiricalType x y) y :=
  mem_condTypeClass_iff.mpr (jointOfCondPMF_empiricalType_condEmpiricalType x y).symm

/-- Finite set of all conditional empirical types `condEmpiricalType x y` given `y : Fin n → β`. -/
def nCondTypes (y : Fin n → β) : Finset (β → PMF α) := by
  classical exact Finset.univ.image (fun x : Fin n → α ↦ condEmpiricalType x y)

/-- Definitional unfolding of `nCondTypes`. -/
lemma nCondTypes_def (y : Fin n → β) :
    nCondTypes (α := α) y =
      by classical exact Finset.univ.image (fun x : Fin n → α ↦ condEmpiricalType x y) := by rfl

/-- Membership in `nCondTypes y` is equivalent to being `condEmpiricalType x y` for some
`x : Fin n → α`. -/
@[simp, grind =] lemma mem_nCondTypes_iff {y : Fin n → β} {V : β → PMF α} :
    V ∈ nCondTypes y ↔ ∃ x : Fin n → α, condEmpiricalType x y = V := by
  classical simp [nCondTypes_def]

/-- For every `x : Fin n → α`, `condEmpiricalType x y ∈ nCondTypes y`. -/
theorem condEmpiricalType_mem_nCondTypes (x : Fin n → α) (y : Fin n → β) :
    condEmpiricalType x y ∈ nCondTypes y :=
  mem_nCondTypes_iff.mpr ⟨x, rfl⟩

/-- Two sequences `x, x' : Fin n → α` have the same joint empirical type with `y` iff they have
the same conditional empirical type given `y`. -/
theorem empiricalJointType_eq_iff_condEmpiricalType_eq {x x' : Fin n → α} {y : Fin n → β} :
    empiricalJointType x y = empiricalJointType x' y ↔
      condEmpiricalType x y = condEmpiricalType x' y := by
  refine ⟨fun h ↦ by simp only [condEmpiricalType_def, h], fun h ↦ ?_⟩
  rw [← jointOfCondPMF_empiricalType_condEmpiricalType x y,
    ← jointOfCondPMF_empiricalType_condEmpiricalType x' y, h]

/-- For `V ∈ nCondTypes y`, `x ∈ condTypeClass V y` iff `condEmpiricalType x y = V`. -/
theorem mem_condTypeClass_iff_condEmpiricalType_eq {y : Fin n → β} {V : β → PMF α}
    (hV : V ∈ nCondTypes y) {x : Fin n → α} :
    x ∈ condTypeClass V y ↔ condEmpiricalType x y = V := by
  obtain ⟨x₀, rfl⟩ := mem_nCondTypes_iff.mp hV
  rw [mem_condTypeClass_iff, jointOfCondPMF_empiricalType_condEmpiricalType,
    empiricalJointType_eq_iff_condEmpiricalType_eq]

/-- **Polynomial upper bound on the number of conditional $n$-types**:
$|\mathcal{V}_n(\alpha \mid y)| \le (n + 1)^{|\alpha| |\beta|}$. -/
theorem card_nCondTypes_le (y : Fin n → β) :
    (nCondTypes (α := α) y).card ≤ (n + 1) ^ (Fintype.card α * Fintype.card β) := by
  have hmaps : ∀ V ∈ nCondTypes (α := α) y,
      jointOfCondPMF (empiricalType y) V ∈ nTypes n (α × β) := fun V hV ↦ by
    obtain ⟨x, rfl⟩ := mem_nCondTypes_iff.mp hV
    rw [jointOfCondPMF_empiricalType_condEmpiricalType, empiricalJointType_def]
    exact empiricalType_mem_nTypes _
  have hinj : Set.InjOn (fun V : β → PMF α ↦ jointOfCondPMF (empiricalType y) V)
      (nCondTypes (α := α) y) := fun V₁ hV₁ V₂ hV₂ heq ↦ by
    obtain ⟨x₁, rfl⟩ := mem_nCondTypes_iff.mp hV₁
    obtain ⟨x₂, rfl⟩ := mem_nCondTypes_iff.mp hV₂
    dsimp only at heq
    rw [jointOfCondPMF_empiricalType_condEmpiricalType,
      jointOfCondPMF_empiricalType_condEmpiricalType] at heq
    exact empiricalJointType_eq_iff_condEmpiricalType_eq.mp heq
  calc
    (nCondTypes (α := α) y).card ≤ (nTypes n (α × β)).card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    _ ≤ (n + 1) ^ Fintype.card (α × β) := card_nTypes_le n (α × β)
    _ = (n + 1) ^ (Fintype.card α * Fintype.card β) := by rw [Fintype.card_prod]

/-- **Support-generalized exact conditionally independent sequence probability formula**: if
`CondSuppLe (condEmpiricalType x y) W (empiricalType y)`, then
$\Pr\{X = x \mid Y = y\} = 2^{-n H(Q_{x \mid y} \Vert W \mid Q_y)}$. -/
theorem toReal_pi_cond_eq_rpow_condCrossEntropy2_of_support {W : β → PMF α}
    {x : Fin n → α} {y : Fin n → β}
    (hsupp : CondSuppLe (condEmpiricalType x y) W (empiricalType y)) :
    (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal =
      (2 : ℝ) ^ (-(n : ℝ) * condCrossEntropy2 (condEmpiricalType x y) W (empiricalType y)) :=
  toReal_pi_cond_of_mem_condTypeClass (self_mem_condTypeClass x y) hsupp

/-- If `¬ CondSuppLe (condEmpiricalType x y) W (empiricalType y)`, then the conditionally
independent sequence probability $\prod_{i=1}^n W(x_i \mid y_i)$ vanishes. -/
theorem pi_cond_eq_zero_of_not_condSuppLe {W : β → PMF α} {x : Fin n → α} {y : Fin n → β}
    (hsupp : ¬ CondSuppLe (condEmpiricalType x y) W (empiricalType y)) :
    PMF.pi (fun i : Fin n ↦ W (y i)) x = 0 := by
  rw [CondSuppLe_def] at hsupp
  push Not at hsupp
  obtain ⟨b, hyb, hnot⟩ := hsupp
  rw [SuppLe_def] at hnot
  push Not at hnot
  obtain ⟨a, hWba, hVba⟩ := hnot
  have hjoint_ne : empiricalJointType x y (a, b) ≠ 0 := by
    rw [← jointOfCondPMF_empiricalType_condEmpiricalType x y, jointOfCondPMF_apply]
    exact mul_ne_zero hyb hVba
  have hpos : 0 < empiricalCount (fun i ↦ (x i, y i)) (a, b) := by
    rw [empiricalJointType_def] at hjoint_ne
    exact (empiricalType_apply_ne_zero_iff (fun i ↦ (x i, y i)) (a, b)).mp hjoint_ne
  obtain ⟨i, hi⟩ := (empiricalCount_pos_iff (fun i ↦ (x i, y i)) (a, b)).mp hpos
  have hxa : x i = a := congrArg Prod.fst hi
  have hyb' : y i = b := congrArg Prod.snd hi
  rw [PMF.pi_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hxa, hyb', hWba])

/-- **Exponential upper bound on the cardinality of a conditional type class**:
$|T_n(V)(y)| \le 2^{n H_{Q_y V}(X \mid Y)}$. -/
theorem card_condTypeClass_le_rpow_condEntropy2 (V : β → PMF α) (y : Fin n → β) :
    ((condTypeClass V y).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * condEntropy2 (jointOfCondPMF (empiricalType y) V)) := by
  have hsum_le : ((condTypeClass V y).card : ℝ) *
      (2 : ℝ) ^ (-(n : ℝ) * condEntropy2 (jointOfCondPMF (empiricalType y) V)) ≤ 1 := by
    rw [← condCrossEntropy2_self,
      ← sum_toReal_pi_condTypeClass (CondSuppLe_refl V (empiricalType y))]
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
      (PMF.pi (fun i : Fin n ↦ V (y i))).sum_toReal_eq_one
  have hmul := mul_le_mul_of_nonneg_right hsum_le
    (Real.rpow_pos_of_pos zero_lt_two
      ((n : ℝ) * condEntropy2 (jointOfCondPMF (empiricalType y) V))).le
  rwa [one_mul, mul_assoc, ← Real.rpow_add zero_lt_two, neg_mul, neg_add_cancel, Real.rpow_zero,
    mul_one] at hmul

/-- **Exponential upper bound on the probability of a conditional type class** under
`CondSuppLe V W (empiricalType y)`:
$\sum_{x \in T_n(V)(y)} \prod_{i=1}^n W(x_i \mid y_i) \le 2^{-n D(V \Vert W \mid Q_y)}$. -/
theorem sum_toReal_pi_condTypeClass_le_rpow_condKLDiv2 {V W : β → PMF α} {y : Fin n → β}
    (hsupp : CondSuppLe V W (empiricalType y)) :
    ∑ x ∈ condTypeClass V y, (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal ≤
      (2 : ℝ) ^ (-(n : ℝ) * condKLDiv2 V W (empiricalType y)) := by
  rw [sum_toReal_pi_condTypeClass hsupp]
  refine (mul_le_mul_of_nonneg_right (card_condTypeClass_le_rpow_condEntropy2 V y)
    (Real.rpow_pos_of_pos zero_lt_two _).le).trans_eq ?_
  rw [← Real.rpow_add zero_lt_two,
    condCrossEntropy2_eq_condEntropy2_add_condKLDiv2_of_support hsupp]
  ring_nf

/-- **Csiszár–Körner polynomial lower bound on the cardinality of a conditional type class**: for
`V ∈ nCondTypes y`,
$|T_n(V)(y)| \ge (n + 1)^{-|\alpha| |\beta|} \, 2^{n H_{Q_y V}(X \mid Y)}$. -/
theorem card_condTypeClass_ge_div_rpow_condEntropy2 {V : β → PMF α} {y : Fin n → β}
    (hV : V ∈ nCondTypes y) :
    (2 : ℝ) ^ ((n : ℝ) * condEntropy2 (jointOfCondPMF (empiricalType y) V)) /
        ((n + 1 : ℝ) ^ (Fintype.card α * Fintype.card β)) ≤
      ((condTypeClass V y).card : ℝ) := by
  obtain ⟨x₀, rfl⟩ := mem_nCondTypes_iff.mp hV
  have hmem := (mem_condTypeClass_iff_fiberDecomp (condEmpiricalType x₀ y) y x₀).mp
    (self_mem_condTypeClass x₀ y)
  have hprod_ge :
      ∏ b : {b : β // 0 < empiricalCount y b},
          ((2 : ℝ) ^ ((empiricalCount y b.1 : ℝ) * pmfEntropy2 (condEmpiricalType x₀ y b.1)) /
            ((empiricalCount y b.1 + 1 : ℝ) ^ Fintype.card α)) ≤
        ((condTypeClass (condEmpiricalType x₀ y) y).card : ℝ) := by
    rw [card_condTypeClass_eq_prod, Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun b _ ↦ div_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le
      (pow_nonneg (by positivity) _)) fun b _ ↦ ?_
    have : NeZero (empiricalCount y b.1) := ⟨b.2.ne'⟩
    exact card_typeClass_ge_div_rpow_pmfEntropy2
      (typeClass_nonempty_iff_mem_nTypes.mp ⟨fiberDecomp y x₀ b, hmem b⟩)
  have hnum :
      ∏ b : {b : β // 0 < empiricalCount y b},
          (2 : ℝ) ^ ((empiricalCount y b.1 : ℝ) * pmfEntropy2 (condEmpiricalType x₀ y b.1)) =
        (2 : ℝ) ^ ((n : ℝ) *
          condEntropy2 (jointOfCondPMF (empiricalType y) (condEmpiricalType x₀ y))) := by
    rw [← Real.rpow_sum_of_pos zero_lt_two, condEntropy2_jointOfCondPMF, Finset.mul_sum]
    congr 1
    rw [← Finset.sum_subtype (Finset.univ.filter (fun b : β ↦ 0 < empiricalCount y b))
      (fun _ ↦ by simp) (fun b ↦ (empiricalCount y b : ℝ) * pmfEntropy2 (condEmpiricalType x₀ y b)),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : 0 < empiricalCount y b
    · simp only [hb, ↓reduceIte, ← mul_assoc, mul_toReal_empiricalType_apply]
    · simp [Nat.eq_zero_of_not_pos hb]
  have hden : ∏ b : {b : β // 0 < empiricalCount y b},
        ((empiricalCount y b.1 + 1 : ℝ) ^ Fintype.card α) ≤
      (n + 1 : ℝ) ^ (Fintype.card α * Fintype.card β) := calc
    _ ≤ ∏ _b : {b : β // 0 < empiricalCount y b}, ((n + 1 : ℝ) ^ Fintype.card α) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (by positivity) _) fun b _ ↦
        pow_le_pow_left₀ (by positivity) (by
          have : (empiricalCount y b.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast empiricalCount_le y b.1
          linarith) _
    _ = ((n + 1 : ℝ) ^ Fintype.card α) ^ Fintype.card {b : β // 0 < empiricalCount y b} := by
      simp [Finset.prod_const]
    _ ≤ ((n + 1 : ℝ) ^ Fintype.card α) ^ Fintype.card β :=
      pow_le_pow_right₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        (Fintype.card_subtype_le _)
    _ = (n + 1 : ℝ) ^ (Fintype.card α * Fintype.card β) := by rw [← pow_mul]
  rw [Finset.prod_div_distrib, hnum] at hprod_ge
  exact le_trans (div_le_div_of_nonneg_left (Real.rpow_pos_of_pos zero_lt_two _).le
    (Finset.prod_pos fun _ _ ↦ pow_pos (by positivity) _) hden) hprod_ge

/-- **Csiszár–Körner polynomial lower bound on the probability of a conditional type class**: for
`V ∈ nCondTypes y` and `CondSuppLe V W (empiricalType y)`,
$\sum_{x \in T_n(V)(y)} \prod_{i=1}^n W(x_i \mid y_i) \ge
(n + 1)^{-|\alpha| |\beta|} \, 2^{-n D(V \Vert W \mid Q_y)}$. -/
theorem sum_toReal_pi_condTypeClass_ge_div_rpow_condKLDiv2 {V W : β → PMF α} {y : Fin n → β}
    (hV : V ∈ nCondTypes y) (hsupp : CondSuppLe V W (empiricalType y)) :
    (2 : ℝ) ^ (-(n : ℝ) * condKLDiv2 V W (empiricalType y)) /
        ((n + 1 : ℝ) ^ (Fintype.card α * Fintype.card β)) ≤
      ∑ x ∈ condTypeClass V y, (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal := by
  rw [sum_toReal_pi_condTypeClass hsupp]
  have hmul := mul_le_mul_of_nonneg_right (card_condTypeClass_ge_div_rpow_condEntropy2 hV)
    (Real.rpow_pos_of_pos zero_lt_two (-(n : ℝ) * condCrossEntropy2 V W (empiricalType y))).le
  refine le_trans ?_ hmul
  rw [div_mul_eq_mul_div, ← Real.rpow_add zero_lt_two,
    condCrossEntropy2_eq_condEntropy2_add_condKLDiv2_of_support hsupp]
  have hexp : (n : ℝ) * condEntropy2 (jointOfCondPMF (empiricalType y) V) +
      -(n : ℝ) * (condEntropy2 (jointOfCondPMF (empiricalType y) V) +
        condKLDiv2 V W (empiricalType y)) = -(n : ℝ) * condKLDiv2 V W (empiricalType y) := by ring
  rw [hexp]

end WithNonempty

end ConditionalTypes

/-! ### 3. Support-Preserving Type Approximations and Uniform Convergence -/

section TypeApproximation

private lemma exists_seq_of_sum_eq {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → ℕ) (hc : ∑ a : α, c a = n) :
    ∃ x : Fin n → α, ∀ a : α, empiricalCount x a = c a := by
  have hcard : Fintype.card (Fin n) = Fintype.card (Σ a : α, Fin (c a)) := by
    simp [Fintype.card_sigma, hc]
  let e : Fin n ≃ Σ a : α, Fin (c a) := Fintype.equivOfCardEq hcard
  refine ⟨fun i ↦ (e i).1, fun a ↦ ?_⟩
  rw [empiricalCount_def]
  symm
  have hfin : c a = (Finset.univ : Finset (Fin (c a))).card := by simp
  rw [hfin]
  refine Finset.card_bij (fun k _ ↦ e.symm ⟨a, k⟩)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun k₁ _ k₂ _ h ↦ by
      have h' := e.symm.injective h
      exact eq_of_heq (Sigma.mk.inj h').2)
    (fun i hi ↦ ?_)
  have hfst : (e i).1 = a := (Finset.mem_filter.mp hi).2
  cases hei : e i with
  | mk a' k =>
    simp only [hei] at hfst
    subst hfst
    exact ⟨k, Finset.mem_univ _, by rw [← hei, e.symm_apply_apply]⟩

/-- **Support-preserving $n$-type approximation**: for any blocklength `n ≥ 1` and distribution
`R : PMF α`, there exists an $n$-type `Q ∈ nTypes n α` with $\mathrm{supp}(Q) \subseteq
\mathrm{supp}(R)$ and $\max_{a \in \alpha} |Q(a) - R(a)| \le |\alpha| / n$. -/
theorem exists_nType_approx {n : ℕ} [NeZero n] {α : Type*} [Fintype α] [DecidableEq α]
    (R : PMF α) :
    ∃ Q ∈ nTypes n α, SuppLe Q R ∧
      ∀ a : α, |(Q a).toReal - (R a).toReal| ≤ (Fintype.card α : ℝ) / (n : ℝ) := by
  obtain ⟨a₀, ha₀⟩ := R.support_nonempty
  have ha₀_ne : R a₀ ≠ 0 := (R.mem_support_iff a₀).mp ha₀
  have hcard_pos : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
    have : Nonempty α := ⟨a₀⟩; exact_mod_cast Fintype.card_pos (α := α)
  let c : α → ℕ := fun a ↦ ⌊(n : ℝ) * (R a).toReal⌋₊
  have hc_le : ∀ a : α, (c a : ℝ) ≤ (n : ℝ) * (R a).toReal := fun a ↦
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg)
  have hc_lt : ∀ a : α, (n : ℝ) * (R a).toReal < (c a : ℝ) + 1 := fun a ↦ Nat.lt_floor_add_one _
  have hsum_R : ∑ a : α, (n : ℝ) * (R a).toReal = (n : ℝ) := by
    rw [← Finset.mul_sum, R.sum_toReal_eq_one, mul_one]
  have hsum_le : ∑ a : α, c a ≤ n := by
    have : ((∑ a : α, c a : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Nat.cast_sum, ← hsum_R]; exact Finset.sum_le_sum fun a _ ↦ hc_le a
    exact_mod_cast this
  let d : ℕ := n - ∑ a : α, c a
  have hd_le_real : (d : ℝ) ≤ (Fintype.card α : ℝ) := by
    have hsum_gt : (n : ℝ) ≤ ∑ a : α, ((c a : ℝ) + 1) :=
      hsum_R ▸ Finset.sum_le_sum fun a _ ↦ (hc_lt a).le
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.cast_sum] at hsum_gt
    linarith [Nat.cast_sub (R := ℝ) hsum_le]
  let c' : α → ℕ := fun a ↦ if a = a₀ then c a + d else c a
  have hc'_sum : ∑ a : α, c' a = n := by
    have hrew : ∑ a : α, c' a = (∑ a : α, c a) + ∑ a : α, (if a = a₀ then d else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [c']; split_ifs <;> simp
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrew; omega
  obtain ⟨x, hx⟩ := exists_seq_of_sum_eq c' hc'_sum
  refine ⟨empiricalType x, empiricalType_mem_nTypes x, ?_, fun a ↦ ?_⟩
  · intro a hRa
    have hne : a ≠ a₀ := fun h ↦ ha₀_ne (h ▸ hRa)
    rw [empiricalType_apply_eq_zero_iff, hx a]
    simp [c', c, hne, hRa]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hdiff : |(c' a : ℝ) - (n : ℝ) * (R a).toReal| ≤ (Fintype.card α : ℝ) := by
      have h1 := hc_le a; have h2 := hc_lt a; have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      by_cases ha : a = a₀
      · subst ha; simp only [c', ↓reduceIte, Nat.cast_add]; rw [abs_le]; constructor <;> linarith
      · simp only [c', ha, ↓reduceIte]; rw [abs_le]; constructor <;> linarith
    have heq : (empiricalType x a).toReal - (R a).toReal =
        ((c' a : ℝ) - (n : ℝ) * (R a).toReal) / (n : ℝ) := by
      rw [toReal_empiricalType_apply, hx a, sub_div, mul_div_cancel_left₀ _ hn_pos.ne']
    rw [heq, abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right hdiff hn_pos.le

/-- **Support-preserving conditional $n$-type approximation**: for any observation `y : Fin n → β`
and conditional kernel `R : β → PMF α`, there exists `V ∈ nCondTypes y` with
`CondSuppLe V R (empiricalType y)` and
$|V(a \mid b) - R(a \mid b)| \le |\alpha| / N(b \mid y)$ on every observed fiber $N(b \mid y) > 0$.
-/
theorem exists_condType_approx {n : ℕ} [NeZero n] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] (y : Fin n → β) (R : β → PMF α) :
    ∃ V ∈ nCondTypes y, CondSuppLe V R (empiricalType y) ∧
      ∀ b : β, 0 < empiricalCount y b → ∀ a : α,
        |(V b a).toReal - (R b a).toReal| ≤ (Fintype.card α : ℝ) / (empiricalCount y b : ℝ) := by
  have hfib : ∀ b : {b : β // 0 < empiricalCount y b},
      have : NeZero (empiricalCount y b.1) := ⟨b.2.ne'⟩
      ∃ x_b : Fin (empiricalCount y b.1) → α,
        SuppLe (empiricalType x_b) (R b.1) ∧
          ∀ a : α, |(empiricalType x_b a).toReal - (R b.1 a).toReal| ≤
            (Fintype.card α : ℝ) / (empiricalCount y b.1 : ℝ) := fun b ↦ by
    have : NeZero (empiricalCount y b.1) := ⟨b.2.ne'⟩
    obtain ⟨Q, hQ, hsupp, hbound⟩ := exists_nType_approx (n := empiricalCount y b.1) (R b.1)
    obtain ⟨x_b, rfl⟩ := mem_nTypes_iff.mp hQ
    exact ⟨x_b, hsupp, hbound⟩
  let f : ∀ b : {b : β // 0 < empiricalCount y b}, Fin (empiricalCount y b.1) → α :=
    fun b ↦ (hfib b).choose
  let x : Fin n → α := (fiberDecomp y).symm f
  have hcond_eq : ∀ b : {b : β // 0 < empiricalCount y b},
      have : NeZero (empiricalCount y b.1) := ⟨b.2.ne'⟩
      condEmpiricalType x y b.1 = empiricalType (f b) := fun b ↦ by
    have : NeZero (empiricalCount y b.1) := ⟨b.2.ne'⟩
    have hyb : (empiricalJointType x y).map Prod.snd b.1 ≠ 0 := by
      rw [map_snd_empiricalJointType]
      exact (empiricalType_apply_ne_zero_iff y b.1).mpr b.2
    ext a
    rw [condEmpiricalType_def, condXGivenYPMF_apply_of_ne_zero hyb, map_snd_empiricalJointType,
      ← empiricalType_fiberDecomp_apply y x b a]
    simp [x]
  refine ⟨condEmpiricalType x y, condEmpiricalType_mem_nCondTypes x y, ?_, ?_⟩
  · intro b hyb
    have hb : 0 < empiricalCount y b := (empiricalType_apply_ne_zero_iff y b).mp hyb
    have : NeZero (empiricalCount y b) := ⟨hb.ne'⟩
    rw [hcond_eq ⟨b, hb⟩]
    exact (hfib ⟨b, hb⟩).choose_spec.1
  · intro b hb a
    have : NeZero (empiricalCount y b) := ⟨hb.ne'⟩
    rw [hcond_eq ⟨b, hb⟩]
    exact (hfib ⟨b, hb⟩).choose_spec.2 a

/-! #### Uniform convergence of information measures along type approximations -/

/-- Continuity of base-2 Shannon entropy under pointwise convergence of probability masses. -/
theorem tendsto_pmfEntropy2_of_tendsto_toReal {α : Type*} [Fintype α]
    {Q : ℕ → PMF α} {R : PMF α}
    (hQ : ∀ a : α, Tendsto (fun n ↦ (Q n a).toReal) atTop (nhds (R a).toReal)) :
    Tendsto (fun n ↦ pmfEntropy2 (Q n)) atTop (nhds (pmfEntropy2 R)) := by
  simp_rw [pmfEntropy2_eq_pmfShannonEntropyReal_div_log_two, pmfShannonEntropyReal_def]
  exact (tendsto_finsetSum Finset.univ fun a _ ↦
    (Real.continuous_negMulLog.tendsto (R a).toReal).comp (hQ a)).div_const (Real.log 2)

/-- Continuity of base-2 cross-entropy `pmfCrossEntropy2 (Q n) P` in its first argument under
pointwise convergence of probability masses. -/
theorem tendsto_pmfCrossEntropy2_of_tendsto_toReal {α : Type*} [Fintype α]
    {Q : ℕ → PMF α} {R P : PMF α}
    (hQ : ∀ a : α, Tendsto (fun n ↦ (Q n a).toReal) atTop (nhds (R a).toReal)) :
    Tendsto (fun n ↦ pmfCrossEntropy2 (Q n) P) atTop (nhds (pmfCrossEntropy2 R P)) := by
  simp_rw [pmfCrossEntropy2_def]
  exact (tendsto_finsetSum Finset.univ fun a _ ↦ (hQ a).mul_const _).neg

/-- Continuity of base-2 KL divergence `pmfKLDiv2 (Q n) P` in its first argument under support
containment and pointwise convergence of probability masses. -/
theorem tendsto_pmfKLDiv2_of_tendsto_toReal {α : Type*} [Fintype α]
    {Q : ℕ → PMF α} {R P : PMF α}
    (hQP : ∀ n, SuppLe (Q n) P) (hRP : SuppLe R P)
    (hQ : ∀ a : α, Tendsto (fun n ↦ (Q n a).toReal) atTop (nhds (R a).toReal)) :
    Tendsto (fun n ↦ pmfKLDiv2 (Q n) P) atTop (nhds (pmfKLDiv2 R P)) := by
  have hQeq : ∀ n, pmfKLDiv2 (Q n) P = pmfCrossEntropy2 (Q n) P - pmfEntropy2 (Q n) := fun n ↦ by
    linarith [pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2_of_support (hQP n)]
  have hReq : pmfKLDiv2 R P = pmfCrossEntropy2 R P - pmfEntropy2 R := by
    linarith [pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2_of_support hRP]
  simp_rw [hQeq, hReq]
  exact (tendsto_pmfCrossEntropy2_of_tendsto_toReal hQ).sub
    (tendsto_pmfEntropy2_of_tendsto_toReal hQ)

/-- **Uniform $O(1/n)$ bound on conditional cross-entropy approximation error**: if `V` approximates
`R` within $|\alpha| / N(b \mid y)$ on every observed fiber $N(b \mid y) > 0$, then
$|H(V \Vert W \mid Q_y) - H(R \Vert W \mid Q_y)| \le C(\alpha, \beta, W) / n$, uniformly over all
observations `y : Fin n → β`. -/
theorem abs_condCrossEntropy2_sub_le {n : ℕ} [NeZero n] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (y : Fin n → β) (V R W : β → PMF α)
    (happrox : ∀ b : β, 0 < empiricalCount y b → ∀ a : α,
      |(V b a).toReal - (R b a).toReal| ≤ (Fintype.card α : ℝ) / (empiricalCount y b : ℝ)) :
    |condCrossEntropy2 V W (empiricalType y) - condCrossEntropy2 R W (empiricalType y)| ≤
      ((Fintype.card α : ℝ) * ∑ b : β, ∑ a : α, |Real.logb 2 (1 / (W b a).toReal)|) / (n : ℝ) := by
  rw [condCrossEntropy2_sub_condCrossEntropy2, Finset.mul_sum, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  by_cases hb : empiricalCount y b = 0
  · simp only [toReal_empiricalType_apply, hb, Nat.cast_zero, zero_div, zero_mul, abs_zero]
    exact div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (Nat.cast_nonneg n)
  · have hb_pos : 0 < empiricalCount y b := Nat.pos_of_ne_zero hb
    have hb_real : (0 : ℝ) < (empiricalCount y b : ℝ) := Nat.cast_pos.mpr hb_pos
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    calc
      (empiricalType y b).toReal *
          |∑ a : α, ((V b a).toReal - (R b a).toReal) * Real.logb 2 (1 / (W b a).toReal)|
        ≤ (empiricalType y b).toReal *
            ∑ a : α, |((V b a).toReal - (R b a).toReal) * Real.logb 2 (1 / (W b a).toReal)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ENNReal.toReal_nonneg
      _ ≤ (empiricalType y b).toReal *
            ∑ a : α, ((Fintype.card α : ℝ) / (empiricalCount y b : ℝ)) *
              |Real.logb 2 (1 / (W b a).toReal)| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) ENNReal.toReal_nonneg
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (happrox b hb_pos a) (abs_nonneg _)
      _ = ((Fintype.card α : ℝ) * ∑ a : α, |Real.logb 2 (1 / (W b a).toReal)|) / (n : ℝ) := by
          rw [← Finset.mul_sum, toReal_empiricalType_apply]
          field_simp [hb_real.ne']

/-- **Uniform convergence of conditional entropy along conditional type approximations** (handling
vanishing marginal coordinates $Q(b) = 0$ with $N(b \mid y^{(n)}) > 0$ seamlessly). -/
theorem tendsto_condEntropy2_approx {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Nonempty α] (R : β → PMF α) (Q : PMF β)
    (yseq : ∀ n : ℕ, Fin (n + 1) → β) (Vseq : ℕ → β → PMF α)
    (hy : ∀ b : β,
      Tendsto (fun n : ℕ ↦ (empiricalType (yseq n) b).toReal) atTop (nhds (Q b).toReal))
    (happrox : ∀ (n : ℕ) (b : β), 0 < empiricalCount (yseq n) b → ∀ a : α,
      |(Vseq n b a).toReal - (R b a).toReal| ≤
        (Fintype.card α : ℝ) / (empiricalCount (yseq n) b : ℝ)) :
    Tendsto
      (fun n : ℕ ↦ condEntropy2 (jointOfCondPMF (empiricalType (yseq n)) (Vseq n)))
      atTop (nhds (condEntropy2 (jointOfCondPMF Q R))) := by
  simp_rw [condEntropy2_jointOfCondPMF]
  refine tendsto_finsetSum Finset.univ fun b _ ↦ ?_
  by_cases hQb : Q b = 0
  · have hQtr : (Q b).toReal = 0 := by simp [hQb]
    rw [hQtr, zero_mul]
    have hupper : Tendsto
        (fun n : ℕ ↦ (empiricalType (yseq n) b).toReal * Real.logb 2 (Fintype.card α))
        atTop (nhds 0) := by simpa [hQtr] using (hy b).mul_const (Real.logb 2 (Fintype.card α))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ mul_nonneg ENNReal.toReal_nonneg (pmfEntropy2_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_left (pmfEntropy2_le_logb_card _) ENNReal.toReal_nonneg)
  · have hcnt_top : Tendsto (fun n : ℕ ↦ (empiricalCount (yseq n) b : ℝ)) atTop atTop :=
      (Tendsto.atTop_mul_pos (ENNReal.toReal_pos hQb (Q.apply_ne_top b))
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) (hy b)).congr
        fun n ↦ mul_toReal_empiricalType_apply (yseq n) b
    have hrad := tendsto_const_nhds (x := (Fintype.card α : ℝ)).div_atTop hcnt_top
    have hV : ∀ a : α, Tendsto (fun n : ℕ ↦ (Vseq n b a).toReal) atTop (nhds (R b a).toReal) :=
      fun a ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
        filter_upwards [hcnt_top.eventually_gt_atTop 0,
          (Metric.tendsto_nhds.mp hrad) ε hε] with n hpos hlt
        rw [Real.dist_eq] at hlt ⊢
        rw [sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le)] at hlt
        exact (happrox n b (by exact_mod_cast hpos) a).trans_lt hlt
    exact (hy b).mul (tendsto_pmfEntropy2_of_tendsto_toReal hV)

/-- **Uniform convergence of conditional cross-entropy along conditional type approximations**. -/
theorem tendsto_condCrossEntropy2_approx {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (W R : β → PMF α) (Q : PMF β)
    (yseq : ∀ n : ℕ, Fin (n + 1) → β) (Vseq : ℕ → β → PMF α)
    (hy : ∀ b : β,
      Tendsto (fun n : ℕ ↦ (empiricalType (yseq n) b).toReal) atTop (nhds (Q b).toReal))
    (happrox : ∀ (n : ℕ) (b : β), 0 < empiricalCount (yseq n) b → ∀ a : α,
      |(Vseq n b a).toReal - (R b a).toReal| ≤
        (Fintype.card α : ℝ) / (empiricalCount (yseq n) b : ℝ)) :
    Tendsto
      (fun n : ℕ ↦ condCrossEntropy2 (Vseq n) W (empiricalType (yseq n)))
      atTop (nhds (condCrossEntropy2 R W Q)) := by
  have hbase : Tendsto (fun n : ℕ ↦ condCrossEntropy2 R W (empiricalType (yseq n)))
      atTop (nhds (condCrossEntropy2 R W Q)) := by
    simp_rw [condCrossEntropy2_def]
    exact tendsto_finsetSum Finset.univ fun b _ ↦ (hy b).mul_const _
  let C : ℝ := (Fintype.card α : ℝ) * ∑ b : β, ∑ a : α, |Real.logb 2 (1 / (W b a).toReal)|
  have hC := tendsto_const_nhds (x := C).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hdiff : Tendsto (fun n : ℕ ↦ condCrossEntropy2 (Vseq n) W (empiricalType (yseq n)) -
      condCrossEntropy2 R W (empiricalType (yseq n))) atTop (nhds 0) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [(Metric.tendsto_nhds.mp hC) ε hε] with n hlt
      rw [Real.dist_eq, sub_zero] at hlt ⊢
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        (Nat.cast_nonneg _))] at hlt
      exact (abs_condCrossEntropy2_sub_le (yseq n) (Vseq n) R W (happrox n)).trans_lt hlt
  simpa only [zero_add] using (hdiff.add hbase).congr fun n ↦ sub_add_cancel _ _

/-- **Uniform convergence of conditional KL divergence along conditional type approximations**
under conditional support containment. -/
theorem tendsto_condKLDiv2_approx {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Nonempty α] (W R : β → PMF α) (Q : PMF β)
    (yseq : ∀ n : ℕ, Fin (n + 1) → β) (Vseq : ℕ → β → PMF α)
    (hVsupp : ∀ n : ℕ, CondSuppLe (Vseq n) W (empiricalType (yseq n)))
    (hRsupp : CondSuppLe R W Q)
    (hy : ∀ b : β,
      Tendsto (fun n : ℕ ↦ (empiricalType (yseq n) b).toReal) atTop (nhds (Q b).toReal))
    (happrox : ∀ (n : ℕ) (b : β), 0 < empiricalCount (yseq n) b → ∀ a : α,
      |(Vseq n b a).toReal - (R b a).toReal| ≤
        (Fintype.card α : ℝ) / (empiricalCount (yseq n) b : ℝ)) :
    Tendsto
      (fun n : ℕ ↦ condKLDiv2 (Vseq n) W (empiricalType (yseq n)))
      atTop (nhds (condKLDiv2 R W Q)) := by
  have hVeq : ∀ n : ℕ,
      condKLDiv2 (Vseq n) W (empiricalType (yseq n)) =
        condCrossEntropy2 (Vseq n) W (empiricalType (yseq n)) -
          condEntropy2 (jointOfCondPMF (empiricalType (yseq n)) (Vseq n)) := fun n ↦ by
    linarith [condCrossEntropy2_eq_condEntropy2_add_condKLDiv2_of_support (hVsupp n)]
  have hReq : condKLDiv2 R W Q =
      condCrossEntropy2 R W Q - condEntropy2 (jointOfCondPMF Q R) := by
    linarith [condCrossEntropy2_eq_condEntropy2_add_condKLDiv2_of_support hRsupp]
  simp_rw [hVeq, hReq]
  exact (tendsto_condCrossEntropy2_approx W R Q yseq Vseq hy happrox).sub
    (tendsto_condEntropy2_approx R Q yseq Vseq hy happrox)

end TypeApproximation

end Papers.arxiv_2608_17949

end
