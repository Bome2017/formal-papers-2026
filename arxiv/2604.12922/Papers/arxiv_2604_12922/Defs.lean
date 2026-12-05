module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, Leo G Rebholz, "Convergence
   analysis and proof of acceleration for NGMRES applied to the Picard iteration for
   Navier-Stokes equations", arXiv:2604.12922, https://arxiv.org/abs/2604.12922. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.Basic
public import PaperLib.Analysis.PDE.SteadyNavierStokes.AbstractOseen

import Mathlib.Algebra.BigOperators.Fin

/-!
# Core Definitions for NGMRES Applied to Navier–Stokes Picard Iteration

This module formalizes the nonlinear residual operator $g : V \to V'$, dual-norm calculus on
$V'$, the unconstrained NGMRES formulation (Algorithm 2.1), the constrained NGMRES formulation for
the steady Navier–Stokes equations (Algorithm 3.1), their exact equivalence, and the optimization
gains $\theta_{k+1}$ and $\gamma_{k+1}$ from Section 2 and Section 3 of He and Rebholz
(`arXiv:2604.12922`).

## Main declarations

- **Dual-norm calculus**: `dualFormNorm_eq_sSup_div`, `dualFormNorm_add_le`,
  `dualFormNorm_sub_le`, `dualFormNorm_sum_le`, `dualFormNorm_bounded_add`,
  `dualFormNorm_bounded_smul`, `dualFormNorm_bounded_sum`.
- **Navier–Stokes nonlinear residual**: `nsNonlinearResidual`, `nsNonlinearResidual_apply`,
  `nsNonlinearResidual_bounded`, `nsNonlinearResidual_eq_zero_iff_isWeakSteadyNSSolution`.
- **Algorithm 2.1 (unconstrained NGMRES)**: `ngmresUnconstrainedComb`,
  `ngmresUnconstrainedResidual`, `IsNGMRESUnconstrainedMinimizer`.
- **Algorithm 3.1 (constrained NGMRES for NSE)**: `IsDualAffineMinimizer`,
  `ngmresResidualTuple`, `ngmresGainTheta`, `ngmresGainGamma`, `IsNGMRESStep`,
  `IsNGMRESStepZero`, `ngmresWeightsOfUnconstrained`, `ngmresUnconstrainedOfWeights`,
  `isNGMRESUnconstrainedMinimizer_iff_isDualAffineMinimizer`.
- **Gain properties & witnesses**: `ngmresGainTheta_nonneg`, `ngmresGainGamma_nonneg`,
  `IsDualAffineMinimizer.ngmresGainTheta_le_one`, `IsDualAffineMinimizer.ngmresGainGamma_le_one`,
  `IsDualAffineMinimizer.dualFormNorm_affineComb_eq_theta_mul`,
  `IsDualAffineMinimizer.dualFormNorm_affineComb_eq_gamma_mul`, plus positive and negative
  non-vacuity witnesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_12922

open TauCeti.PDE

section DualNormCalculus

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A linear functional $\ell : V \to_{\mathbb{R}} \mathbb{R}$ is $A$-bounded if there exists
$C \in \mathbb{R}$ with $|\ell(v)| \le C \|v\|_A$ for all $v \in V$. -/
def IsDualFormBounded (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ℓ : V →ₗ[ℝ] ℝ) : Prop :=
  ∃ C : ℝ, ∀ v : V, |ℓ v| ≤ C * formNorm A v

/-- Characterization of `IsDualFormBounded`. -/
@[simp]
lemma isDualFormBounded_iff {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ℓ : V →ₗ[ℝ] ℝ} :
    IsDualFormBounded A ℓ ↔ ∃ C : ℝ, ∀ v : V, |ℓ v| ≤ C * formNorm A v :=
  Iff.rfl

/-- The zero functional is $A$-bounded. -/
lemma isDualFormBounded_zero (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    IsDualFormBounded A (0 : V →ₗ[ℝ] ℝ) :=
  ⟨0, fun _ ↦ by simp⟩

/-- Scalar multiples of $A$-bounded functionals are $A$-bounded. -/
lemma IsDualFormBounded.smul {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ℓ : V →ₗ[ℝ] ℝ}
    (hℓ : IsDualFormBounded A ℓ) (c : ℝ) :
    IsDualFormBounded A (c • ℓ) := by
  obtain ⟨C, hC⟩ := hℓ
  refine ⟨|c| * max C 0, fun v ↦ ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((hC v).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (formNorm_nonneg A v)))
    (abs_nonneg c)

/-- Negation preserves $A$-boundedness. -/
lemma IsDualFormBounded.neg {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ℓ : V →ₗ[ℝ] ℝ}
    (hℓ : IsDualFormBounded A ℓ) :
    IsDualFormBounded A (-ℓ) := by
  obtain ⟨C, hC⟩ := hℓ
  exact ⟨C, fun v ↦ by simpa using hC v⟩

/-- Sums of $A$-bounded functionals are $A$-bounded. -/
lemma IsDualFormBounded.add {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ℓ₁ ℓ₂ : V →ₗ[ℝ] ℝ}
    (h₁ : IsDualFormBounded A ℓ₁) (h₂ : IsDualFormBounded A ℓ₂) :
    IsDualFormBounded A (ℓ₁ + ℓ₂) := by
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  refine ⟨C₁ + C₂, fun v ↦ ?_⟩
  calc
    |(ℓ₁ + ℓ₂) v| = |ℓ₁ v + ℓ₂ v| := rfl
    _ ≤ |ℓ₁ v| + |ℓ₂ v| := abs_add_le _ _
    _ ≤ C₁ * formNorm A v + C₂ * formNorm A v := add_le_add (hC₁ v) (hC₂ v)
    _ = (C₁ + C₂) * formNorm A v := by ring

/-- Differences of $A$-bounded functionals are $A$-bounded. -/
lemma IsDualFormBounded.sub {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ℓ₁ ℓ₂ : V →ₗ[ℝ] ℝ}
    (h₁ : IsDualFormBounded A ℓ₁) (h₂ : IsDualFormBounded A ℓ₂) :
    IsDualFormBounded A (ℓ₁ - ℓ₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Finite sums of $A$-bounded functionals are $A$-bounded. -/
lemma isDualFormBounded_sum {ι : Type*} (s : Finset ι) {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {f : ι → V →ₗ[ℝ] ℝ} (hf : ∀ i ∈ s, IsDualFormBounded A (f i)) :
    IsDualFormBounded A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDualFormBounded_zero A
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Triangle inequality for `dualFormNorm` on $A$-bounded functionals:
$\|\ell_1 + \ell_2\|_{V'} \le \|\ell_1\|_{V'} + \|\ell_2\|_{V'}$. -/
theorem dualFormNorm_add_le {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {ℓ₁ ℓ₂ : V →ₗ[ℝ] ℝ} (h₁ : IsDualFormBounded A ℓ₁) (h₂ : IsDualFormBounded A ℓ₂) :
    dualFormNorm A (ℓ₁ + ℓ₂) ≤ dualFormNorm A ℓ₁ + dualFormNorm A ℓ₂ := by
  refine dualFormNorm_le_of_forall_le
    (add_nonneg (dualFormNorm_nonneg A ℓ₁) (dualFormNorm_nonneg A ℓ₂)) fun v ↦ ?_
  calc
    |(ℓ₁ + ℓ₂) v| = |ℓ₁ v + ℓ₂ v| := rfl
    _ ≤ |ℓ₁ v| + |ℓ₂ v| := abs_add_le _ _
    _ ≤ dualFormNorm A ℓ₁ * formNorm A v + dualFormNorm A ℓ₂ * formNorm A v :=
      add_le_add (abs_apply_le_dualFormNorm_mul hA h₁ v) (abs_apply_le_dualFormNorm_mul hA h₂ v)
    _ = (dualFormNorm A ℓ₁ + dualFormNorm A ℓ₂) * formNorm A v := by ring

/-- Difference triangle inequality for `dualFormNorm` on $A$-bounded functionals. -/
theorem dualFormNorm_sub_le {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {ℓ₁ ℓ₂ : V →ₗ[ℝ] ℝ} (h₁ : IsDualFormBounded A ℓ₁) (h₂ : IsDualFormBounded A ℓ₂) :
    dualFormNorm A (ℓ₁ - ℓ₂) ≤ dualFormNorm A ℓ₁ + dualFormNorm A ℓ₂ := by
  rw [sub_eq_add_neg, ← dualFormNorm_neg A ℓ₂]
  exact dualFormNorm_add_le hA h₁ h₂.neg

/-- Finite-sum triangle inequality for `dualFormNorm` on $A$-bounded functionals. -/
theorem dualFormNorm_sum_le {ι : Type*} (s : Finset ι) {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {f : ι → V →ₗ[ℝ] ℝ}
    (hf : ∀ i ∈ s, IsDualFormBounded A (f i)) :
    dualFormNorm A (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dualFormNorm A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ht : ∀ i ∈ t, IsDualFormBounded A (f i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    calc
      dualFormNorm A (f a + ∑ i ∈ t, f i)
        ≤ dualFormNorm A (f a) + dualFormNorm A (∑ i ∈ t, f i) :=
          dualFormNorm_add_le hA (hf a (Finset.mem_insert_self a t)) (isDualFormBounded_sum t ht)
      _ ≤ dualFormNorm A (f a) + ∑ i ∈ t, dualFormNorm A (f i) :=
          add_le_add le_rfl (ih ht)

/-- Dual-norm supremum characterization: for a nontrivial space $V$, inner-product form $A$, and
$A$-bounded functional $\ell$,
$\|\ell\|_{V'} = \sup \{ \ell(\chi) / \|\chi\|_A : 0 \ne \chi \in V \}$. -/
theorem dualFormNorm_eq_sSup_div [Nontrivial V] {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {ℓ : V →ₗ[ℝ] ℝ} (hℓ : IsDualFormBounded A ℓ) :
    dualFormNorm A ℓ = sSup {r : ℝ | ∃ χ : V, χ ≠ 0 ∧ r = ℓ χ / formNorm A χ} := by
  set S := {r : ℝ | ∃ χ : V, χ ≠ 0 ∧ r = ℓ χ / formNorm A χ}
  have hS_ne : S.Nonempty := by
    obtain ⟨χ, hχ⟩ := exists_ne (0 : V)
    exact ⟨ℓ χ / formNorm A χ, χ, hχ, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨dualFormNorm A ℓ, ?_⟩
    rintro r ⟨χ, hχ, rfl⟩
    have hpos : 0 < formNorm A χ := (formNorm_pos_iff hA).mpr hχ
    rw [div_le_iff₀ hpos]
    exact (le_abs_self (ℓ χ)).trans (abs_apply_le_dualFormNorm_mul hA hℓ χ)
  refine le_antisymm ?_ (csSup_le hS_ne fun r ⟨χ, hχ, hr⟩ ↦ ?_)
  · have hS_nn : 0 ≤ sSup S := by
      obtain ⟨χ, hχ⟩ := exists_ne (0 : V)
      have hpos : 0 < formNorm A χ := (formNorm_pos_iff hA).mpr hχ
      by_cases hsign : 0 ≤ ℓ χ
      · exact (div_nonneg hsign hpos.le).trans (le_csSup hS_bdd ⟨χ, hχ, rfl⟩)
      · have hneg : 0 ≤ ℓ (-χ) := by rw [map_neg]; linarith
        have hmem : ℓ (-χ) / formNorm A (-χ) ∈ S := ⟨-χ, neg_ne_zero.mpr hχ, rfl⟩
        rw [formNorm_neg] at hmem
        exact (div_nonneg hneg hpos.le).trans (le_csSup hS_bdd hmem)
    refine dualFormNorm_le_of_forall_le hS_nn fun v ↦ ?_
    by_cases hv : v = 0
    · subst hv; simp
    · have hpos : 0 < formNorm A v := (formNorm_pos_iff hA).mpr hv
      rw [← div_le_iff₀ hpos]
      rcases le_total 0 (ℓ v) with hnn | hnp
      · rw [abs_of_nonneg hnn]
        exact le_csSup hS_bdd ⟨v, hv, rfl⟩
      · rw [abs_of_nonpos hnp]
        have hmem : ℓ (-v) / formNorm A (-v) ∈ S := ⟨-v, neg_ne_zero.mpr hv, rfl⟩
        rw [map_neg, formNorm_neg] at hmem
        exact le_csSup hS_bdd hmem
  · subst hr
    have hpos : 0 < formNorm A χ := (formNorm_pos_iff hA).mpr hχ
    rw [div_le_iff₀ hpos]
    exact (le_abs_self (ℓ χ)).trans (abs_apply_le_dualFormNorm_mul hA hℓ χ)

end DualNormCalculus

section ResidualDefs

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The steady Navier–Stokes nonlinear residual operator $g : V \to V^*$:
for $v, \chi \in V$, $(g(v), \chi) = \nu A(v, \chi) + b(v, v, \chi) - f(\chi)$. -/
def nsNonlinearResidual (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ν : ℝ) (f : V →ₗ[ℝ] ℝ) (v : V) : V →ₗ[ℝ] ℝ :=
  ν • A v + b v v - f

/-- Explicit formula unfolding `nsNonlinearResidual`. -/
lemma nsNonlinearResidual_def (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ν : ℝ) (f : V →ₗ[ℝ] ℝ) (v : V) :
    nsNonlinearResidual A b ν f v = ν • A v + b v v - f := by
  rfl

/-- Evaluation of the nonlinear residual $g(v)$ on a test function $\chi \in V$:
$(g(v), \chi) = \nu A(v, \chi) + b(v, v, \chi) - f(\chi)$. -/
@[simp]
lemma nsNonlinearResidual_apply (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ν : ℝ) (f : V →ₗ[ℝ] ℝ) (v χ : V) :
    nsNonlinearResidual A b ν f v χ = ν * A v χ + b v v χ - f χ := by
  simp [nsNonlinearResidual_def]

/-- Vanishing of the nonlinear residual $g(u) = 0$ is equivalent to $u$ being a weak steady
Navier–Stokes solution. -/
theorem nsNonlinearResidual_eq_zero_iff_isWeakSteadyNSSolution
    {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν : ℝ} {f : V →ₗ[ℝ] ℝ} {u : V} :
    nsNonlinearResidual A b ν f u = 0 ↔ IsWeakSteadyNSSolution A b ν f u := by
  rw [LinearMap.ext_iff, isWeakSteadyNSSolution_iff]
  refine forall_congr' fun v ↦ ?_
  simp [sub_eq_zero]

/-- The convective functional $v \mapsto b(x, y, v)$ is $A$-bounded under the trilinear bound
$|b(x, y, z)| \le M \|x\|_A \|y\|_A \|z\|_A$. -/
lemma isDualFormBounded_convective {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {M : ℝ} (hb : ∀ x y z : V, |b x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (x y : V) :
    IsDualFormBounded A (b x y) :=
  ⟨M * formNorm A x * formNorm A y, fun z ↦ hb x y z⟩

/-- Dual-norm convective estimate: $\|b(x, y, \cdot)\|_{V'} \le M \|x\|_A \|y\|_A$. -/
theorem dualFormNorm_convective_le {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x y z : V, |b x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (x y : V) :
    dualFormNorm A (b x y) ≤ M * formNorm A x * formNorm A y :=
  dualFormNorm_le_of_forall_le
    (mul_nonneg (mul_nonneg hM (formNorm_nonneg A x)) (formNorm_nonneg A y))
    (fun z ↦ hb x y z)

/-- The Navier–Stokes nonlinear residual $g(v)$ is $A$-bounded for every $v \in V$ whenever $A$ is
an inner-product form, $b$ satisfies the trilinear bound, and $f$ is $A$-bounded. -/
lemma isDualFormBounded_nsNonlinearResidual {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ν M : ℝ}
    (hb : ∀ x y z : V, |b x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : V →ₗ[ℝ] ℝ} (hf : IsDualFormBounded A f) (v : V) :
    IsDualFormBounded A (nsNonlinearResidual A b ν f v) := by
  rw [nsNonlinearResidual_def]
  have hAv : IsDualFormBounded A (A v) := ⟨formNorm A v, fun z ↦ abs_apply_le_formNorm_mul hA v z⟩
  exact ((hAv.smul ν).add (isDualFormBounded_convective hb v v)).sub hf

/-- Picard fixed-point residual $w_{k+1} = \tilde{u}_{k+1} - u_k$. -/
def picardResidual (uPrev uTilde : V) : V :=
  uTilde - uPrev

omit [Module ℝ V] in
/-- Explicit formula unfolding `picardResidual`. -/
lemma picardResidual_def (uPrev uTilde : V) :
    picardResidual uPrev uTilde = uTilde - uPrev := by
  rfl

/-- Successive iterate difference $e_k = u_k - u_{k-1}$. -/
def iterateDiff (uPrev uCurr : V) : V :=
  uCurr - uPrev

omit [Module ℝ V] in
/-- Explicit formula unfolding `iterateDiff`. -/
lemma iterateDiff_def (uPrev uCurr : V) :
    iterateDiff uPrev uCurr = uCurr - uPrev := by
  rfl

end ResidualDefs

section NGMRESAlgorithms

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Unconstrained NGMRES iterate update:
$u_{k+1} = \tilde{u}_{k+1} + \sum_{i=0}^{m} \beta_i (\tilde{u}_{k+1} - u_{k-i})$, where
`uHist : Fin (m + 1) → V` lists $(u_k, u_{k-1}, \dots, u_{k-m})$. -/
def ngmresUnconstrainedComb {m : ℕ} (uTilde : V) (uHist : Fin (m + 1) → V)
    (β : Fin (m + 1) → ℝ) : V :=
  uTilde + ∑ i : Fin (m + 1), β i • (uTilde - uHist i)

/-- Explicit formula unfolding `ngmresUnconstrainedComb`. -/
lemma ngmresUnconstrainedComb_def {m : ℕ} (uTilde : V) (uHist : Fin (m + 1) → V)
    (β : Fin (m + 1) → ℝ) :
    ngmresUnconstrainedComb uTilde uHist β =
      uTilde + ∑ i : Fin (m + 1), β i • (uTilde - uHist i) := by
  rfl

/-- Unconstrained NGMRES residual combination:
$g(\tilde{u}_{k+1}) + \sum_{i=0}^{m} \beta_i (g(\tilde{u}_{k+1}) - g(u_{k-i}))$. -/
def ngmresUnconstrainedResidual {m : ℕ} (gTilde : V →ₗ[ℝ] ℝ)
    (gHist : Fin (m + 1) → (V →ₗ[ℝ] ℝ)) (β : Fin (m + 1) → ℝ) : V →ₗ[ℝ] ℝ :=
  gTilde + ∑ i : Fin (m + 1), β i • (gTilde - gHist i)

/-- Explicit formula unfolding `ngmresUnconstrainedResidual`. -/
lemma ngmresUnconstrainedResidual_def {m : ℕ} (gTilde : V →ₗ[ℝ] ℝ)
    (gHist : Fin (m + 1) → (V →ₗ[ℝ] ℝ)) (β : Fin (m + 1) → ℝ) :
    ngmresUnconstrainedResidual gTilde gHist β =
      gTilde + ∑ i : Fin (m + 1), β i • (gTilde - gHist i) := by
  rfl

/-- Unconstrained NGMRES least-squares minimality predicate in the $V'$ dual norm. -/
def IsNGMRESUnconstrainedMinimizer (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {m : ℕ}
    (gTilde : V →ₗ[ℝ] ℝ) (gHist : Fin (m + 1) → (V →ₗ[ℝ] ℝ)) (β : Fin (m + 1) → ℝ) : Prop :=
  ∀ β' : Fin (m + 1) → ℝ,
    dualFormNorm A (ngmresUnconstrainedResidual gTilde gHist β) ^ 2 ≤
      dualFormNorm A (ngmresUnconstrainedResidual gTilde gHist β') ^ 2

/-- Characterization of `IsNGMRESUnconstrainedMinimizer`. -/
@[simp]
lemma isNGMRESUnconstrainedMinimizer_iff {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {m : ℕ}
    {gTilde : V →ₗ[ℝ] ℝ} {gHist : Fin (m + 1) → (V →ₗ[ℝ] ℝ)} {β : Fin (m + 1) → ℝ} :
    IsNGMRESUnconstrainedMinimizer A gTilde gHist β ↔
      ∀ β' : Fin (m + 1) → ℝ,
        dualFormNorm A (ngmresUnconstrainedResidual gTilde gHist β) ^ 2 ≤
          dualFormNorm A (ngmresUnconstrainedResidual gTilde gHist β') ^ 2 :=
  Iff.rfl

/-- Constrained affine minimization predicate in the $V'$ dual norm:
$\alpha \in \mathbb{R}^{n+1}$ satisfies $\sum_{j=0}^{n} \alpha_j = 1$ and minimizes
$\|\sum_{j=0}^{n} \alpha_j r_j\|_{V'}$ over all unit-sum weight vectors $\alpha'$. -/
def IsDualAffineMinimizer (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {n : ℕ}
    (r : Fin (n + 1) → (V →ₗ[ℝ] ℝ)) (α : Fin (n + 1) → ℝ) : Prop :=
  IsAffineWeight α ∧
    ∀ α' : Fin (n + 1) → ℝ, IsAffineWeight α' →
      dualFormNorm A (affineComb r α) ≤ dualFormNorm A (affineComb r α')

/-- Characterization of `IsDualAffineMinimizer`. -/
@[simp]
lemma isDualAffineMinimizer_iff {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {n : ℕ}
    {r : Fin (n + 1) → (V →ₗ[ℝ] ℝ)} {α : Fin (n + 1) → ℝ} :
    IsDualAffineMinimizer A r α ↔
      IsAffineWeight α ∧
        ∀ α' : Fin (n + 1) → ℝ, IsAffineWeight α' →
          dualFormNorm A (affineComb r α) ≤ dualFormNorm A (affineComb r α') :=
  Iff.rfl

/-- The $(m + 2)$-tuple of NGMRES residuals
$(g(\tilde{u}_{k+1}), g(u_k), g(u_{k-1}), \dots, g(u_{k-m}))$ indexed by `Fin (m + 2)`. -/
def ngmresResidualTuple {m : ℕ} (g : V → (V →ₗ[ℝ] ℝ)) (uTilde : V)
    (uHist : Fin (m + 1) → V) : Fin (m + 2) → (V →ₗ[ℝ] ℝ) :=
  Fin.cons (g uTilde) (fun i ↦ g (uHist i))

/-- Explicit formula unfolding `ngmresResidualTuple`. -/
lemma ngmresResidualTuple_def {m : ℕ} (g : V → (V →ₗ[ℝ] ℝ)) (uTilde : V)
    (uHist : Fin (m + 1) → V) :
    ngmresResidualTuple g uTilde uHist = Fin.cons (g uTilde) (fun i ↦ g (uHist i)) := by
  rfl

/-- Index `0` of `ngmresResidualTuple` is $g(\tilde{u}_{k+1})$. -/
@[simp]
lemma ngmresResidualTuple_zero {m : ℕ} (g : V → (V →ₗ[ℝ] ℝ)) (uTilde : V)
    (uHist : Fin (m + 1) → V) :
    ngmresResidualTuple g uTilde uHist 0 = g uTilde := by
  rfl

/-- Index `i.succ` of `ngmresResidualTuple` is $g(u_{k-i})$. -/
@[simp]
lemma ngmresResidualTuple_succ {m : ℕ} (g : V → (V →ₗ[ℝ] ℝ)) (uTilde : V)
    (uHist : Fin (m + 1) → V) (i : Fin (m + 1)) :
    ngmresResidualTuple g uTilde uHist i.succ = g (uHist i) := by
  rfl

/-- Map from unconstrained NGMRES coefficients $\beta \in \mathbb{R}^{m+1}$ to unit-sum affine
weights $\alpha \in \mathbb{R}^{m+2}$:
$\alpha_0 = 1 + \sum_{i=0}^m \beta_i$, $\alpha_{i+1} = -\beta_i$. -/
def ngmresWeightsOfUnconstrained {m : ℕ} (β : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ :=
  Fin.cons (1 + ∑ i : Fin (m + 1), β i) (fun i ↦ -β i)

/-- Explicit formula unfolding `ngmresWeightsOfUnconstrained`. -/
lemma ngmresWeightsOfUnconstrained_def {m : ℕ} (β : Fin (m + 1) → ℝ) :
    ngmresWeightsOfUnconstrained β = Fin.cons (1 + ∑ i : Fin (m + 1), β i) (fun i ↦ -β i) := by
  rfl

/-- Head weight of `ngmresWeightsOfUnconstrained`. -/
@[simp]
lemma ngmresWeightsOfUnconstrained_zero {m : ℕ} (β : Fin (m + 1) → ℝ) :
    ngmresWeightsOfUnconstrained β 0 = 1 + ∑ i : Fin (m + 1), β i := by
  rfl

/-- Tail weight of `ngmresWeightsOfUnconstrained`. -/
@[simp]
lemma ngmresWeightsOfUnconstrained_succ {m : ℕ} (β : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    ngmresWeightsOfUnconstrained β i.succ = -β i := by
  rfl

/-- `ngmresWeightsOfUnconstrained β` always sums to $1$. -/
lemma isAffineWeight_ngmresWeightsOfUnconstrained {m : ℕ} (β : Fin (m + 1) → ℝ) :
    IsAffineWeight (ngmresWeightsOfUnconstrained β) := by
  rw [isAffineWeight_iff, Fin.sum_univ_succ]
  simp [Finset.sum_neg_distrib]

/-- Map from constrained affine weights $\alpha \in \mathbb{R}^{m+2}$ to unconstrained NGMRES
coefficients $\beta \in \mathbb{R}^{m+1}$: $\beta_i = -\alpha_{i+1}$. -/
def ngmresUnconstrainedOfWeights {m : ℕ} (α : Fin (m + 2) → ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ -α i.succ

/-- Explicit formula unfolding `ngmresUnconstrainedOfWeights`. -/
lemma ngmresUnconstrainedOfWeights_def {m : ℕ} (α : Fin (m + 2) → ℝ) :
    ngmresUnconstrainedOfWeights α = fun i ↦ -α i.succ := by
  rfl

/-- Pointwise evaluation of `ngmresUnconstrainedOfWeights`. -/
@[simp]
lemma ngmresUnconstrainedOfWeights_apply {m : ℕ} (α : Fin (m + 2) → ℝ) (i : Fin (m + 1)) :
    ngmresUnconstrainedOfWeights α i = -α i.succ := by
  rfl

/-- Left inverse on unconstrained coordinates. -/
@[simp]
lemma ngmresUnconstrainedOfWeights_ngmresWeightsOfUnconstrained {m : ℕ}
    (β : Fin (m + 1) → ℝ) :
    ngmresUnconstrainedOfWeights (ngmresWeightsOfUnconstrained β) = β := by
  ext i
  simp

/-- Right inverse on unit-sum affine weights. -/
lemma ngmresWeightsOfUnconstrained_ngmresUnconstrainedOfWeights {m : ℕ}
    {α : Fin (m + 2) → ℝ} (hα : IsAffineWeight α) :
    ngmresWeightsOfUnconstrained (ngmresUnconstrainedOfWeights α) = α := by
  ext j
  refine Fin.cases ?_ (fun i ↦ by simp) j
  simp only [ngmresWeightsOfUnconstrained_zero, ngmresUnconstrainedOfWeights_apply,
    Finset.sum_neg_distrib]
  have hsum := isAffineWeight_iff.mp hα
  rw [Fin.sum_univ_succ] at hsum
  linarith

/-- Exact equivalence of the unconstrained NGMRES iterate update and the constrained affine
combination. -/
theorem affineComb_ngmresWeightsOfUnconstrained {m : ℕ} (uTilde : V)
    (uHist : Fin (m + 1) → V) (β : Fin (m + 1) → ℝ) :
    affineComb (Fin.cons uTilde uHist) (ngmresWeightsOfUnconstrained β) =
      ngmresUnconstrainedComb uTilde uHist β := by
  rw [affineComb_eq_sub_sum_sub _ (isAffineWeight_ngmresWeightsOfUnconstrained β)]
  simp only [ngmresUnconstrainedComb_def, Fin.cons_zero, Fin.cons_succ,
    ngmresWeightsOfUnconstrained_succ, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- Exact equivalence of the unconstrained NGMRES residual combination and the constrained affine
residual combination. -/
theorem affineComb_residual_ngmresWeightsOfUnconstrained {m : ℕ} (gTilde : V →ₗ[ℝ] ℝ)
    (gHist : Fin (m + 1) → (V →ₗ[ℝ] ℝ)) (β : Fin (m + 1) → ℝ) :
    affineComb (Fin.cons gTilde gHist) (ngmresWeightsOfUnconstrained β) =
      ngmresUnconstrainedResidual gTilde gHist β := by
  rw [affineComb_eq_sub_sum_sub _ (isAffineWeight_ngmresWeightsOfUnconstrained β)]
  simp only [ngmresUnconstrainedResidual_def, Fin.cons_zero, Fin.cons_succ,
    ngmresWeightsOfUnconstrained_succ, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- Equivalence between unconstrained least-squares NGMRES minimality and constrained affine
minimality in the $V'$ dual norm. -/
theorem isNGMRESUnconstrainedMinimizer_iff_isDualAffineMinimizer
    {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {m : ℕ} {gTilde : V →ₗ[ℝ] ℝ}
    {gHist : Fin (m + 1) → (V →ₗ[ℝ] ℝ)} {β : Fin (m + 1) → ℝ} :
    IsNGMRESUnconstrainedMinimizer A gTilde gHist β ↔
      IsDualAffineMinimizer A (Fin.cons gTilde gHist) (ngmresWeightsOfUnconstrained β) := by
  have hsq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x ^ 2 ≤ y ^ 2 ↔ x ≤ y) := fun x y hx hy ↦
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  constructor
  · intro hmin
    refine ⟨isAffineWeight_ngmresWeightsOfUnconstrained β, fun α' hα' ↦ ?_⟩
    rw [affineComb_residual_ngmresWeightsOfUnconstrained]
    have hα'_eq :
        affineComb (Fin.cons gTilde gHist) α' =
          ngmresUnconstrainedResidual gTilde gHist (ngmresUnconstrainedOfWeights α') := by
      rw [← affineComb_residual_ngmresWeightsOfUnconstrained,
        ngmresWeightsOfUnconstrained_ngmresUnconstrainedOfWeights hα']
    rw [hα'_eq]
    exact (hsq _ _ (dualFormNorm_nonneg A _) (dualFormNorm_nonneg A _)).mp
      (hmin (ngmresUnconstrainedOfWeights α'))
  · intro ⟨_, hmin⟩ β'
    have hle := hmin (ngmresWeightsOfUnconstrained β')
      (isAffineWeight_ngmresWeightsOfUnconstrained β')
    rw [affineComb_residual_ngmresWeightsOfUnconstrained,
      affineComb_residual_ngmresWeightsOfUnconstrained] at hle
    exact (hsq _ _ (dualFormNorm_nonneg A _) (dualFormNorm_nonneg A _)).mpr hle

/-- Optimization gain $\theta_{k+1}$ over the previous iterate $u_k$:
$\theta_{k+1} = \|\alpha_{k+1} g(\tilde{u}_{k+1}) + \sum_{i=0}^m \alpha_{k-i} g(u_{k-i})\|_{V'}
  / \|g(u_k)\|_{V'}$. -/
def ngmresGainTheta (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {m : ℕ}
    (r : Fin (m + 2) → (V →ₗ[ℝ] ℝ)) (α : Fin (m + 2) → ℝ) : ℝ :=
  dualFormNorm A (affineComb r α) / dualFormNorm A (r 1)

/-- Explicit formula unfolding `ngmresGainTheta`. -/
lemma ngmresGainTheta_def (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {m : ℕ}
    (r : Fin (m + 2) → (V →ₗ[ℝ] ℝ)) (α : Fin (m + 2) → ℝ) :
    ngmresGainTheta A r α = dualFormNorm A (affineComb r α) / dualFormNorm A (r 1) := by
  rfl

/-- Optimization gain $\gamma_{k+1}$ over the Picard iterate $\tilde{u}_{k+1}$:
$\gamma_{k+1} = \|\alpha_{k+1} g(\tilde{u}_{k+1}) + \sum_{i=0}^m \alpha_{k-i} g(u_{k-i})\|_{V'}
  / \|g(\tilde{u}_{k+1})\|_{V'}$. -/
def ngmresGainGamma (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {m : ℕ}
    (r : Fin (m + 2) → (V →ₗ[ℝ] ℝ)) (α : Fin (m + 2) → ℝ) : ℝ :=
  dualFormNorm A (affineComb r α) / dualFormNorm A (r 0)

/-- Explicit formula unfolding `ngmresGainGamma`. -/
lemma ngmresGainGamma_def (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {m : ℕ}
    (r : Fin (m + 2) → (V →ₗ[ℝ] ℝ)) (α : Fin (m + 2) → ℝ) :
    ngmresGainGamma A r α = dualFormNorm A (affineComb r α) / dualFormNorm A (r 0) := by
  rfl

/-- Nonnegativity of $\theta_{k+1}$. -/
lemma ngmresGainTheta_nonneg (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {m : ℕ}
    (r : Fin (m + 2) → (V →ₗ[ℝ] ℝ)) (α : Fin (m + 2) → ℝ) :
    0 ≤ ngmresGainTheta A r α :=
  div_nonneg (dualFormNorm_nonneg A _) (dualFormNorm_nonneg A _)

/-- Nonnegativity of $\gamma_{k+1}$. -/
lemma ngmresGainGamma_nonneg (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {m : ℕ}
    (r : Fin (m + 2) → (V →ₗ[ℝ] ℝ)) (α : Fin (m + 2) → ℝ) :
    0 ≤ ngmresGainGamma A r α :=
  div_nonneg (dualFormNorm_nonneg A _) (dualFormNorm_nonneg A _)

namespace IsDualAffineMinimizer

/-- Minimality yields $\|\sum \alpha_j r_j\|_{V'} \le \|r_j\|_{V'}$ for every index $j$. -/
lemma dualFormNorm_affineComb_le_entry {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {n : ℕ}
    {r : Fin (n + 1) → (V →ₗ[ℝ] ℝ)} {α : Fin (n + 1) → ℝ}
    (hmin : IsDualAffineMinimizer A r α) (j : Fin (n + 1)) :
    dualFormNorm A (affineComb r α) ≤ dualFormNorm A (r j) := by
  have hle := hmin.2 (Pi.single j (1 : ℝ)) (isAffineWeight_single j)
  rwa [affineComb_single] at hle

/-- The gain over the previous iterate satisfies $\theta_{k+1} \le 1$. -/
lemma ngmresGainTheta_le_one {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {m : ℕ}
    {r : Fin (m + 2) → (V →ₗ[ℝ] ℝ)} {α : Fin (m + 2) → ℝ}
    (hmin : IsDualAffineMinimizer A r α) :
    ngmresGainTheta A r α ≤ 1 := by
  rw [ngmresGainTheta_def]
  exact div_le_one_of_le₀ (hmin.dualFormNorm_affineComb_le_entry 1) (dualFormNorm_nonneg A _)

/-- The gain over the Picard iterate satisfies $\gamma_{k+1} \le 1$. -/
lemma ngmresGainGamma_le_one {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {m : ℕ}
    {r : Fin (m + 2) → (V →ₗ[ℝ] ℝ)} {α : Fin (m + 2) → ℝ}
    (hmin : IsDualAffineMinimizer A r α) :
    ngmresGainGamma A r α ≤ 1 := by
  rw [ngmresGainGamma_def]
  exact div_le_one_of_le₀ (hmin.dualFormNorm_affineComb_le_entry 0) (dualFormNorm_nonneg A _)

/-- Exact identity $\|\sum \alpha_j r_j\|_{V'} = \theta_{k+1} \|r_1\|_{V'}$, holding unconditionally
(even when $\|r_1\|_{V'} = 0$, because minimality forces the numerator to vanish). -/
lemma dualFormNorm_affineComb_eq_theta_mul {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {m : ℕ}
    {r : Fin (m + 2) → (V →ₗ[ℝ] ℝ)} {α : Fin (m + 2) → ℝ}
    (hmin : IsDualAffineMinimizer A r α) :
    dualFormNorm A (affineComb r α) = ngmresGainTheta A r α * dualFormNorm A (r 1) := by
  rw [ngmresGainTheta_def]
  by_cases h0 : dualFormNorm A (r 1) = 0
  · have hle := hmin.dualFormNorm_affineComb_le_entry 1
    rw [h0] at hle ⊢
    have hnum0 : dualFormNorm A (affineComb r α) = 0 :=
      le_antisymm hle (dualFormNorm_nonneg A _)
    simp [hnum0]
  · exact (div_mul_cancel₀ _ h0).symm

/-- Exact identity $\|\sum \alpha_j r_j\|_{V'} = \gamma_{k+1} \|r_0\|_{V'}$, holding unconditionally
(even when $\|r_0\|_{V'} = 0$, because minimality forces the numerator to vanish). -/
lemma dualFormNorm_affineComb_eq_gamma_mul {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {m : ℕ}
    {r : Fin (m + 2) → (V →ₗ[ℝ] ℝ)} {α : Fin (m + 2) → ℝ}
    (hmin : IsDualAffineMinimizer A r α) :
    dualFormNorm A (affineComb r α) = ngmresGainGamma A r α * dualFormNorm A (r 0) := by
  rw [ngmresGainGamma_def]
  by_cases h0 : dualFormNorm A (r 0) = 0
  · have hle := hmin.dualFormNorm_affineComb_le_entry 0
    rw [h0] at hle ⊢
    have hnum0 : dualFormNorm A (affineComb r α) = 0 :=
      le_antisymm hle (dualFormNorm_nonneg A _)
    simp [hnum0]
  · exact (div_mul_cancel₀ _ h0).symm

end IsDualAffineMinimizer

/-- One step of NGMRES for Navier–Stokes with depth $m \ge 0$:
1. $\tilde{u}_{k+1}$ satisfies the Oseen–Picard step from $u_k = \text{uHist } 0$;
2. $\alpha \in \mathbb{R}^{m+2}$ minimizes the $V'$-norm of the affine combination of residuals
   $(g(\tilde{u}_{k+1}), g(u_k), \dots, g(u_{k-m}))$;
3. $u_{k+1} = \alpha_0 \tilde{u}_{k+1} + \sum_{i=0}^m \alpha_{i+1} u_{k-i}$. -/
def IsNGMRESStep (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ν : ℝ) (f : V →ₗ[ℝ] ℝ) {m : ℕ} (uHist : Fin (m + 1) → V)
    (uTilde : V) (α : Fin (m + 2) → ℝ) (uNext : V) : Prop :=
  IsOseenPicardStep A b ν f (uHist 0) uTilde ∧
    IsDualAffineMinimizer A (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist) α ∧
    uNext = affineComb (Fin.cons uTilde uHist) α

/-- Characterization of `IsNGMRESStep`. -/
@[simp]
lemma isNGMRESStep_iff {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {ν : ℝ} {f : V →ₗ[ℝ] ℝ} {m : ℕ} {uHist : Fin (m + 1) → V}
    {uTilde : V} {α : Fin (m + 2) → ℝ} {uNext : V} :
    IsNGMRESStep A b ν f uHist uTilde α uNext ↔
      IsOseenPicardStep A b ν f (uHist 0) uTilde ∧
        IsDualAffineMinimizer A
          (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde uHist) α ∧
        uNext = affineComb (Fin.cons uTilde uHist) α :=
  Iff.rfl

/-- Depth-zero ($m = 0$) step of NGMRES–Picard for Navier–Stokes:
1. $\tilde{u}_{k+1}$ solves the Oseen–Picard step from $u_k$;
2. $\alpha \in \mathbb{R}$ minimizes $\|\alpha g(\tilde{u}_{k+1}) + (1 - \alpha) g(u_k)\|_{V'}$;
3. $u_{k+1} = \alpha \tilde{u}_{k+1} + (1 - \alpha) u_k$. -/
def IsNGMRESStepZero (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ν : ℝ) (f : V →ₗ[ℝ] ℝ) (uCurr uTilde : V) (α : ℝ) (uNext : V) : Prop :=
  IsOseenPicardStep A b ν f uCurr uTilde ∧
    (∀ α' : ℝ,
      dualFormNorm A (α • nsNonlinearResidual A b ν f uTilde +
          (1 - α) • nsNonlinearResidual A b ν f uCurr) ≤
        dualFormNorm A (α' • nsNonlinearResidual A b ν f uTilde +
          (1 - α') • nsNonlinearResidual A b ν f uCurr)) ∧
    uNext = α • uTilde + (1 - α) • uCurr

/-- Characterization of `IsNGMRESStepZero`. -/
@[simp]
lemma isNGMRESStepZero_iff {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {ν : ℝ} {f : V →ₗ[ℝ] ℝ} {uCurr uTilde : V} {α : ℝ} {uNext : V} :
    IsNGMRESStepZero A b ν f uCurr uTilde α uNext ↔
      IsOseenPicardStep A b ν f uCurr uTilde ∧
        (∀ α' : ℝ,
          dualFormNorm A (α • nsNonlinearResidual A b ν f uTilde +
              (1 - α) • nsNonlinearResidual A b ν f uCurr) ≤
            dualFormNorm A (α' • nsNonlinearResidual A b ν f uTilde +
              (1 - α') • nsNonlinearResidual A b ν f uCurr)) ∧
        uNext = α • uTilde + (1 - α) • uCurr :=
  Iff.rfl

/-- Exact correspondence between depth-$0$ `IsNGMRESStep` (with `m = 0`) and `IsNGMRESStepZero`. -/
theorem isNGMRESStep_zero_iff_isNGMRESStepZero
    {A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {ν : ℝ} {f : V →ₗ[ℝ] ℝ} {uCurr uTilde : V} {α : ℝ} {uNext : V} :
    IsNGMRESStep A b ν f ![uCurr] uTilde ![α, 1 - α] uNext ↔
      IsNGMRESStepZero A b ν f uCurr uTilde α uNext := by
  have hcomb_r :
      ∀ a : ℝ,
        affineComb (ngmresResidualTuple (nsNonlinearResidual A b ν f) uTilde ![uCurr]) ![a, 1 - a] =
          a • nsNonlinearResidual A b ν f uTilde +
            (1 - a) • nsNonlinearResidual A b ν f uCurr := fun a ↦ by
    simp [affineComb_def, Fin.sum_univ_two, ngmresResidualTuple_def]
  have hcomb_u :
      affineComb (Fin.cons uTilde ![uCurr]) ![α, 1 - α] = α • uTilde + (1 - α) • uCurr := by
    simp [affineComb_def, Fin.sum_univ_two]
  rw [isNGMRESStep_iff, isNGMRESStepZero_iff, hcomb_u]
  simp only [Matrix.cons_val_zero]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro ⟨_, hmin⟩ α'
    have hα' : IsAffineWeight (![α', 1 - α'] : Fin 2 → ℝ) := by
      rw [isAffineWeight_iff, Fin.sum_univ_two]
      simp
    simpa [hcomb_r] using hmin ![α', 1 - α'] hα'
  · intro hmin
    refine ⟨by rw [isAffineWeight_iff, Fin.sum_univ_two]; simp, fun α' hα' ↦ ?_⟩
    have hsum := isAffineWeight_iff.mp hα'
    rw [Fin.sum_univ_two] at hsum
    have hα'_eq : α' = ![α' 0, 1 - α' 0] := by
      ext i
      fin_cases i
      · simp
      · simp; linarith
    rw [hα'_eq, hcomb_r, hcomb_r]
    exact hmin (α' 0)

/-! ### Positive and negative sanity witnesses -/

/-- Positive witness for `IsDualAffineMinimizer` on $\mathbb{R}$ with $A(x,y) = xy$. -/
lemma exists_isDualAffineMinimizer :
    ∃ α : Fin 2 → ℝ,
      IsDualAffineMinimizer (LinearMap.mul ℝ ℝ) ![LinearMap.id, 0] α := by
  refine ⟨![0, 1], by rw [isAffineWeight_iff, Fin.sum_univ_two]; simp, fun α' _ ↦ ?_⟩
  have h0 : affineComb (![LinearMap.id, (0 : ℝ →ₗ[ℝ] ℝ)] : Fin 2 → (ℝ →ₗ[ℝ] ℝ)) ![0, 1] = 0 := by
    simp [affineComb_def, Fin.sum_univ_two]
  rw [h0, dualFormNorm_zero]
  exact dualFormNorm_nonneg _ _

/-- Negative witness showing `IsDualAffineMinimizer` is non-tautological. -/
lemma exists_not_isDualAffineMinimizer :
    ∃ α : Fin 2 → ℝ,
      ¬ IsDualAffineMinimizer (LinearMap.mul ℝ ℝ) ![LinearMap.id, 0] α := by
  refine ⟨![1, 0], fun hmin ↦ ?_⟩
  have hle := hmin.2 ![0, 1] (by rw [isAffineWeight_iff, Fin.sum_univ_two]; simp)
  have h1 : affineComb (![LinearMap.id, (0 : ℝ →ₗ[ℝ] ℝ)] : Fin 2 → (ℝ →ₗ[ℝ] ℝ)) ![1, 0] =
      LinearMap.id := by
    simp [affineComb_def, Fin.sum_univ_two]
  have h0 : affineComb (![LinearMap.id, (0 : ℝ →ₗ[ℝ] ℝ)] : Fin 2 → (ℝ →ₗ[ℝ] ℝ)) ![0, 1] = 0 := by
    simp [affineComb_def, Fin.sum_univ_two]
  rw [h1, h0, dualFormNorm_zero] at hle
  have hid : dualFormNorm (LinearMap.mul ℝ ℝ) (LinearMap.id : ℝ →ₗ[ℝ] ℝ) = 1 := by
    have hmul : (LinearMap.id : ℝ →ₗ[ℝ] ℝ) = LinearMap.mul ℝ ℝ 1 := by ext; simp
    rw [hmul, dualFormNorm_apply_left isInnerProductForm_mul_real]
    simp [formNorm_def]
  linarith

/-- Positive witness for `IsNGMRESStepZero` on $\mathbb{R}$ with $A(x,y) = xy$, $b = 0$, $\nu = 1$,
$f = \mathrm{id}$, $u_0 = 0$, $\tilde{u}_1 = 1$, $\alpha = 1$, $u_1 = 1$. -/
lemma exists_isNGMRESStepZero :
    ∃ (uCurr uTilde uNext : ℝ) (α : ℝ),
      IsNGMRESStepZero (LinearMap.mul ℝ ℝ) (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
        1 LinearMap.id uCurr uTilde α uNext := by
  refine ⟨0, 1, 1, 1, ?_, ?_, by simp⟩
  · intro v; simp
  · intro α'
    have hres1 : nsNonlinearResidual (LinearMap.mul ℝ ℝ) (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
        1 LinearMap.id 1 = 0 := by
      ext; simp
    rw [hres1]
    simp only [smul_zero, sub_self, zero_smul, add_zero, dualFormNorm_zero]
    exact dualFormNorm_nonneg _ _

/-- Negative witness showing `IsNGMRESStepZero` is non-tautological. -/
lemma exists_not_isNGMRESStepZero :
    ∃ (uCurr uTilde uNext : ℝ) (α : ℝ),
      ¬ IsNGMRESStepZero (LinearMap.mul ℝ ℝ) (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
        1 LinearMap.id uCurr uTilde α uNext := by
  refine ⟨0, 0, 0, 1, fun h ↦ ?_⟩
  have h1 := h.1 1
  norm_num at h1

end NGMRESAlgorithms

end Papers.arxiv_2604_12922
