module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Ben Basat, Michael Mitzenmacher, Shay
   Vargaftik, "TORQUE: Optimizing What (not) to Quantize Before and After Rotation",
   arXiv:2609.36032, https://arxiv.org/abs/2609.36032. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ran Ben Basat, Michael Mitzenmacher,
Shay Vargaftik, "TORQUE: Optimizing What (not) to Quantize Before and After Rotation",
arXiv:2609.36032 (v1), https://arxiv.org/abs/2609.36032.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.36032/README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Pre-Rotation Coordinate Retention and Top-k Optimality

This module formalizes the pre-rotation coordinate retention stage and the optimality of
retaining the $k$ largest-magnitude coordinates before random rotation in TORQUE
(arXiv:2609.36032v1, Section 2.2, Section 2.3, and Appendix A).

Given an input vector $x \in \mathbb{R}^d$ and a set $\mathcal{I} \subseteq \{1, \ldots, d\}$ of $k$
retained coordinate positions:
* `nmse` defines the vector normalized mean squared error
  $\mathrm{NMSE} = \mathbb{E}\|\widehat{x} - x\|_2^2 / \|x\|_2^2$.
* `retainedVec` ($h_{\mathcal{I}}$) keeps the entries of $x$ at positions in $\mathcal{I}$ and sets
  all other coordinates to zero, while `residualVec` ($x - h_{\mathcal{I}}$) stores the remaining
  coordinates.
* `residualNormFrac` ($\rho_{\mathcal{I}} = \|x - h_{\mathcal{I}}\|_2^2 / \|x\|_2^2$) is the
  fraction of the squared input norm remaining after retaining $\mathcal{I}$, and
  `normalizedResidual`
  ($z_{\mathcal{I}} = (\sqrt{d} / \|x - h_{\mathcal{I}}\|_2)(x - h_{\mathcal{I}})$)
  rescales any nonzero residual vector to squared norm $d$.
* `IsTopKSet` characterizes sets of $k$ coordinates of largest magnitude, `topKSet` chooses a
  canonical top-$k$ index set, and `topKRetainedVec` ($x_k$), `topKResidualVec` ($x_{-k}$),
  `topKResidualNormFrac` ($\rho_k$), and `topKNormalizedResidual` ($z_k$) specialize the retention
  operators to `topKSet`.
* `residualNormFrac_exchange`, `sum_sq_le_of_isTopKSet`, `prop_topk_error_bound`, and
  `topKResidualNormFrac_mul_le` establish that retaining the $k$ largest-magnitude coordinates
  minimizes the residual norm fraction $\rho_{\mathcal{I}}$ and the post-rotation error bound
  $\rho_{\mathcal{I}}\,\epsilon_d(c,s)$ over all size-$k$ index sets $\mathcal{I}$, together with
  tie-breaking invariance, zero-residual dominance, antitonicity of $\rho_k$ in $k$, and the
  reduced-dimension extension $m = d - k$.

## Main declarations

* `Papers.«arxiv-2609.36032».nmse`: vector normalized mean squared error
  $\mathbb{E}\|\widehat{x} - x\|_2^2 / \|x\|_2^2$.
* `Papers.«arxiv-2609.36032».retainedVec`: pre-rotation retained coordinate vector
  $h_{\mathcal{I}}$.
* `Papers.«arxiv-2609.36032».residualVec`: pre-rotation residual vector $x - h_{\mathcal{I}}$.
* `Papers.«arxiv-2609.36032».residualNormFrac`: remaining squared-norm fraction
  $\rho_{\mathcal{I}} = \|x - h_{\mathcal{I}}\|_2^2 / \|x\|_2^2$.
* `Papers.«arxiv-2609.36032».normalizedResidual`: normalized residual vector
  $z_{\mathcal{I}} = (\sqrt{d} / \|x - h_{\mathcal{I}}\|_2)(x - h_{\mathcal{I}})$.
* `Papers.«arxiv-2609.36032».IsTopKSet`: predicate characterizing a set of $k$ coordinates of
  largest magnitude.
* `Papers.«arxiv-2609.36032».topKSet`, `Papers.«arxiv-2609.36032».topKRetainedVec`,
  `Papers.«arxiv-2609.36032».topKResidualVec`,
  `Papers.«arxiv-2609.36032».topKResidualNormFrac`,
  `Papers.«arxiv-2609.36032».topKNormalizedResidual`: canonical top-$k$ retention operators
  ($x_k$, $x_{-k}$, $\rho_k$, $z_k$).
* `Papers.«arxiv-2609.36032».residualNormFrac_exchange`: single-coordinate exchange identity for
  $\rho_{\mathcal{I}}$.
* `Papers.«arxiv-2609.36032».sum_sq_le_of_isTopKSet`: any top-$k$ set maximizes
  $\sum_{i \in \mathcal{I}} x_i^2$ among all sets of cardinality $k$.
* `Papers.«arxiv-2609.36032».prop_topk_error_bound` and
  `Papers.«arxiv-2609.36032».topKResidualNormFrac_mul_le`: optimality of top-$k$ coordinate
  retention for the pre-rotation error bound.
* `Papers.«arxiv-2609.36032».topKResidualNormFrac_antitone`: $\rho_k$ is nonincreasing in $k$.

## Source correspondence

* `\label{eq:nmse}` (Section 2.2, Equation 1): `Papers.«arxiv-2609.36032».nmse`,
  `Papers.«arxiv-2609.36032».nmse_nonneg`, `Papers.«arxiv-2609.36032».nmse_self`,
  `Papers.«arxiv-2609.36032».nmse_const`.
* `\label{sec:Torque:subsec:Formulation}` (Section 2.2, input normalization and retained
  coordinates): `Papers.«arxiv-2609.36032».retainedVec`,
  `Papers.«arxiv-2609.36032».residualVec`,
  `Papers.«arxiv-2609.36032».residualNormFrac`,
  `Papers.«arxiv-2609.36032».normalizedResidual`,
  `Papers.«arxiv-2609.36032».norm_normalizedResidual_sq`,
  `Papers.«arxiv-2609.36032».topKRetainedVec`,
  `Papers.«arxiv-2609.36032».topKResidualVec`,
  `Papers.«arxiv-2609.36032».topKResidualNormFrac`,
  `Papers.«arxiv-2609.36032».topKNormalizedResidual`.
* `\label{app:topk}` and `\label{prop:topk}` (Appendix A, Proposition 1):
  `Papers.«arxiv-2609.36032».IsTopKSet`, `Papers.«arxiv-2609.36032».exists_isTopKSet`,
  `Papers.«arxiv-2609.36032».residualNormFrac_exchange`,
  `Papers.«arxiv-2609.36032».sum_sq_le_of_isTopKSet`,
  `Papers.«arxiv-2609.36032».residualNormFrac_le_of_isTopKSet`,
  `Papers.«arxiv-2609.36032».prop_topk_error_bound`,
  `Papers.«arxiv-2609.36032».topKResidualNormFrac_mul_le`,
  `Papers.«arxiv-2609.36032».topKResidualNormFrac_eq_zero_of_card_eq`,
  `Papers.«arxiv-2609.36032».topKResidualNormFrac_antitone`,
  `Papers.«arxiv-2609.36032».topKResidualNormFrac_mul_reduced_dim_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_36032

/-! ### Vector Normalized Mean Squared Error -/

section NMSE

variable {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) {d : ℕ}

/-- The vector normalized mean squared error
$\mathrm{NMSE} = \mathbb{E}\|\widehat{x} - x\|_2^2 / \|x\|_2^2$ of a random reconstruction
$\widehat{x} : \Omega \to \mathbb{R}^d$ of an input vector $x \in \mathbb{R}^d$ with respect to
a measure $\mu$. -/
noncomputable def nmse (x : EuclideanSpace ℝ (Fin d))
    (xHat : Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ ω, ‖xHat ω - x‖ ^ 2 ∂μ) / ‖x‖ ^ 2

theorem nmse_def (x : EuclideanSpace ℝ (Fin d))
    (xHat : Ω → EuclideanSpace ℝ (Fin d)) :
    nmse μ x xHat = (∫ ω, ‖xHat ω - x‖ ^ 2 ∂μ) / ‖x‖ ^ 2 := by
  rfl

/-- The vector normalized mean squared error is always nonnegative. -/
theorem nmse_nonneg (x : EuclideanSpace ℝ (Fin d))
    (xHat : Ω → EuclideanSpace ℝ (Fin d)) :
    0 ≤ nmse μ x xHat := by
  rw [nmse_def]
  exact div_nonneg (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)

/-- Exact reconstruction $\widehat{x}(\omega) = x$ has zero normalized mean squared error. -/
@[simp, grind =]
theorem nmse_self (x : EuclideanSpace ℝ (Fin d)) :
    nmse μ x (fun _ ↦ x) = 0 := by
  simp [nmse_def]

/-- For a deterministic reconstruction $\widehat{x}(\omega) = y$ under a probability measure $\mu$,
the normalized mean squared error equals $\|y - x\|_2^2 / \|x\|_2^2$. -/
theorem nmse_const [MeasureTheory.IsProbabilityMeasure μ]
    (x y : EuclideanSpace ℝ (Fin d)) :
    nmse μ x (fun _ ↦ y) = ‖y - x‖ ^ 2 / ‖x‖ ^ 2 := by
  simp [nmse_def]

end NMSE

/-! ### Pre-Rotation Coordinate Retention for an Arbitrary Position Set -/

section CoordinateRetention

variable {d : ℕ}

/-- The retained coordinate vector $h_{\mathcal{I}} \in \mathbb{R}^d$ that equals $x_i$ on indices
$i \in \mathcal{I}$ and $0$ on indices $i \notin \mathcal{I}$. -/
noncomputable def retainedVec (x : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ if i ∈ I then x i else 0)

theorem retainedVec_def (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d)) :
    retainedVec x I = (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ if i ∈ I then x i else 0) := by
  rfl

@[simp, grind =]
theorem retainedVec_apply (x : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) (i : Fin d) :
    retainedVec x I i = if i ∈ I then x i else 0 := by
  rfl

@[grind =]
theorem retainedVec_apply_of_mem (x : EuclideanSpace ℝ (Fin d))
    {I : Finset (Fin d)} {i : Fin d} (hi : i ∈ I) :
    retainedVec x I i = x i := by
  simp [hi]

@[grind =]
theorem retainedVec_apply_of_notMem (x : EuclideanSpace ℝ (Fin d))
    {I : Finset (Fin d)} {i : Fin d} (hi : i ∉ I) :
    retainedVec x I i = 0 := by
  simp [hi]

/-- The residual coordinate vector $x - h_{\mathcal{I}} \in \mathbb{R}^d$ obtained by setting the
retained positions $i \in \mathcal{I}$ to zero. -/
noncomputable def residualVec (x : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - retainedVec x I

theorem residualVec_def (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d)) :
    residualVec x I = x - retainedVec x I := by
  rfl

@[simp, grind =]
theorem residualVec_apply (x : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) (i : Fin d) :
    residualVec x I i = if i ∈ I then 0 else x i := by
  rw [residualVec_def, PiLp.sub_apply, retainedVec_apply]
  split_ifs <;> ring

@[grind =]
theorem residualVec_apply_of_mem (x : EuclideanSpace ℝ (Fin d))
    {I : Finset (Fin d)} {i : Fin d} (hi : i ∈ I) :
    residualVec x I i = 0 := by
  simp [hi]

@[grind =]
theorem residualVec_apply_of_notMem (x : EuclideanSpace ℝ (Fin d))
    {I : Finset (Fin d)} {i : Fin d} (hi : i ∉ I) :
    residualVec x I i = x i := by
  simp [hi]

@[simp, grind =]
theorem retainedVec_empty (x : EuclideanSpace ℝ (Fin d)) :
    retainedVec x ∅ = 0 := by
  ext i
  simp

@[simp, grind =]
theorem residualVec_empty (x : EuclideanSpace ℝ (Fin d)) :
    residualVec x ∅ = x := by
  simp [residualVec_def]

@[simp, grind =]
theorem retainedVec_univ (x : EuclideanSpace ℝ (Fin d)) :
    retainedVec x Finset.univ = x := by
  ext i
  simp

@[simp, grind =]
theorem residualVec_univ (x : EuclideanSpace ℝ (Fin d)) :
    residualVec x Finset.univ = 0 := by
  simp [residualVec_def]

@[simp, grind =]
theorem retainedVec_add_residualVec (x : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) :
    retainedVec x I + residualVec x I = x :=
  add_sub_cancel _ _

/-- The squared Euclidean norm of the retained vector $h_{\mathcal{I}}$ equals
$\sum_{i \in \mathcal{I}} x_i^2$. -/
theorem norm_retainedVec_sq (x : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) :
    ‖retainedVec x I‖ ^ 2 = ∑ i ∈ I, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [retainedVec_apply, Real.norm_eq_abs, sq_abs]
  have h_ite : ∀ i : Fin d, (if i ∈ I then x i else 0) ^ 2 = if i ∈ I then (x i) ^ 2 else 0 := by
    intro i
    split_ifs <;> ring
  simp_rw [h_ite]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The squared Euclidean norm of the residual vector $x - h_{\mathcal{I}}$ equals
$\sum_{i \notin \mathcal{I}} x_i^2$. -/
theorem norm_residualVec_sq (x : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) :
    ‖residualVec x I‖ ^ 2 = ∑ i ∈ Iᶜ, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [residualVec_apply, Real.norm_eq_abs, sq_abs]
  have h_ite : ∀ i : Fin d,
      (if i ∈ I then (0 : ℝ) else x i) ^ 2 = if i ∈ Iᶜ then (x i) ^ 2 else 0 := by
    intro i
    by_cases hi : i ∈ I <;> simp [hi]
  simp_rw [h_ite]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The retained vector $h_{\mathcal{I}}$ and the residual vector $x - h_{\mathcal{I}}$ have
disjoint coordinate support and are therefore orthogonal. -/
theorem inner_retainedVec_residualVec (x : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) :
    inner ℝ (retainedVec x I) (residualVec x I) = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [retainedVec_apply, residualVec_apply]
  split_ifs <;> simp

/-- Pythagorean norm decomposition:
$\|h_{\mathcal{I}}\|_2^2 + \|x - h_{\mathcal{I}}\|_2^2 = \|x\|_2^2$. -/
theorem norm_retainedVec_sq_add_norm_residualVec_sq (x : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) :
    ‖retainedVec x I‖ ^ 2 + ‖residualVec x I‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_retainedVec_sq, norm_residualVec_sq, Finset.sum_add_sum_compl,
    EuclideanSpace.norm_sq_eq]
  simp [sq_abs]

/-- The squared norm of the residual vector satisfies
$\|x - h_{\mathcal{I}}\|_2^2 = \|x\|_2^2 - \sum_{i \in \mathcal{I}} x_i^2$. -/
theorem norm_residualVec_sq_eq_sub (x : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) :
    ‖residualVec x I‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ I, (x i) ^ 2 := by
  linarith [norm_retainedVec_sq_add_norm_residualVec_sq x I, norm_retainedVec_sq x I]

/-- The fraction $\rho_{\mathcal{I}} = \|x - h_{\mathcal{I}}\|_2^2 / \|x\|_2^2$ of the squared
input norm remaining after retaining the coordinates in $\mathcal{I}$. -/
noncomputable def residualNormFrac (x : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) : ℝ :=
  ‖residualVec x I‖ ^ 2 / ‖x‖ ^ 2

theorem residualNormFrac_def (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d)) :
    residualNormFrac x I = ‖residualVec x I‖ ^ 2 / ‖x‖ ^ 2 := by
  rfl

/-- For any nonzero input vector $x \neq 0$, the remaining squared-norm fraction expands as
$\rho_{\mathcal{I}} = 1 - (\sum_{i \in \mathcal{I}} x_i^2) / \|x\|_2^2$. -/
theorem residualNormFrac_eq_one_sub {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (I : Finset (Fin d)) :
    residualNormFrac x I = 1 - (∑ i ∈ I, (x i) ^ 2) / ‖x‖ ^ 2 := by
  have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [residualNormFrac_def, norm_residualVec_sq_eq_sub, sub_div, div_self hnorm]

/-- The remaining squared-norm fraction $\rho_{\mathcal{I}}$ is always nonnegative. -/
theorem residualNormFrac_nonneg (x : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) :
    0 ≤ residualNormFrac x I :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The remaining squared-norm fraction $\rho_{\mathcal{I}}$ is at most $1$. -/
theorem residualNormFrac_le_one (x : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) :
    residualNormFrac x I ≤ 1 := by
  by_cases hx : x = 0
  · subst hx
    simp [residualNormFrac_def]
  · rw [residualNormFrac_eq_one_sub hx]
    have hsum : 0 ≤ (∑ i ∈ I, (x i) ^ 2) / ‖x‖ ^ 2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    linarith

/-- Retaining no coordinates of a nonzero vector leaves the full squared norm
($\rho_{\emptyset} = 1$). -/
theorem residualNormFrac_empty {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    residualNormFrac x ∅ = 1 := by
  rw [residualNormFrac_eq_one_sub hx]
  simp

/-- Retaining all $d$ coordinates leaves zero residual norm fraction
($\rho_{\{1,\ldots,d\}} = 0$). -/
@[simp, grind =]
theorem residualNormFrac_univ (x : EuclideanSpace ℝ (Fin d)) :
    residualNormFrac x Finset.univ = 0 := by
  simp [residualNormFrac_def]

/-- For a nonzero vector $x \neq 0$, the remaining squared-norm fraction vanishes if and only if
the residual vector is zero. -/
theorem residualNormFrac_eq_zero_iff {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (I : Finset (Fin d)) :
    residualNormFrac x I = 0 ↔ residualVec x I = 0 := by
  have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [residualNormFrac_def, div_eq_zero_iff, or_iff_left hnorm, sq_eq_zero_iff, norm_eq_zero]

/-- The normalized residual vector
$z_{\mathcal{I}} = (\sqrt{d} / \|x - h_{\mathcal{I}}\|_2) (x - h_{\mathcal{I}}) \in \mathbb{R}^d$,
which rescales a nonzero residual vector to squared Euclidean norm $d$. -/
noncomputable def normalizedResidual (x : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (d : ℝ) / ‖residualVec x I‖) • residualVec x I

theorem normalizedResidual_def (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d)) :
    normalizedResidual x I = (Real.sqrt (d : ℝ) / ‖residualVec x I‖) • residualVec x I := by
  rfl

@[grind =]
theorem normalizedResidual_apply_of_mem (x : EuclideanSpace ℝ (Fin d))
    {I : Finset (Fin d)} {i : Fin d} (hi : i ∈ I) :
    normalizedResidual x I i = 0 := by
  simp [normalizedResidual_def, hi]

/-- Whenever the residual vector $x - h_{\mathcal{I}}$ is nonzero, the normalized residual vector
$z_{\mathcal{I}}$ has squared Euclidean norm $\|z_{\mathcal{I}}\|_2^2 = d$. -/
theorem norm_normalizedResidual_sq {x : EuclideanSpace ℝ (Fin d)}
    {I : Finset (Fin d)} (h : residualVec x I ≠ 0) :
    ‖normalizedResidual x I‖ ^ 2 = (d : ℝ) := by
  have hnorm : ‖residualVec x I‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hsqrt_nonneg : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have hdiv_nonneg : 0 ≤ Real.sqrt (d : ℝ) / ‖residualVec x I‖ :=
    div_nonneg hsqrt_nonneg (norm_nonneg _)
  rw [normalizedResidual_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hdiv_nonneg,
    div_mul_cancel₀ _ hnorm, Real.sq_sqrt (Nat.cast_nonneg d)]

/-- Rescaling the normalized residual vector $z_{\mathcal{I}}$ by
$\|x - h_{\mathcal{I}}\|_2 / \sqrt{d}$ recovers the residual vector $x - h_{\mathcal{I}}$
whenever $d > 0$. -/
theorem residualVec_eq_smul_normalizedResidual (x : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) (hd : 0 < d) :
    (‖residualVec x I‖ / Real.sqrt (d : ℝ)) • normalizedResidual x I = residualVec x I := by
  by_cases h : residualVec x I = 0
  · simp [normalizedResidual_def, h]
  · have hnorm : ‖residualVec x I‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have hsqrt : Real.sqrt (d : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hd)
    have h_mul :
        ‖residualVec x I‖ / Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) / ‖residualVec x I‖) = 1 := by
      field_simp
    rw [normalizedResidual_def, smul_smul, h_mul, one_smul]

end CoordinateRetention

/-! ### Top-$k$ Coordinate Retention and Proposition 1 -/

section TopKRetention

variable {d : ℕ}

/-- A finite set of coordinate indices $\mathcal{I} \subseteq \{1, \ldots, d\}$ is a top-$k$ set for
$x \in \mathbb{R}^d$ if $|\mathcal{I}| = k$ and every retained coordinate $i \in \mathcal{I}$ has
squared magnitude at least as large as every unretained coordinate $j \notin \mathcal{I}$. -/
def IsTopKSet (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) (I : Finset (Fin d)) : Prop :=
  I.card = k ∧ ∀ i ∈ I, ∀ j ∉ I, (x j) ^ 2 ≤ (x i) ^ 2

theorem isTopKSet_iff (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) (I : Finset (Fin d)) :
    IsTopKSet x k I ↔ I.card = k ∧ ∀ i ∈ I, ∀ j ∉ I, (x j) ^ 2 ≤ (x i) ^ 2 :=
  Iff.rfl

/-- Characterization of a top-$k$ coordinate set in terms of absolute coordinate magnitudes
$|x_j| \le |x_i|$. -/
theorem isTopKSet_iff_abs (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) (I : Finset (Fin d)) :
    IsTopKSet x k I ↔ I.card = k ∧ ∀ i ∈ I, ∀ j ∉ I, |x j| ≤ |x i| := by
  simp only [IsTopKSet, sq_le_sq]

/-- For every vector $x \in \mathbb{R}^d$ and every $k \le d$, there exists a top-$k$ set of
coordinate indices. -/
theorem exists_isTopKSet (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ d) :
    ∃ I : Finset (Fin d), IsTopKSet x k I := by
  induction k with
  | zero =>
    exact ⟨∅, Finset.card_empty, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  | succ k ih =>
    obtain ⟨I, hI_card, hI_top⟩ := ih (Nat.le_of_succ_le hk)
    have hIc_card : 0 < Iᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin, hI_card]
      omega
    obtain ⟨j₀, hj₀_mem, hj₀_max⟩ :=
      Finset.exists_max_image Iᶜ (fun j ↦ (x j) ^ 2) (Finset.card_pos.mp hIc_card)
    have hj₀_notMem : j₀ ∉ I := Finset.mem_compl.mp hj₀_mem
    refine ⟨insert j₀ I, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hj₀_notMem, hI_card]
    · intro i hi j hj
      have hj_notMem : j ∉ I := fun hjI ↦ hj (Finset.mem_insert_of_mem hjI)
      rcases Finset.mem_insert.mp hi with rfl | hiI
      · exact hj₀_max j (Finset.mem_compl.mpr hj_notMem)
      · exact hI_top i hiI j hj_notMem

/-- A canonical top-$k$ index set for $x \in \mathbb{R}^d$, choosing a witness of `IsTopKSet x k`
when $k \le d$ and all indices `Finset.univ` when $k > d$. -/
noncomputable def topKSet (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) : Finset (Fin d) :=
  if hk : k ≤ d then (exists_isTopKSet x hk).choose else Finset.univ

/-- When $k \le d$, `topKSet x k` satisfies `IsTopKSet x k`. -/
theorem isTopKSet_topKSet (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ d) :
    IsTopKSet x k (topKSet x k) := by
  simp only [topKSet, hk, ↓reduceDIte]
  exact (exists_isTopKSet x hk).choose_spec

/-- When $k \le d$, `topKSet x k` has cardinality $k$. -/
@[simp, grind =]
theorem card_topKSet (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ d) :
    (topKSet x k).card = k :=
  (isTopKSet_topKSet x hk).1

/-- The vector $x_k \in \mathbb{R}^d$ keeping the $k$ largest-magnitude coordinates of $x$ and zeros
elsewhere. -/
noncomputable def topKRetainedVec (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  retainedVec x (topKSet x k)

theorem topKRetainedVec_def (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    topKRetainedVec x k = retainedVec x (topKSet x k) := by
  rfl

/-- The vector $x_{-k} \in \mathbb{R}^d$ obtained by setting the $k$ largest-magnitude coordinates
of $x$ to zero. -/
noncomputable def topKResidualVec (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  residualVec x (topKSet x k)

theorem topKResidualVec_def (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    topKResidualVec x k = residualVec x (topKSet x k) := by
  rfl

/-- The fraction $\rho_k = \|x_{-k}\|_2^2 / \|x\|_2^2$ of the squared input norm remaining after
retaining the $k$ largest-magnitude coordinates of $x$. -/
noncomputable def topKResidualNormFrac (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  residualNormFrac x (topKSet x k)

theorem topKResidualNormFrac_def (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    topKResidualNormFrac x k = residualNormFrac x (topKSet x k) := by
  rfl

/-- The normalized top-$k$ residual vector
$z_k = (\sqrt{d} / \|x_{-k}\|_2)\,x_{-k} \in \mathbb{R}^d$. -/
noncomputable def topKNormalizedResidual (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  normalizedResidual x (topKSet x k)

theorem topKNormalizedResidual_def (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    topKNormalizedResidual x k = normalizedResidual x (topKSet x k) := by
  rfl

/-- Single-coordinate exchange identity (Appendix A, proof of Proposition 1): replacing a retained
coordinate $i \in \mathcal{I}$ with an unretained coordinate $j \notin \mathcal{I}$ preserves the
cardinality $|\mathcal{I}|$ and changes $\rho_{\mathcal{I}}$ by $-(x_j^2 - x_i^2) / \|x\|_2^2$. -/
theorem residualNormFrac_exchange (x : EuclideanSpace ℝ (Fin d))
    {I : Finset (Fin d)} {i j : Fin d} (hi : i ∈ I) (hj : j ∉ I) :
    (insert j (I.erase i)).card = I.card ∧
      residualNormFrac x (insert j (I.erase i)) =
        residualNormFrac x I - ((x j) ^ 2 - (x i) ^ 2) / ‖x‖ ^ 2 := by
  have hj_erase : j ∉ I.erase i := fun h ↦ hj (Finset.mem_of_mem_erase h)
  have hcard : (insert j (I.erase i)).card = I.card := by
    rw [Finset.card_insert_of_notMem hj_erase, Finset.card_erase_of_mem hi,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩)]
  refine ⟨hcard, ?_⟩
  rw [residualNormFrac_def, residualNormFrac_def, norm_residualVec_sq_eq_sub,
    norm_residualVec_sq_eq_sub, Finset.sum_insert hj_erase,
    Finset.sum_erase_eq_sub hi]
  ring

/-- Any top-$k$ index set $\mathcal{I}^*$ maximizes the retained squared-norm sum
$\sum_{i \in \mathcal{I}} x_i^2$ among all index sets $\mathcal{I}$ of cardinality $k$. -/
theorem sum_sq_le_of_isTopKSet (x : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    {I_star I : Finset (Fin d)} (h_top : IsTopKSet x k I_star) (hI : I.card = k) :
    ∑ i ∈ I, (x i) ^ 2 ≤ ∑ i ∈ I_star, (x i) ^ 2 := by
  have h_card_eq : (I \ I_star).card = (I_star \ I).card := by
    have h1 := Finset.card_inter_add_card_sdiff I I_star
    have h2 := Finset.card_inter_add_card_sdiff I_star I
    rw [Finset.inter_comm] at h2
    have h_star : I_star.card = k := h_top.1
    omega
  have h_diff_le : ∑ j ∈ I \ I_star, (x j) ^ 2 ≤ ∑ i ∈ I_star \ I, (x i) ^ 2 := by
    by_cases h_empty : (I_star \ I).card = 0
    · have hI_empty : I \ I_star = ∅ :=
        Finset.card_eq_zero.mp (h_card_eq.trans h_empty)
      have hIs_empty : I_star \ I = ∅ := Finset.card_eq_zero.mp h_empty
      simp [hI_empty, hIs_empty]
    · have h_pos : (0 : ℝ) < ((I_star \ I).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h_empty)
      have h_dbl :
          ∑ j ∈ I \ I_star, ∑ i ∈ I_star \ I, (x j) ^ 2 ≤
            ∑ j ∈ I \ I_star, ∑ i ∈ I_star \ I, (x i) ^ 2 := by
        refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i hi ↦ ?_
        exact h_top.2 i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).2
      have h_lhs :
          ∑ j ∈ I \ I_star, ∑ i ∈ I_star \ I, (x j) ^ 2 =
            ((I_star \ I).card : ℝ) * ∑ j ∈ I \ I_star, (x j) ^ 2 := by
        simp [Finset.mul_sum]
      have h_rhs :
          ∑ j ∈ I \ I_star, ∑ i ∈ I_star \ I, (x i) ^ 2 =
            ((I_star \ I).card : ℝ) * ∑ i ∈ I_star \ I, (x i) ^ 2 := by
        rw [Finset.sum_comm]
        simp [h_card_eq, Finset.mul_sum]
      rw [h_lhs, h_rhs] at h_dbl
      exact le_of_mul_le_mul_left h_dbl h_pos
  have h_decomp_I :
      ∑ i ∈ I \ I_star, (x i) ^ 2 + ∑ i ∈ I ∩ I_star, (x i) ^ 2 = ∑ i ∈ I, (x i) ^ 2 := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I I_star), Finset.sdiff_union_inter]
  have h_decomp_Is :
      ∑ i ∈ I_star \ I, (x i) ^ 2 + ∑ i ∈ I ∩ I_star, (x i) ^ 2 = ∑ i ∈ I_star, (x i) ^ 2 := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter I_star I),
      Finset.sdiff_union_inter]
  linarith

/-- Any top-$k$ index set $\mathcal{I}^*$ minimizes the remaining squared-norm fraction
$\rho_{\mathcal{I}}$ over all index sets $\mathcal{I}$ of cardinality $k$. -/
theorem residualNormFrac_le_of_isTopKSet (x : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    {I_star I : Finset (Fin d)} (h_top : IsTopKSet x k I_star) (hI : I.card = k) :
    residualNormFrac x I_star ≤ residualNormFrac x I := by
  rw [residualNormFrac_def, residualNormFrac_def, norm_residualVec_sq_eq_sub,
    norm_residualVec_sq_eq_sub]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  linarith [sum_sq_le_of_isTopKSet x h_top hI]

/-- Tie-breaking invariance: any two top-$k$ index sets $\mathcal{I}_1, \mathcal{I}_2$ for $x$
yield the exact same remaining squared-norm fraction
$\rho_{\mathcal{I}_1} = \rho_{\mathcal{I}_2}$. -/
theorem residualNormFrac_eq_of_isTopKSet (x : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    {I₁ I₂ : Finset (Fin d)} (h₁ : IsTopKSet x k I₁) (h₂ : IsTopKSet x k I₂) :
    residualNormFrac x I₁ = residualNormFrac x I₂ :=
  le_antisymm (residualNormFrac_le_of_isTopKSet x h₁ h₂.1)
    (residualNormFrac_le_of_isTopKSet x h₂ h₁.1)

/-- For any top-$k$ set $\mathcal{I}^*$, the canonical top-$k$ residual norm fraction $\rho_k$
coincides with $\rho_{\mathcal{I}^*}$. -/
theorem topKResidualNormFrac_eq_of_isTopKSet (x : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    {I_star : Finset (Fin d)} (h_top : IsTopKSet x k I_star) :
    topKResidualNormFrac x k = residualNormFrac x I_star := by
  have hk : k ≤ d := h_top.1 ▸ (I_star.card_le_univ.trans_eq (Fintype.card_fin d))
  exact residualNormFrac_eq_of_isTopKSet x (isTopKSet_topKSet x hk) h_top

/-- The canonical top-$k$ residual norm fraction $\rho_k$ is at most $\rho_{\mathcal{I}}$ for every
index set $\mathcal{I}$ of cardinality $k$. -/
theorem topKResidualNormFrac_le (x : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    {I : Finset (Fin d)} (hI : I.card = k) :
    topKResidualNormFrac x k ≤ residualNormFrac x I := by
  have hk : k ≤ d := hI ▸ (I.card_le_univ.trans_eq (Fintype.card_fin d))
  exact residualNormFrac_le_of_isTopKSet x (isTopKSet_topKSet x hk) hI

/-- **Proposition 1** (`\label{prop:topk}`, optimal pre-rotation coordinate retention for the error
bound): for any nonzero input $x \in \mathbb{R}^d$, any top-$k$ coordinate set $\mathcal{I}^*$,
any size-$k$ coordinate set $\mathcal{I}$, and any nonnegative post-rotation normalized squared
error $\epsilon_d(c,s) \ge 0$, retaining $\mathcal{I}^*$ minimizes the error bound
$(1 - (\sum_{i \in \mathcal{I}} x_i^2) / \|x\|_2^2)\,\epsilon_d(c,s)$. -/
theorem prop_topk_error_bound {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {k : ℕ}
    {I_star I : Finset (Fin d)} (h_top : IsTopKSet x k I_star) (hI : I.card = k)
    {eps : ℝ} (heps : 0 ≤ eps) :
    (1 - (∑ i ∈ I_star, (x i) ^ 2) / ‖x‖ ^ 2) * eps ≤
      (1 - (∑ i ∈ I, (x i) ^ 2) / ‖x‖ ^ 2) * eps := by
  rw [← residualNormFrac_eq_one_sub hx I_star, ← residualNormFrac_eq_one_sub hx I]
  exact mul_le_mul_of_nonneg_right (residualNormFrac_le_of_isTopKSet x h_top hI) heps

/-- Canonical form of Proposition 1 (`\label{prop:topk}`): for any index set $\mathcal{I}$ of
cardinality $k$ and any $\epsilon \ge 0$, $\rho_k \epsilon \le \rho_{\mathcal{I}} \epsilon$. -/
theorem topKResidualNormFrac_mul_le (x : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    {I : Finset (Fin d)} (hI : I.card = k) {eps : ℝ} (heps : 0 ≤ eps) :
    topKResidualNormFrac x k * eps ≤ residualNormFrac x I * eps :=
  mul_le_mul_of_nonneg_right (topKResidualNormFrac_le x hI) heps

/-- Zero-residual dominance (Appendix A): if any set $\mathcal{I}$ of $k$ coordinate positions
leaves zero residual squared-norm fraction ($\rho_{\mathcal{I}} = 0$), then the top-$k$ set also
achieves $\rho_k = 0$. -/
theorem topKResidualNormFrac_eq_zero_of_card_eq (x : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    {I : Finset (Fin d)} (hI : I.card = k) (hzero : residualNormFrac x I = 0) :
    topKResidualNormFrac x k = 0 :=
  le_antisymm
    (hzero ▸ topKResidualNormFrac_le x hI)
    (residualNormFrac_nonneg x (topKSet x k))

/-- If any set $\mathcal{I}$ of $k$ retained coordinates specifies $x$ completely
($x - h_{\mathcal{I}} = 0$), then the top-$k$ residual vector $x_{-k}$ is also zero. -/
theorem topKResidualVec_eq_zero_of_card_eq (x : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    {I : Finset (Fin d)} (hI : I.card = k) (hzero : residualVec x I = 0) :
    topKResidualVec x k = 0 := by
  by_cases hx : x = 0
  · subst hx
    ext i
    simp [topKResidualVec_def]
  · have hfrac_I : residualNormFrac x I = 0 :=
      (residualNormFrac_eq_zero_iff hx I).mpr hzero
    have hfrac_top : topKResidualNormFrac x k = 0 :=
      topKResidualNormFrac_eq_zero_of_card_eq x hI hfrac_I
    exact (residualNormFrac_eq_zero_iff hx (topKSet x k)).mp hfrac_top

/-- The top-$k$ remaining squared-norm fraction $\rho_k$ is nonincreasing (antitone) in $k$ on
$\{0, \ldots, d\}$ (Section 2.3). -/
theorem topKResidualNormFrac_antitone (x : EuclideanSpace ℝ (Fin d)) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ d) :
    topKResidualNormFrac x k₂ ≤ topKResidualNormFrac x k₁ := by
  have hk₁ : k₁ ≤ d := hk.trans hk₂
  have h_card₁ : (topKSet x k₁).card ≤ k₂ := by
    rw [card_topKSet x hk₁]
    exact hk
  have h_card₂ : k₂ ≤ Fintype.card (Fin d) :=
    hk₂.trans_eq (Fintype.card_fin d).symm
  obtain ⟨J, hJ_sub, hJ_card⟩ :=
    Finset.exists_superset_card_eq h_card₁ h_card₂
  have h_sum_J : ∑ i ∈ topKSet x k₁, (x i) ^ 2 ≤ ∑ i ∈ J, (x i) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun _ _ _ ↦ sq_nonneg _
  have h_sum_top : ∑ i ∈ J, (x i) ^ 2 ≤ ∑ i ∈ topKSet x k₂, (x i) ^ 2 :=
    sum_sq_le_of_isTopKSet x (isTopKSet_topKSet x hk₂) hJ_card
  rw [topKResidualNormFrac_def, topKResidualNormFrac_def, residualNormFrac_def,
    residualNormFrac_def, norm_residualVec_sq_eq_sub, norm_residualVec_sq_eq_sub]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  linarith

/-- Reduced-dimension $m = d - k$ optimality (Appendix A): when retained coordinates are removed
before rotation so that the rotation operates in dimension $m = d - k$ with normalized squared error
$\epsilon_{d - k}(c,s) \ge 0$, retaining the $k$ largest-magnitude coordinates still minimizes the
error bound $\rho_{\mathcal{I}}\,\epsilon_{d - k}(c,s)$ over all size-$k$ sets $\mathcal{I}$. -/
theorem topKResidualNormFrac_mul_reduced_dim_le (x : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    {I : Finset (Fin d)} (hI : I.card = k) (eps_dim : ℕ → ℝ)
    (heps : 0 ≤ eps_dim (d - k)) :
    topKResidualNormFrac x k * eps_dim (d - k) ≤
      residualNormFrac x I * eps_dim (d - k) :=
  topKResidualNormFrac_mul_le x hI heps

end TopKRetention

/-! ### Concrete Non-Vacuity Benchmark in $\mathbb{R}^4$ -/

section Benchmark

/-- A concrete benchmark vector $x = (1, 1, 1, 4) \in \mathbb{R}^4$ with a single outlier coordinate
at index $3$. -/
noncomputable def benchmarkOutlierVec : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![1, 1, 1, 4]

@[simp, grind =]
theorem benchmarkOutlierVec_apply (i : Fin 4) :
    benchmarkOutlierVec i = (![1, 1, 1, 4] : Fin 4 → ℝ) i := by
  rfl

/-- The singleton `{3}` containing the outlier coordinate of `benchmarkOutlierVec` is the unique
top-$1$ coordinate set, and its residual norm fraction $\rho_1 = 3 / 19$ is strictly smaller than
the residual norm fraction $\rho_{\{0\}} = 18 / 19$ obtained by retaining a non-outlier
coordinate. -/
theorem benchmarkOutlierVec_topKResidualNormFrac_lt :
    IsTopKSet benchmarkOutlierVec 1 {3} ∧
      topKResidualNormFrac benchmarkOutlierVec 1 <
        residualNormFrac benchmarkOutlierVec {0} := by
  have h_top : IsTopKSet benchmarkOutlierVec 1 {3} := by
    refine ⟨Finset.card_singleton 3, ?_⟩
    intro i hi j hj
    fin_cases i <;> simp at hi
    fin_cases j <;> first | contradiction | norm_num [benchmarkOutlierVec]
  refine ⟨h_top, ?_⟩
  rw [topKResidualNormFrac_eq_of_isTopKSet benchmarkOutlierVec h_top]
  have h_norm_sq : ‖benchmarkOutlierVec‖ ^ 2 = 19 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    norm_num [benchmarkOutlierVec]
  have h_res3 : residualNormFrac benchmarkOutlierVec {3} = 3 / 19 := by
    rw [residualNormFrac_def, norm_residualVec_sq_eq_sub, h_norm_sq, Finset.sum_singleton]
    norm_num [benchmarkOutlierVec]
  have h_res0 : residualNormFrac benchmarkOutlierVec {0} = 18 / 19 := by
    rw [residualNormFrac_def, norm_residualVec_sq_eq_sub, h_norm_sq, Finset.sum_singleton]
    norm_num [benchmarkOutlierVec]
  rw [h_res3, h_res0]
  norm_num

end Benchmark

end Papers.arxiv_2609_36032

end
