module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torey Hilbert, "Predictive Inference via
   Kernel Density Estimates", arXiv:2605.14008 (v1), https://arxiv.org/abs/2605.14008. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Characteristic Function Infinite Products for Kernel Density Processes

This module formalizes Appendix 1 of T. Hilbert,
*Predictive Inference via Kernel Density Estimates* (`arXiv:2605.14008v1`), together with the
deterministic infinite-product multipliers $a_n(t)$, $b_n(t)$, $c_n(t)$, $\tilde{a}_n(t)$, and
$\tilde{c}_n(t)$ used in the characteristic-function martingale arguments of Sections 3.4 and 3.5.

## Main declarations

- `Papers.arxiv_2605_14008.kdeFactor`: the factor
  $a_k(t) = \frac{\phi_K(h_k t)}{k+1} + \frac{k}{k+1}$.
- `Papers.arxiv_2605_14008.recursiveFactor`: the factor
  $\tilde{a}_k(t) = \frac{\phi_K(h_{k+1} t)}{k+1} + \frac{k}{k+1}$ (Section 3.5).
- `Papers.arxiv_2605_14008.kdeTransitionFactor`: the step factor
  $b_n(t) = a_n(t) \frac{\phi_K(h_{n+1} t)}{\phi_K(h_n t)}$ (Section 3.4).
- `Papers.arxiv_2605_14008.kdeTailProd`, `Papers.arxiv_2605_14008.kdeMultiplier`:
  the tail product $\prod_{k=n}^\infty a_k(t)$ and martingale multiplier
  $c_n(t) = \left(\prod_{k=n}^\infty a_k(t)\right) / \phi_K(h_n t)$ (Section 3.4).
- `Papers.arxiv_2605_14008.recursiveMultiplier`:
  the tail product $\tilde{c}_n(t) = \prod_{k=n}^\infty \tilde{a}_k(t)$ (Section 3.5).
- `Papers.arxiv_2605_14008.norm_charFun_sub_one_le`: first-moment Lipschitz bound
  $\|\phi_K(s) - 1\| \le \|s\| \int \|x\| \, dK(x)$.
- `Papers.arxiv_2605_14008.summable_norm_kdeFactor_sub_one`: summability of
  $\sum_{k=0}^\infty \|a_k(t) - 1\|$ under polynomial bandwidth decay $h_n \le C n^{-\delta}$.
- `Papers.arxiv_2605_14008.exists_kdeTailProd_ne_zero`,
  `exists_tprod_kdeFactor_ne_zero`: Appendix 1 Lemma 1, showing that there exists $N$ such that
  for all
  $n \ge N$, $\prod_{k=n}^\infty \left(\frac{\phi_K(h_k t)}{k+1} + \frac{k}{k+1}\right) \ne 0$.
- `Papers.arxiv_2605_14008.tendsto_kdeTailProd_one`,
  `Papers.arxiv_2605_14008.tendsto_kdeMultiplier_one`,
  `Papers.arxiv_2605_14008.tendsto_recursiveMultiplier_one`: convergence of the tail products
  and martingale multipliers to $1$ as $n \to \infty$.

## Source correspondence

- `main.tex` (`arXiv:2605.14008v1`):
  - Appendix 1, Lemma 1 (`\label{lem-product}`, lines 329–344):
    `Papers.arxiv_2605_14008.exists_tprod_kdeFactor_ne_zero` and
    `Papers.arxiv_2605_14008.exists_kdeTailProd_ne_zero`.
  - Section 3.4 (lines 226–238): `Papers.arxiv_2605_14008.kdeFactor`,
    `Papers.arxiv_2605_14008.kdeTransitionFactor`, `Papers.arxiv_2605_14008.kdeMultiplier`,
    `Papers.arxiv_2605_14008.kdeMultiplier_succ_mul_transitionFactor`,
    `Papers.arxiv_2605_14008.tendsto_kdeMultiplier_one`.
  - Section 3.5 (lines 253–264): `Papers.arxiv_2605_14008.recursiveFactor`,
    `Papers.arxiv_2605_14008.recursiveMultiplier`,
    `Papers.arxiv_2605_14008.recursiveMultiplier_eq_mul_succ`,
    `Papers.arxiv_2605_14008.tendsto_recursiveMultiplier_one`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Complex Filter
open scoped Topology RealInnerProductSpace ENNReal

namespace Papers.arxiv_2605_14008

section Definitions

variable {E : Type*} [Inner ℝ E] [SMul ℝ E] [MeasurableSpace E]

/-- The deterministic characteristic-function factor
$a_k(t) = \frac{\phi_K(h_k t)}{k + 1} + \frac{k}{k + 1}$ from Section 3.4 and Appendix 1. -/
noncomputable def kdeFactor (K : Measure E) (h : ℕ → ℝ) (t : E) (k : ℕ) : ℂ :=
  charFun K (h k • t) / (k + 1 : ℂ) + (k : ℂ) / (k + 1 : ℂ)

theorem kdeFactor_def (K : Measure E) (h : ℕ → ℝ) (t : E) (k : ℕ) :
    kdeFactor K h t k = charFun K (h k • t) / (k + 1 : ℂ) + (k : ℂ) / (k + 1 : ℂ) := by
  rfl

/-- The deterministic characteristic-function factor
$\tilde{a}_k(t) = \frac{\phi_K(h_{k+1} t)}{k + 1} + \frac{k}{k + 1}$ for the recursive kernel
process from Section 3.5. -/
noncomputable def recursiveFactor (K : Measure E) (h : ℕ → ℝ) (t : E) (k : ℕ) : ℂ :=
  charFun K (h (k + 1) • t) / (k + 1 : ℂ) + (k : ℂ) / (k + 1 : ℂ)

theorem recursiveFactor_def (K : Measure E) (h : ℕ → ℝ) (t : E) (k : ℕ) :
    recursiveFactor K h t k =
      charFun K (h (k + 1) • t) / (k + 1 : ℂ) + (k : ℂ) / (k + 1 : ℂ) := by
  rfl

/-- The recursive factor $\tilde{a}_k(t)$ equals `kdeFactor` with the shifted bandwidth sequence
$k \mapsto h_{k+1}$. -/
@[simp]
theorem recursiveFactor_eq_kdeFactor_shift (K : Measure E) (h : ℕ → ℝ) (t : E) (k : ℕ) :
    recursiveFactor K h t k = kdeFactor K (fun m ↦ h (m + 1)) t k := by
  rfl

/-- The one-step transition multiplier
$b_n(t) = a_n(t) \frac{\phi_K(h_{n+1} t)}{\phi_K(h_n t)}$ for the KDE characteristic function
recurrence $\mathbb{E}[\phi_{n+1}(t) \mid \mathcal{F}_n] = b_n(t) \phi_n(t)$ in Section 3.4. -/
noncomputable def kdeTransitionFactor (K : Measure E) (h : ℕ → ℝ) (t : E) (n : ℕ) : ℂ :=
  kdeFactor K h t n * (charFun K (h (n + 1) • t) / charFun K (h n • t))

theorem kdeTransitionFactor_def (K : Measure E) (h : ℕ → ℝ) (t : E) (n : ℕ) :
    kdeTransitionFactor K h t n =
      kdeFactor K h t n * (charFun K (h (n + 1) • t) / charFun K (h n • t)) := by
  rfl

/-- The tail infinite product $\prod_{k=n}^\infty a_k(t) = \prod_{j=0}^\infty a_{j+n}(t)$ from
Appendix 1 and Section 3.4. -/
noncomputable def kdeTailProd (K : Measure E) (h : ℕ → ℝ) (t : E) (n : ℕ) : ℂ :=
  ∏' j : ℕ, kdeFactor K h t (j + n)

theorem kdeTailProd_def (K : Measure E) (h : ℕ → ℝ) (t : E) (n : ℕ) :
    kdeTailProd K h t n = ∏' j : ℕ, kdeFactor K h t (j + n) := by
  rfl

/-- The martingale normalizing multiplier
$c_n(t) = \left(\prod_{k=n}^\infty a_k(t)\right) \frac{1}{\phi_K(h_n t)}$ for the KDE
characteristic function from Section 3.4. -/
noncomputable def kdeMultiplier (K : Measure E) (h : ℕ → ℝ) (t : E) (n : ℕ) : ℂ :=
  kdeTailProd K h t n / charFun K (h n • t)

theorem kdeMultiplier_def (K : Measure E) (h : ℕ → ℝ) (t : E) (n : ℕ) :
    kdeMultiplier K h t n = kdeTailProd K h t n / charFun K (h n • t) := by
  rfl

/-- The martingale normalizing multiplier
$\tilde{c}_n(t) = \prod_{k=n}^\infty \tilde{a}_k(t) = \prod_{j=0}^\infty \tilde{a}_{j+n}(t)$
for the recursive characteristic function from Section 3.5. -/
noncomputable def recursiveMultiplier (K : Measure E) (h : ℕ → ℝ) (t : E) (n : ℕ) : ℂ :=
  ∏' j : ℕ, recursiveFactor K h t (j + n)

theorem recursiveMultiplier_def (K : Measure E) (h : ℕ → ℝ) (t : E) (n : ℕ) :
    recursiveMultiplier K h t n = ∏' j : ℕ, recursiveFactor K h t (j + n) := by
  rfl

/-- The recursive multiplier $\tilde{c}_n(t)$ equals `kdeTailProd` with the shifted bandwidth
sequence $m \mapsto h_{m+1}$. -/
@[simp]
theorem recursiveMultiplier_eq_kdeTailProd_shift (K : Measure E) (h : ℕ → ℝ) (t : E) (n : ℕ) :
    recursiveMultiplier K h t n = kdeTailProd K (fun m ↦ h (m + 1)) t n := by
  rfl

end Definitions

section AlgebraicEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Algebraic identity $a_k(t) - 1 = \frac{\phi_K(h_k t) - 1}{k + 1}$. -/
theorem kdeFactor_sub_one (K : Measure E) (h : ℕ → ℝ) (t : E) (k : ℕ) :
    kdeFactor K h t k - 1 = (charFun K (h k • t) - 1) / (k + 1 : ℂ) := by
  have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [kdeFactor_def]
  field_simp [hk]
  ring

/-- Writing $a_k(t)$ in the form $1 + \frac{\phi_K(h_k t) - 1}{k + 1}$. -/
theorem kdeFactor_eq_one_add (K : Measure E) (h : ℕ → ℝ) (t : E) (k : ℕ) :
    kdeFactor K h t k = 1 + (charFun K (h k • t) - 1) / (k + 1 : ℂ) := by
  rw [← kdeFactor_sub_one, add_sub_cancel]

/-- For any probability measure $K$, each factor $a_k(t)$ has complex norm at most $1$. -/
theorem norm_kdeFactor_le_one (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (t : E) (k : ℕ) :
    ‖kdeFactor K h t k‖ ≤ 1 := by
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnorm_denom : ‖(k + 1 : ℂ)‖ = (k : ℝ) + 1 := by
    rw [show (k + 1 : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hkpos.le]
  have hnorm_num : ‖(k : ℂ)‖ = (k : ℝ) := Complex.norm_natCast k
  calc ‖kdeFactor K h t k‖
      ≤ ‖charFun K (h k • t) / (k + 1 : ℂ)‖ + ‖(k : ℂ) / (k + 1 : ℂ)‖ :=
        norm_add_le _ _
    _ = (‖charFun K (h k • t)‖ + (k : ℝ)) / ((k : ℝ) + 1) := by
        rw [norm_div, norm_div, hnorm_denom, hnorm_num, add_div]
    _ ≤ (1 + (k : ℝ)) / ((k : ℝ) + 1) := by
        gcongr
        exact norm_charFun_le_one _
    _ = 1 := by
        rw [add_comm (1 : ℝ), div_self hkpos.ne']

/-- For any probability measure $K$ and index $k \in \mathbb{N}$,
$\|a_k(t)\| \ge \frac{k - 1}{k + 1}$. In particular, $a_k(t) \ne 0$ for all $k \ge 2$. -/
theorem norm_kdeFactor_ge (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (t : E) (k : ℕ) :
    ((k : ℝ) - 1) / ((k : ℝ) + 1) ≤ ‖kdeFactor K h t k‖ := by
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnorm_denom : ‖(k + 1 : ℂ)‖ = (k : ℝ) + 1 := by
    rw [show (k + 1 : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hkpos.le]
  have hnorm_num : ‖(k : ℂ)‖ = (k : ℝ) := Complex.norm_natCast k
  calc ((k : ℝ) - 1) / ((k : ℝ) + 1)
      ≤ ((k : ℝ) - ‖charFun K (h k • t)‖) / ((k : ℝ) + 1) := by
        gcongr
        exact norm_charFun_le_one _
    _ = ‖(k : ℂ) / (k + 1 : ℂ)‖ - ‖charFun K (h k • t) / (k + 1 : ℂ)‖ := by
        rw [norm_div, norm_div, hnorm_denom, hnorm_num, sub_div]
    _ ≤ ‖(k : ℂ) / (k + 1 : ℂ) + charFun K (h k • t) / (k + 1 : ℂ)‖ := by
        simpa [sub_eq_add_neg] using
          norm_sub_norm_le ((k : ℂ) / (k + 1 : ℂ)) (-(charFun K (h k • t) / (k + 1 : ℂ)))
    _ = ‖kdeFactor K h t k‖ := by
        rw [kdeFactor_def, add_comm]

/-- For any probability measure $K$ and index $k \ge 2$, the factor $a_k(t)$ is automatically
nonzero. -/
theorem kdeFactor_ne_zero_of_two_le (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (t : E) {k : ℕ} (hk : 2 ≤ k) :
    kdeFactor K h t k ≠ 0 := by
  rw [← norm_pos_iff]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpos : (0 : ℝ) < ((k : ℝ) - 1) / ((k : ℝ) + 1) := by
    refine div_pos (by linarith) (by linarith)
  exact hpos.trans_le (norm_kdeFactor_ge K h t k)

/-- Every tail product $\prod_{k=n}^\infty a_k(t)$ has norm at most $1$. -/
theorem norm_kdeTailProd_le_one (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (t : E) (n : ℕ) :
    ‖kdeTailProd K h t n‖ ≤ 1 := by
  rw [kdeTailProd_def]
  by_cases hm : Multipliable (fun j : ℕ ↦ kdeFactor K h t (j + n))
  · refine le_of_tendsto' hm.hasProd.norm (fun s ↦ ?_)
    exact (Finset.norm_prod_le s _).trans
      (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
        (fun j _ ↦ norm_kdeFactor_le_one K h t (j + n)))
  · rw [tprod_eq_one_of_not_multipliable hm, norm_one]

/-- Every recursive multiplier $\tilde{c}_n(t)$ has norm at most $1$
(Section 3.5, line 263). -/
theorem norm_recursiveMultiplier_le_one (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (t : E) (n : ℕ) :
    ‖recursiveMultiplier K h t n‖ ≤ 1 := by
  rw [recursiveMultiplier_eq_kdeTailProd_shift]
  exact norm_kdeTailProd_le_one K (fun m ↦ h (m + 1)) t n

end AlgebraicEstimates

section BorelEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- First-moment Lipschitz bound on the characteristic function of a probability measure:
$\|\phi_K(s) - 1\| \le \|s\| \int \|x\| \, dK(x)$. -/
theorem norm_charFun_sub_one_le (K : Measure E) [IsProbabilityMeasure K]
    (hK : Integrable (fun x : E ↦ ‖x‖) K) (s : E) :
    ‖charFun K s - 1‖ ≤ ‖s‖ * ∫ x, ‖x‖ ∂K := by
  have hint_exp : Integrable (fun x : E ↦ cexp (⟪x, s⟫ * I)) K :=
    BoundedContinuousFunction.integrable K (BoundedContinuousFunction.innerProbChar s)
  have hsub : charFun K s - 1 = ∫ x, (cexp (⟪x, s⟫ * I) - 1) ∂K := by
    rw [charFun_apply, integral_sub hint_exp (integrable_const (1 : ℂ)), integral_const,
      probReal_univ, one_smul]
  have hpoint (x : E) : ‖cexp (⟪x, s⟫ * I) - 1‖ ≤ ‖s‖ * ‖x‖ := by
    calc ‖cexp (⟪x, s⟫ * I) - 1‖
        = ‖cexp (I * (⟪x, s⟫ : ℂ)) - 1‖ := by rw [mul_comm]
      _ ≤ ‖⟪x, s⟫‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ ≤ ‖x‖ * ‖s‖ := norm_inner_le_norm x s
      _ = ‖s‖ * ‖x‖ := mul_comm _ _
  rw [hsub]
  calc ‖∫ x, (cexp (⟪x, s⟫ * I) - 1) ∂K‖
      ≤ ∫ x, ‖cexp (⟪x, s⟫ * I) - 1‖ ∂K := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖s‖ * ‖x‖ ∂K := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hK.const_mul ‖s‖)
          (ae_of_all _ hpoint)
    _ = ‖s‖ * ∫ x, ‖x‖ ∂K := integral_const_mul _ _

/-- Pointwise upper bound on $\|a_k(t) - 1\|$ in terms of $|h_k| \|t\| \int \|x\| \, dK(x)$. -/
theorem norm_kdeFactor_sub_one_le (K : Measure E) [IsProbabilityMeasure K]
    (hK : Integrable (fun x : E ↦ ‖x‖) K) (h : ℕ → ℝ) (t : E) (k : ℕ) :
    ‖kdeFactor K h t k - 1‖ ≤ (|h k| * ‖t‖ * ∫ x, ‖x‖ ∂K) / ((k : ℝ) + 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnorm_denom : ‖(k + 1 : ℂ)‖ = (k : ℝ) + 1 := by
    rw [show (k + 1 : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hkpos.le]
  rw [kdeFactor_sub_one, norm_div, hnorm_denom]
  gcongr
  calc ‖charFun K (h k • t) - 1‖
      ≤ ‖h k • t‖ * ∫ x, ‖x‖ ∂K := norm_charFun_sub_one_le K hK (h k • t)
    _ = |h k| * ‖t‖ * ∫ x, ‖x‖ ∂K := by
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]

/-- Under polynomial bandwidth decay $|h_n| \le C n^{-\delta}$ ($\delta > 0$) and finite first
moment $\int \|x\| \, dK(x) < \infty$, the series $\sum_{k=0}^\infty \|a_k(t) - 1\|$ converges
(Appendix 1, proof of Lemma 1). -/
theorem summable_norm_kdeFactor_sub_one (K : Measure E) [IsProbabilityMeasure K]
    (hK : Integrable (fun x : E ↦ ‖x‖) K) {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ (-δ)) (t : E) :
    Summable (fun k : ℕ ↦ ‖kdeFactor K h t k - 1‖) := by
  rw [← summable_nat_add_iff 1]
  have hM0 : 0 ≤ ∫ x, ‖x‖ ∂K := integral_nonneg fun _ ↦ norm_nonneg _
  have h_pseries : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(1 + δ))) := by
    have hs : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(1 + δ))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact (summable_nat_add_iff 1).mpr hs
  refine (h_pseries.mul_left (C * ‖t‖ * ∫ x, ‖x‖ ∂K)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
  have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hnum_nonneg : 0 ≤ |h (k + 1)| * ‖t‖ * ∫ x, ‖x‖ ∂K :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hM0
  calc ‖kdeFactor K h t (k + 1) - 1‖
      ≤ (|h (k + 1)| * ‖t‖ * ∫ x, ‖x‖ ∂K) / (((k + 1 : ℕ) : ℝ) + 1) :=
        norm_kdeFactor_sub_one_le K hK h t (k + 1)
    _ ≤ (|h (k + 1)| * ‖t‖ * ∫ x, ‖x‖ ∂K) / ((k + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hnum_nonneg hk_pos (by linarith)
    _ ≤ (C * ((k + 1 : ℕ) : ℝ) ^ (-δ) * ‖t‖ * ∫ x, ‖x‖ ∂K) / ((k + 1 : ℕ) : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hk_pos.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hh (k + 1) hk1) (norm_nonneg _)) hM0
    _ = (C * ‖t‖ * ∫ x, ‖x‖ ∂K) * (((k + 1 : ℕ) : ℝ) ^ (-δ) * ((k + 1 : ℕ) : ℝ)⁻¹) := by
        ring
    _ = (C * ‖t‖ * ∫ x, ‖x‖ ∂K) * ((k + 1 : ℕ) : ℝ) ^ (-(1 + δ)) := by
        congr 1
        rw [← Real.rpow_neg_one ((k + 1 : ℕ) : ℝ), ← Real.rpow_add hk_pos]
        ring_nf

/-- For every $n \in \mathbb{N}$, the shifted factor sequence $j \mapsto a_{j+n}(t)$ is
multipliable. -/
theorem multipliable_kdeFactor_add (K : Measure E) [IsProbabilityMeasure K]
    (hK : Integrable (fun x : E ↦ ‖x‖) K) {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ (-δ)) (t : E) (n : ℕ) :
    Multipliable (fun j : ℕ ↦ kdeFactor K h t (j + n)) := by
  have hsum : Summable (fun j : ℕ ↦ ‖kdeFactor K h t (j + n) - 1‖) :=
    (summable_nat_add_iff n).mpr (summable_norm_kdeFactor_sub_one K hK hδ hh t)
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum

/-- One-step multiplicative recurrence for the tail product:
$\prod_{k=n}^\infty a_k(t) = a_n(t) \prod_{k=n+1}^\infty a_k(t)$. -/
theorem kdeTailProd_eq_mul_succ (K : Measure E) [IsProbabilityMeasure K]
    (hK : Integrable (fun x : E ↦ ‖x‖) K) {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ (-δ)) (t : E) (n : ℕ) :
    kdeTailProd K h t n = kdeFactor K h t n * kdeTailProd K h t (n + 1) := by
  rw [kdeTailProd_def, kdeTailProd_def]
  have hfun : (fun j : ℕ ↦ kdeFactor K h t (j + 1 + n)) =
      (fun j : ℕ ↦ kdeFactor K h t (j + (n + 1))) := by
    funext j
    rw [Nat.add_right_comm j 1 n, Nat.add_assoc j n 1]
  have hm : Multipliable (fun j : ℕ ↦ kdeFactor K h t (j + 1 + n)) := by
    rw [hfun]
    exact multipliable_kdeFactor_add K hK hδ hh t (n + 1)
  have hstep := tprod_eq_zero_mul' (f := fun j : ℕ ↦ kdeFactor K h t (j + n)) hm
  rw [zero_add, hfun] at hstep
  exact hstep

/-- For every $n \ge 2$, the tail infinite product
$\prod_{k=n}^\infty \left(\frac{\phi_K(h_k t)}{k+1} + \frac{k}{k+1}\right)$ is nonzero. -/
theorem kdeTailProd_ne_zero_of_two_le (K : Measure E) [IsProbabilityMeasure K]
    (hK : Integrable (fun x : E ↦ ‖x‖) K) {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ (-δ)) (t : E) {n : ℕ} (hn : 2 ≤ n) :
    kdeTailProd K h t n ≠ 0 := by
  rw [kdeTailProd_def]
  have hsum : Summable (fun j : ℕ ↦ ‖kdeFactor K h t (j + n) - 1‖) :=
    (summable_nat_add_iff n).mpr (summable_norm_kdeFactor_sub_one K hK hδ hh t)
  have hne : ∀ j : ℕ, 1 + (kdeFactor K h t (j + n) - 1) ≠ 0 := by
    intro j
    rw [add_sub_cancel]
    exact kdeFactor_ne_zero_of_two_le K h t (by omega)
  simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable hne hsum

/-- **Lemma 1** (`\label{lem-product}`, measure version):
If $0 \le h_n \le C n^{-\delta}$ ($\delta > 0$) and $\int \|x\| \, dK(x) < \infty$, then for every
$t \in E$ there exists $N$ such that for all $n \ge N$,
$\prod_{k=n}^\infty \left(\frac{\phi_K(h_k t)}{k+1} + \frac{k}{k+1}\right) \ne 0$. -/
theorem exists_kdeTailProd_ne_zero (K : Measure E) [IsProbabilityMeasure K]
    (hK : Integrable (fun x : E ↦ ‖x‖) K) {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ h n)
    (hh : ∀ n : ℕ, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ)) (t : E) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, kdeTailProd K h t n ≠ 0 := by
  have habs : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ (-δ) := fun n hn ↦ by
    rw [abs_of_nonneg (hh0 n hn)]
    exact hh n hn
  exact ⟨2, by omega, fun n hn ↦ kdeTailProd_ne_zero_of_two_le K hK hδ habs t hn⟩

/-- **Lemma 1** (`\label{lem-product}`, random-variable version matching
Appendix 1):
Suppose $0 \le h_n \le C n^{-\delta}$ ($\delta > 0$) and $W \sim K$ has
$\mathbb{E}[\|W\|] < \infty$. Then for every $t \in E$ there exists $N$ such that for all
$n \ge N$, $\prod_{k=n}^\infty \left(\frac{\phi_K(h_k t)}{k+1} + \frac{k}{k+1}\right) \ne 0$. -/
theorem exists_tprod_kdeFactor_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → E} {K : Measure E} [IsProbabilityMeasure K] (hW_law : HasLaw W K P)
    (hW_int : Integrable (fun ω ↦ ‖W ω‖) P) {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ h n)
    (hh : ∀ n : ℕ, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ)) (t : E) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      (∏' j : ℕ, (charFun K (h (j + n) • t) / ((j + n : ℕ) + 1 : ℂ) +
        ((j + n : ℕ) : ℂ) / ((j + n : ℕ) + 1 : ℂ))) ≠ 0 := by
  have hK_int : Integrable (fun x : E ↦ ‖x‖) K := by
    rw [← hW_law.map_eq,
      integrable_map_measure measurable_norm.aestronglyMeasurable hW_law.aemeasurable]
    exact hW_int
  exact exists_kdeTailProd_ne_zero K hK_int hδ hh0 hh t

/-- As $n \to \infty$, the tail infinite product
$\prod_{k=n}^\infty a_k(t) = \prod_{j=0}^\infty a_{j+n}(t)$ converges to $1$. -/
theorem tendsto_kdeTailProd_one (K : Measure E) [IsProbabilityMeasure K]
    (hK : Integrable (fun x : E ↦ ‖x‖) K) {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ (-δ)) (t : E) :
    Tendsto (fun n : ℕ ↦ kdeTailProd K h t n) atTop (𝓝 1) := by
  have h2 : kdeTailProd K h t 2 ≠ 0 := kdeTailProd_ne_zero_of_two_le K hK hδ hh t le_rfl
  have hm2 : Multipliable (fun j : ℕ ↦ kdeFactor K h t (j + 2)) :=
    multipliable_kdeFactor_add K hK hδ hh t 2
  have hsplit : ∀ m : ℕ,
      kdeTailProd K h t 2 =
        (∏ i ∈ Finset.range m, kdeFactor K h t (i + 2)) * kdeTailProd K h t (m + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih, kdeTailProd_eq_mul_succ K hK hδ hh t (m + 2), ← mul_assoc, ← Finset.prod_range_succ,
        Nat.add_right_comm m 1 2]
  have h_eq : (fun m : ℕ ↦ kdeTailProd K h t (m + 2)) =
      (fun m : ℕ ↦ kdeTailProd K h t 2 / ∏ i ∈ Finset.range m, kdeFactor K h t (i + 2)) := by
    funext m
    have hprod_ne : (∏ i ∈ Finset.range m, kdeFactor K h t (i + 2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ kdeFactor_ne_zero_of_two_le K h t (by omega)
    rw [eq_div_iff hprod_ne, mul_comm, ← hsplit m]
  rw [← tendsto_add_atTop_iff_nat 2, h_eq]
  have hdiv :=
    (tendsto_const_nhds (x := kdeTailProd K h t 2)).div hm2.hasProd.tendsto_prod_nat h2
  rw [← kdeTailProd_def, div_self h2] at hdiv
  exact hdiv

/-- Shifted bandwidth bound $|h_{n+1}| \le C n^{-\delta}$ from $|h_n| \le C n^{-\delta}$. -/
private theorem shifted_bandwidth_bound {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ (-δ)) :
    ∀ n : ℕ, 1 ≤ n → |h (n + 1)| ≤ C * (n : ℝ) ^ (-δ) := by
  intro n hn
  have hC0 : 0 ≤ C := by
    have h1 := hh 1 le_rfl
    rw [Nat.cast_one, Real.one_rpow, mul_one] at h1
    exact (abs_nonneg (h 1)).trans h1
  calc |h (n + 1)|
      ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-δ) := hh (n + 1) (by omega)
    _ ≤ C * (n : ℝ) ^ (-δ) := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.le_succ n)
          (by linarith)

/-- For every $n \ge 2$, the recursive multiplier
$\tilde{c}_n(t) = \prod_{k=n}^\infty \tilde{a}_k(t)$ is nonzero (Section 3.5, line 263). -/
theorem recursiveMultiplier_ne_zero_of_two_le (K : Measure E) [IsProbabilityMeasure K]
    (hK : Integrable (fun x : E ↦ ‖x‖) K) {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ (-δ)) (t : E) {n : ℕ} (hn : 2 ≤ n) :
    recursiveMultiplier K h t n ≠ 0 := by
  rw [recursiveMultiplier_eq_kdeTailProd_shift]
  exact kdeTailProd_ne_zero_of_two_le K hK hδ (shifted_bandwidth_bound hδ hh) t hn

/-- One-step multiplicative recurrence for the recursive martingale multiplier $\tilde{c}_n(t)$:
$\tilde{c}_n(t) = \tilde{a}_n(t) \tilde{c}_{n+1}(t)$ (Section 3.5, line 261). -/
theorem recursiveMultiplier_eq_mul_succ (K : Measure E) [IsProbabilityMeasure K]
    (hK : Integrable (fun x : E ↦ ‖x‖) K) {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ (-δ)) (t : E) (n : ℕ) :
    recursiveMultiplier K h t n =
      recursiveFactor K h t n * recursiveMultiplier K h t (n + 1) := by
  simpa only [recursiveMultiplier_eq_kdeTailProd_shift, recursiveFactor_eq_kdeFactor_shift] using
    kdeTailProd_eq_mul_succ K hK hδ (shifted_bandwidth_bound hδ hh) t n

/-- As $n \to \infty$, the recursive martingale multiplier $\tilde{c}_n(t)$ converges to $1$
(Section 3.5, line 263). -/
theorem tendsto_recursiveMultiplier_one (K : Measure E) [IsProbabilityMeasure K]
    (hK : Integrable (fun x : E ↦ ‖x‖) K) {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ (-δ)) (t : E) :
    Tendsto (fun n : ℕ ↦ recursiveMultiplier K h t n) atTop (𝓝 1) := by
  simpa only [recursiveMultiplier_eq_kdeTailProd_shift] using
    tendsto_kdeTailProd_one K hK hδ (shifted_bandwidth_bound hδ hh) t

/-- One-step multiplicative recurrence for the KDE martingale multiplier $c_n(t)$:
when $\phi_K(h_{n+1} t) \ne 0$, $c_{n+1}(t) b_n(t) = c_n(t)$ (Section 3.4, line 235). -/
theorem kdeMultiplier_succ_mul_transitionFactor (K : Measure E) [IsProbabilityMeasure K]
    (hK : Integrable (fun x : E ↦ ‖x‖) K) {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ (-δ)) (t : E) {n : ℕ}
    (hcf : charFun K (h (n + 1) • t) ≠ 0) :
    kdeMultiplier K h t (n + 1) * kdeTransitionFactor K h t n = kdeMultiplier K h t n := by
  rw [kdeMultiplier_def, kdeMultiplier_def, kdeTransitionFactor_def,
    kdeTailProd_eq_mul_succ K hK hδ hh t n]
  field_simp [hcf]

end BorelEstimates

section ContinuityEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- If $|h_n| \le C n^{-\delta}$ with $\delta > 0$, then $h_n \to 0$ as $n \to \infty$. -/
theorem tendsto_bandwidth_zero {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ (-δ)) :
    Tendsto h atTop (𝓝 0) := by
  have h_rpow : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-δ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using h0.const_mul C
  refine squeeze_zero_norm' ?_ h_rpow
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [Real.norm_eq_abs] using hh n hn

/-- As $n \to \infty$, $\phi_K(h_n t) \to 1$. -/
theorem tendsto_charFun_bandwidth_smul_one (K : Measure E) [IsProbabilityMeasure K]
    {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ (-δ)) (t : E) :
    Tendsto (fun n : ℕ ↦ charFun K (h n • t)) atTop (𝓝 1) := by
  have h_smul : Tendsto (fun n : ℕ ↦ h n • t) atTop (𝓝 (0 : E)) := by
    simpa only [zero_smul] using (tendsto_bandwidth_zero hδ hh).smul_const t
  have h_zero : charFun K (0 : E) = 1 := by simp
  rw [← h_zero]
  exact continuous_charFun.continuousAt.tendsto.comp h_smul

/-- There exists $N \ge 2$ such that for all $n \ge N$, $\phi_K(h_n t) \ne 0$,
$\prod_{k=n}^\infty a_k(t) \ne 0$, and $c_n(t) \ne 0$ (Section 3.4, lines 226–237). -/
theorem exists_kdeMultiplier_ne_zero (K : Measure E) [IsProbabilityMeasure K]
    (hK : Integrable (fun x : E ↦ ‖x‖) K) {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ (-δ)) (t : E) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
      charFun K (h n • t) ≠ 0 ∧ kdeTailProd K h t n ≠ 0 ∧ kdeMultiplier K h t n ≠ 0 ∧
      ‖kdeMultiplier K h t n‖ ≤ 2 := by
  have h_tend : Tendsto (fun n : ℕ ↦ ‖charFun K (h n • t)‖) atTop (𝓝 1) := by
    simpa only [norm_one] using (tendsto_charFun_bandwidth_smul_one K hδ hh t).norm
  have hev : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < ‖charFun K (h n • t)‖ :=
    h_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max 2 N₀, le_max_left 2 N₀, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 N₀).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_right 2 N₀).trans hn
  have hnorm_ge : (1 / 2 : ℝ) ≤ ‖charFun K (h n • t)‖ := (hN₀ n hnN₀).le
  have hcf_ne : charFun K (h n • t) ≠ 0 := by
    rw [← norm_pos_iff]
    linarith
  have htail_ne : kdeTailProd K h t n ≠ 0 := kdeTailProd_ne_zero_of_two_le K hK hδ hh t hn2
  refine ⟨hcf_ne, htail_ne, div_ne_zero htail_ne hcf_ne, ?_⟩
  rw [kdeMultiplier_def, norm_div]
  calc ‖kdeTailProd K h t n‖ / ‖charFun K (h n • t)‖
      ≤ 1 / (1 / 2 : ℝ) :=
        div_le_div₀ zero_le_one (norm_kdeTailProd_le_one K h t n) (by norm_num) hnorm_ge
    _ = 2 := by norm_num

/-- As $n \to \infty$, the KDE martingale multiplier $c_n(t)$ converges to $1$
(Section 3.4, line 237). -/
theorem tendsto_kdeMultiplier_one (K : Measure E) [IsProbabilityMeasure K]
    (hK : Integrable (fun x : E ↦ ‖x‖) K) {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ (-δ)) (t : E) :
    Tendsto (fun n : ℕ ↦ kdeMultiplier K h t n) atTop (𝓝 1) := by
  have hdiv :=
    Tendsto.div (tendsto_kdeTailProd_one K hK hδ hh t)
      (tendsto_charFun_bandwidth_smul_one K hδ hh t) one_ne_zero
  rw [div_one] at hdiv
  exact hdiv

end ContinuityEstimates

end Papers.arxiv_2605_14008
