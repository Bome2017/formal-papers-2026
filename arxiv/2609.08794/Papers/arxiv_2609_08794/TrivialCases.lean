module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Virginia Worf, "MA(1)
   processes with Laplace innovations conditioned to stay positive", arXiv:2609.08794v1,
   https://arxiv.org/abs/2609.08794v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08794.PosThetaSmall
public import Papers.arxiv_2609_08794.PosThetaLarge
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Trivial, Degenerate, and Boundary Cases

Formalizes Theorems 1.1(iv)–(v), Theorems 1.2(iv)–(v), the degenerate boundary case $\theta = 1$,
and Section 5 (The trivial cases) of `arXiv:2609.08794`, all under standard Lean axioms:

- **Case (v): $\theta = 0$, $\xi \in [0, 1)$, $\Omega = \mathbb{R}$** (plus boundary $\xi = 1$):
  exact persistence formulas $p_n^{\xi, y}(0) = p_n^\xi(0) = (1 - \xi)^n$, right eigenfunction
  $h \equiv 1$ with eigenvalue $\lambda = 1 - \xi$, convergence to the limiting Markov chain
  (Theorem 1.1(v)), reduction of the limiting kernel to $\mathrm{Exp}(1)$, and uniqueness of the
  invariant probability measure $\mathrm{Exp}(1)$ (Theorem 1.2(v)).
- **Case (iv): $\theta < 0$, $\xi = 0$, $\Omega = \mathbb{R}$**:
  exact persistence formulas ($p_n^{0, y}(\theta) = 1$ for $y \ge 0$, $p_n^{0, y}(\theta) =
  e^{-\theta y}$ for $y < 0$ and $n \ge 1$, $p_n^0(\theta) = 1$), right eigenfunction
  $h(x) = \mathbf{1}_{x \ge 0} + e^{-\theta x}\mathbf{1}_{x < 0}$ with $\lambda = 1$,
  convergence to the limiting Markov chain (Theorem 1.1(iv)), and uniqueness of the invariant
  probability measure $\mathrm{Exp}(1)$ (Theorem 1.2(iv)).
- **Boundary $\theta = 1$, $\xi \in [0, 1]$**:
  exact formulas $p_n^{\xi, y}(1) = p_1^{\xi, y}(1)^n / n!$ and $p_n^\xi(1) = 1 / (n + 1)!$.
- **Superexponential boundary cases** ($0 < \theta < 1, \xi = 1$ and $\theta > 1, \xi = 0$):
  vanishing on $y \ge 0$ when $\xi = 1$, and superexponential decay $p_n / r^n \to 0$ for all
  $r > 0$ (both started for every $y \in \mathbb{R}$ and unconditional).
- **Vanishing negative-$\theta$ boundary** ($\theta < 0, \xi = 1$):
  exact formula for $n = 1$, $p_n^{1, y}(\theta) = 0$ for $n \ge 2$ and all $y \in \mathbb{R}$,
  and $p_n^1(\theta) = 0$ for $n \ge 1$.

## Source correspondence

Corresponds to Theorem `\ref{maintheorem}` (iv)–(v) (lines 212–219), the $\theta = 1$ remark
(lines 221–223), Theorem `\ref{invariant_distribution}` (iv)–(v) (lines 255–263), and Section 5
(`\label{trivialcases}`, lines 1691–1706) of `arXiv:2609.08794`.
-/

public section

namespace Papers.arxiv_2609_08794

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-! ### 1. Case (v): $\theta = 0$, $\xi \in [0, 1)$, and $\xi = 1$ -/

/-- Exact started persistence probability for $\theta = 0$ and $\xi \in [0, 1]$:
$p_n^{\xi, y}(0) = (1 - \xi)^n$ for all $y \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem persistenceProbStarted_theta_zero {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (y : ℝ) (n : ℕ) :
    persistenceProbStarted ξ 0 y n = (1 - ξ) ^ n := by
  induction n generalizing y with
  | zero => simp [persistenceProbStarted_zero hξ0 hξ1]
  | succ k ih =>
    rw [persistenceProbStarted_succ hξ0 hξ1 0 y k, zero_mul]
    have h_eq : EqOn (fun x ↦ persistenceProbStarted ξ 0 x k * laplaceDensity ξ x)
        (fun x ↦ (1 - ξ) ^ k * laplaceDensity ξ x) (Ioi 0) :=
      fun x _ ↦ by dsimp only; rw [ih x]
    rw [setIntegral_congr_fun measurableSet_Ioi h_eq, integral_const_mul,
      integral_laplaceDensity_Ioi_zero ξ, pow_succ]

/-- Exact unconditional persistence probability for $\theta = 0$ and $\xi \in [0, 1]$:
$p_n^\xi(0) = (1 - \xi)^n$ for all $n \in \mathbb{N}$. -/
theorem persistenceProb_theta_zero {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (n : ℕ) :
    persistenceProb ξ 0 n = (1 - ξ) ^ n := by
  rw [persistenceProb_eq_integral_started hξ0 hξ1 0 n]
  have h_eq : (fun y ↦ persistenceProbStarted ξ 0 y n * laplaceDensity ξ y) =
      fun y ↦ (1 - ξ) ^ n * laplaceDensity ξ y :=
    funext fun y ↦ by rw [persistenceProbStarted_theta_zero hξ0 hξ1 y n]
  rw [h_eq, integral_const_mul, integral_laplaceDensity_eq_one ξ, mul_one]

/-- At $\theta = 0$ and $\xi = 1$, $p_n^{1, y}(0) = 0$ for all $y \in \mathbb{R}$ and
$n \ge 1$. -/
theorem persistenceProbStarted_theta_zero_xi_one (y : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    persistenceProbStarted 1 0 y n = 0 := by
  rw [persistenceProbStarted_theta_zero zero_le_one le_rfl y n, sub_self,
    zero_pow (Nat.one_le_iff_ne_zero.mp hn)]

/-- At $\theta = 0$ and $\xi = 1$, $p_n^1(0) = 0$ for all $n \ge 1$. -/
theorem persistenceProb_theta_zero_xi_one {n : ℕ} (hn : 1 ≤ n) :
    persistenceProb 1 0 n = 0 := by
  rw [persistenceProb_theta_zero zero_le_one le_rfl n, sub_self,
    zero_pow (Nat.one_le_iff_ne_zero.mp hn)]

/-- Right eigenfunction $h \equiv 1$ for $\theta = 0$, $\xi \in [0, 1)$. -/
def hThetaZero (_ : ℝ) : ℝ := 1

/-- Definitional characterization of `hThetaZero`. -/
lemma hThetaZero_def : hThetaZero = fun _ : ℝ ↦ (1 : ℝ) := by
  unfold hThetaZero; rfl

@[simp]
lemma hThetaZero_apply (x : ℝ) : hThetaZero x = 1 := by
  rw [hThetaZero_def]

/-- Right eigenfunction equation for $\theta = 0$, $h \equiv 1$, and $\lambda = 1 - \xi$. -/
theorem isRightEigenfunction_theta_zero (ξ : ℝ) :
    IsRightEigenfunction 0 ξ (1 - ξ) (fun _ ↦ 1) := by
  rw [isRightEigenfunction_def]
  intro x
  rw [mul_one, zero_mul]
  simp only [one_mul, integral_laplaceDensity_Ioi_zero ξ]

/-- The reduced Doob $h$-transform kernel on $\mathbb{R}$ for $\theta = 0$, $\xi \in [0, 1)$,
$h \equiv 1$, and $\lambda = 1 - \xi$ is a Markov kernel. -/
theorem isMarkovKernel_reducedLimKernelOn_theta_zero {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    IsMarkovKernel
      (reducedLimKernelOn Set.univ MeasurableSet.univ 0 ξ (fun _ ↦ 1) (1 - ξ)) := by
  have hlam : 0 < 1 - ξ := sub_pos.mpr hξ1
  have hc : 0 < (1 - ξ)⁻¹ := inv_pos.mpr hlam
  have h1 : ∀ x : ℝ, Tendsto
      (fun n : ℕ ↦ persistenceProbStarted ξ 0 x n / ((1 - ξ)⁻¹ * (1 - ξ) ^ (n + 1)))
      atTop (𝓝 (1 : ℝ)) := fun x ↦ by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [persistenceProbStarted_theta_zero hξ0 hξ1.le x n, pow_succ',
      ← mul_assoc (1 - ξ)⁻¹ (1 - ξ) ((1 - ξ) ^ n), inv_mul_cancel₀ hlam.ne', one_mul,
      div_self (pow_ne_zero n hlam.ne')]
  have h2 : Tendsto
      (fun n : ℕ ↦ persistenceProb ξ 0 n / ((1 - ξ)⁻¹ * (1 - ξ) ^ (n + 1)))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [persistenceProb_theta_zero hξ0 hξ1.le n, pow_succ',
      ← mul_assoc (1 - ξ)⁻¹ (1 - ξ) ((1 - ξ) ^ n), inv_mul_cancel₀ hlam.ne', one_mul,
      div_self (pow_ne_zero n hlam.ne')]
  exact isMarkovKernel_reducedLimKernelOn_of_persistence_asymptotics MeasurableSet.univ
    hξ0 hξ1.le continuous_const (fun _ ↦ zero_le_one) hlam hc hc
    (fun _ _ ↦ zero_lt_one) (fun x hx ↦ False.elim (hx (Set.mem_univ x))) h1 h2

/-- Theorem 1.1(v) (`maintheorem`): for $\theta = 0$, $\xi \in [0, 1)$, and $\Omega = \mathbb{R}$,
the conditioned chain converges in finite-dimensional distributions to the time-homogeneous Markov
chain with reduced kernel built from $h \equiv 1$ and $\lambda = 1 - \xi$. -/
theorem theorem1_1_v {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    @HasLimitingCondChain Set.univ 0 ξ
      (reducedLimKernelOn Set.univ MeasurableSet.univ 0 ξ (fun _ ↦ 1) (1 - ξ))
      (isMarkovKernel_reducedLimKernelOn_theta_zero hξ0 hξ1) := by
  have hlam : 0 < 1 - ξ := sub_pos.mpr hξ1
  have hc : 0 < (1 - ξ)⁻¹ := inv_pos.mpr hlam
  have h1 : ∀ x : ℝ, Tendsto
      (fun n : ℕ ↦ persistenceProbStarted ξ 0 x n / ((1 - ξ)⁻¹ * (1 - ξ) ^ (n + 1)))
      atTop (𝓝 (1 : ℝ)) := fun x ↦ by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [persistenceProbStarted_theta_zero hξ0 hξ1.le x n, pow_succ',
      ← mul_assoc (1 - ξ)⁻¹ (1 - ξ) ((1 - ξ) ^ n), inv_mul_cancel₀ hlam.ne', one_mul,
      div_self (pow_ne_zero n hlam.ne')]
  have h2 : Tendsto
      (fun n : ℕ ↦ persistenceProb ξ 0 n / ((1 - ξ)⁻¹ * (1 - ξ) ^ (n + 1)))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [persistenceProb_theta_zero hξ0 hξ1.le n, pow_succ',
      ← mul_assoc (1 - ξ)⁻¹ (1 - ξ) ((1 - ξ) ^ n), inv_mul_cancel₀ hlam.ne', one_mul,
      div_self (pow_ne_zero n hlam.ne')]
  exact hasLimitingCondChain_of_persistence_asymptotics MeasurableSet.univ
    hξ0 hξ1.le continuous_const (fun _ ↦ zero_le_one) hlam hc hc
    (Or.inl ⟨zero_le_one, rfl⟩) (fun _ _ ↦ zero_lt_one)
    (fun x hx ↦ False.elim (hx (Set.mem_univ x))) h1 h2

/-- For $\theta = 0$ and $\xi < 1$, the reduced transition kernel from any starting point $x$
is the standard exponential distribution $\mathrm{Exp}(1)$. -/
theorem reducedLimKernel_theta_zero_eq {ξ : ℝ} (hξ1 : ξ < 1) (x : ℝ) :
    reducedLimKernel 0 ξ (fun _ ↦ 1) (1 - ξ) x = ProbabilityTheory.expMeasure 1 := by
  rw [reducedLimKernel_apply measurable_const x, TauCeti.Probability.expMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy
  simp only [mem_compl_iff, mem_singleton_iff] at hy
  rw [doobKernelDensity_def, zero_mul]
  rcases lt_or_gt_of_ne hy with hy0 | hy0
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hy0.le)),
      ProbabilityTheory.exponentialPDF_of_neg hy0]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy0 h),
      ProbabilityTheory.exponentialPDF_of_nonneg hy0.le, laplaceDensity_of_pos ξ hy0]
    have h1ξ : 1 - ξ ≠ 0 := (sub_pos.mpr hξ1).ne'
    have hval : 1 / (1 : ℝ) * (1 / (1 - ξ)) * ((1 - ξ) * Real.exp (-y)) =
        1 * Real.exp (-(1 * y)) := by
      field_simp [h1ξ]
    rw [hval]

/-- Theorem 1.2(v) (`invariant_distribution`): for $\theta = 0$ and $\xi \in [0, 1)$,
$\mathrm{Exp}(1)$ is the unique invariant probability measure for
`reducedLimKernel 0 ξ (fun _ ↦ 1) (1 - ξ)`. -/
theorem theorem1_2_v {ξ : ℝ} (hξ1 : ξ < 1) :
    IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) ∧
      (reducedLimKernel 0 ξ (fun _ ↦ 1) (1 - ξ)).Invariant (ProbabilityTheory.expMeasure 1) ∧
      ∀ (π : Measure ℝ) [IsProbabilityMeasure π],
        (reducedLimKernel 0 ξ (fun _ ↦ 1) (1 - ξ)).Invariant π →
          π = ProbabilityTheory.expMeasure 1 := by
  have hexp_prob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  let κ := reducedLimKernel 0 ξ (fun _ ↦ 1) (1 - ξ)
  have hbind_eq : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      κ ∘ₘ μ = ProbabilityTheory.expMeasure 1 := fun μ _ ↦ by
    ext B hB
    rw [Measure.bind_apply hB (Kernel.aemeasurable κ)]
    have hcongr : (fun x : ℝ ↦ κ x B) = fun _ ↦ ProbabilityTheory.expMeasure 1 B :=
      funext fun x ↦ by rw [reducedLimKernel_theta_zero_eq hξ1 x]
    rw [hcongr, lintegral_const, measure_univ, mul_one]
  refine ⟨hexp_prob, hbind_eq (ProbabilityTheory.expMeasure 1), fun π _ hπ ↦ ?_⟩
  rw [← hπ, hbind_eq π]

/-- Subtype-space version of Theorem 1.2(v) for
`reducedLimKernelOn Set.univ MeasurableSet.univ`. -/
theorem theorem1_2_v_on {ξ : ℝ} (hξ1 : ξ < 1) :
    IsProbabilityMeasure
        ((ProbabilityTheory.expMeasure 1).comap (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ)) ∧
      (reducedLimKernelOn Set.univ MeasurableSet.univ 0 ξ (fun _ ↦ 1) (1 - ξ)).Invariant
        ((ProbabilityTheory.expMeasure 1).comap (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ)) ∧
      ∀ (π : Measure (Set.univ : Set ℝ)) [IsProbabilityMeasure π],
        (reducedLimKernelOn Set.univ MeasurableSet.univ 0 ξ (fun _ ↦ 1) (1 - ξ)).Invariant π →
          π = (ProbabilityTheory.expMeasure 1).comap
            (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ) := by
  let ν : Measure (Set.univ : Set ℝ) :=
    (ProbabilityTheory.expMeasure 1).comap (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ)
  change IsProbabilityMeasure ν ∧
    (reducedLimKernelOn Set.univ MeasurableSet.univ 0 ξ (fun _ ↦ 1) (1 - ξ)).Invariant ν ∧
    ∀ (π : Measure (Set.univ : Set ℝ)) [IsProbabilityMeasure π],
      (reducedLimKernelOn Set.univ MeasurableSet.univ 0 ξ (fun _ ↦ 1) (1 - ξ)).Invariant π →
        π = ν
  have hemb : MeasurableEmbedding (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ) :=
    MeasurableEmbedding.subtype_coe MeasurableSet.univ
  have hexp_prob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ ht ↦ hemb.measurableSet_image.mpr ht) _ MeasurableSet.univ,
      Subtype.coe_image_univ, measure_univ]
  let κ := reducedLimKernel 0 ξ (fun _ ↦ 1) (1 - ξ)
  have hclosed : κ.IsClosedSet (Set.univ : Set ℝ) :=
    (Kernel.isClosedSet_def _ _).mpr fun x _ ↦ by simp
  obtain ⟨_, hexp_inv, huniq⟩ := theorem1_2_v hξ1
  have hν_inv :
      (reducedLimKernelOn Set.univ MeasurableSet.univ 0 ξ (fun _ ↦ 1) (1 - ξ)).Invariant ν := by
    rw [reducedLimKernelOn_def]
    exact (Kernel.invariant_comap_subtype_iff κ MeasurableSet.univ hclosed
      (ProbabilityTheory.expMeasure 1) (by simp)).mpr hexp_inv
  refine ⟨hν_prob, hν_inv, fun π _ hπ ↦ ?_⟩
  have hmap_prob : IsProbabilityMeasure (π.map Subtype.val) :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have hmap_inv : κ.Invariant (π.map Subtype.val) := by
    rw [reducedLimKernelOn_def] at hπ
    exact (Kernel.invariant_subtype_iff κ MeasurableSet.univ hclosed π).mp hπ
  have hmap_eq : π.map Subtype.val = ProbabilityTheory.expMeasure 1 := huniq _ hmap_inv
  ext s hs
  dsimp only [ν]
  rw [← hmap_eq, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦ hemb.measurableSet_image.mpr ht) _ hs,
    Measure.map_apply measurable_subtype_coe (hemb.measurableSet_image.mpr hs),
    Subtype.val_injective.preimage_image]

/-! ### 2. Case (iv): $\theta < 0$, $\xi = 0$, $\Omega = \mathbb{R}$ -/

/-- Right eigenfunction $h(x) = \mathbf{1}_{x \ge 0} + e^{-\theta x}\mathbf{1}_{x < 0}$ for
$\theta < 0$ and $\xi = 0$. -/
noncomputable def hNegXiZero (θ x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else Real.exp (-θ * x)

/-- Definitional characterization of `hNegXiZero`. -/
lemma hNegXiZero_def (θ x : ℝ) :
    hNegXiZero θ x = if 0 ≤ x then 1 else Real.exp (-θ * x) := by
  unfold hNegXiZero; rfl

@[simp]
lemma hNegXiZero_of_nonneg (θ : ℝ) {x : ℝ} (hx : 0 ≤ x) : hNegXiZero θ x = 1 := by
  simp [hNegXiZero_def, hx]

@[simp]
lemma hNegXiZero_of_neg (θ : ℝ) {x : ℝ} (hx : x < 0) :
    hNegXiZero θ x = Real.exp (-θ * x) := by
  simp [hNegXiZero_def, not_le.mpr hx]

lemma hNegXiZero_pos (θ x : ℝ) : 0 < hNegXiZero θ x := by
  rw [hNegXiZero_def]
  split_ifs
  · exact zero_lt_one
  · exact Real.exp_pos _

lemma continuous_hNegXiZero (θ : ℝ) : Continuous (hNegXiZero θ) := by
  have heq : hNegXiZero θ = fun x : ℝ ↦ Real.exp (-θ * min x 0) := by
    ext x
    rw [hNegXiZero_def]
    split_ifs with hx
    · rw [min_eq_right hx, mul_zero, Real.exp_zero]
    · rw [min_eq_left (not_le.mp hx).le]
  rw [heq]
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_id.min continuous_const))

lemma measurable_hNegXiZero (θ : ℝ) : Measurable (hNegXiZero θ) :=
  (continuous_hNegXiZero θ).measurable

private lemma laplaceDensity_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    laplaceDensity 0 x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact laplaceDensity_zero 0
  · rw [laplaceDensity_of_neg 0 hlt, zero_mul]

/-- Exact started persistence probability for $\theta < 0$, $\xi = 0$, and $y \ge 0$:
$p_n^{0, y}(\theta) = 1$ for all $n \in \mathbb{N}$. -/
theorem persistenceProbStarted_neg_theta_xi_zero_nonneg {θ : ℝ} (hθ : θ < 0)
    {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    persistenceProbStarted 0 θ y n = 1 := by
  induction n generalizing y with
  | zero => simp [persistenceProbStarted_zero le_rfl zero_le_one]
  | succ k ih =>
    rw [persistenceProbStarted_succ le_rfl zero_le_one θ y k]
    have h_eq : (fun x ↦ persistenceProbStarted 0 θ x k * laplaceDensity 0 x) =
        laplaceDensity 0 := funext fun x ↦ by
      rcases le_or_gt 0 x with hx | hx
      · rw [ih hx, one_mul]
      · rw [laplaceDensity_zero_of_nonpos hx.le, mul_zero]
    rw [h_eq, integral_laplaceDensity_Ioi_of_nonpos 0 (mul_nonpos_of_nonpos_of_nonneg hθ.le hy)]
    ring

/-- Exact started persistence probability for $\theta < 0$, $\xi = 0$, and $y < 0$:
$p_n^{0, y}(\theta) = e^{-\theta y}$ for all $n \ge 1$. -/
theorem persistenceProbStarted_neg_theta_xi_zero_neg {θ : ℝ} (hθ : θ < 0)
    {y : ℝ} (hy : y < 0) {n : ℕ} (hn : 1 ≤ n) :
    persistenceProbStarted 0 θ y n = Real.exp (-θ * y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hθy : 0 ≤ θ * y := mul_nonneg_of_nonpos_of_nonpos hθ.le hy.le
  rw [persistenceProbStarted_succ le_rfl zero_le_one θ y k]
  have h_eq : EqOn (fun x ↦ persistenceProbStarted 0 θ x k * laplaceDensity 0 x)
      (laplaceDensity 0) (Ioi (θ * y)) := fun x hx ↦ by
    dsimp only
    rw [persistenceProbStarted_neg_theta_xi_zero_nonneg hθ (hθy.trans (le_of_lt hx)) k, one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq,
    integral_laplaceDensity_Ioi_of_nonneg 0 hθy, sub_zero, one_mul, neg_mul]

/-- Unified exact started persistence probability for $\theta < 0$ and $\xi = 0$:
$p_n^{0, y}(\theta) = h_{\theta, 0}(y)$ for all $y \in \mathbb{R}$ and $n \ge 1$. -/
theorem persistenceProbStarted_neg_theta_xi_zero {θ : ℝ} (hθ : θ < 0)
    (y : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    persistenceProbStarted 0 θ y n = hNegXiZero θ y := by
  rcases le_or_gt 0 y with hy | hy
  · rw [persistenceProbStarted_neg_theta_xi_zero_nonneg hθ hy n, hNegXiZero_of_nonneg θ hy]
  · rw [persistenceProbStarted_neg_theta_xi_zero_neg hθ hy hn, hNegXiZero_of_neg θ hy]

/-- Exact unconditional persistence probability for $\theta < 0$ and $\xi = 0$:
$p_n^0(\theta) = 1$ for all $n \in \mathbb{N}$. -/
theorem persistenceProb_neg_theta_xi_zero {θ : ℝ} (hθ : θ < 0) (n : ℕ) :
    persistenceProb 0 θ n = 1 := by
  rw [persistenceProb_eq_integral_started le_rfl zero_le_one θ n]
  have h_eq : (fun y ↦ persistenceProbStarted 0 θ y n * laplaceDensity 0 y) =
      laplaceDensity 0 := funext fun y ↦ by
    rcases le_or_gt 0 y with hy | hy
    · rw [persistenceProbStarted_neg_theta_xi_zero_nonneg hθ hy n, one_mul]
    · rw [laplaceDensity_zero_of_nonpos hy.le, mul_zero]
  rw [h_eq, integral_laplaceDensity_eq_one 0]

/-- Right eigenfunction equation for $\theta < 0$, $\xi = 0$, $\lambda = 1$, and
`hNegXiZero θ`. -/
theorem isRightEigenfunction_hNegXiZero {θ : ℝ} (hθ : θ < 0) :
    IsRightEigenfunction θ 0 1 (hNegXiZero θ) := by
  rw [isRightEigenfunction_def]
  intro x
  rw [one_mul]
  have h_eq : (fun y ↦ hNegXiZero θ y * laplaceDensity 0 y) = laplaceDensity 0 :=
    funext fun y ↦ by
      rcases le_or_gt 0 y with hy | hy
      · rw [hNegXiZero_of_nonneg θ hy, one_mul]
      · rw [laplaceDensity_zero_of_nonpos hy.le, mul_zero]
  rw [h_eq]
  rcases le_or_gt 0 x with hx | hx
  · rw [hNegXiZero_of_nonneg θ hx,
      integral_laplaceDensity_Ioi_of_nonpos 0 (mul_nonpos_of_nonpos_of_nonneg hθ.le hx)]
    ring
  · rw [hNegXiZero_of_neg θ hx,
      integral_laplaceDensity_Ioi_of_nonneg 0 (mul_nonneg_of_nonpos_of_nonpos hθ.le hx.le),
      sub_zero, one_mul, neg_mul]

/-- The reduced Doob $h$-transform kernel on $\mathbb{R}$ for $\theta < 0$, $\xi = 0$,
`hNegXiZero θ`, and $\lambda = 1$ is a Markov kernel. -/
theorem isMarkovKernel_reducedLimKernelOn_negXiZero {θ : ℝ} (hθ : θ < 0) :
    IsMarkovKernel (reducedLimKernelOn Set.univ MeasurableSet.univ θ 0 (hNegXiZero θ) 1) := by
  have h1 : ∀ x : ℝ, Tendsto
      (fun n : ℕ ↦ persistenceProbStarted 0 θ x n / (1 * (1 : ℝ) ^ (n + 1)))
      atTop (𝓝 (hNegXiZero θ x)) := fun x ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [persistenceProbStarted_neg_theta_xi_zero hθ x hn]
  have h2 : Tendsto (fun n : ℕ ↦ persistenceProb 0 θ n / (1 * (1 : ℝ) ^ (n + 1)))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    simp [persistenceProb_neg_theta_xi_zero hθ n]
  exact isMarkovKernel_reducedLimKernelOn_of_persistence_asymptotics MeasurableSet.univ
    le_rfl zero_le_one (continuous_hNegXiZero θ) (fun x ↦ (hNegXiZero_pos θ x).le)
    one_pos one_pos one_pos (fun x _ ↦ hNegXiZero_pos θ x)
    (fun x hx ↦ False.elim (hx (Set.mem_univ x))) h1 h2

/-- Theorem 1.1(iv) (`maintheorem`): for $\theta < 0$, $\xi = 0$, and $\Omega = \mathbb{R}$,
the conditioned chain converges in finite-dimensional distributions to the time-homogeneous Markov
chain with reduced kernel built from `hNegXiZero θ` and $\lambda = 1$. -/
theorem theorem1_1_iv {θ : ℝ} (hθ : θ < 0) :
    @HasLimitingCondChain Set.univ θ 0
      (reducedLimKernelOn Set.univ MeasurableSet.univ θ 0 (hNegXiZero θ) 1)
      (isMarkovKernel_reducedLimKernelOn_negXiZero hθ) := by
  have h1 : ∀ x : ℝ, Tendsto
      (fun n : ℕ ↦ persistenceProbStarted 0 θ x n / (1 * (1 : ℝ) ^ (n + 1)))
      atTop (𝓝 (hNegXiZero θ x)) := fun x ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [persistenceProbStarted_neg_theta_xi_zero hθ x hn]
  have h2 : Tendsto (fun n : ℕ ↦ persistenceProb 0 θ n / (1 * (1 : ℝ) ^ (n + 1)))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    simp [persistenceProb_neg_theta_xi_zero hθ n]
  exact hasLimitingCondChain_of_persistence_asymptotics MeasurableSet.univ
    le_rfl zero_le_one (continuous_hNegXiZero θ) (fun x ↦ (hNegXiZero_pos θ x).le)
    one_pos one_pos one_pos (Or.inl ⟨hθ.le.trans zero_le_one, rfl⟩)
    (fun x _ ↦ hNegXiZero_pos θ x) (fun x hx ↦ False.elim (hx (Set.mem_univ x))) h1 h2

private lemma reducedLimKernel_negXiZero_Iio_zero {θ : ℝ} (x : ℝ) :
    reducedLimKernel θ 0 (hNegXiZero θ) 1 x (Iio 0) = 0 := by
  rw [reducedLimKernel_apply_set (measurable_hNegXiZero θ) x (Iio 0)]
  refine (setLIntegral_eq_zero_iff' measurableSet_Iio
    ((measurable_doobKernelDensity (measurable_hNegXiZero θ)).of_uncurry_left.aemeasurable)).mpr
    (ae_of_all _ fun y hy ↦ ?_)
  rw [doobKernelDensity_def, laplaceDensity_of_neg 0 hy]
  simp

private lemma reducedLimKernel_negXiZero_of_nonneg {θ : ℝ} (hθ : θ < 0)
    {x : ℝ} (hx : 0 ≤ x) :
    reducedLimKernel θ 0 (hNegXiZero θ) 1 x = ProbabilityTheory.expMeasure 1 := by
  rw [reducedLimKernel_apply (measurable_hNegXiZero θ) x,
    TauCeti.Probability.expMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy
  simp only [mem_compl_iff, mem_singleton_iff] at hy
  rw [doobKernelDensity_def]
  rcases lt_or_gt_of_ne hy with hy0 | hy0
  · rw [ProbabilityTheory.exponentialPDF_of_neg hy0]
    by_cases hlt : θ * x < y
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), laplaceDensity_of_neg 0 hy0]
      simp
    · exact ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)
  · have hθx : θ * x < y := (mul_nonpos_of_nonpos_of_nonneg hθ.le hx).trans_lt hy0
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hθx h), hNegXiZero_of_nonneg θ hx,
      hNegXiZero_of_nonneg θ hy0.le, laplaceDensity_of_pos 0 hy0,
      ProbabilityTheory.exponentialPDF_of_nonneg hy0.le]
    simp

/-- Theorem 1.2(iv) (`invariant_distribution`): for $\theta < 0$ and $\xi = 0$,
$\mathrm{Exp}(1)$ is the unique invariant probability measure for
`reducedLimKernel θ 0 (hNegXiZero θ) 1`. -/
theorem theorem1_2_iv {θ : ℝ} (hθ : θ < 0) :
    IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) ∧
      (reducedLimKernel θ 0 (hNegXiZero θ) 1).Invariant (ProbabilityTheory.expMeasure 1) ∧
      ∀ (π : Measure ℝ) [IsProbabilityMeasure π],
        (reducedLimKernel θ 0 (hNegXiZero θ) 1).Invariant π →
          π = ProbabilityTheory.expMeasure 1 := by
  have hexp_prob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  let κ := reducedLimKernel θ 0 (hNegXiZero θ) 1
  have hinv_of_ae_nonneg : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ x ∂μ, 0 ≤ x) → κ ∘ₘ μ = ProbabilityTheory.expMeasure 1 := fun μ _ hae ↦ by
    ext B hB
    rw [Measure.bind_apply hB (Kernel.aemeasurable κ)]
    have hcongr : (fun x : ℝ ↦ κ x B) =ᵐ[μ] fun _ ↦ ProbabilityTheory.expMeasure 1 B := by
      filter_upwards [hae] with x hx
      rw [reducedLimKernel_negXiZero_of_nonneg hθ hx]
    rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
  have hexp_ae : ∀ᵐ x ∂(ProbabilityTheory.expMeasure 1), 0 ≤ x := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    exact hx.le
  refine ⟨hexp_prob, hinv_of_ae_nonneg (ProbabilityTheory.expMeasure 1) hexp_ae,
    fun π _ hπ ↦ ?_⟩
  have hπ_neg : π (Iio 0) = 0 := by
    rw [← hπ, Measure.bind_apply measurableSet_Iio (Kernel.aemeasurable κ)]
    simp [κ, reducedLimKernel_negXiZero_Iio_zero]
  have hπ_ae : ∀ᵐ x ∂π, 0 ≤ x := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
    rwa [hset]
  rw [← hπ, hinv_of_ae_nonneg π hπ_ae]

/-- Subtype-space version of Theorem 1.2(iv) for
`reducedLimKernelOn Set.univ MeasurableSet.univ`. -/
theorem theorem1_2_iv_on {θ : ℝ} (hθ : θ < 0) :
    IsProbabilityMeasure
        ((ProbabilityTheory.expMeasure 1).comap (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ)) ∧
      (reducedLimKernelOn Set.univ MeasurableSet.univ θ 0 (hNegXiZero θ) 1).Invariant
        ((ProbabilityTheory.expMeasure 1).comap (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ)) ∧
      ∀ (π : Measure (Set.univ : Set ℝ)) [IsProbabilityMeasure π],
        (reducedLimKernelOn Set.univ MeasurableSet.univ θ 0 (hNegXiZero θ) 1).Invariant π →
          π = (ProbabilityTheory.expMeasure 1).comap
            (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ) := by
  let ν : Measure (Set.univ : Set ℝ) :=
    (ProbabilityTheory.expMeasure 1).comap (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ)
  change IsProbabilityMeasure ν ∧
    (reducedLimKernelOn Set.univ MeasurableSet.univ θ 0 (hNegXiZero θ) 1).Invariant ν ∧
    ∀ (π : Measure (Set.univ : Set ℝ)) [IsProbabilityMeasure π],
      (reducedLimKernelOn Set.univ MeasurableSet.univ θ 0 (hNegXiZero θ) 1).Invariant π →
        π = ν
  have hemb : MeasurableEmbedding (Subtype.val : ↑(Set.univ : Set ℝ) → ℝ) :=
    MeasurableEmbedding.subtype_coe MeasurableSet.univ
  have hexp_prob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ ht ↦ hemb.measurableSet_image.mpr ht) _ MeasurableSet.univ,
      Subtype.coe_image_univ, measure_univ]
  let κ := reducedLimKernel θ 0 (hNegXiZero θ) 1
  have hclosed : κ.IsClosedSet (Set.univ : Set ℝ) :=
    (Kernel.isClosedSet_def _ _).mpr fun x _ ↦ by simp
  obtain ⟨_, hexp_inv, huniq⟩ := theorem1_2_iv hθ
  have hν_inv :
      (reducedLimKernelOn Set.univ MeasurableSet.univ θ 0 (hNegXiZero θ) 1).Invariant ν := by
    rw [reducedLimKernelOn_def]
    exact (Kernel.invariant_comap_subtype_iff κ MeasurableSet.univ hclosed
      (ProbabilityTheory.expMeasure 1) (by simp)).mpr hexp_inv
  refine ⟨hν_prob, hν_inv, fun π _ hπ ↦ ?_⟩
  have hmap_prob : IsProbabilityMeasure (π.map Subtype.val) :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have hmap_inv : κ.Invariant (π.map Subtype.val) := by
    rw [reducedLimKernelOn_def] at hπ
    exact (Kernel.invariant_subtype_iff κ MeasurableSet.univ hclosed π).mp hπ
  have hmap_eq : π.map Subtype.val = ProbabilityTheory.expMeasure 1 := huniq _ hmap_inv
  ext s hs
  dsimp only [ν]
  rw [← hmap_eq, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦ hemb.measurableSet_image.mpr ht) _ hs,
    Measure.map_apply measurable_subtype_coe (hemb.measurableSet_image.mpr hs),
    Subtype.val_injective.preimage_image]

/-! ### 3. Degenerate boundary case $\theta = 1$, $\xi \in [0, 1]$ -/

private noncomputable def thetaOneTailL (ξ x : ℝ) : ℝ := 1 - ξ * Real.exp x
private noncomputable def thetaOneTailR (ξ x : ℝ) : ℝ := (1 - ξ) * Real.exp (-x)

private lemma persistenceProbStarted_one_eq_tailR {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) :
    persistenceProbStarted ξ 1 x 1 = thetaOneTailR ξ x := by
  rw [persistenceProbStarted_one hξ0 hξ1 1 x, one_mul,
    integral_laplaceDensity_Ioi_of_nonneg ξ hx, thetaOneTailR]

private lemma persistenceProbStarted_one_eq_tailL {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    {x : ℝ} (hx : x ≤ 0) :
    persistenceProbStarted ξ 1 x 1 = thetaOneTailL ξ x := by
  rw [persistenceProbStarted_one hξ0 hξ1 1 x, one_mul,
    integral_laplaceDensity_Ioi_of_nonpos ξ hx, thetaOneTailL]
  ring

private lemma hasDerivAt_thetaOneTailL_pow (ξ : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ -(thetaOneTailL ξ t) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
      ((thetaOneTailL ξ x) ^ n * (ξ * Real.exp x)) x := by
  have hg : HasDerivAt (fun t : ℝ ↦ 1 - ξ * Real.exp t) (-(ξ * Real.exp x)) x := by
    have hd := (hasDerivAt_const x (1 : ℝ)).fun_sub ((Real.hasDerivAt_exp x).const_mul ξ)
    simpa only [zero_sub] using hd
  have hpow : HasDerivAt (fun t : ℝ ↦ -(1 - ξ * Real.exp t) ^ (n + 1))
      (-(((n + 1 : ℕ) : ℝ) * (1 - ξ * Real.exp x) ^ n * -(ξ * Real.exp x))) x :=
    (hg.fun_pow (n + 1)).fun_neg
  have hdiv := hpow.div_const ((n + 1 : ℕ) : ℝ)
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  refine (hdiv.congr_deriv ?_ :
    HasDerivAt (fun t ↦ -(thetaOneTailL ξ t) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) _ x)
  dsimp only [thetaOneTailL]
  field_simp [hne]

private lemma hasDerivAt_thetaOneTailR_pow (ξ : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ -(thetaOneTailR ξ t) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
      ((thetaOneTailR ξ x) ^ n * ((1 - ξ) * Real.exp (-x))) x := by
  have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).fun_neg
  have hg : HasDerivAt (fun t : ℝ ↦ (1 - ξ) * Real.exp (-t))
      (-((1 - ξ) * Real.exp (-x))) x := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x hneg
    simpa only [mul_neg, mul_one] using hexp.const_mul (1 - ξ)
  have hpow : HasDerivAt (fun t : ℝ ↦ -((1 - ξ) * Real.exp (-t)) ^ (n + 1))
      (-(((n + 1 : ℕ) : ℝ) * ((1 - ξ) * Real.exp (-x)) ^ n *
        -((1 - ξ) * Real.exp (-x)))) x :=
    (hg.fun_pow (n + 1)).fun_neg
  have hdiv := hpow.div_const ((n + 1 : ℕ) : ℝ)
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  refine (hdiv.congr_deriv ?_ :
    HasDerivAt (fun t ↦ -(thetaOneTailR ξ t) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) _ x)
  dsimp only [thetaOneTailR]
  field_simp [hne]

private lemma integrable_thetaOne_pow_mul_laplace {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (n : ℕ) :
    Integrable (fun x ↦ (persistenceProbStarted ξ 1 x 1) ^ n * laplaceDensity ξ x) volume := by
  refine (integrable_laplaceDensity ξ).mono'
    (((measurable_persistenceProbStarted hξ0 hξ1 1 1).pow_const n).mul
      (measurable_laplaceDensity ξ)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hp_nn : 0 ≤ persistenceProbStarted ξ 1 x 1 := persistenceProbStarted_nonneg ξ 1 x 1
  have hp_le : persistenceProbStarted ξ 1 x 1 ≤ 1 :=
    persistenceProbStarted_le_one hξ0 hξ1 1 x 1
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp_nn n) (laplaceDensity_nonneg hξ0 hξ1 x))]
  exact mul_le_of_le_one_left (laplaceDensity_nonneg hξ0 hξ1 x) (pow_le_one₀ hp_nn hp_le)

private lemma integral_thetaOne_pow_Ioi_nonneg {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∫ x in Ioi y, (persistenceProbStarted ξ 1 x 1) ^ n * laplaceDensity ξ x =
      (persistenceProbStarted ξ 1 y 1) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hint : IntegrableOn (fun x ↦ (persistenceProbStarted ξ 1 x 1) ^ n * laplaceDensity ξ x)
      (Ioi y) volume := (integrable_thetaOne_pow_mul_laplace hξ0 hξ1 n).integrableOn
  have h_tend := intervalIntegral_tendsto_integral_Ioi y hint tendsto_id
  have heval : ∀ R : ℝ, y ≤ R →
      ∫ x in y..R, (persistenceProbStarted ξ 1 x 1) ^ n * laplaceDensity ξ x =
        (persistenceProbStarted ξ 1 y 1) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) -
          (thetaOneTailR ξ R) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := fun R hR ↦ by
    have h_eq : EqOn (fun x ↦ (persistenceProbStarted ξ 1 x 1) ^ n * laplaceDensity ξ x)
        (fun x ↦ (thetaOneTailR ξ x) ^ n * ((1 - ξ) * Real.exp (-x))) (Ioc y R) :=
      fun x hx ↦ by
        have hx0 : 0 < x := lt_of_le_of_lt hy hx.1
        dsimp only
        rw [persistenceProbStarted_one_eq_tailR hξ0 hξ1 hx0.le, laplaceDensity_of_pos ξ hx0]
    rw [intervalIntegral.integral_of_le hR, setIntegral_congr_fun measurableSet_Ioc h_eq,
      ← intervalIntegral.integral_of_le hR]
    have hcont : Continuous fun x ↦ (thetaOneTailR ξ x) ^ n * ((1 - ξ) * Real.exp (-x)) := by
      unfold thetaOneTailR; continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_thetaOneTailR_pow ξ n x) (hcont.intervalIntegrable y R),
      persistenceProbStarted_one_eq_tailR hξ0 hξ1 hy]
    ring
  have hlim_R : Tendsto (fun R : ℝ ↦
      (persistenceProbStarted ξ 1 y 1) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) -
        (thetaOneTailR ξ R) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 ((persistenceProbStarted ξ 1 y 1) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) := by
    have htail0 : Tendsto (fun R : ℝ ↦ thetaOneTailR ξ R) atTop (𝓝 0) := by
      have hexp : Tendsto (fun R : ℝ ↦ Real.exp (-R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa [thetaOneTailR] using hexp.const_mul (1 - ξ)
    have hdiv0 : Tendsto (fun R : ℝ ↦ (thetaOneTailR ξ R) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 0) := by
      simpa using (htail0.pow (n + 1)).div_const ((n + 1 : ℕ) : ℝ)
    simpa using tendsto_const_nhds.sub hdiv0
  have h_tend' : Tendsto (fun R : ℝ ↦
      ∫ x in y..R, (persistenceProbStarted ξ 1 x 1) ^ n * laplaceDensity ξ x)
      atTop (𝓝 ((persistenceProbStarted ξ 1 y 1) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) :=
    hlim_R.congr' (by filter_upwards [eventually_ge_atTop y] with R hR; exact (heval R hR).symm)
  exact tendsto_nhds_unique h_tend h_tend'

private lemma integral_thetaOne_pow_Ioi_nonpos {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (n : ℕ) {y : ℝ} (hy : y ≤ 0) :
    ∫ x in Ioi y, (persistenceProbStarted ξ 1 x 1) ^ n * laplaceDensity ξ x =
      (persistenceProbStarted ξ 1 y 1) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hint := integrable_thetaOne_pow_mul_laplace hξ0 hξ1 n
  have hsplit : Ioi y =ᵐ[volume] (Ioo y 0 ∪ Ioi 0) := by
    have hdiff : Ioi y \ {0} = Ioo y 0 ∪ Ioi 0 := by
      ext x; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, mem_union, mem_Ioo]
      refine ⟨fun ⟨hyx, hx0⟩ ↦ (lt_or_gt_of_ne hx0).imp (fun h ↦ ⟨hyx, h⟩) id, ?_⟩
      rintro (⟨hyx, hx0⟩ | hx0)
      · exact ⟨hyx, hx0.ne⟩
      · exact ⟨hy.trans_lt hx0, hx0.ne'⟩
    exact hdiff ▸ (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right
      (measure_singleton 0))).symm
  have hdisj : Disjoint (Ioo y 0) (Ioi 0) :=
    disjoint_left.mpr fun x (h1 : y < x ∧ x < 0) (h2 : 0 < x) ↦ not_lt_of_gt h2 h1.2
  rw [setIntegral_congr_set hsplit,
    setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn,
    integral_thetaOne_pow_Ioi_nonneg hξ0 hξ1 n le_rfl]
  have h_eq : EqOn (fun x ↦ (persistenceProbStarted ξ 1 x 1) ^ n * laplaceDensity ξ x)
      (fun x ↦ (thetaOneTailL ξ x) ^ n * (ξ * Real.exp x)) (Ioo y 0) := fun x hx ↦ by
    dsimp only
    rw [persistenceProbStarted_one_eq_tailL hξ0 hξ1 hx.2.le, laplaceDensity_of_neg ξ hx.2]
  have hcont : Continuous fun x ↦ (thetaOneTailL ξ x) ^ n * (ξ * Real.exp x) := by
    unfold thetaOneTailL; continuity
  rw [setIntegral_congr_fun measurableSet_Ioo h_eq, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hy,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_thetaOneTailL_pow ξ n x) (hcont.intervalIntegrable y 0),
    persistenceProbStarted_one_eq_tailL hξ0 hξ1 hy,
    persistenceProbStarted_one_eq_tailL hξ0 hξ1 le_rfl]
  ring

/-- Degenerate $\theta = 1$ boundary formula (`Laplace.tex` line 221):
$p_n^{\xi, y}(1) = \frac{p_1^{\xi, y}(1)^n}{n!}$ for all $\xi \in [0, 1]$, $y \in \mathbb{R}$,
and $n \in \mathbb{N}$. -/
theorem persistenceProbStarted_theta_one {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (y : ℝ) (n : ℕ) :
    persistenceProbStarted ξ 1 y n =
      (persistenceProbStarted ξ 1 y 1) ^ n / (n.factorial : ℝ) := by
  induction n generalizing y with
  | zero => simp [persistenceProbStarted_zero hξ0 hξ1]
  | succ k ih =>
    rw [persistenceProbStarted_succ hξ0 hξ1 1 y k, one_mul]
    have h_eq : (fun x ↦ persistenceProbStarted ξ 1 x k * laplaceDensity ξ x) =
        fun x ↦ ((persistenceProbStarted ξ 1 x 1) ^ k * laplaceDensity ξ x) /
          (k.factorial : ℝ) :=
      funext fun x ↦ by rw [ih x]; ring
    rw [h_eq, integral_div]
    have hint_val :
        ∫ x in Ioi y, (persistenceProbStarted ξ 1 x 1) ^ k * laplaceDensity ξ x =
          (persistenceProbStarted ξ 1 y 1) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
      rcases le_or_gt 0 y with hy | hy
      · exact integral_thetaOne_pow_Ioi_nonneg hξ0 hξ1 k hy
      · exact integral_thetaOne_pow_Ioi_nonpos hξ0 hξ1 k hy.le
    rw [hint_val, div_div, Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ)]

/-- Unconditional $\theta = 1$ persistence probability:
$p_n^\xi(1) = \frac{1}{(n + 1)!}$ for all $\xi \in [0, 1]$ and $n \in \mathbb{N}$. -/
theorem persistenceProb_theta_one {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (n : ℕ) :
    persistenceProb ξ 1 n = 1 / ((n + 1).factorial : ℝ) := by
  rw [persistenceProb_eq_integral_started hξ0 hξ1 1 n]
  have h_eq : (fun x ↦ persistenceProbStarted ξ 1 x n * laplaceDensity ξ x) =
      fun x ↦ ((persistenceProbStarted ξ 1 x 1) ^ n * laplaceDensity ξ x) /
        (n.factorial : ℝ) :=
    funext fun x ↦ by rw [persistenceProbStarted_theta_one hξ0 hξ1 x n]; ring
  rw [h_eq, integral_div]
  have hint := integrable_thetaOne_pow_mul_laplace hξ0 hξ1 n
  have hsplit : (Iio (0 : ℝ) ∪ Ioi 0) =ᵐ[volume] (univ : Set ℝ) := by
    have h1 : (Iio (0 : ℝ) ∪ Ioi 0) = ({0} : Set ℝ)ᶜ := by
      ext x; simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, fun h ↦ lt_or_gt_of_ne h⟩
    rw [h1]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    exact ⟨fun _ ↦ mem_univ x, fun _ ↦ hx⟩
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
    disjoint_left.mpr fun x (h1 : x < 0) (h2 : 0 < x) ↦ not_lt_of_gt h2 h1
  have hIio :
      ∫ x in Iio (0 : ℝ), (persistenceProbStarted ξ 1 x 1) ^ n * laplaceDensity ξ x =
        (1 - (persistenceProbStarted ξ 1 0 1) ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) := by
    have h_tend := intervalIntegral_tendsto_integral_Iic (0 : ℝ) hint.integrableOn
      tendsto_neg_atTop_atBot
    have heval : ∀ R : ℝ, 0 ≤ R →
        ∫ x in (-R)..0, (persistenceProbStarted ξ 1 x 1) ^ n * laplaceDensity ξ x =
          (thetaOneTailL ξ (-R)) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) -
            (persistenceProbStarted ξ 1 0 1) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := fun R hR ↦ by
      have h_eq' : EqOn (fun x ↦ (persistenceProbStarted ξ 1 x 1) ^ n * laplaceDensity ξ x)
          (fun x ↦ (thetaOneTailL ξ x) ^ n * (ξ * Real.exp x)) (Ioo (-R) 0) := fun x hx ↦ by
        dsimp only
        rw [persistenceProbStarted_one_eq_tailL hξ0 hξ1 hx.2.le, laplaceDensity_of_neg ξ hx.2]
      have hcont : Continuous fun x ↦ (thetaOneTailL ξ x) ^ n * (ξ * Real.exp x) := by
        unfold thetaOneTailL; continuity
      rw [intervalIntegral.integral_of_le (neg_nonpos.mpr hR),
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_fun measurableSet_Ioo h_eq',
        setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (neg_nonpos.mpr hR),
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ hasDerivAt_thetaOneTailL_pow ξ n x) (hcont.intervalIntegrable (-R) 0),
        persistenceProbStarted_one_eq_tailL hξ0 hξ1 le_rfl]
      ring
    have hlim_R : Tendsto (fun R : ℝ ↦
        (thetaOneTailL ξ (-R)) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) -
          (persistenceProbStarted ξ 1 0 1) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 ((1 - (persistenceProbStarted ξ 1 0 1) ^ (n + 1)) / ((n + 1 : ℕ) : ℝ))) := by
      have htail1 : Tendsto (fun R : ℝ ↦ thetaOneTailL ξ (-R)) atTop (𝓝 1) := by
        have hexp : Tendsto (fun R : ℝ ↦ Real.exp (-R)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        simpa [thetaOneTailL] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hexp.const_mul ξ)
      have hpow1 := (htail1.pow (n + 1)).div_const ((n + 1 : ℕ) : ℝ)
      rw [one_pow] at hpow1
      simpa only [sub_div] using hpow1.sub_const _
    have h_tend' : Tendsto (fun R : ℝ ↦
        ∫ x in (-R)..0, (persistenceProbStarted ξ 1 x 1) ^ n * laplaceDensity ξ x)
        atTop (𝓝 ((1 - (persistenceProbStarted ξ 1 0 1) ^ (n + 1)) / ((n + 1 : ℕ) : ℝ))) :=
      hlim_R.congr'
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR; exact (heval R hR).symm)
    have h_tend_iio : Tendsto (fun R : ℝ ↦
        ∫ x in (-R)..0, (persistenceProbStarted ξ 1 x 1) ^ n * laplaceDensity ξ x)
        atTop (𝓝 (∫ x in Iio (0 : ℝ),
          (persistenceProbStarted ξ 1 x 1) ^ n * laplaceDensity ξ x)) := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic]
      exact h_tend
    exact tendsto_nhds_unique h_tend_iio h_tend'
  have hIoi := integral_thetaOne_pow_Ioi_nonneg hξ0 hξ1 n le_rfl
  rw [← setIntegral_univ, ← setIntegral_congr_set hsplit,
    setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn,
    hIio, hIoi]
  have hsum : (1 - (persistenceProbStarted ξ 1 0 1) ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) +
      (persistenceProbStarted ξ 1 0 1) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) =
      1 / ((n + 1 : ℕ) : ℝ) := by ring
  rw [hsum, div_div, Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℝ)]

/-! ### 4. Superexponential cases ($0 < \theta < 1, \xi = 1$ and $\theta > 1, \xi = 0$) -/

/-- For $\theta > 0$, $\xi = 1$, $y \ge 0$, and $n \ge 1$, $p_n^{1, y}(\theta) = 0$. -/
theorem persistenceProbStarted_of_lt_one_xi_one_nonneg {θ : ℝ} (hθ0 : 0 < θ)
    {y : ℝ} (hy : 0 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    persistenceProbStarted 1 θ y n = 0 := by
  rw [persistenceProbStarted_of_nonneg_of_pos hθ0 zero_le_one le_rfl hy hn,
    posC_def, sub_self, zero_pow (Nat.one_le_iff_ne_zero.mp hn), zero_div, zero_mul]

private lemma tendsto_div_pow_zero_of_summable_inv {p : ℕ → ℝ} {r : ℝ}
    (hs : Summable fun n : ℕ ↦ (p n : ℂ) * ((r⁻¹ : ℝ) : ℂ) ^ n) :
    Tendsto (fun n : ℕ ↦ p n / r ^ n) atTop (𝓝 0) := by
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hs.tendsto_atTop_zero
  rw [Complex.zero_re] at hre
  refine hre.congr fun n ↦ ?_
  simp only [Function.comp_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
    inv_pow, div_eq_mul_inv]

private lemma tendsto_div_pow_zero_of_entire_powerSeries {p : ℕ → ℝ} {f : ℂ → ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hf : Differentiable ℂ f)
    (hsumm : ∀ z : ℂ, ‖z‖ < r₀ → Summable fun n : ℕ ↦ ‖(p n : ℂ)‖ * ‖z‖ ^ n)
    (heq : ∀ z : ℂ, ‖z‖ < r₀ → (∑' n : ℕ, (p n : ℂ) * z ^ n) = f z) :
    ∀ r > 0, Tendsto (fun n : ℕ ↦ p n / r ^ n) atTop (𝓝 0) := by
  intro r hr
  let Rnn : NNReal := ⟨r⁻¹ + 1, by positivity⟩
  have hRnn_pos : (0 : NNReal) < Rnn := by
    change (0 : ℝ) < r⁻¹ + 1; positivity
  have hps_f : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 Rnn) 0 (Rnn : ℝ≥0∞) :=
    (hf.differentiableOn.mono (subset_univ _)).hasFPowerSeriesOnBall hRnn_pos
  have hps_p : HasFPowerSeriesAt (fun z : ℂ ↦ ∑' n : ℕ, (p n : ℂ) * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (p n : ℂ)) 0 := by
    let sNN : NNReal := ⟨r₀ / 2, by positivity⟩
    have hsNN_pos : (0 : NNReal) < sNN := by change (0 : ℝ) < r₀ / 2; linarith
    have hsNN_lt : (sNN : ℝ) < r₀ := by change r₀ / 2 < r₀; linarith
    have hs_s : Summable fun n : ℕ ↦ ‖(p n : ℂ)‖ * (sNN : ℝ) ^ n := by
      simpa [Complex.norm_real, Real.norm_of_nonneg sNN.coe_nonneg] using
        hsumm (sNN : ℂ) (by simpa [Complex.norm_real, Real.norm_of_nonneg sNN.coe_nonneg]
          using hsNN_lt)
    have hle_rad : (sNN : ℝ≥0∞) ≤
        (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (p n : ℂ)).radius := by
      refine FormalMultilinearSeries.le_radius_of_bound _
        (∑' k : ℕ, ‖(p k : ℂ)‖ * (sNN : ℝ) ^ k) fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm]
      exact hs_s.le_tsum n fun k _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg sNN.coe_nonneg k)
    refine HasFPowerSeriesOnBall.hasFPowerSeriesAt
      ⟨hle_rad, ENNReal.coe_pos.mpr hsNN_pos, fun {w} hw ↦ ?_⟩
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hw
    have hw' : ‖w‖ < (sNN : ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hw)
    have hw_summ : Summable fun n : ℕ ↦ (p n : ℂ) * w ^ n :=
      Summable.of_norm_bounded (hsumm w (lt_trans hw' hsNN_lt)) fun n ↦ by
        rw [norm_mul, norm_pow]
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
      hw_summ.hasSum
  have hev : f =ᶠ[𝓝 0] (fun z : ℂ ↦ ∑' n : ℕ, (p n : ℂ) * z ^ n) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with z hz
    exact (heq z (by simpa [Metric.mem_ball, dist_zero_right] using hz)).symm
  have hser_eq := hps_f.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hps_p hev
  rw [hser_eq] at hps_f
  have hmem : ((r⁻¹ : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) (Rnn : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (by
      change ‖((r⁻¹ : ℝ) : ℂ)‖ < r⁻¹ + 1
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      linarith))
  have hhas : HasSum (fun n : ℕ ↦ (p n : ℂ) * ((r⁻¹ : ℝ) : ℂ) ^ n) (f ((r⁻¹ : ℝ) : ℂ)) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, sub_zero] using
      hps_f.hasSum_sub hmem
  exact tendsto_div_pow_zero_of_summable_inv hhas.summable

/-- Superexponential decay of started persistence probabilities for $0 < \theta < 1$ and
$\xi = 1$, for every starting point $y \in \mathbb{R}$. -/
theorem superexp_decay_of_lt_one_xi_one_started {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (y : ℝ) :
    ∀ r > 0, Tendsto (fun n : ℕ ↦ persistenceProbStarted 1 θ y n / r ^ n) atTop (𝓝 0) := by
  rcases le_or_gt 0 y with hy | hy
  · intro r hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [persistenceProbStarted_of_lt_one_xi_one_nonneg hθ0 hy hn, zero_div]
  · let r₀ : ℝ := min 1 (1 - θ)⁻¹
    have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (inv_pos.mpr (sub_pos.mpr hθ1))
    refine tendsto_div_pow_zero_of_entire_powerSeries hr₀_pos
      (differentiable_posSmallV hθ0 hθ1 1 y) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · have hz1 : ‖z‖ < 1 := lt_of_lt_of_le hz (min_le_left _ _)
      refine (summable_geometric_of_lt_one (norm_nonneg z) hz1).of_nonneg_of_le
        (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) _)) fun n ↦ ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (persistenceProbStarted_nonneg _ _ _ _)]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n)
        (persistenceProbStarted_le_one zero_le_one le_rfl θ y n)
    · have hz_inv : ‖-(1 : ℂ) * z‖ < (1 - θ)⁻¹ := by
        simpa using lt_of_lt_of_le hz (min_le_right _ _)
      have h1_zero : ‖(1 - (1 : ℂ)) * z‖ < (1 - θ)⁻¹ := by
        simpa using inv_pos.mpr (sub_pos.mpr hθ1)
      have hgf := (persistenceGF_of_nonpos_of_lt_one hθ0 hθ1 zero_le_one le_rfl hy.le
        h1_zero hz_inv).2.2
      rw [← persistenceGF_def, hgf, posSmallV_eq_qExp_inv_mul hθ0 hθ1 1 y hz_inv]
      simp [sub_self, zero_mul, qExp_zero, div_eq_mul_inv]

/-- Superexponential decay of unconditional persistence probabilities for $0 < \theta < 1$ and
$\xi = 1$. -/
theorem superexp_decay_of_lt_one_xi_one_uncond {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ r > 0, Tendsto (fun n : ℕ ↦ persistenceProb 1 θ n / r ^ n) atTop (𝓝 0) := by
  intro r _
  exact tendsto_div_pow_zero_of_summable_inv
    (persistenceGFUncond_eq_of_lt_one_xi_one hθ0 hθ1 ((r⁻¹ : ℝ) : ℂ)).1.of_norm

/-- Section 5 (`0 < θ < 1, ξ = 1`): superexponential decay of both started and unconditional
persistence probabilities for every $y \in \mathbb{R}$. -/
theorem superexp_decay_of_lt_one_xi_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (y : ℝ) :
    ∀ r > 0,
      Tendsto (fun n : ℕ ↦ persistenceProbStarted 1 θ y n / r ^ n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ persistenceProb 1 θ n / r ^ n) atTop (𝓝 0) :=
  fun r hr ↦ ⟨superexp_decay_of_lt_one_xi_one_started hθ0 hθ1 y r hr,
    superexp_decay_of_lt_one_xi_one_uncond hθ0 hθ1 r hr⟩

/-- Superexponential decay of started persistence probabilities for $\theta > 1$ and $\xi = 0$,
for every starting point $y \in \mathbb{R}$. -/
theorem superexp_decay_of_gt_one_xi_zero_started {θ : ℝ} (hθ : 1 < θ) (y : ℝ) :
    ∀ r > 0, Tendsto (fun n : ℕ ↦ persistenceProbStarted 0 θ y n / r ^ n) atTop (𝓝 0) := by
  intro r hr
  rcases le_or_gt 0 y with hy | hy
  · exact asymptotic_pos_theta_ge1_pos_y hθ le_rfl zero_le_one hy r hr
  · have h2 : ‖-(0 : ℂ) * ((r⁻¹ : ℝ) : ℂ)‖ < (1 - θ⁻¹)⁻¹ := by
      simp [inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ))]
    exact tendsto_div_pow_zero_of_summable_inv
      (persistenceGF_of_nonpos_of_gt_one hθ le_rfl zero_le_one hy.le h2).1.of_norm

/-- Superexponential decay of unconditional persistence probabilities for $\theta > 1$ and
$\xi = 0$. -/
theorem superexp_decay_of_gt_one_xi_zero_uncond {θ : ℝ} (hθ : 1 < θ) :
    ∀ r > 0, Tendsto (fun n : ℕ ↦ persistenceProb 0 θ n / r ^ n) atTop (𝓝 0) := by
  intro r _
  exact tendsto_div_pow_zero_of_summable_inv
    (persistenceGFUncond_eq_of_gt_one_xi_zero hθ ((r⁻¹ : ℝ) : ℂ)).1.of_norm

/-- Section 5 ($\theta > 1, \xi = 0$): superexponential decay of both started and unconditional
persistence probabilities for every $y \in \mathbb{R}$. -/
theorem superexp_decay_of_gt_one_xi_zero {θ : ℝ} (hθ : 1 < θ) (y : ℝ) :
    ∀ r > 0,
      Tendsto (fun n : ℕ ↦ persistenceProbStarted 0 θ y n / r ^ n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ persistenceProb 0 θ n / r ^ n) atTop (𝓝 0) :=
  fun r hr ↦ ⟨superexp_decay_of_gt_one_xi_zero_started hθ y r hr,
    superexp_decay_of_gt_one_xi_zero_uncond hθ r hr⟩

/-! ### 5. Vanishing case $\theta < 0$, $\xi = 1$ -/

private lemma laplaceDensity_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    laplaceDensity 1 x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact laplaceDensity_zero 1
  · rw [laplaceDensity_of_pos 1 hlt, sub_self, zero_mul]

/-- One-step started persistence probability for $\theta < 0$ and $\xi = 1$:
$p_1^{1, y}(\theta) = 0$ for $y \le 0$ and $1 - e^{\theta y}$ for $y > 0$. -/
theorem persistenceProbStarted_neg_theta_xi_one_one {θ : ℝ} (hθ : θ < 0) (y : ℝ) :
    persistenceProbStarted 1 θ y 1 = if y ≤ 0 then 0 else 1 - Real.exp (θ * y) := by
  rw [persistenceProbStarted_one zero_le_one le_rfl θ y]
  by_cases hy : y ≤ 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
    have hθy : 0 ≤ θ * y := mul_nonneg_of_nonpos_of_nonpos hθ.le hy
    have h_eq : EqOn (laplaceDensity 1) (fun _ ↦ (0 : ℝ)) (Ioi (θ * y)) := fun x hx ↦
      laplaceDensity_one_of_nonneg (hθy.trans (le_of_lt hx))
    rw [setIntegral_congr_fun measurableSet_Ioi h_eq, integral_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
    have hθy : θ * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθ.le (not_le.mp hy).le
    rw [integral_laplaceDensity_Ioi_of_nonpos 1 hθy, sub_self, add_zero, one_mul]

/-- Section 5 ($\theta < 0, \xi = 1$): for all $y \in \mathbb{R}$ and $n \ge 2$,
$p_n^{1, y}(\theta) = 0$. -/
theorem persistenceProbStarted_neg_theta_xi_one_eq_zero {θ : ℝ} (hθ : θ < 0)
    (y : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    persistenceProbStarted 1 θ y n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k generalizing y with
  | zero =>
    rw [zero_add, persistenceProbStarted_succ zero_le_one le_rfl θ y 1]
    have h_eq : (fun x ↦ persistenceProbStarted 1 θ x 1 * laplaceDensity 1 x) = fun _ ↦ 0 :=
      funext fun x ↦ by
        rcases le_or_gt x 0 with hx | hx
        · rw [persistenceProbStarted_neg_theta_xi_one_one hθ x,
            ite_eq_left_iff.mpr (fun h ↦ absurd hx h), zero_mul]
        · rw [laplaceDensity_one_of_nonneg hx.le, mul_zero]
    rw [h_eq, integral_zero]
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega,
      persistenceProbStarted_succ zero_le_one le_rfl θ y (k + 2)]
    have h_eq : (fun x ↦ persistenceProbStarted 1 θ x (k + 2) * laplaceDensity 1 x) =
        fun _ ↦ 0 := funext fun x ↦ by rw [ih x, zero_mul]
    rw [h_eq, integral_zero]

/-- Section 5 ($\theta < 0, \xi = 1$): unconditional persistence probability $p_n^1(\theta) = 0$
for all $n \ge 1$. -/
theorem persistenceProb_neg_theta_xi_one_eq_zero {θ : ℝ} (hθ : θ < 0)
    {n : ℕ} (hn : 1 ≤ n) :
    persistenceProb 1 θ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [persistenceProb_eq_integral_started zero_le_one le_rfl θ (k + 1)]
  have h_eq : (fun y ↦ persistenceProbStarted 1 θ y (k + 1) * laplaceDensity 1 y) = fun _ ↦ 0 :=
    funext fun y ↦ by
      rcases k with _ | m
      · rcases le_or_gt y 0 with hy | hy
        · rw [persistenceProbStarted_neg_theta_xi_one_one hθ y,
            ite_eq_left_iff.mpr (fun h ↦ absurd hy h), zero_mul]
        · rw [laplaceDensity_one_of_nonneg hy.le, mul_zero]
      · rw [persistenceProbStarted_neg_theta_xi_one_eq_zero hθ y (by omega), zero_mul]
  rw [h_eq, integral_zero]

end Papers.arxiv_2609_08794
