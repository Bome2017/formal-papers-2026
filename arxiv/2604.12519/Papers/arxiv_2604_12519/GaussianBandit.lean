module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Tobias J. Oechtering,
   Mikael Skoglund, "Instantiating Bayesian CVaR lower bounds in Interactive Decision Making
   Problems", arXiv:2604.12519 (v1), https://arxiv.org/abs/2604.12519v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12519.TwoPointHellinger
public import PaperLib.Probability.Decision.OnlineRegret.SequentialBanditKL
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Two-Armed Gaussian Bandits: α-Dependent Bayesian CVaR Lower Bounds

This module formalizes Theorem 2 (`thm:two-armed-gaussian-hellinger-cvar`) and the two-armed
bandit portion of Remark 1 (`rem:comparison-with-bayes-risk`) from `arXiv:2604.12519v1`,
instantiating the balanced two-point Hellinger--CVaR template on the canonical sequential bandit
interaction model (`ProbabilityTheory.SeqBanditHistory`, `ProbabilityTheory.banditTrajMeasure`, and
`ProbabilityTheory.banditHistoryPullCount`).

## Main definitions and results

* `Papers.arxiv_2604_12519.gaussianBanditEnv`,
  `Papers.arxiv_2604_12519.gaussianBanditRewardKernel`,
  `Papers.arxiv_2604_12519.gaussianBanditTrajKernel`,
  `Papers.arxiv_2604_12519.gaussianBanditTrajKernel_apply`: unit-variance two-armed Gaussian
  bandit reward kernel and induced finite-horizon ISDM trajectory kernel on
  `SeqBanditHistory (Fin 2) ℝ T`, agreeing pointwise with `banditTrajMeasure`.
* `Papers.arxiv_2604_12519.banditModelOne`, `Papers.arxiv_2604_12519.banditModelTwo`,
  `Papers.arxiv_2604_12519.twoArmedRegret`, `Papers.arxiv_2604_12519.twoArmedOptGap`:
  hard symmetric two-model Gaussian bandit subfamily `(±g/2, ∓g/2)`, genuine model-dependent
  bandit pseudo-regret `R_T(m, h)`, and optimal gap `g* = ρ*(α) / √T`.
* `Papers.arxiv_2604_12519.toReal_klDiv_gaussianBanditTrajKernel`,
  `Papers.arxiv_2604_12519.toReal_ehellingerSq_gaussianBanditTrajKernel_le`: exact sequential
  Gaussian KL divergence `g^2 * T / 2` and squared-Hellinger upper bound.
* `Papers.arxiv_2604_12519.banditVariationalObj`,
  `Papers.arxiv_2604_12519.sInf_banditVariationalObj`,
  `Papers.arxiv_2604_12519.two_armed_gaussian_hellinger_cvar_variational`,
  `Papers.arxiv_2604_12519.two_armed_gaussian_hellinger_cvar_psiAlpha`,
  `Papers.arxiv_2604_12519.two_armed_gaussian_hellinger_cvar_optimal`,
  `Papers.arxiv_2604_12519.two_armed_gaussian_worst_case_cvar_ereal`,
  `Papers.arxiv_2604_12519.two_armed_gaussian_worst_case_cvar_sSup`,
  `Papers.arxiv_2604_12519.two_armed_gaussian_worst_case_cvar_sSup_Ioc`,
  `Papers.arxiv_2604_12519.two_armed_gaussian_worst_case_cvar_sSup_prior`:
  variational (`t ∈ [0, gT]`), fixed-`g` closed-form `g * T * Ψ_α(g * √T)`, and worst-case
  `c_α * √T` Bayesian CVaR lower bounds (`thm:two-armed-gaussian-hellinger-cvar`).
* `Papers.arxiv_2604_12519.two_armed_gaussian_bayesRisk_benchmark`,
  `Papers.arxiv_2604_12519.two_armed_gaussian_cvar_strictly_exceeds_bayes_benchmark`:
  calibration against the `(2 / 27) * √T` expected-risk benchmark and strict excess for all
  `α ∈ (0, 1)` (`rem:comparison-with-bayes-risk`).

## Source correspondence

* `\label{thm:two-armed-gaussian-hellinger-cvar}` (`bare_jrnl.tex:1297-1367, 1850-1950`).
* `\label{rem:comparison-with-bayes-risk}` (`bare_jrnl.tex:1368-1373`).

## Formalization Notes

* In `thm:two-armed-gaussian-hellinger-cvar` (`bare_jrnl.tex:1333, 1902`), the variational
  minimization is restricted from `t ∈ ℝ` to `t ∈ [0, g * T]` so that the normalized hinge
  transform stays `[0, 1]`-valued and the minimum matches `g * T * Ψ_α(g * √T)`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2604_12519

/-! ### 1. Two-Armed Gaussian Bandit Environment and Trajectory Kernel -/

section BanditKernel

/-- Unit-variance two-armed Gaussian bandit environment mapping arm `a : Fin 2` to the Gaussian
reward law `N(m a, 1)` for any arm-mean vector `m : Fin 2 → ℝ`. -/
noncomputable def gaussianBanditEnv (m : Fin 2 → ℝ) : Kernel (Fin 2) ℝ :=
  Kernel.ofFunOfCountable fun a : Fin 2 ↦ gaussianReal (m a) 1

/-- Definitional unfolding of `gaussianBanditEnv`. -/
lemma gaussianBanditEnv_def (m : Fin 2 → ℝ) :
    gaussianBanditEnv m = Kernel.ofFunOfCountable fun a : Fin 2 ↦ gaussianReal (m a) 1 := by
  rfl

/-- Pointwise evaluation of `gaussianBanditEnv`. -/
@[simp, grind =]
lemma gaussianBanditEnv_apply (m : Fin 2 → ℝ) (a : Fin 2) :
    gaussianBanditEnv m a = gaussianReal (m a) 1 := by rfl

/-- Each unit-variance two-armed Gaussian bandit environment is a Markov kernel. -/
instance instIsMarkovKernelGaussianBanditEnv (m : Fin 2 → ℝ) :
    IsMarkovKernel (gaussianBanditEnv m) :=
  ⟨fun a ↦ by rw [gaussianBanditEnv_apply]; infer_instance⟩

private lemma measurable_finTwo_eval :
    Measurable fun p : (Fin 2 → ℝ) × Fin 2 ↦ p.1 p.2 := by
  have heq : (fun p : (Fin 2 → ℝ) × Fin 2 ↦ p.1 p.2) =
      fun p ↦ if p.2 = 0 then p.1 0 else p.1 1 := by
    ext ⟨m, a⟩
    fin_cases a <;> rfl
  rw [heq]
  exact Measurable.ite ((measurableSet_singleton (0 : Fin 2)).preimage measurable_snd)
    ((measurable_pi_apply 0).comp measurable_fst)
    ((measurable_pi_apply 1).comp measurable_fst)

/-- Jointly measurable one-step reward kernel mapping `(m, a) : (Fin 2 → ℝ) × Fin 2` to the
unit-variance Gaussian reward distribution `N(m a, 1)`. -/
noncomputable def gaussianBanditRewardKernel : Kernel ((Fin 2 → ℝ) × Fin 2) ℝ where
  toFun p := gaussianReal (p.1 p.2) 1
  measurable' := measurable_gaussianReal.comp (measurable_finTwo_eval.prodMk measurable_const)

/-- Definitional unfolding of `gaussianBanditRewardKernel` as a measure-valued map. -/
lemma gaussianBanditRewardKernel_def :
    (gaussianBanditRewardKernel : (Fin 2 → ℝ) × Fin 2 → Measure ℝ) =
      fun p ↦ gaussianReal (p.1 p.2) 1 := by rfl

/-- Pointwise evaluation of `gaussianBanditRewardKernel`. -/
@[simp, grind =]
lemma gaussianBanditRewardKernel_apply (p : (Fin 2 → ℝ) × Fin 2) :
    gaussianBanditRewardKernel p = gaussianReal (p.1 p.2) 1 := by rfl

/-- `gaussianBanditRewardKernel` is a Markov kernel. -/
instance instIsMarkovKernelGaussianBanditRewardKernel :
    IsMarkovKernel gaussianBanditRewardKernel :=
  ⟨fun p ↦ by rw [gaussianBanditRewardKernel_apply]; infer_instance⟩

/-- Finite-horizon ISDM trajectory kernel `m ↦ P^{m, π}_T` induced on `SeqBanditHistory (Fin 2) ℝ T`
by a sequential bandit policy `π` interacting with the unit-variance two-armed Gaussian
environment with mean vector `m : Fin 2 → ℝ`. -/
noncomputable def gaussianBanditTrajKernel
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2)) :
    ∀ T : ℕ, Kernel (Fin 2 → ℝ) (SeqBanditHistory (Fin 2) ℝ T)
  | 0 => Kernel.const (Fin 2 → ℝ) (Measure.dirac ⟨()⟩)
  | t + 1 =>
    gaussianBanditTrajKernel π t ⊗ₖ
      (((π t).prodMkLeft (Fin 2 → ℝ)) ⊗ₖ
        (gaussianBanditRewardKernel.comap
          (fun p : ((Fin 2 → ℝ) × SeqBanditHistory (Fin 2) ℝ t) × Fin 2 ↦ (p.1.1, p.2))
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))

/-- At horizon `0`, `gaussianBanditTrajKernel` is the constant Dirac law on the empty history. -/
@[simp, grind =]
lemma gaussianBanditTrajKernel_zero
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2)) :
    gaussianBanditTrajKernel π 0 = Kernel.const (Fin 2 → ℝ) (Measure.dirac ⟨()⟩) := by rfl

/-- One-step recursion for `gaussianBanditTrajKernel` via kernel composition-product. -/
lemma gaussianBanditTrajKernel_succ
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2)) (t : ℕ) :
    gaussianBanditTrajKernel π (t + 1) =
      gaussianBanditTrajKernel π t ⊗ₖ
        (((π t).prodMkLeft (Fin 2 → ℝ)) ⊗ₖ
          (gaussianBanditRewardKernel.comap
            (fun p : ((Fin 2 → ℝ) × SeqBanditHistory (Fin 2) ℝ t) × Fin 2 ↦ (p.1.1, p.2))
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))) := by rfl

/-- Every Markov sequential policy induces a Markov trajectory kernel
`gaussianBanditTrajKernel π T`. -/
instance instIsMarkovKernelGaussianBanditTrajKernel
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2))
    [∀ t, IsMarkovKernel (π t)] :
    ∀ T : ℕ, IsMarkovKernel (gaussianBanditTrajKernel π T)
  | 0 => by
    rw [gaussianBanditTrajKernel_zero]
    infer_instance
  | t + 1 => by
    have _ := instIsMarkovKernelGaussianBanditTrajKernel π t
    rw [gaussianBanditTrajKernel_succ]
    infer_instance

/-- Pointwise agreement of `gaussianBanditTrajKernel π T m` with the canonical trajectory measure
`banditTrajMeasure π (gaussianBanditEnv m) T`. -/
theorem gaussianBanditTrajKernel_apply
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2))
    [∀ t, IsMarkovKernel (π t)] (T : ℕ) (m : Fin 2 → ℝ) :
    gaussianBanditTrajKernel π T m = banditTrajMeasure π (gaussianBanditEnv m) T := by
  induction T with
  | zero =>
    rw [gaussianBanditTrajKernel_zero, Kernel.const_apply, banditTrajMeasure_zero]
  | succ t ih =>
    rw [gaussianBanditTrajKernel_succ, Kernel.compProd_apply_eq_compProd_sectR, ih,
      banditTrajMeasure_succ]
    congr 1
    ext h s hs
    rw [Kernel.sectR_apply, Kernel.compProd_apply_eq_compProd_sectR, Kernel.prodMkLeft_apply,
      seqBanditStepKernel_apply]
    congr 1

end BanditKernel

/-! ### 2. Hard Two-Environment Subfamily and Pseudo-Regret -/

section ModelsAndRegret

/-- First hard two-armed Gaussian bandit mean vector `M₁ = (g / 2, -g / 2)`. -/
noncomputable def banditModelOne (g : ℝ) : Fin 2 → ℝ := ![g / 2, -g / 2]

/-- Second hard two-armed Gaussian bandit mean vector `M₂ = (-g / 2, g / 2)`. -/
noncomputable def banditModelTwo (g : ℝ) : Fin 2 → ℝ := ![-g / 2, g / 2]

/-- Definitional unfolding of `banditModelOne`. -/
lemma banditModelOne_def (g : ℝ) : banditModelOne g = ![g / 2, -g / 2] := by rfl

/-- Pointwise evaluation of `banditModelOne`. -/
@[simp, grind =]
lemma banditModelOne_apply (g : ℝ) (a : Fin 2) :
    banditModelOne g a = ![g / 2, -g / 2] a := by rfl

/-- Definitional unfolding of `banditModelTwo`. -/
lemma banditModelTwo_def (g : ℝ) : banditModelTwo g = ![-g / 2, g / 2] := by rfl

/-- Pointwise evaluation of `banditModelTwo`. -/
@[simp, grind =]
lemma banditModelTwo_apply (g : ℝ) (a : Fin 2) :
    banditModelTwo g a = ![-g / 2, g / 2] a := by rfl

/-- Model-dependent finite-horizon bandit pseudo-regret
`R_T(m, h) = ∑ a, N_a(h) * (max (m 0) (m 1) - m a)` for any mean vector `m : Fin 2 → ℝ` and
interaction history `h : SeqBanditHistory (Fin 2) ℝ T`. -/
noncomputable def twoArmedRegret {T : ℕ} :
    (Fin 2 → ℝ) × SeqBanditHistory (Fin 2) ℝ T → ℝ :=
  fun p ↦ ∑ a : Fin 2, (banditHistoryPullCount a p.2 : ℝ) * (max (p.1 0) (p.1 1) - p.1 a)

/-- Definitional unfolding of `twoArmedRegret`. -/
lemma twoArmedRegret_def {T : ℕ} :
    (twoArmedRegret : (Fin 2 → ℝ) × SeqBanditHistory (Fin 2) ℝ T → ℝ) =
      fun p ↦
        ∑ a : Fin 2, (banditHistoryPullCount a p.2 : ℝ) * (max (p.1 0) (p.1 1) - p.1 a) := by
  rfl

/-- Pointwise evaluation of `twoArmedRegret`. -/
@[simp, grind =]
lemma twoArmedRegret_apply {T : ℕ} (p : (Fin 2 → ℝ) × SeqBanditHistory (Fin 2) ℝ T) :
    twoArmedRegret p =
      ∑ a : Fin 2, (banditHistoryPullCount a p.2 : ℝ) * (max (p.1 0) (p.1 1) - p.1 a) := by rfl

/-- Joint measurability of `twoArmedRegret` on `(Fin 2 → ℝ) × SeqBanditHistory (Fin 2) ℝ T`. -/
@[fun_prop]
theorem measurable_twoArmedRegret {T : ℕ} : Measurable (twoArmedRegret (T := T)) := by
  have heq : (twoArmedRegret (T := T)) =
      fun p ↦
        ∑ a : Fin 2, (banditHistoryPullCount a p.2 : ℝ) * (max (p.1 0) (p.1 1) - p.1 a) := by
    rfl
  rw [heq]
  refine Finset.measurable_sum _ fun a _ ↦ ?_
  have hcnt : Measurable fun p : (Fin 2 → ℝ) × SeqBanditHistory (Fin 2) ℝ T ↦
      (banditHistoryPullCount a p.2 : ℝ) :=
    measurable_from_top.comp ((measurable_banditHistoryPullCount a).comp measurable_snd)
  have hm0 : Measurable fun p : (Fin 2 → ℝ) × SeqBanditHistory (Fin 2) ℝ T ↦ p.1 0 :=
    (measurable_pi_apply 0).comp measurable_fst
  have hm1 : Measurable fun p : (Fin 2 → ℝ) × SeqBanditHistory (Fin 2) ℝ T ↦ p.1 1 :=
    (measurable_pi_apply 1).comp measurable_fst
  have hma : Measurable fun p : (Fin 2 → ℝ) × SeqBanditHistory (Fin 2) ℝ T ↦ p.1 a :=
    (measurable_pi_apply a).comp measurable_fst
  exact hcnt.mul ((hm0.max hm1).sub hma)

/-- At horizon `0`, `twoArmedRegret` vanishes identically. -/
lemma twoArmedRegret_zero (p : (Fin 2 → ℝ) × SeqBanditHistory (Fin 2) ℝ 0) :
    twoArmedRegret p = 0 := by
  simp [twoArmedRegret_apply]

/-- Nonnegativity of `twoArmedRegret` on all models and histories. -/
lemma twoArmedRegret_nonneg {T : ℕ} (p : (Fin 2 → ℝ) × SeqBanditHistory (Fin 2) ℝ T) :
    0 ≤ twoArmedRegret p := by
  rw [twoArmedRegret_apply]
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
  fin_cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Under `banditModelOne g` (`0 ≤ g`), arm `0` is optimal and pseudo-regret equals
`g * N₁(h)`. -/
lemma twoArmedRegret_banditModelOne {T : ℕ} {g : ℝ} (hg : 0 ≤ g)
    (h : SeqBanditHistory (Fin 2) ℝ T) :
    twoArmedRegret (banditModelOne g, h) = g * (banditHistoryPullCount 1 h : ℝ) := by
  rw [twoArmedRegret_apply, Fin.sum_univ_two]
  simp only [banditModelOne_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [max_eq_left (by linarith)]
  ring

/-- Under `banditModelTwo g` (`0 ≤ g`), arm `1` is optimal and pseudo-regret equals
`g * N₀(h)`. -/
lemma twoArmedRegret_banditModelTwo {T : ℕ} {g : ℝ} (hg : 0 ≤ g)
    (h : SeqBanditHistory (Fin 2) ℝ T) :
    twoArmedRegret (banditModelTwo g, h) = g * (banditHistoryPullCount 0 h : ℝ) := by
  rw [twoArmedRegret_apply, Fin.sum_univ_two]
  simp only [banditModelTwo_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [max_eq_right (by linarith)]
  ring

/-- Boundedness `0 ≤ R_T(M₁, h) ≤ g * T` for `0 ≤ g`. -/
lemma twoArmedRegret_mem_Icc_banditModelOne {T : ℕ} {g : ℝ} (hg : 0 ≤ g)
    (h : SeqBanditHistory (Fin 2) ℝ T) :
    twoArmedRegret (banditModelOne g, h) ∈ Set.Icc 0 (g * T) := by
  rw [twoArmedRegret_banditModelOne hg]
  refine ⟨mul_nonneg hg (Nat.cast_nonneg _), mul_le_mul_of_nonneg_left ?_ hg⟩
  exact_mod_cast banditHistoryPullCount_le (1 : Fin 2) h

/-- Boundedness `0 ≤ R_T(M₂, h) ≤ g * T` for `0 ≤ g`. -/
lemma twoArmedRegret_mem_Icc_banditModelTwo {T : ℕ} {g : ℝ} (hg : 0 ≤ g)
    (h : SeqBanditHistory (Fin 2) ℝ T) :
    twoArmedRegret (banditModelTwo g, h) ∈ Set.Icc 0 (g * T) := by
  rw [twoArmedRegret_banditModelTwo hg]
  refine ⟨mul_nonneg hg (Nat.cast_nonneg _), mul_le_mul_of_nonneg_left ?_ hg⟩
  exact_mod_cast banditHistoryPullCount_le (0 : Fin 2) h

/-- Balanced-pair identity `R_T(M₁, h) + R_T(M₂, h) = g * T` for every history `h` and `0 ≤ g`. -/
theorem twoArmedRegret_pair_add {T : ℕ} {g : ℝ} (hg : 0 ≤ g)
    (h : SeqBanditHistory (Fin 2) ℝ T) :
    twoArmedRegret (banditModelOne g, h) + twoArmedRegret (banditModelTwo g, h) = g * T := by
  rw [twoArmedRegret_banditModelOne hg, twoArmedRegret_banditModelTwo hg]
  have hsum :
      (banditHistoryPullCount (0 : Fin 2) h : ℝ) +
        (banditHistoryPullCount (1 : Fin 2) h : ℝ) = T := by
    have hnat := sum_banditHistoryPullCount (A := Fin 2) T h
    rw [Fin.sum_univ_two] at hnat
    exact_mod_cast hnat
  calc g * (banditHistoryPullCount 1 h : ℝ) + g * (banditHistoryPullCount 0 h : ℝ)
      = g * ((banditHistoryPullCount 0 h : ℝ) + (banditHistoryPullCount 1 h : ℝ)) := by ring
    _ = g * T := by rw [hsum]

/-- Optimal worst-case separation gap `g*(T, α) = ρ*(α) / √T`. -/
noncomputable def twoArmedOptGap (T : ℕ) (α : ℝ) : ℝ :=
  optimalRho α / Real.sqrt T

/-- Definitional unfolding of `twoArmedOptGap`. -/
lemma twoArmedOptGap_def (T : ℕ) (α : ℝ) :
    twoArmedOptGap T α = optimalRho α / Real.sqrt T := by rfl

/-- Pointwise evaluation of `twoArmedOptGap`. -/
@[simp, grind =]
lemma twoArmedOptGap_apply (T : ℕ) (α : ℝ) :
    twoArmedOptGap T α = optimalRho α / Real.sqrt T := by rfl

/-- Strict positivity of `twoArmedOptGap T α` whenever `0 < T`. -/
lemma twoArmedOptGap_pos {T : ℕ} (hT : 0 < T) (α : ℝ) : 0 < twoArmedOptGap T α :=
  div_pos optimalRho_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT))

end ModelsAndRegret

/-! ### 3. Sequential Trajectory KL Divergence and Hellinger Budget -/

section DivergenceBudget

private lemma klDiv_gaussianBanditEnv_pair (g : ℝ) (a : Fin 2) :
    klDiv (gaussianBanditEnv (banditModelOne g) a) (gaussianBanditEnv (banditModelTwo g) a) =
      ENNReal.ofReal (g ^ 2 / 2) := by
  rw [gaussianBanditEnv_apply, gaussianBanditEnv_apply,
    klDiv_gaussianReal_same_var _ _ one_ne_zero]
  fin_cases a
  · simp only [banditModelOne_apply, banditModelTwo_apply]
    congr 1
    norm_num
    ring
  · simp only [banditModelOne_apply, banditModelTwo_apply]
    congr 1
    norm_num
    ring

private lemma toReal_klDiv_gaussianBanditEnv_pair (g : ℝ) (a : Fin 2) :
    (klDiv (gaussianBanditEnv (banditModelOne g) a)
      (gaussianBanditEnv (banditModelTwo g) a)).toReal = g ^ 2 / 2 := by
  rw [klDiv_gaussianBanditEnv_pair, ENNReal.toReal_ofReal (by positivity)]

/-- Finiteness of the sequential KL divergence between the two hard Gaussian bandit trajectory
laws. -/
theorem klDiv_gaussianBanditTrajKernel_ne_top
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2))
    [∀ t, IsMarkovKernel (π t)] (T : ℕ) (g : ℝ) :
    klDiv ((gaussianBanditTrajKernel π T) (banditModelOne g))
        ((gaussianBanditTrajKernel π T) (banditModelTwo g)) ≠ ∞ := by
  rw [gaussianBanditTrajKernel_apply, gaussianBanditTrajKernel_apply]
  refine klDiv_banditTrajMeasure_ne_top π _ _ T
    (B := ENNReal.ofReal (g ^ 2 / 2)) (fun a ↦ ?_) ENNReal.ofReal_ne_top
  rw [klDiv_gaussianBanditEnv_pair]

/-- Exact trajectory KL divergence identity (Step 2 of `thm:two-armed-gaussian-hellinger-cvar`):
`D_KL(P^{M₁, π}_T || P^{M₂, π}_T) = g^2 * T / 2`. -/
theorem toReal_klDiv_gaussianBanditTrajKernel
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2))
    [∀ t, IsMarkovKernel (π t)] (T : ℕ) (g : ℝ) :
    (klDiv ((gaussianBanditTrajKernel π T) (banditModelOne g))
        ((gaussianBanditTrajKernel π T) (banditModelTwo g))).toReal =
      g ^ 2 * T / 2 := by
  rw [gaussianBanditTrajKernel_apply, gaussianBanditTrajKernel_apply,
    toReal_klDiv_banditTrajMeasure_eq_sum_integral]
  · set μ := banditTrajMeasure π (gaussianBanditEnv (banditModelOne g)) T
    simp_rw [toReal_klDiv_gaussianBanditEnv_pair]
    rw [← Finset.sum_mul, Fin.sum_univ_two,
      ← integral_add (integrable_banditHistoryPullCount (Y := ℝ) 0 μ)
        (integrable_banditHistoryPullCount (Y := ℝ) 1 μ)]
    have hsum : (fun ω : SeqBanditHistory (Fin 2) ℝ T ↦
        (banditHistoryPullCount (0 : Fin 2) ω : ℝ) +
          (banditHistoryPullCount (1 : Fin 2) ω : ℝ)) =
        fun _ ↦ (T : ℝ) := by
      funext ω
      have hnat := sum_banditHistoryPullCount (A := Fin 2) T ω
      rw [Fin.sum_univ_two] at hnat
      exact_mod_cast hnat
    rw [hsum, integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  · intro a
    rw [klDiv_gaussianBanditEnv_pair]
    exact ENNReal.ofReal_ne_top

/-- Squared-Hellinger trajectory divergence upper bound (Step 2 of
`thm:two-armed-gaussian-hellinger-cvar`):
`D_{H^2}(P^{M₁, π}_T || P^{M₂, π}_T) ≤ g^2 * T / 2`. -/
theorem toReal_ehellingerSq_gaussianBanditTrajKernel_le
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2))
    [∀ t, IsMarkovKernel (π t)] (T : ℕ) (g : ℝ) :
    (ehellingerSq ((gaussianBanditTrajKernel π T) (banditModelOne g))
        ((gaussianBanditTrajKernel π T) (banditModelTwo g))).toReal ≤
      g ^ 2 * T / 2 := by
  have hle := toReal_ehellingerSq_le_toReal_klDiv
    (klDiv_gaussianBanditTrajKernel_ne_top π T g)
  exact hle.trans_eq (toReal_klDiv_gaussianBanditTrajKernel π T g)

end DivergenceBudget

/-! ### 4. Variational and Fixed-`g` Closed-Form Lower Bounds -/

section FixedGapBounds

/-- Variational objective over `t ∈ [0, g * T]` for the two-armed Gaussian bandit CVaR lower
bound (`thm:two-armed-gaussian-hellinger-cvar`). -/
noncomputable def banditVariationalObj (T : ℕ) (g α t : ℝ) : ℝ :=
  t + (g * T) / (1 - α) *
    (max (Real.sqrt (max ((g * T / 2 - t) / (g * T)) 0) - g * Real.sqrt T / Real.sqrt 2) 0) ^ 2

/-- Definitional unfolding of `banditVariationalObj`. -/
lemma banditVariationalObj_def (T : ℕ) (g α t : ℝ) :
    banditVariationalObj T g α t =
      t + (g * T) / (1 - α) *
        (max (Real.sqrt (max ((g * T / 2 - t) / (g * T)) 0) -
          g * Real.sqrt T / Real.sqrt 2) 0) ^ 2 := by rfl

/-- Pointwise evaluation of `banditVariationalObj`. -/
@[simp, grind =]
lemma banditVariationalObj_apply (T : ℕ) (g α t : ℝ) :
    banditVariationalObj T g α t =
      t + (g * T) / (1 - α) *
        (max (Real.sqrt (max ((g * T / 2 - t) / (g * T)) 0) -
          g * Real.sqrt T / Real.sqrt 2) 0) ^ 2 := by rfl

private lemma banditVariationalObj_eq_balancedHellingerObj {T : ℕ} (hT : 0 < T)
    {g : ℝ} (hg : 0 < g) (α t : ℝ) :
    banditVariationalObj T g α t = balancedHellingerObj (g * T) (g ^ 2 * T / 2) α t := by
  have hgT : g * T ≠ 0 := (mul_pos hg (Nat.cast_pos.mpr hT)).ne'
  have harg : (g * T / 2 - t) / (g * T) = 1 / 2 - t / (g * T) := by
    field_simp [hgT]
  have hsqrt : Real.sqrt (g ^ 2 * T / 2) = g * Real.sqrt T / Real.sqrt 2 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg.le]
  rw [banditVariationalObj_def, balancedHellingerObj_def, harg, hsqrt]

private lemma sqrt_two_mul_half_sq (T : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    Real.sqrt (2 * (g ^ 2 * T / 2)) = g * Real.sqrt T := by
  have h2 : 2 * (g ^ 2 * (T : ℝ) / 2) = g ^ 2 * T := by ring
  rw [h2, Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg]

/-- Exact attainment of the minimum of `banditVariationalObj T g α` on `[0, g * T]` with closed
form `g * T * Ψ_α(g * √T)`. -/
theorem isLeast_banditVariationalObj {T : ℕ} (hT : 0 < T) {g α : ℝ} (hg : 0 < g)
    (hα : α ∈ Set.Ico 0 1) :
    IsLeast ((banditVariationalObj T g α) '' Set.Icc 0 (g * T))
      (g * T * psiAlpha α (g * Real.sqrt T)) := by
  have hfun : banditVariationalObj T g α = balancedHellingerObj (g * T) (g ^ 2 * T / 2) α := by
    funext t
    exact banditVariationalObj_eq_balancedHellingerObj hT hg α t
  rw [hfun, ← sqrt_two_mul_half_sq T hg.le]
  exact isLeast_balancedHellingerObj (g ^ 2 * T / 2) (mul_pos hg (Nat.cast_pos.mpr hT)) hα

/-- Infimum evaluation of `banditVariationalObj` on `[0, g * T]`:
`sInf (banditVariationalObj T g α '' [0, g * T]) = g * T * Ψ_α(g * √T)`. -/
theorem sInf_banditVariationalObj {T : ℕ} (hT : 0 < T) {g α : ℝ} (hg : 0 < g)
    (hα : α ∈ Set.Ico 0 1) :
    sInf ((banditVariationalObj T g α) '' Set.Icc 0 (g * T)) =
      g * T * psiAlpha α (g * Real.sqrt T) :=
  (isLeast_banditVariationalObj hT hg hα).csInf_eq

/-- **Variational two-armed Gaussian bandit CVaR lower bound
(`thm:two-armed-gaussian-hellinger-cvar`, Part 2)**: for `0 < T`, `0 < g`, and `α ∈ [0, 1)`,
the infimum over `t ∈ [0, g * T]` of `banditVariationalObj T g α t` lower bounds the Bayesian CVaR
of `twoArmedRegret` under the symmetric two-point prior on `{M₁, M₂}`. -/
theorem two_armed_gaussian_hellinger_cvar_variational
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2)) [∀ t, IsMarkovKernel (π t)]
    {T : ℕ} (hT : 0 < T) {g α : ℝ} (hg : 0 < g) (hα : α ∈ Set.Ico 0 1) :
    sInf ((banditVariationalObj T g α) '' Set.Icc 0 (g * T)) ≤
      bayesianCVaR (twoPointPrior (banditModelOne g) (banditModelTwo g))
        (gaussianBanditTrajKernel π T) α twoArmedRegret := by
  have hfun : banditVariationalObj T g α = balancedHellingerObj (g * T) (g ^ 2 * T / 2) α := by
    funext t
    exact banditVariationalObj_eq_balancedHellingerObj hT hg α t
  rw [hfun]
  exact balanced_two_point_hellinger_cvar_lower_bound (banditModelOne g) (banditModelTwo g)
    (gaussianBanditTrajKernel π T) (mul_pos hg (Nat.cast_pos.mpr hT)) hα measurable_twoArmedRegret
    (twoArmedRegret_mem_Icc_banditModelOne hg.le)
    (twoArmedRegret_mem_Icc_banditModelTwo hg.le)
    (fun h ↦ (twoArmedRegret_pair_add hg.le h).ge)
    (toReal_ehellingerSq_gaussianBanditTrajKernel_le π T g)

/-- **Fixed-`g` closed-form two-armed Gaussian bandit CVaR lower bound
(`thm:two-armed-gaussian-hellinger-cvar`, Part 1)**: for every horizon `T : ℕ`, gap `g > 0`,
risk level `α ∈ [0, 1)`, and sequential Markov policy `π`,
`g * T * Ψ_α(g * √T) ≤ bayesianCVaR μ P^{·, π}_T α R_T`. -/
theorem two_armed_gaussian_hellinger_cvar_psiAlpha
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2)) [∀ t, IsMarkovKernel (π t)]
    (T : ℕ) {g α : ℝ} (hg : 0 < g) (hα : α ∈ Set.Ico 0 1) :
    g * T * psiAlpha α (g * Real.sqrt T) ≤
      bayesianCVaR (twoPointPrior (banditModelOne g) (banditModelTwo g))
        (gaussianBanditTrajKernel π T) α twoArmedRegret := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hzero : (twoArmedRegret (T := 0)) = 0 := by
      funext p
      exact twoArmedRegret_zero p
    rw [bayesianCVaR_apply, hzero, rvExpectedShortfall_zero_Ico hα]
    simp
  · rw [← sInf_banditVariationalObj hT hg hα]
    exact two_armed_gaussian_hellinger_cvar_variational π hT hg hα

end FixedGapBounds

/-! ### 5. Optimal Gap Choice and Worst-Case `c_α √T` Lower Bounds -/

section WorstCaseBounds

private lemma optGap_mul_sqrt {T : ℕ} (hT : 0 < T) (α : ℝ) :
    twoArmedOptGap T α * Real.sqrt T = optimalRho α := by
  have hsq : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne'
  rw [twoArmedOptGap_apply, div_mul_cancel₀ _ hsq]

private lemma optGap_mul_natCast {T : ℕ} (hT : 0 < T) (α : ℝ) :
    twoArmedOptGap T α * T = optimalRho α * Real.sqrt T := by
  have hsq : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne'
  calc twoArmedOptGap T α * T
      = (optimalRho α / Real.sqrt T) * (Real.sqrt T * Real.sqrt T) := by
        rw [twoArmedOptGap_apply, Real.mul_self_sqrt (Nat.cast_nonneg T)]
    _ = optimalRho α * Real.sqrt T := by field_simp [hsq]

/-- **Optimized hard-prior Bayesian CVaR lower bound (`thm:two-armed-gaussian-hellinger-cvar`,
Part 3)**: at `g* = twoArmedOptGap T α`, `bayesianCVaR` under `twoPointPrior` is at least
`c_α * √T`. -/
theorem two_armed_gaussian_hellinger_cvar_optimal
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2)) [∀ t, IsMarkovKernel (π t)]
    {T : ℕ} (hT : 0 < T) {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    cAlpha α * Real.sqrt T ≤
      bayesianCVaR
        (twoPointPrior (banditModelOne (twoArmedOptGap T α))
          (banditModelTwo (twoArmedOptGap T α)))
        (gaussianBanditTrajKernel π T) α twoArmedRegret := by
  have hbound := two_armed_gaussian_hellinger_cvar_psiAlpha π T (twoArmedOptGap_pos hT α) hα
  rwa [optGap_mul_sqrt hT, optGap_mul_natCast hT, mul_right_comm,
    optimalRho_mul_psiAlpha hα.1 hα.2] at hbound

/-- For every `T : ℕ`, `α ∈ [0, 1)`, and sequential policy `π`, the `EReal` supremum over
symmetric two-point priors with `g > 0` is bounded above by the `EReal` supremum over all
probability priors `ν` on `Fin 2 → ℝ`. -/
theorem two_armed_gaussian_iSup_twoPoint_le_ereal
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2)) (T : ℕ) (α : ℝ) :
    (⨆ (g : ℝ) (_ : 0 < g),
        (bayesianCVaR (twoPointPrior (banditModelOne g) (banditModelTwo g))
          (gaussianBanditTrajKernel π T) α twoArmedRegret : EReal)) ≤
      ⨆ (ν : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure ν),
        (bayesianCVaR ν (gaussianBanditTrajKernel π T) α twoArmedRegret : EReal) := by
  refine iSup₂_le fun g _ ↦ ?_
  exact le_iSup₂ (f := fun (ν : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure ν) ↦
    (bayesianCVaR ν (gaussianBanditTrajKernel π T) α twoArmedRegret : EReal))
    (twoPointPrior (banditModelOne g) (banditModelTwo g)) inferInstance

/-- **Worst-case `c_α * √T` Bayesian CVaR lower bound (`EReal` form,
`thm:two-armed-gaussian-hellinger-cvar`, Part 3)**: holds unconditionally for all horizons
`T : ℕ`, risk levels `α ∈ [0, 1)`, and sequential Markov policies `π` without boundedness side
conditions. -/
theorem two_armed_gaussian_worst_case_cvar_ereal
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2)) [∀ t, IsMarkovKernel (π t)]
    (T : ℕ) {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    ((cAlpha α * Real.sqrt T : ℝ) : EReal) ≤
      ⨆ (g : ℝ) (_ : 0 < g),
        (bayesianCVaR (twoPointPrior (banditModelOne g) (banditModelTwo g))
          (gaussianBanditTrajKernel π T) α twoArmedRegret : EReal) ∧
    ((cAlpha α * Real.sqrt T : ℝ) : EReal) ≤
      ⨆ (ν : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure ν),
        (bayesianCVaR ν (gaussianBanditTrajKernel π T) α twoArmedRegret : EReal) := by
  have h1 : ((cAlpha α * Real.sqrt T : ℝ) : EReal) ≤
      ⨆ (g : ℝ) (_ : 0 < g),
        (bayesianCVaR (twoPointPrior (banditModelOne g) (banditModelTwo g))
          (gaussianBanditTrajKernel π T) α twoArmedRegret : EReal) := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · have hzero : (twoArmedRegret (T := 0)) = 0 := by
        funext p
        exact twoArmedRegret_zero p
      have h0 : bayesianCVaR (twoPointPrior (banditModelOne 1) (banditModelTwo 1))
          (gaussianBanditTrajKernel π 0) α twoArmedRegret = 0 := by
        rw [bayesianCVaR_apply, hzero, rvExpectedShortfall_zero_Ico hα]
      have hle : ((cAlpha α * Real.sqrt (0 : ℕ) : ℝ) : EReal) ≤
          (bayesianCVaR (twoPointPrior (banditModelOne 1) (banditModelTwo 1))
            (gaussianBanditTrajKernel π 0) α twoArmedRegret : EReal) := by
        rw [h0]
        simp
      exact hle.trans (le_iSup₂ (f := fun (g : ℝ) (_ : 0 < g) ↦
        (bayesianCVaR (twoPointPrior (banditModelOne g) (banditModelTwo g))
          (gaussianBanditTrajKernel π 0) α twoArmedRegret : EReal)) 1 zero_lt_one)
    · exact (EReal.coe_le_coe_iff.mpr (two_armed_gaussian_hellinger_cvar_optimal π hT hα)).trans
        (le_iSup₂ (f := fun (g : ℝ) (_ : 0 < g) ↦
          (bayesianCVaR (twoPointPrior (banditModelOne g) (banditModelTwo g))
            (gaussianBanditTrajKernel π T) α twoArmedRegret : EReal))
          (twoArmedOptGap T α) (twoArmedOptGap_pos hT α))
  exact ⟨h1, h1.trans (two_armed_gaussian_iSup_twoPoint_le_ereal π T α)⟩

private lemma dirac_compProd_eq_map {M X : Type*} [MeasurableSpace M] [MeasurableSpace X]
    (m : M) (P : Kernel M X) [IsMarkovKernel P] :
    Measure.dirac m ⊗ₘ P = (P m).map (Prod.mk m) := by
  ext s hs
  rw [Measure.compProd_apply hs, lintegral_dirac' m (Kernel.measurable_kernel_prodMk_left hs),
    Measure.map_apply measurable_prodMk_left hs]

private lemma ae_mem_Icc_twoPointPrior_twoArmedRegret
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2)) [∀ t, IsMarkovKernel (π t)]
    (T : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    ∀ᵐ p ∂(twoPointPrior (banditModelOne g) (banditModelTwo g) ⊗ₘ
        gaussianBanditTrajKernel π T),
      twoArmedRegret p ∈ Set.Icc 0 (g * T) := by
  set M₁ := banditModelOne g
  set M₂ := banditModelTwo g
  set P := gaussianBanditTrajKernel π T
  rw [twoPointPrior_eq_add_dirac M₁ M₂, Measure.compProd_add_left,
    Measure.compProd_smul_left, Measure.compProd_smul_left,
    dirac_compProd_eq_map M₁ P, dirac_compProd_eq_map M₂ P]
  refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_map_iff measurable_prodMk_left.aemeasurable
      (measurable_twoArmedRegret measurableSet_Icc)]
    exact Filter.Eventually.of_forall (twoArmedRegret_mem_Icc_banditModelOne hg)
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_map_iff measurable_prodMk_left.aemeasurable
      (measurable_twoArmedRegret measurableSet_Icc)]
    exact Filter.Eventually.of_forall (twoArmedRegret_mem_Icc_banditModelTwo hg)

private lemma bayesianCVaR_twoPoint_le_mul
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2)) [∀ t, IsMarkovKernel (π t)]
    (T : ℕ) {g α : ℝ} (hg : 0 ≤ g) (hα : α ∈ Set.Ico 0 1) :
    bayesianCVaR (twoPointPrior (banditModelOne g) (banditModelTwo g))
        (gaussianBanditTrajKernel π T) α twoArmedRegret ≤ g * T := by
  rw [bayesianCVaR_apply]
  exact (rvExpectedShortfall_mem_Icc_of_ae_mem_Icc (mul_nonneg hg (Nat.cast_nonneg T))
    measurable_twoArmedRegret.aemeasurable
    (ae_mem_Icc_twoPointPrior_twoArmedRegret π T hg) hα).2

/-- **Worst-case `c_α * √T` Bayesian CVaR lower bound (real `sSup` form over any `BddAbove` gap
family `I : Set ℝ`, `thm:two-armed-gaussian-hellinger-cvar`, Part 3)**: holds whenever `I`
contains `twoArmedOptGap T α` (when `0 < T`) or is nonempty (when `T = 0`). -/
theorem two_armed_gaussian_worst_case_cvar_sSup
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2)) [∀ t, IsMarkovKernel (π t)]
    (T : ℕ) {α : ℝ} (hα : α ∈ Set.Ico 0 1) (I : Set ℝ)
    (hI_pos : 0 < T → twoArmedOptGap T α ∈ I) (hI_zero : T = 0 → I.Nonempty)
    (hbdd : BddAbove ((fun g ↦
      bayesianCVaR (twoPointPrior (banditModelOne g) (banditModelTwo g))
        (gaussianBanditTrajKernel π T) α twoArmedRegret) '' I)) :
    cAlpha α * Real.sqrt T ≤
      sSup ((fun g ↦
        bayesianCVaR (twoPointPrior (banditModelOne g) (banditModelTwo g))
          (gaussianBanditTrajKernel π T) α twoArmedRegret) '' I) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · obtain ⟨g₀, hg₀⟩ := hI_zero rfl
    have hzero : (twoArmedRegret (T := 0)) = 0 := by
      funext p
      exact twoArmedRegret_zero p
    have h0 : bayesianCVaR (twoPointPrior (banditModelOne g₀) (banditModelTwo g₀))
        (gaussianBanditTrajKernel π 0) α twoArmedRegret = 0 := by
      rw [bayesianCVaR_apply, hzero, rvExpectedShortfall_zero_Ico hα]
    calc cAlpha α * Real.sqrt (0 : ℕ) = 0 := by simp
      _ = bayesianCVaR (twoPointPrior (banditModelOne g₀) (banditModelTwo g₀))
          (gaussianBanditTrajKernel π 0) α twoArmedRegret := h0.symm
      _ ≤ sSup ((fun g ↦
          bayesianCVaR (twoPointPrior (banditModelOne g) (banditModelTwo g))
            (gaussianBanditTrajKernel π 0) α twoArmedRegret) '' I) :=
        le_csSup hbdd ⟨g₀, hg₀, rfl⟩
  · exact (two_armed_gaussian_hellinger_cvar_optimal π hT hα).trans
      (le_csSup hbdd ⟨twoArmedOptGap T α, hI_pos hT, rfl⟩)

/-- **Unconditional bounded-gap real `sSup` lower bound (`thm:two-armed-gaussian-hellinger-cvar`,
Part 3)**: over `g ∈ Set.Ioc 0 G` for any cap `G > 0` dominating `twoArmedOptGap T α`, boundedness
holds automatically via `bayesianCVaR ≤ G * T` and the supremum is at least `c_α * √T`. -/
theorem two_armed_gaussian_worst_case_cvar_sSup_Ioc
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2)) [∀ t, IsMarkovKernel (π t)]
    (T : ℕ) {α G : ℝ} (hα : α ∈ Set.Ico 0 1) (hG : 0 < G)
    (hopt : 0 < T → twoArmedOptGap T α ≤ G) :
    cAlpha α * Real.sqrt T ≤
      sSup ((fun g ↦
        bayesianCVaR (twoPointPrior (banditModelOne g) (banditModelTwo g))
          (gaussianBanditTrajKernel π T) α twoArmedRegret) '' Set.Ioc 0 G) := by
  have hbdd : BddAbove ((fun g ↦
      bayesianCVaR (twoPointPrior (banditModelOne g) (banditModelTwo g))
        (gaussianBanditTrajKernel π T) α twoArmedRegret) '' Set.Ioc 0 G) := by
    refine ⟨G * T, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact (bayesianCVaR_twoPoint_le_mul π T hg.1.le hα).trans
      (mul_le_mul_of_nonneg_right hg.2 (Nat.cast_nonneg T))
  exact two_armed_gaussian_worst_case_cvar_sSup π T hα (Set.Ioc 0 G)
    (fun hT ↦ ⟨twoArmedOptGap_pos hT α, hopt hT⟩)
    (fun _ ↦ ⟨G, ⟨hG, le_rfl⟩⟩) hbdd

/-- **Worst-case `c_α * √T` Bayesian CVaR lower bound (real `sSup` form over a prior family `S`,
`thm:two-armed-gaussian-hellinger-cvar`, Part 3)**: holds for any `BddAbove` prior family `S`
containing the hard two-point prior at `g* = twoArmedOptGap T α` (when `0 < T`) or any
probability prior (when `T = 0`). -/
theorem two_armed_gaussian_worst_case_cvar_sSup_prior
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2)) [∀ t, IsMarkovKernel (π t)]
    (T : ℕ) {α : ℝ} (hα : α ∈ Set.Ico 0 1) (S : Set (Measure (Fin 2 → ℝ)))
    (hS_pos : 0 < T →
      twoPointPrior (banditModelOne (twoArmedOptGap T α))
        (banditModelTwo (twoArmedOptGap T α)) ∈ S)
    (hS_zero : T = 0 → ∃ ν ∈ S, IsProbabilityMeasure ν)
    (hbdd : BddAbove ((fun ν ↦
      bayesianCVaR ν (gaussianBanditTrajKernel π T) α twoArmedRegret) '' S)) :
    cAlpha α * Real.sqrt T ≤
      sSup ((fun ν ↦
        bayesianCVaR ν (gaussianBanditTrajKernel π T) α twoArmedRegret) '' S) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · obtain ⟨ν, hνS, _⟩ := hS_zero rfl
    have hzero : (twoArmedRegret (T := 0)) = 0 := by
      funext p
      exact twoArmedRegret_zero p
    have h0 : bayesianCVaR ν (gaussianBanditTrajKernel π 0) α twoArmedRegret = 0 := by
      rw [bayesianCVaR_apply, hzero, rvExpectedShortfall_zero_Ico hα]
    calc cAlpha α * Real.sqrt (0 : ℕ) = 0 := by simp
      _ = bayesianCVaR ν (gaussianBanditTrajKernel π 0) α twoArmedRegret := h0.symm
      _ ≤ sSup ((fun ν ↦
          bayesianCVaR ν (gaussianBanditTrajKernel π 0) α twoArmedRegret) '' S) :=
        le_csSup hbdd ⟨ν, hνS, rfl⟩
  · exact (two_armed_gaussian_hellinger_cvar_optimal π hT hα).trans
      (le_csSup hbdd ⟨_, hS_pos hT, rfl⟩)

end WorstCaseBounds

/-! ### 6. Comparison with the Bayes Expected-Risk Benchmark (`rem:comparison-with-bayes-risk`) -/

section ComparisonWithBayesRisk

/-- Bayes expected-risk benchmark obtained at risk level `α = 0`: `c_0 * √T = (2 / 27) * √T`
(`rem:comparison-with-bayes-risk`). -/
theorem two_armed_gaussian_bayesRisk_benchmark (T : ℕ) :
    cAlpha 0 * Real.sqrt T = (2 / 27 : ℝ) * Real.sqrt T := by
  rw [cAlpha_zero]

/-- Specializing the Hellinger--CVaR lower bound at `α = 0` yields the `(2 / 27) * √T` Bayes
expected-risk lower bound (`rem:comparison-with-bayes-risk`). -/
theorem two_armed_gaussian_bayesRisk_lower_bound
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2)) [∀ t, IsMarkovKernel (π t)]
    (T : ℕ) :
    (2 / 27 : ℝ) * Real.sqrt T ≤
      bayesRisk
        (twoPointPrior (banditModelOne (twoArmedOptGap T 0))
          (banditModelTwo (twoArmedOptGap T 0)))
        (gaussianBanditTrajKernel π T) twoArmedRegret := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hzero : (twoArmedRegret (T := 0)) = 0 := by
      funext p
      exact twoArmedRegret_zero p
    rw [bayesRisk_apply, hzero]
    simp only [Pi.zero_apply, integral_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero, le_refl]
  · rw [← bayesianCVaR_zero_eq_bayesRisk measurable_twoArmedRegret,
      ← two_armed_gaussian_bayesRisk_benchmark T]
    exact two_armed_gaussian_hellinger_cvar_optimal π hT ⟨le_rfl, zero_lt_one⟩

/-- Any `c * √T` Bayes-risk lower bound immediately yields a `c * √T` Bayesian CVaR lower bound
via `prop:cvar-dominates-bayes-risk` (`rem:comparison-with-bayes-risk`). -/
theorem two_armed_gaussian_cvar_ge_of_bayesRisk_ge
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2)) [∀ t, IsMarkovKernel (π t)]
    (T : ℕ) (ν : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure ν]
    {α c : ℝ} (hα : α ∈ Set.Ico 0 1)
    (hint : Integrable twoArmedRegret (ν ⊗ₘ gaussianBanditTrajKernel π T))
    (hge : c * Real.sqrt T ≤ bayesRisk ν (gaussianBanditTrajKernel π T) twoArmedRegret) :
    c * Real.sqrt T ≤ bayesianCVaR ν (gaussianBanditTrajKernel π T) α twoArmedRegret :=
  hge.trans (bayesRisk_le_bayesianCVaR ν (gaussianBanditTrajKernel π T) hα hint)

/-- Explicit `α`-dependence of the fixed-`g` closed-form lower bound: `α ↦ g * T * Ψ_α(g * √T)`
is monotone nondecreasing on `[0, 1)` (`rem:comparison-with-bayes-risk`). -/
theorem two_armed_gaussian_psiAlpha_monoOn_alpha (T : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    MonotoneOn (fun α ↦ g * T * psiAlpha α (g * Real.sqrt T)) (Set.Ico 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  exact mul_le_mul_of_nonneg_left
    (psiAlpha_monoOn_alpha (mul_nonneg hg (Real.sqrt_nonneg T)) hα₁ hα₂ hle)
    (mul_nonneg hg (Nat.cast_nonneg T))

/-- **Strict excess over the expected-risk benchmark (`rem:comparison-with-bayes-risk`)**:
for every positive horizon `0 < T`, tail risk level `α ∈ (0, 1)`, and sequential Markov policy
`π`, `c_α * √T` strictly exceeds `(2 / 27) * √T` and the optimal two-point Bayesian CVaR strictly
dominates the `(2 / 27) * √T` Bayes expected-risk benchmark. -/
theorem two_armed_gaussian_cvar_strictly_exceeds_bayes_benchmark
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory (Fin 2) ℝ t) (Fin 2)) [∀ t, IsMarkovKernel (π t)]
    {T : ℕ} (hT : 0 < T) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (2 / 27 : ℝ) * Real.sqrt T < cAlpha α * Real.sqrt T ∧
      (2 / 27 : ℝ) * Real.sqrt T <
        bayesianCVaR
          (twoPointPrior (banditModelOne (twoArmedOptGap T α))
            (banditModelTwo (twoArmedOptGap T α)))
          (gaussianBanditTrajKernel π T) α twoArmedRegret := by
  have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hc_lt : (2 / 27 : ℝ) * Real.sqrt T < cAlpha α * Real.sqrt T :=
    mul_lt_mul_of_pos_right (two_div_twenty_seven_lt_cAlpha hα.1 hα.2) hsqrt
  have hc_le := two_armed_gaussian_hellinger_cvar_optimal π hT ⟨hα.1.le, hα.2⟩
  exact ⟨hc_lt, hc_lt.trans_le hc_le⟩

end ComparisonWithBayesRisk

end Papers.arxiv_2604_12519
