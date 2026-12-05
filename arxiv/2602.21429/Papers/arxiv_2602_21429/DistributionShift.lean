module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Ahmed Allibhoy, Fabio
   Pasqualetti, "Provably Safe Generative Sampling with Constricting Barrier Functions",
   arXiv:2602.21429 (v3), https://arxiv.org/abs/2602.21429v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21429.QpControlAndDiscrete
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Discrete-Time Distributional Shift Bounds and Case-2 Refutation

Formalizes Section 3.1 (`eqn:euler_maruyama`) and Section 4.2 (`eqn:guided-discrete`,
`thm:discrete-kl`, `eqn:discrete-kl`) of Gadginmath, Allibhoy, and Pasqualetti
(`arXiv:2602.21429v3`, `main.tex:154–158, 367–413`):

1. **Positive Theorem 4.3 (`thm:discrete-kl`) for state-only feedback `u_k(x_k, t_k)`**:
   `PathHistory`, `gaussianEulerKernel`, `discreteMarkovPathMeasure`,
   `discrete_klDiv_pathMeasure_eq_of_stateControl`, `discrete_klDiv_terminal_le_of_stateControl`,
   and `discrete_klDiv_stateControl_witness`.
2. **Case-2 Refutation for noise-dependent `u_k(x_k, ξ_k, t_k)`**: under `eqn:guided-discrete`,
   Theorem 4.3 fails both for smooth linear feedback (`not_thm_discrete_kl_smooth`,
   `not_thm_discrete_kl_guided_sampling`: `301 / 200 < klDiv`, energy `81 / 100`) and for
   Algorithm 1's `discreteQpControl` (`not_thm_discrete_kl_algorithm1_qp`: atom at
   `(1 / 20) • e₀` gives `klDiv = ⊤` with finite expected control energy).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_21429

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

/-! ### Section 1: Discrete-Time Theorem 4.3 under State-Only Feedback (`thm:discrete-kl`) -/

section DiscreteStateControlKL

/-- Finite-horizon discrete path history `(x_K, ..., x_{K-m})` after `m` steps. -/
@[reducible] def PathHistory (E : Type*) : ℕ → Type _
  | 0 => E
  | m + 1 => PathHistory E m × E

instance instMeasurableSpacePathHistory (E : Type*) [mE : MeasurableSpace E] :
    ∀ m : ℕ, MeasurableSpace (PathHistory E m)
  | 0 => mE
  | m + 1 => @Prod.instMeasurableSpace _ _ (instMeasurableSpacePathHistory E m) mE

/-- Extract the latest state `x_{K-m}` from `PathHistory E m`. -/
def pathHistoryLast {E : Type*} : ∀ {m : ℕ}, PathHistory E m → E
  | 0, x => x
  | _ + 1, p => p.2

@[simp, grind =] theorem pathHistoryLast_zero {E : Type*} (x : PathHistory E 0) :
    pathHistoryLast x = x := rfl

@[simp, grind =] theorem pathHistoryLast_succ {E : Type*} {m : ℕ} (p : PathHistory E (m + 1)) :
    pathHistoryLast p = p.2 := rfl

@[fun_prop] theorem measurable_pathHistoryLast {E : Type*} [MeasurableSpace E] :
    ∀ {m : ℕ}, Measurable (pathHistoryLast (E := E) (m := m))
  | 0 => measurable_id
  | _ + 1 => measurable_snd

/-- Extract the `i`-th forward-indexed state (`i = K - k` extracts `x_k`). -/
def pathHistoryState {E : Type*} : ∀ {m : ℕ}, ℕ → PathHistory E m → E
  | 0, _, x => x
  | m + 1, i, p => if i ≤ m then pathHistoryState i p.1 else p.2

@[simp] theorem pathHistoryState_zero {E : Type*} (i : ℕ) (x : PathHistory E 0) :
    pathHistoryState i x = x := rfl

theorem pathHistoryState_of_le {E : Type*} {m i : ℕ} (hi : i ≤ m) (p : PathHistory E (m + 1)) :
    pathHistoryState i p = pathHistoryState i p.1 := by simp [pathHistoryState, hi]

@[simp] theorem pathHistoryState_last {E : Type*} :
    ∀ {m : ℕ} (p : PathHistory E m), pathHistoryState m p = pathHistoryLast p
  | 0, _ => rfl
  | m + 1, p => by simp [pathHistoryState, pathHistoryLast]

@[fun_prop] theorem measurable_pathHistoryState {E : Type*} [MeasurableSpace E] :
    ∀ {m : ℕ} (i : ℕ), Measurable (pathHistoryState (E := E) (m := m) i)
  | 0, _ => measurable_id
  | m + 1, i => by
    by_cases hi : i ≤ m
    · simp only [pathHistoryState, hi, ↓reduceIte]
      exact (measurable_pathHistoryState i).comp measurable_fst
    · simp only [pathHistoryState, hi, ↓reduceIte]; exact measurable_snd

/-- Conditional mean `x_k - [f_θ(x_k, t_k) + u_k(x_k)] Δt` under state-only feedback `u`. -/
def discreteStepMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fθ : E → ℝ → E) (u : ℕ → E → E) (T : ℝ) (K k : ℕ) (x : E) : E :=
  x - guidedSamplingStepSize T K • (fθ x (guidedSamplingTime T K k) + u k x)

theorem discreteStepMean_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fθ : E → ℝ → E) (u : ℕ → E → E) (T : ℝ) (K k : ℕ) : discreteStepMean fθ u T K k =
      fun x ↦ x - guidedSamplingStepSize T K • (fθ x (guidedSamplingTime T K k) + u k x) := rfl

@[simp, grind =] theorem discreteStepMean_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (fθ : E → ℝ → E) (u : ℕ → E → E) (T : ℝ) (K k : ℕ) (x : E) :
    discreteStepMean fθ u T K k x =
      x - guidedSamplingStepSize T K • (fθ x (guidedSamplingTime T K k) + u k x) := rfl

/-- Step covariance matrix `(g(t_k) √Δt)^2 • I`. -/
def discreteStepCov (n : ℕ) (g : ℝ → ℝ) (T : ℝ) (K k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ((g (guidedSamplingTime T K k) * Real.sqrt (guidedSamplingStepSize T K)) ^ 2) •
    (1 : Matrix (Fin n) (Fin n) ℝ)

theorem discreteStepCov_def (n : ℕ) (g : ℝ → ℝ) (T : ℝ) (K k : ℕ) :
    discreteStepCov n g T K k =
      ((g (guidedSamplingTime T K k) * Real.sqrt (guidedSamplingStepSize T K)) ^ 2) •
        (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

private def toLpEquiv (n : ℕ) : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) where
  toFun := WithLp.toLp 2
  invFun := WithLp.ofLp
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable
  measurable_invFun := (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable

/-- One-step Markov transition kernel on `EuclideanSpace ℝ (Fin n)` with state-only `u_k(x_k)`. -/
def gaussianEulerKernel {n : ℕ}
    (fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (g : ℝ → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : ℝ) (K k : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin n))
    (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))).map
    (fun p ↦ discreteStepMean fθ u T K k p.1 +
      (g (guidedSamplingTime T K k) * Real.sqrt (guidedSamplingStepSize T K)) • p.2)

theorem gaussianEulerKernel_def {n : ℕ}
    (fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (g : ℝ → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : ℝ) (K k : ℕ) :
    gaussianEulerKernel fθ g u T K k =
      (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin n))
        (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))).map
        (fun p ↦ discreteStepMean fθ u T K k p.1 +
          (g (guidedSamplingTime T K k) * Real.sqrt (guidedSamplingStepSize T K)) • p.2) := rfl

private lemma measurable_gaussianEulerStepMap {n : ℕ}
    {fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} (g : ℝ → ℝ)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : ℝ} {K k : ℕ}
    (hf : Measurable fun x ↦ fθ x (guidedSamplingTime T K k)) (hu : Measurable (u k)) :
    Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      discreteStepMean fθ u T K k p.1 +
        (g (guidedSamplingTime T K k) * Real.sqrt (guidedSamplingStepSize T K)) • p.2 :=
  ((measurable_id.sub ((hf.add hu).const_smul (guidedSamplingStepSize T K))).comp
    measurable_fst).add ((measurable_const_smul _).comp measurable_snd)

theorem isMarkovKernel_gaussianEulerKernel {n : ℕ}
    {fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {g : ℝ → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : ℝ} {K k : ℕ}
    (hf : Measurable fun x ↦ fθ x (guidedSamplingTime T K k)) (hu : Measurable (u k)) :
    IsMarkovKernel (gaussianEulerKernel fθ g u T K k) :=
  Kernel.IsMarkovKernel.map _ (measurable_gaussianEulerStepMap g hf hu)

private lemma gaussianEulerKernel_map_eq {n : ℕ}
    {fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {g : ℝ → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : ℝ} {K k : ℕ}
    (hf : Measurable fun x ↦ fθ x (guidedSamplingTime T K k)) (hu : Measurable (u k))
    (x : EuclideanSpace ℝ (Fin n)) :
    gaussianEulerKernel fθ g u T K k x =
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).map
        (fun z ↦ discreteStepMean fθ u T K k x +
          (g (guidedSamplingTime T K k) * Real.sqrt (guidedSamplingStepSize T K)) • z) := by
  have hstep := measurable_gaussianEulerStepMap g hf hu
  have hmk : Measurable (Prod.mk x : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := measurable_const.prodMk measurable_id
  rw [gaussianEulerKernel_def, Kernel.map_apply _ hstep, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hstep hmk]
  rfl

/-- Evaluation of `gaussianEulerKernel` via `map_add_smul_multivariateGaussian`. -/
theorem gaussianEulerKernel_apply {n : ℕ}
    {fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {g : ℝ → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : ℝ} {K k : ℕ}
    (hf : Measurable fun x ↦ fθ x (guidedSamplingTime T K k)) (hu : Measurable (u k))
    (x : EuclideanSpace ℝ (Fin n)) :
    gaussianEulerKernel fθ g u T K k x =
      multivariateGaussian (discreteStepMean fθ u T K k x) (discreteStepCov n g T K k) := by
  rw [gaussianEulerKernel_map_eq hf hu x]
  rw [map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one (discreteStepMean fθ u T K k x)
    (g (guidedSamplingTime T K k) * Real.sqrt (guidedSamplingStepSize T K)), smul_zero, add_zero]
  rfl

private lemma gaussianEulerKernel_eq_map_pi {n : ℕ}
    {fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {g : ℝ → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : ℝ} {K k : ℕ}
    (hf : Measurable fun x ↦ fθ x (guidedSamplingTime T K k)) (hu : Measurable (u k))
    (x : EuclideanSpace ℝ (Fin n)) :
    gaussianEulerKernel fθ g u T K k x =
      (Measure.pi fun i : Fin n ↦
        gaussianReal (discreteStepMean fθ u T K k x i)
          (NNReal.mk ((g (guidedSamplingTime T K k) *
            Real.sqrt (guidedSamplingStepSize T K)) ^ 2) (sq_nonneg _) * 1)).map
        (toLpEquiv n) := by
  set σ : ℝ := g (guidedSamplingTime T K k) * Real.sqrt (guidedSamplingStepSize T K)
  set m : EuclideanSpace ℝ (Fin n) := discreteStepMean fθ u T K k x
  set v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1
  have hpi : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
      (fun a : Fin n → ℝ ↦ fun i ↦ m i + σ * a i) =
      Measure.pi fun i : Fin n ↦ gaussianReal (m i) v := by
    refine (measurePreserving_pi (fun _ : Fin n ↦ gaussianReal 0 1)
      (fun i : Fin n ↦ gaussianReal (m i) v) (f := fun i a ↦ m i + σ * a) fun i ↦ ?_).map_eq
    refine ⟨measurable_const.add (measurable_const_mul σ), ?_⟩
    have hmap := gaussianReal_map_const_add_const_mul 0 1 (m i) σ
    simp only [mul_zero, add_zero] at hmap
    exact hmap
  have haff : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ m + σ • z) :=
    measurable_const.add (measurable_const_smul σ)
  have hlin : Measurable (fun a : Fin n → ℝ ↦ fun i : Fin n ↦ m i + σ * a i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.add (measurable_const_mul σ |>.comp
      (measurable_pi_apply i))
  have hcomp : ((fun z : EuclideanSpace ℝ (Fin n) ↦ m + σ • z) ∘ (toLpEquiv n)) =
      (toLpEquiv n) ∘ (fun a : Fin n → ℝ ↦ fun i : Fin n ↦ m i + σ * a i) := by
    ext a i; rfl
  rw [gaussianEulerKernel_map_eq hf hu x,
    show multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (toLpEquiv n) by
        simpa [toLpEquiv] using multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin n)),
    Measure.map_map haff (toLpEquiv n).measurable, hcomp,
    ← Measure.map_map (toLpEquiv n).measurable hlin, hpi]

/-- Single-step conditional KL divergence (`thm:discrete-kl`, `main.tex:404`). -/
theorem klDiv_gaussianEulerKernel {n : ℕ}
    {fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {g : ℝ → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : ℝ} {K k : ℕ}
    (hT : 0 < T) (hK : 1 ≤ K)
    (hf : Measurable fun x ↦ fθ x (guidedSamplingTime T K k)) (hu : Measurable (u k))
    (hg : g (guidedSamplingTime T K k) ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    klDiv (gaussianEulerKernel fθ g u T K k x)
        (gaussianEulerKernel fθ g (fun _ _ ↦ 0) T K k x) =
      ENNReal.ofReal ((1 / 2 : ℝ) *
        (‖u k x‖ ^ 2 / (g (guidedSamplingTime T K k)) ^ 2 * guidedSamplingStepSize T K)) := by
  have hdt_pos : 0 < guidedSamplingStepSize T K := div_pos hT (Nat.cast_pos.mpr hK)
  set σ : ℝ := g (guidedSamplingTime T K k) * Real.sqrt (guidedSamplingStepSize T K)
  have hσ_ne : σ ≠ 0 := mul_ne_zero hg (Real.sqrt_pos.mpr hdt_pos).ne'
  set v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1
  have hv_ne : v ≠ 0 :=
    mul_ne_zero (NNReal.coe_ne_zero.mp (sq_pos_of_ne_zero hσ_ne).ne') one_ne_zero
  have hv_real : (v : ℝ) = (g (guidedSamplingTime T K k)) ^ 2 * guidedSamplingStepSize T K := by
    simp [v, σ, mul_pow, Real.sq_sqrt hdt_pos.le]
  rw [gaussianEulerKernel_eq_map_pi hf hu x,
    gaussianEulerKernel_eq_map_pi (u := fun _ _ ↦ 0) hf measurable_const x]
  have hkl_map :
      klDiv ((Measure.pi fun i : Fin n ↦ gaussianReal (discreteStepMean fθ u T K k x i) v).map
          (toLpEquiv n))
        ((Measure.pi fun i : Fin n ↦
          gaussianReal (discreteStepMean fθ (fun _ _ ↦ 0) T K k x i) v).map (toLpEquiv n)) =
      klDiv (Measure.pi fun i : Fin n ↦ gaussianReal (discreteStepMean fθ u T K k x i) v)
        (Measure.pi fun i : Fin n ↦
          gaussianReal (discreteStepMean fθ (fun _ _ ↦ 0) T K k x i) v) := by
    refine le_antisymm (klDiv_map_le _ _ (toLpEquiv n).measurable) ?_
    have hinv (μ : Measure (Fin n → ℝ)) :
        (μ.map (toLpEquiv n)).map (toLpEquiv n).symm = μ := by
      rw [Measure.map_map (toLpEquiv n).symm.measurable (toLpEquiv n).measurable]; simp
    nth_rw 1 [← hinv (Measure.pi fun i : Fin n ↦ gaussianReal (discreteStepMean fθ u T K k x i) v),
      ← hinv (Measure.pi fun i : Fin n ↦
        gaussianReal (discreteStepMean fθ (fun _ _ ↦ 0) T K k x i) v)]
    exact klDiv_map_le _ _ (toLpEquiv n).symm.measurable
  rw [hkl_map, klDiv_pi_gaussianReal _ _ (fun _ ↦ hv_ne) (fun _ ↦ hv_ne)]
  congr 1
  have hcoord_diff (i : Fin n) :
      discreteStepMean fθ u T K k x i - discreteStepMean fθ (fun _ _ ↦ 0) T K k x i =
        -(guidedSamplingStepSize T K * (u k x i)) := by
    simp only [discreteStepMean_apply, add_zero, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hv_real_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv_ne
  simp_rw [hcoord_diff, neg_sq, mul_pow, div_self hv_real_ne, Real.log_one, zero_add, add_div,
    div_self hv_real_ne, add_sub_cancel_left]
  rw [← Finset.sum_div, ← Finset.mul_sum, hv_real, EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]
  field_simp [hg, hdt_pos.ne']

/-- Joint path measure on `PathHistory (EuclideanSpace ℝ (Fin n)) m` via `compProd` (`⊗ₘ`). -/
def discreteMarkovPathMeasure {n : ℕ} (pT : Measure (EuclideanSpace ℝ (Fin n)))
    (fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (g : ℝ → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : ℝ) (K : ℕ) :
    ∀ m : ℕ, Measure (PathHistory (EuclideanSpace ℝ (Fin n)) m)
  | 0 => pT
  | m + 1 =>
    (discreteMarkovPathMeasure pT fθ g u T K m) ⊗ₘ
      ((gaussianEulerKernel fθ g u T K (K - m)).comap
        pathHistoryLast measurable_pathHistoryLast)

@[simp] theorem discreteMarkovPathMeasure_zero {n : ℕ} (pT : Measure (EuclideanSpace ℝ (Fin n)))
    (fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (g : ℝ → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : ℝ) (K : ℕ) :
    discreteMarkovPathMeasure pT fθ g u T K 0 = pT := rfl

theorem discreteMarkovPathMeasure_succ {n : ℕ} (pT : Measure (EuclideanSpace ℝ (Fin n)))
    (fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (g : ℝ → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : ℝ) (K m : ℕ) :
    discreteMarkovPathMeasure pT fθ g u T K (m + 1) =
      (discreteMarkovPathMeasure pT fθ g u T K m) ⊗ₘ
        ((gaussianEulerKernel fθ g u T K (K - m)).comap
          pathHistoryLast measurable_pathHistoryLast) := rfl

theorem isProbabilityMeasure_discreteMarkovPathMeasure {n : ℕ}
    (pT : Measure (EuclideanSpace ℝ (Fin n))) [hPT : IsProbabilityMeasure pT]
    {fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} (g : ℝ → ℝ)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : ℝ} {K : ℕ}
    (hf : ∀ k, 1 ≤ k → k ≤ K → Measurable fun x ↦ fθ x (guidedSamplingTime T K k))
    (hu : ∀ k, 1 ≤ k → k ≤ K → Measurable (u k)) :
    ∀ m : ℕ, m ≤ K → IsProbabilityMeasure (discreteMarkovPathMeasure pT fθ g u T K m)
  | 0, _ => hPT
  | m + 1, hm => by
    have _ : IsProbabilityMeasure (discreteMarkovPathMeasure pT fθ g u T K m) :=
      isProbabilityMeasure_discreteMarkovPathMeasure pT g hf hu m (Nat.le_of_succ_le hm)
    have hk1 : 1 ≤ K - m := by omega
    have hkK : K - m ≤ K := Nat.sub_le K m
    have _ : IsMarkovKernel (gaussianEulerKernel fθ g u T K (K - m)) :=
      isMarkovKernel_gaussianEulerKernel (g := g) (hf (K - m) hk1 hkK) (hu (K - m) hk1 hkK)
    have _ : IsMarkovKernel ((gaussianEulerKernel fθ g u T K (K - m)).comap
        (pathHistoryLast (m := m)) measurable_pathHistoryLast) :=
      Kernel.IsMarkovKernel.comap _ measurable_pathHistoryLast
    rw [discreteMarkovPathMeasure_succ]; infer_instance

private lemma lintegral_fst_compProd_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsMarkovKernel κ]
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p : α × β, f p.1 ∂(μ ⊗ₘ κ) = ∫⁻ a, f a ∂μ := by
  change ∫⁻ p, (f ∘ Prod.fst) p ∂(μ ⊗ₘ κ) = _
  rw [Measure.lintegral_compProd (hf.comp measurable_fst)]; simp

private lemma discrete_klDiv_pathMeasure_eq_range {n : ℕ}
    (pT : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure pT]
    {fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} (g : ℝ → ℝ)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : ℝ} {K : ℕ}
    (hT : 0 < T) (hK : 1 ≤ K)
    (hf : ∀ k, 1 ≤ k → k ≤ K → Measurable fun x ↦ fθ x (guidedSamplingTime T K k))
    (hu : ∀ k, 1 ≤ k → k ≤ K → Measurable (u k))
    (hg : ∀ k, 1 ≤ k → k ≤ K → g (guidedSamplingTime T K k) ≠ 0) :
    ∀ m : ℕ, m ≤ K →
      klDiv (discreteMarkovPathMeasure pT fθ g u T K m)
          (discreteMarkovPathMeasure pT fθ g (fun _ _ ↦ 0) T K m) =
        ∫⁻ p, ∑ j ∈ Finset.range m,
          ENNReal.ofReal ((1 / 2 : ℝ) *
            (‖u (K - j) (pathHistoryState j p)‖ ^ 2 /
              (g (guidedSamplingTime T K (K - j))) ^ 2 * guidedSamplingStepSize T K))
          ∂(discreteMarkovPathMeasure pT fθ g u T K m)
  | 0, _ => by simp [klDiv_self]
  | m + 1, hm => by
    have hm' : m ≤ K := Nat.le_of_succ_le hm
    have hk1 : 1 ≤ K - m := by omega
    have hkK : K - m ≤ K := Nat.sub_le K m
    let Q := discreteMarkovPathMeasure pT fθ g u T K m
    let P := discreteMarkovPathMeasure pT fθ g (fun _ _ ↦ 0) T K m
    let κ : Kernel (PathHistory (EuclideanSpace ℝ (Fin n)) m) (EuclideanSpace ℝ (Fin n)) :=
      (gaussianEulerKernel fθ g u T K (K - m)).comap pathHistoryLast measurable_pathHistoryLast
    let η : Kernel (PathHistory (EuclideanSpace ℝ (Fin n)) m) (EuclideanSpace ℝ (Fin n)) :=
      (gaussianEulerKernel fθ g (fun _ _ ↦ 0) T K (K - m)).comap
        pathHistoryLast measurable_pathHistoryLast
    have _ : IsProbabilityMeasure Q :=
      isProbabilityMeasure_discreteMarkovPathMeasure pT g hf hu m hm'
    have _ : IsProbabilityMeasure P :=
      isProbabilityMeasure_discreteMarkovPathMeasure pT g (u := fun _ _ ↦ 0) hf
        (fun _ _ _ ↦ measurable_const) m hm'
    have _ : IsMarkovKernel (gaussianEulerKernel fθ g u T K (K - m)) :=
      isMarkovKernel_gaussianEulerKernel (g := g) (hf (K - m) hk1 hkK) (hu (K - m) hk1 hkK)
    have _ : IsMarkovKernel (gaussianEulerKernel fθ g (fun _ _ ↦ 0) T K (K - m)) :=
      isMarkovKernel_gaussianEulerKernel (g := g) (u := fun _ _ ↦ 0)
        (hf (K - m) hk1 hkK) measurable_const
    have _ : IsMarkovKernel κ := Kernel.IsMarkovKernel.comap _ measurable_pathHistoryLast
    have _ : IsMarkovKernel η := Kernel.IsMarkovKernel.comap _ measurable_pathHistoryLast
    have ih := discrete_klDiv_pathMeasure_eq_range pT g hT hK hf hu hg m hm'
    let term : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun j x ↦ ENNReal.ofReal ((1 / 2 : ℝ) *
      (‖u (K - j) x‖ ^ 2 / (g (guidedSamplingTime T K (K - j))) ^ 2 *
        guidedSamplingStepSize T K))
    have hterm_meas (j : ℕ) (hj : j ≤ m) : Measurable (term j) := by
      have hj1 : 1 ≤ K - j := by omega
      have hjK : K - j ≤ K := Nat.sub_le K j
      exact ENNReal.measurable_ofReal.comp
        ((((((hu (K - j) hj1 hjK).norm).pow_const 2).div_const _).mul_const _).const_mul _)
    have hsum_meas : Measurable (fun p : PathHistory (EuclideanSpace ℝ (Fin n)) m ↦
        ∑ j ∈ Finset.range m, term j (pathHistoryState j p)) :=
      Finset.measurable_sum _ fun j hj ↦
        (hterm_meas j (Finset.mem_range.mp hj).le).comp (measurable_pathHistoryState j)
    have hlast_meas : Measurable (fun p : PathHistory (EuclideanSpace ℝ (Fin n)) m ↦
        term m (pathHistoryState m p)) :=
      (hterm_meas m le_rfl).comp (measurable_pathHistoryState m)
    rw [discreteMarkovPathMeasure_succ, discreteMarkovPathMeasure_succ]
    change klDiv (Q ⊗ₘ κ) (P ⊗ₘ η) = _
    rw [TauCeti.klDiv_compProd_eq_add_lintegral, ih]
    have hstep_eq (p : PathHistory (EuclideanSpace ℝ (Fin n)) m) :
        klDiv (κ p) (η p) = term m (pathHistoryState m p) := by
      dsimp only [κ, η]
      rw [Kernel.comap_apply, Kernel.comap_apply,
        klDiv_gaussianEulerKernel hT hK (hf (K - m) hk1 hkK) (hu (K - m) hk1 hkK)
          (hg (K - m) hk1 hkK) (pathHistoryLast p), pathHistoryState_last]
    have hadd : (∫⁻ p, ∑ j ∈ Finset.range m, term j (pathHistoryState j p) ∂Q) +
        ∫⁻ p, klDiv (κ p) (η p) ∂Q =
        ∫⁻ p, (∑ j ∈ Finset.range m, term j (pathHistoryState j p)) +
          term m (pathHistoryState m p) ∂Q := by
      simp_rw [hstep_eq]; exact (lintegral_add_left hsum_meas _).symm
    rw [hadd, ← lintegral_fst_compProd_eq Q κ (f := fun p ↦
      (∑ j ∈ Finset.range m, term j (pathHistoryState j p)) + term m (pathHistoryState m p))
      (hsum_meas.add hlast_meas)]
    refine lintegral_congr fun q ↦ ?_
    rw [Finset.sum_range_succ, pathHistoryState_of_le (le_rfl : m ≤ m)]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ pathHistoryState_of_le (Finset.mem_range.mp hj).le q ▸ rfl

private lemma sum_range_eq_sum_Icc {α : Type*} [AddCommMonoid α] (K : ℕ) (f : ℕ → α) :
    (∑ j ∈ Finset.range K, f (K - j)) = ∑ k ∈ Finset.Icc 1 K, f k := by
  refine Finset.sum_bij (fun j _ ↦ K - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj; have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le K j⟩
  · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
  · intro k hk; obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    exact ⟨K - k, Finset.mem_range.mpr (by omega), by omega⟩

/-- **Path-space KL identity for state-only feedback** (`lintegral` form, `thm:discrete-kl`). -/
theorem discrete_klDiv_pathMeasure_eq_lintegral_of_stateControl {n : ℕ}
    {pT : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure pT]
    {fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {g : ℝ → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : ℝ} {K : ℕ}
    (hT : 0 < T) (hK : 1 ≤ K)
    (hf : ∀ k, 1 ≤ k → k ≤ K → Measurable fun x ↦ fθ x (guidedSamplingTime T K k))
    (hu : ∀ k, 1 ≤ k → k ≤ K → Measurable (u k))
    (hg : ∀ k, 1 ≤ k → k ≤ K → g (guidedSamplingTime T K k) ≠ 0) :
    klDiv (discreteMarkovPathMeasure pT fθ g u T K K)
        (discreteMarkovPathMeasure pT fθ g (fun _ _ ↦ 0) T K K) =
      ∫⁻ p, ∑ k ∈ Finset.Icc 1 K, ENNReal.ofReal ((1 / 2 : ℝ) *
        (‖u k (pathHistoryState (K - k) p)‖ ^ 2 /
          (g (guidedSamplingTime T K k)) ^ 2 * guidedSamplingStepSize T K))
        ∂(discreteMarkovPathMeasure pT fθ g u T K K) := by
  rw [discrete_klDiv_pathMeasure_eq_range pT g hT hK hf hu hg K le_rfl]
  refine lintegral_congr fun p ↦ ?_
  have hrew : (∑ j ∈ Finset.range K, ENNReal.ofReal ((1 / 2 : ℝ) *
        (‖u (K - j) (pathHistoryState j p)‖ ^ 2 /
          (g (guidedSamplingTime T K (K - j))) ^ 2 * guidedSamplingStepSize T K))) =
      ∑ j ∈ Finset.range K, ENNReal.ofReal ((1 / 2 : ℝ) *
        (‖u (K - j) (pathHistoryState (K - (K - j)) p)‖ ^ 2 /
          (g (guidedSamplingTime T K (K - j))) ^ 2 * guidedSamplingStepSize T K)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have := Finset.mem_range.mp hj; rw [show K - (K - j) = j by omega]
  rw [hrew]
  exact sum_range_eq_sum_Icc K fun k ↦ ENNReal.ofReal ((1 / 2 : ℝ) *
    (‖u k (pathHistoryState (K - k) p)‖ ^ 2 /
      (g (guidedSamplingTime T K k)) ^ 2 * guidedSamplingStepSize T K))

/-- **Path-space KL identity for state-only feedback** (`ENNReal.ofReal (∫ ...)` form,
`thm:discrete-kl`, `main.tex:408`). -/
theorem discrete_klDiv_pathMeasure_eq_of_stateControl {n : ℕ}
    {pT : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure pT]
    {fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {g : ℝ → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : ℝ} {K : ℕ}
    (hT : 0 < T) (hK : 1 ≤ K)
    (hf : ∀ k, 1 ≤ k → k ≤ K → Measurable fun x ↦ fθ x (guidedSamplingTime T K k))
    (hu : ∀ k, 1 ≤ k → k ≤ K → Measurable (u k))
    (hg : ∀ k, 1 ≤ k → k ≤ K → g (guidedSamplingTime T K k) ≠ 0)
    (hInt : Integrable (fun p : PathHistory (EuclideanSpace ℝ (Fin n)) K ↦
      ∑ k ∈ Finset.Icc 1 K, ‖u k (pathHistoryState (K - k) p)‖ ^ 2 /
        (g (guidedSamplingTime T K k)) ^ 2 * guidedSamplingStepSize T K)
      (discreteMarkovPathMeasure pT fθ g u T K K)) :
    klDiv (discreteMarkovPathMeasure pT fθ g u T K K)
        (discreteMarkovPathMeasure pT fθ g (fun _ _ ↦ 0) T K K) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ p,
        (∑ k ∈ Finset.Icc 1 K, ‖u k (pathHistoryState (K - k) p)‖ ^ 2 /
          (g (guidedSamplingTime T K k)) ^ 2 * guidedSamplingStepSize T K)
        ∂(discreteMarkovPathMeasure pT fθ g u T K K)) := by
  have hdt_nn : 0 ≤ guidedSamplingStepSize T K := div_nonneg hT.le (Nat.cast_nonneg K)
  have hterm_nn (k : ℕ) (p : PathHistory (EuclideanSpace ℝ (Fin n)) K) :
      0 ≤ (1 / 2 : ℝ) * (‖u k (pathHistoryState (K - k) p)‖ ^ 2 /
        (g (guidedSamplingTime T K k)) ^ 2 * guidedSamplingStepSize T K) :=
    mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) hdt_nn)
  rw [discrete_klDiv_pathMeasure_eq_lintegral_of_stateControl hT hK hf hu hg]
  have hsum_eq (p : PathHistory (EuclideanSpace ℝ (Fin n)) K) :
      (∑ k ∈ Finset.Icc 1 K, ENNReal.ofReal ((1 / 2 : ℝ) *
        (‖u k (pathHistoryState (K - k) p)‖ ^ 2 /
          (g (guidedSamplingTime T K k)) ^ 2 * guidedSamplingStepSize T K))) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 K,
        ‖u k (pathHistoryState (K - k) p)‖ ^ 2 /
          (g (guidedSamplingTime T K k)) ^ 2 * guidedSamplingStepSize T K) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hterm_nn k p), ← Finset.mul_sum]
  simp_rw [hsum_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal (hInt.const_mul (1 / 2 : ℝ))
    (.of_forall fun p ↦ mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) hdt_nn)), integral_const_mul]

/-- **Positive Theorem 4.3 (`thm:discrete-kl`) for state-only feedback `u_k(x_k, t_k)`**. -/
theorem discrete_klDiv_terminal_le_of_stateControl {n : ℕ}
    {pT : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure pT]
    {fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {g : ℝ → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : ℝ} {K : ℕ}
    (hT : 0 < T) (hK : 1 ≤ K)
    (hf : ∀ k, 1 ≤ k → k ≤ K → Measurable fun x ↦ fθ x (guidedSamplingTime T K k))
    (hu : ∀ k, 1 ≤ k → k ≤ K → Measurable (u k))
    (hg : ∀ k, 1 ≤ k → k ≤ K → g (guidedSamplingTime T K k) ≠ 0)
    (hInt : Integrable (fun p : PathHistory (EuclideanSpace ℝ (Fin n)) K ↦
      ∑ k ∈ Finset.Icc 1 K, ‖u k (pathHistoryState (K - k) p)‖ ^ 2 /
        (g (guidedSamplingTime T K k)) ^ 2 * guidedSamplingStepSize T K)
      (discreteMarkovPathMeasure pT fθ g u T K K)) :
    klDiv ((discreteMarkovPathMeasure pT fθ g u T K K).map pathHistoryLast)
        ((discreteMarkovPathMeasure pT fθ g (fun _ _ ↦ 0) T K K).map pathHistoryLast) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ p,
        (∑ k ∈ Finset.Icc 1 K, ‖u k (pathHistoryState (K - k) p)‖ ^ 2 /
          (g (guidedSamplingTime T K k)) ^ 2 * guidedSamplingStepSize T K)
        ∂(discreteMarkovPathMeasure pT fθ g u T K K)) := by
  have _ : IsProbabilityMeasure (discreteMarkovPathMeasure pT fθ g u T K K) :=
    isProbabilityMeasure_discreteMarkovPathMeasure pT g hf hu K le_rfl
  have _ : IsProbabilityMeasure (discreteMarkovPathMeasure pT fθ g (fun _ _ ↦ 0) T K K) :=
    isProbabilityMeasure_discreteMarkovPathMeasure pT g (u := fun _ _ ↦ 0) hf
      (fun _ _ _ ↦ measurable_const) K le_rfl
  rw [← discrete_klDiv_pathMeasure_eq_of_stateControl hT hK hf hu hg hInt]
  exact klDiv_map_le _ _ measurable_pathHistoryLast

/-- Non-vacuous `n = 1, K = 1, T = 1` state-only feedback witness verifying all hypotheses and
`D_KL(Q_1 ‖ P_1) = 1 / 2 > 0` together with the terminal Data Processing bound. -/
theorem discrete_klDiv_stateControl_witness :
    let pT : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let fθ : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let g : ℝ → ℝ := fun _ ↦ 1
    let u : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let Q₁ := discreteMarkovPathMeasure pT fθ g u 1 1 1
    let P₁ := discreteMarkovPathMeasure pT fθ g (fun _ _ ↦ 0) 1 1 1
    IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure P₁ ∧ 0 < klDiv Q₁ P₁ ∧
      klDiv Q₁ P₁ = ENNReal.ofReal (1 / 2 : ℝ) ∧
      klDiv (Q₁.map pathHistoryLast) (P₁.map pathHistoryLast) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  intro pT fθ g u Q₁ P₁
  have hf : ∀ k, 1 ≤ k → k ≤ 1 → Measurable fun x ↦ fθ x (guidedSamplingTime 1 1 k) :=
    fun _ _ _ ↦ measurable_const
  have hu : ∀ k, 1 ≤ k → k ≤ 1 → Measurable (u k) := fun _ _ _ ↦ measurable_const
  have hg : ∀ k, 1 ≤ k → k ≤ 1 → g (guidedSamplingTime 1 1 k) ≠ 0 := fun _ _ _ ↦ one_ne_zero
  have hQ : IsProbabilityMeasure Q₁ :=
    isProbabilityMeasure_discreteMarkovPathMeasure pT g hf hu 1 le_rfl
  have hP : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_discreteMarkovPathMeasure pT g (u := fun _ _ ↦ 0) hf
      (fun _ _ _ ↦ measurable_const) 1 le_rfl
  have hE_eq : ∀ p : PathHistory (EuclideanSpace ℝ (Fin 1)) 1,
      (∑ k ∈ Finset.Icc 1 1, ‖u k (pathHistoryState (1 - k) p)‖ ^ 2 /
        (g (guidedSamplingTime 1 1 k)) ^ 2 * guidedSamplingStepSize 1 1) = (1 : ℝ) := by
    intro p; simp [u, g, guidedSamplingStepSize_def, PiLp.norm_single]
  have hInt : Integrable (fun p : PathHistory (EuclideanSpace ℝ (Fin 1)) 1 ↦
      ∑ k ∈ Finset.Icc 1 1, ‖u k (pathHistoryState (1 - k) p)‖ ^ 2 /
        (g (guidedSamplingTime 1 1 k)) ^ 2 * guidedSamplingStepSize 1 1) Q₁ := by
    simpa only [hE_eq] using integrable_const (1 : ℝ)
  have heq := discrete_klDiv_pathMeasure_eq_of_stateControl zero_lt_one le_rfl hf hu hg hInt
  have hval : (1 / 2 : ℝ) * ∫ p, (∑ k ∈ Finset.Icc 1 1, ‖u k (pathHistoryState (1 - k) p)‖ ^ 2 /
      (g (guidedSamplingTime 1 1 k)) ^ 2 * guidedSamplingStepSize 1 1) ∂Q₁ = 1 / 2 := by
    simp_rw [hE_eq]; simp
  rw [hval] at heq
  have hle := discrete_klDiv_terminal_le_of_stateControl zero_lt_one le_rfl hf hu hg hInt
  rw [hval] at hle
  refine ⟨hQ, hP, ?_, heq, hle⟩
  rw [heq]; exact ENNReal.ofReal_pos.mpr (by norm_num)

end DiscreteStateControlKL

/-! ### Section 2: Case-2 Refutation of Theorem 4.3 for Noise-Dependent Controls -/

section DiscreteNoiseControlRefutation

/-- Joint sampling space `p(T) ⊗ (N(0, I))^K` over `(x_K, (ξ_1, ..., ξ_K))`. -/
def jointNoiseMeasure {n : ℕ} (pT : Measure (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n))) :=
  pT.prod (Measure.pi fun _ : Fin K ↦ multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))

theorem jointNoiseMeasure_def {n : ℕ} (pT : Measure (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    jointNoiseMeasure pT K = pT.prod
      (Measure.pi fun _ : Fin K ↦ multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) := rfl

instance instIsProbabilityMeasureJointNoiseMeasure {n : ℕ}
    (pT : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure pT] (K : ℕ) :
    IsProbabilityMeasure (jointNoiseMeasure pT K) := by
  rw [jointNoiseMeasure_def]; infer_instance

/-- Embed `v : Fin K → E` as a `ℕ → E` noise sequence `ξ_k = v ⟨k - 1, _⟩` for `1 ≤ k ≤ K`. -/
def noiseSeqOfVec {E : Type*} [Zero E] {K : ℕ} (v : Fin K → E) (k : ℕ) : E :=
  if h : 1 ≤ k ∧ k ≤ K then v ⟨k - 1, by omega⟩ else 0

@[simp] theorem noiseSeqOfVec_apply {E : Type*} [Zero E] {K : ℕ} (v : Fin K → E) {k : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) : noiseSeqOfVec v k = v ⟨k - 1, by omega⟩ := by
  simp [noiseSeqOfVec, hk1, hkK]

@[fun_prop] theorem measurable_noiseSeqOfVec {E : Type*} [MeasurableSpace E] [Zero E] {K : ℕ}
    (k : ℕ) : Measurable (fun v : Fin K → E ↦ noiseSeqOfVec v k) := by
  by_cases h : 1 ≤ k ∧ k ≤ K
  · simp only [noiseSeqOfVec, h]; exact measurable_pi_apply (⟨k - 1, by omega⟩ : Fin K)
  · simp only [noiseSeqOfVec, h]; exact measurable_const

/-- Cumulative control-energy sum `∑_{k=1}^K ‖u_k(x_k, ξ_k, t_k)‖² / g(t_k)² Δt`
along `discreteGuidedTrajectory` (`eqn:discrete-kl`). -/
def discreteGuidedControlEnergy {n : ℕ}
    (fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (g : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n))
    (T : ℝ) (K : ℕ) (xK : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    ‖u (discreteGuidedTrajectory fθ g u T K xK ξ k) (ξ k) (guidedSamplingTime T K k)‖ ^ 2 /
      (g (guidedSamplingTime T K k)) ^ 2 * guidedSamplingStepSize T K

theorem discreteGuidedControlEnergy_def {n : ℕ}
    (fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (g : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n)) (T : ℝ) (K : ℕ) :
    discreteGuidedControlEnergy fθ g u T K = fun xK ξ ↦
      ∑ k ∈ Finset.Icc 1 K,
        ‖u (discreteGuidedTrajectory fθ g u T K xK ξ k) (ξ k) (guidedSamplingTime T K k)‖ ^ 2 /
          (g (guidedSamplingTime T K k)) ^ 2 * guidedSamplingStepSize T K := rfl

@[simp, grind =] theorem discreteGuidedControlEnergy_apply {n : ℕ}
    (fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (g : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n)) (T : ℝ) (K : ℕ) (xK : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → EuclideanSpace ℝ (Fin n)) :
    discreteGuidedControlEnergy fθ g u T K xK ξ =
      ∑ k ∈ Finset.Icc 1 K,
        ‖u (discreteGuidedTrajectory fθ g u T K xK ξ k) (ξ k) (guidedSamplingTime T K k)‖ ^ 2 /
          (g (guidedSamplingTime T K k)) ^ 2 * guidedSamplingStepSize T K := rfl

private def coordEquivOne : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ where
  toFun x := x 0
  invFun r := r • EuclideanSpace.single 0 (1 : ℝ)
  left_inv x := by ext i; fin_cases i; simp
  right_inv r := by simp
  measurable_toFun := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  measurable_invFun := measurable_id.smul_const _

private lemma measurable_coord0 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable

private lemma measurable_jointFst0 :
    Measurable fun ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦ ω.1 0 :=
  measurable_coord0.comp measurable_fst

private lemma measurable_jointSnd :
    Measurable fun ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦ ω.2 0 :=
  (@measurable_pi_apply (Fin 1) (fun _ ↦ EuclideanSpace ℝ (Fin 1)) _ 0).comp measurable_snd

private lemma measurable_jointSnd0 :
    Measurable fun ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦
      ω.2 0 0 :=
  measurable_coord0.comp measurable_jointSnd

private lemma measurePreserving_eval0_std :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) (gaussianReal 0 1) := by
  simpa using measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
    Matrix.PosSemidef.one (i := 0)

private lemma measurePreserving_jointPair_one :
    MeasurePreserving
      (fun ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦ (ω.1 0, ω.2 0 0))
      (jointNoiseMeasure (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  measurePreserving_eval0_std.prod (measurePreserving_eval0_std.comp
    (measurePreserving_eval (fun _ : Fin 1 ↦
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0))

private lemma map_sum_jointNoise_one :
    (jointNoiseMeasure (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1).map
      (fun ω ↦ ω.1 0 + ω.2 0 0) = gaussianReal 0 2 := by
  have hcomp :
      (fun ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦ ω.1 0 + ω.2 0 0) =
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ (fun ω ↦ (ω.1 0, ω.2 0 0)) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (measurable_jointFst0.prodMk measurable_jointSnd0),
    measurePreserving_jointPair_one.map_eq]
  change ((gaussianReal 0 1) ∗ (gaussianReal 0 1)) = gaussianReal 0 2
  rw [gaussianReal_conv_gaussianReal, zero_add]; norm_num

private lemma trajectory_one_step_eq {n : ℕ}
    (fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (g : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n))
    (T : ℝ) (xK : EuclideanSpace ℝ (Fin n)) (v : Fin 1 → EuclideanSpace ℝ (Fin n)) :
    discreteGuidedTrajectory fθ g u T 1 xK (noiseSeqOfVec v) 0 =
      eulerMaruyamaStep fθ g T xK (v 0) T (u xK (v 0) T) := by
  rw [discreteGuidedTrajectory_def, show (1 - 0 : ℕ) = 0 + 1 by rfl, discreteGuidedState_succ]
  simp [guidedSamplingStepSize_def]

private lemma measurable_unconstrained_one :
    Measurable fun ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦
      discreteGuidedTrajectory (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ ↦ 0) 1 1 ω.1
        (noiseSeqOfVec ω.2) 0 := by
  have heq :
      (fun ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦
        discreteGuidedTrajectory (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ ↦ 0) 1 1 ω.1
          (noiseSeqOfVec ω.2) 0) = fun ω ↦ ω.1 + ω.2 0 := by
    ext ω; rw [trajectory_one_step_eq]; simp
  rw [heq]; exact measurable_fst.add measurable_jointSnd

private lemma map_unconstrained_one_eq :
    ((jointNoiseMeasure (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1).map fun ω ↦
      discreteGuidedTrajectory (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ ↦ 0) 1 1 ω.1
        (noiseSeqOfVec ω.2) 0).map (fun x ↦ x 0) = gaussianReal 0 2 := by
  rw [Measure.map_map measurable_coord0 measurable_unconstrained_one]
  have htraj0 (ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1))) :
      (discreteGuidedTrajectory (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ ↦ 0) 1 1 ω.1
        (noiseSeqOfVec ω.2) 0) 0 = ω.1 0 + ω.2 0 0 := by
    rw [trajectory_one_step_eq]; simp
  simpa only [Function.comp_def, htraj0] using map_sum_jointNoise_one

/-- **Case-2 Formal Refutation 1 (smooth linear noise-dependent control)**: `pSafe0` corresponds
to `gaussianReal 0 (1 / 50)` and `p0` to `gaussianReal 0 2`, giving `301 / 200 < klDiv.toReal`
while expected control energy equals `ENNReal.ofReal (81 / 100) < klDiv pSafe0 p0`. -/
theorem not_thm_discrete_kl_smooth :
    let pT : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let μ := jointNoiseMeasure pT 1
    let fθ : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let g : ℝ → ℝ := fun _ ↦ 1
    let u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ →
        EuclideanSpace ℝ (Fin 1) := fun x ξ _ ↦ (9 / 10 : ℝ) • (x + ξ)
    let p0 := μ.map fun ω ↦
      discreteGuidedTrajectory fθ g (fun _ _ _ ↦ 0) 1 1 ω.1 (noiseSeqOfVec ω.2) 0
    let pSafe0 := μ.map fun ω ↦
      discreteGuidedTrajectory fθ g u 1 1 ω.1 (noiseSeqOfVec ω.2) 0
    pSafe0.map (fun x ↦ x 0) = gaussianReal 0 (1 / 50 : ℝ≥0) ∧
      p0.map (fun x ↦ x 0) = gaussianReal 0 2 ∧ (301 / 200 : ℝ) < (klDiv pSafe0 p0).toReal ∧
      Integrable (fun ω ↦ discreteGuidedControlEnergy fθ g u 1 1 ω.1 (noiseSeqOfVec ω.2)) μ ∧
      (1 / 2 : ℝ) * ∫ ω,
        discreteGuidedControlEnergy fθ g u 1 1 ω.1 (noiseSeqOfVec ω.2) ∂μ = 81 / 100 ∧
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ ω,
        discreteGuidedControlEnergy fθ g u 1 1 ω.1 (noiseSeqOfVec ω.2) ∂μ) <
        klDiv pSafe0 p0 := by
  intro pT μ fθ g u p0 pSafe0
  have hpSafe_eq : (fun ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦
        discreteGuidedTrajectory fθ g u 1 1 ω.1 (noiseSeqOfVec ω.2) 0) =
      fun ω ↦ (1 / 10 : ℝ) • (ω.1 + ω.2 0) := by
    ext ω i; rw [trajectory_one_step_eq]
    simp only [eulerMaruyamaStep_apply, fθ, g, u, zero_add, one_smul, Real.sqrt_one, mul_one,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hpSafe_meas : Measurable (fun ω : EuclideanSpace ℝ (Fin 1) ×
      (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦
      discreteGuidedTrajectory fθ g u 1 1 ω.1 (noiseSeqOfVec ω.2) 0) := by
    rw [hpSafe_eq]; exact (measurable_fst.add measurable_jointSnd).const_smul (1 / 10 : ℝ)
  have hp0_map : p0.map (fun x ↦ x 0) = gaussianReal 0 2 := map_unconstrained_one_eq
  have hpSafe_map : pSafe0.map (fun x ↦ x 0) = gaussianReal 0 (1 / 50 : ℝ≥0) := by
    dsimp only [pSafe0]
    rw [Measure.map_map measurable_coord0 hpSafe_meas]
    have hcomp : ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘
        fun ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦
          discreteGuidedTrajectory fθ g u 1 1 ω.1 (noiseSeqOfVec ω.2) 0) =
        (fun r : ℝ ↦ (1 / 10 : ℝ) * r) ∘ (fun ω ↦ ω.1 0 + ω.2 0 0) := by
      ext ω; simp [hpSafe_eq]; ring
    have hm1 : Measurable fun r : ℝ ↦ (1 / 10 : ℝ) * r := measurable_const_mul _
    have hm2 : Measurable fun ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦
        ω.1 0 + ω.2 0 0 := measurable_jointFst0.add measurable_jointSnd0
    rw [hcomp, ← Measure.map_map hm1 hm2, map_sum_jointNoise_one, gaussianReal_map_const_mul]
    congr 1; · norm_num
    · apply NNReal.coe_injective; norm_num
  have hkl_eq : klDiv pSafe0 p0 = klDiv (gaussianReal 0 (1 / 50 : ℝ≥0)) (gaussianReal 0 2) := by
    refine le_antisymm ?_ ?_
    · have hid (ν : Measure (EuclideanSpace ℝ (Fin 1))) :
          (ν.map coordEquivOne).map coordEquivOne.symm = ν := by
        rw [Measure.map_map coordEquivOne.symm.measurable coordEquivOne.measurable]; simp
      rw [← hpSafe_map, ← hp0_map]; nth_rw 1 [← hid pSafe0, ← hid p0]
      exact klDiv_map_le _ _ coordEquivOne.symm.measurable
    · rw [← hpSafe_map, ← hp0_map]; exact klDiv_map_le _ _ measurable_coord0
  have hv1 : (1 / 50 : ℝ≥0) ≠ 0 := by norm_num
  have hv2 : (2 : ℝ≥0) ≠ 0 := by norm_num
  have hkl_val : (klDiv pSafe0 p0).toReal = 2⁻¹ * (Real.log 100 + 1 / 100 - 1) := by
    rw [hkl_eq, toReal_klDiv_gaussianReal 0 0 hv1 hv2]; norm_num
  have hexp1_lt3 : Real.exp 1 < 3 := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.succ_eq_add_one] at hb
    norm_num at hb
    linarith [(abs_lt.mp (lt_of_le_of_lt hb (by norm_num : (5 / 96 : ℝ) < 1 / 3))).2]
  have hexp4 : Real.exp 4 < 100 := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]; exact (pow_lt_pow_left₀ hexp1_lt3 (Real.exp_pos 1).le
      (by norm_num)).trans (by norm_num)
  have hlog4 : 4 < Real.log 100 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp4
  have hkl_gt : (301 / 200 : ℝ) < (klDiv pSafe0 p0).toReal := by rw [hkl_val]; linarith
  have henergy_eq (ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1))) :
      discreteGuidedControlEnergy fθ g u 1 1 ω.1 (noiseSeqOfVec ω.2) =
        (81 / 100 : ℝ) * (ω.1 0 + ω.2 0 0) ^ 2 := by
    have hidx : (⟨1 - 1, by omega⟩ : Fin 1) = 0 := rfl
    simp only [discreteGuidedControlEnergy_apply, Finset.Icc_self, Finset.sum_singleton,
      discreteGuidedTrajectory_top, noiseSeqOfVec_apply _ le_rfl le_rfl, hidx,
      guidedSamplingStepSize_def, Nat.cast_one, div_one, mul_one, g, one_pow, div_one, u,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10), mul_pow]
    have hnorm : ‖ω.1 + ω.2 0‖ ^ 2 = (ω.1 0 + ω.2 0 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
    rw [hnorm]; ring
  have hsum_mp : MeasurePreserving (fun ω ↦ ω.1 0 + ω.2 0 0) μ (gaussianReal 0 2) :=
    ⟨measurable_jointFst0.add measurable_jointSnd0, map_sum_jointNoise_one⟩
  have hsq_int : Integrable (fun ω ↦ (ω.1 0 + ω.2 0 0) ^ 2) μ :=
    hsum_mp.integrable_comp_of_integrable
      ((memLp_id_gaussianReal (μ := 0) (v := 2) 2).integrable_sq)
  have hInt : Integrable (fun ω ↦ discreteGuidedControlEnergy fθ g u 1 1 ω.1 (noiseSeqOfVec ω.2))
      μ := by simpa only [henergy_eq] using hsq_int.const_mul (81 / 100 : ℝ)
  have hsq_integral : ∫ ω, (ω.1 0 + ω.2 0 0) ^ 2 ∂μ = 2 := by
    have him := integral_map (μ := μ) hsum_mp.measurable.aemeasurable
      (f := fun r : ℝ ↦ r ^ 2) (by fun_prop)
    rw [hsum_mp.map_eq] at him
    have hvar := integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal (μ := 0) (v := 2) 2) 0
    have h2 : ∫ r : ℝ, r ^ 2 ∂gaussianReal 0 2 = 2 := by
      simpa [variance_id_gaussianReal, integral_id_gaussianReal] using hvar
    exact him.symm.trans h2
  have hrhs_val : (1 / 2 : ℝ) * ∫ ω,
      discreteGuidedControlEnergy fθ g u 1 1 ω.1 (noiseSeqOfVec ω.2) ∂μ = 81 / 100 := by
    simp_rw [henergy_eq, integral_const_mul, hsq_integral]; norm_num
  refine ⟨hpSafe_map, hp0_map, hkl_gt, hInt, hrhs_val, ?_⟩
  have hfin : klDiv pSafe0 p0 ≠ ⊤ := by rw [hkl_eq]; exact klDiv_gaussianReal_ne_top hv1 hv2
  rw [hrhs_val, ← ENNReal.ofReal_toReal hfin]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

/-- **Case-2 Universal Refutation of Theorem 4.3 (`thm:discrete-kl`, `eqn:discrete-kl`)**. -/
theorem not_thm_discrete_kl_guided_sampling :
    ¬ ∀ (n K : ℕ) (_hn : 1 ≤ n) (_hK : 1 ≤ K) (T : ℝ) (_hT : 0 < T)
      (pT : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure pT]
      (fθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
      (_hf : Continuous (Function.uncurry fθ))
      (g : ℝ → ℝ) (_hg_cont : Continuous g) (_hg_pos : ∀ t, 0 < g t)
      (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ →
        EuclideanSpace ℝ (Fin n))
      (_hu : Continuous (fun p :
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦ u p.1 p.2.1 p.2.2))
      (_hint : Integrable
        (fun ω ↦ discreteGuidedControlEnergy fθ g u T K ω.1 (noiseSeqOfVec ω.2))
        (jointNoiseMeasure pT K)),
      let μ := jointNoiseMeasure pT K
      let p0 := μ.map fun ω ↦
        discreteGuidedTrajectory fθ g (fun _ _ _ ↦ 0) T K ω.1 (noiseSeqOfVec ω.2) 0
      let pSafe0 := μ.map fun ω ↦
        discreteGuidedTrajectory fθ g u T K ω.1 (noiseSeqOfVec ω.2) 0
      klDiv pSafe0 p0 ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ∫ ω,
        discreteGuidedControlEnergy fθ g u T K ω.1 (noiseSeqOfVec ω.2) ∂μ) := by
  intro hall
  obtain ⟨_, _, _, hInt, _, hlt⟩ := not_thm_discrete_kl_smooth
  exact hlt.not_ge (hall 1 1 le_rfl le_rfl 1 zero_lt_one
    (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun _ _ ↦ 0) continuous_const (fun _ ↦ 1) continuous_const (fun _ ↦ zero_lt_one)
    (fun x ξ _ ↦ (9 / 10 : ℝ) • (x + ξ)) (by fun_prop) hInt)

private def coord0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).comp
    (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap

private lemma coord0CLM_apply (v : EuclideanSpace ℝ (Fin 1)) : coord0CLM v = v 0 := rfl

private lemma fderiv_coord0 (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x = coord0CLM := coord0CLM.fderiv

private def e0Fin1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private lemma norm_sq_e0Fin1 : ‖e0Fin1‖ ^ 2 = (1 : ℝ) := by simp [e0Fin1, PiLp.norm_single]

private def algo1Control1D (x ξ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  discreteQpControl (fun _ _ ↦ 0) (fun _ ↦ 1) (fun y ↦ y 0)
    (linearConstriction 1 (1 / 10) fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
    (fun _ ↦ (initialViolation (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x + 1 / 10) / 1)
    (1 / 2) (guidedSamplingStepSize 1 1) x x ξ t

private lemma riesz_coord0 (x : EuclideanSpace ℝ (Fin 1)) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x) = e0Fin1 := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
  ext v
  rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_symm_apply, fderiv_coord0]
  simp [coord0CLM, e0Fin1, PiLp.inner_apply]

private lemma algo1Control1D_eq (x ξ : EuclideanSpace ℝ (Fin 1)) :
    algo1Control1D x ξ 1 =
      min 0 ((1 / 2 : ℝ) * (x 0 + max 0 (-x 0)) - max 0 (-x 0) + ξ 0 - 1 / 20) • e0Fin1 := by
  have hnorm : discreteCbfNormal (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (guidedSamplingStepSize 1 1) x = e0Fin1 := by
    rw [discreteCbfNormal_def, riesz_coord0, guidedSamplingStepSize_def]; simp
  have hbound : discreteCbfBound (fun _ _ ↦ 0) (fun _ ↦ 1)
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (linearConstriction 1 (1 / 10) fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (fun _ ↦ (initialViolation (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x + 1 / 10) / 1)
      (1 / 2) (guidedSamplingStepSize 1 1) x x ξ 1 =
      (1 / 2 : ℝ) * (x 0 + max 0 (-x 0)) - max 0 (-x 0) + ξ 0 - 1 / 20 := by
    simp only [discreteCbfBound_def, constrictingBarrier_apply, linearConstriction_apply,
      initialViolation_def, guidedSamplingStepSize_def, Nat.cast_one, div_one, mul_one,
      Real.sqrt_one, one_smul, map_zero, sub_zero, fderiv_coord0, coord0CLM_apply]
    ring
  rw [algo1Control1D, discreteQpControl_def, qpControl_eq_min_div_norm_sq, hnorm, norm_sq_e0Fin1,
    div_one, hbound]

private def algo1FeedbackScalar
    (ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1))) : ℝ :=
  min 0 ((1 / 2 : ℝ) * (ω.1 0 + max 0 (-ω.1 0)) - max 0 (-ω.1 0) + ω.2 0 0 - 1 / 20)

private lemma continuous_algo1FeedbackScalar : Continuous algo1FeedbackScalar := by
  have h1 : Continuous (fun ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦
      ω.1 0) := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst
  have h0 : Continuous (fun v : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦ v 0) := continuous_apply 0
  have h2 : Continuous (fun ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦
      ω.2 0 0) := ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp h0).comp continuous_snd
  have hmax : Continuous (fun ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦
      max 0 (-ω.1 0)) := continuous_const.max h1.neg
  exact continuous_const.min ((((continuous_const.mul (h1.add hmax)).sub hmax).add h2).sub
    continuous_const)

private lemma algo1Control1D_traj_eq
    (ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1))) :
    discreteGuidedTrajectory (fun _ _ ↦ 0) (fun _ ↦ 1) algo1Control1D 1 1 ω.1
      (noiseSeqOfVec ω.2) 0 = ω.1 - algo1FeedbackScalar ω • e0Fin1 + ω.2 0 := by
  rw [trajectory_one_step_eq]
  simp only [eulerMaruyamaStep_apply, zero_add, one_smul, Real.sqrt_one, mul_one, algo1Control1D_eq]
  rfl

private lemma algo1Control1D_energy_eq
    (ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1))) :
    discreteGuidedControlEnergy (fun _ _ ↦ 0) (fun _ ↦ 1) algo1Control1D 1 1 ω.1
      (noiseSeqOfVec ω.2) = (algo1FeedbackScalar ω) ^ 2 := by
  have hidx : (⟨1 - 1, by omega⟩ : Fin 1) = 0 := rfl
  simp only [discreteGuidedControlEnergy_apply, Finset.Icc_self, Finset.sum_singleton,
    discreteGuidedTrajectory_top, noiseSeqOfVec_apply _ le_rfl le_rfl, hidx,
    guidedSamplingTime_top, guidedSamplingStepSize_def, Nat.cast_one, div_one, mul_one, one_pow,
    algo1Control1D_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_e0Fin1]
  rfl

private lemma algo1Control1D_energy_le
    (ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1))) :
    0 ≤ (algo1FeedbackScalar ω) ^ 2 ∧
      (algo1FeedbackScalar ω) ^ 2 ≤ 3 * (4 * (ω.1 0) ^ 2 + (ω.2 0 0) ^ 2 + 1) := by
  refine ⟨sq_nonneg _, ?_⟩
  set b : ℝ := (1 / 2 : ℝ) * (ω.1 0 + max 0 (-ω.1 0)) - max 0 (-ω.1 0) + ω.2 0 0 - 1 / 20
  have hmin_sq : (min 0 b) ^ 2 ≤ b ^ 2 := by
    rcases le_total 0 b with hb | hb
    · rw [min_eq_left hb, zero_pow two_ne_zero]; exact sq_nonneg b
    · rw [min_eq_right hb]
  have hmax_abs : |max 0 (-ω.1 0)| ≤ |ω.1 0| := by
    rcases le_total 0 (-ω.1 0) with hneg | hneg
    · rw [max_eq_right hneg, abs_neg]
    · rw [max_eq_left hneg, abs_zero]; exact abs_nonneg _
  have hb_abs : |b| ≤ 2 * |ω.1 0| + |ω.2 0 0| + 1 := by
    dsimp only [b]
    have hadd1 := abs_add_le (ω.1 0) (max 0 (-ω.1 0))
    have h1 : |1 / 2 * (ω.1 0 + max 0 (-ω.1 0))| ≤ |ω.1 0| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
    have h2 := abs_sub ((1 / 2 : ℝ) * (ω.1 0 + max 0 (-ω.1 0)) - max 0 (-ω.1 0) + ω.2 0 0)
      (1 / 20 : ℝ)
    have h3 := abs_add_le ((1 / 2 : ℝ) * (ω.1 0 + max 0 (-ω.1 0)) - max 0 (-ω.1 0)) (ω.2 0 0)
    have h4 := abs_sub ((1 / 2 : ℝ) * (ω.1 0 + max 0 (-ω.1 0))) (max 0 (-ω.1 0))
    have h5 : |(1 / 20 : ℝ)| ≤ 1 := by norm_num
    linarith
  have hsq_b : b ^ 2 ≤ (2 * |ω.1 0| + |ω.2 0 0| + 1) ^ 2 := by
    rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb_abs 2
  change (min 0 b) ^ 2 ≤ _
  nlinarith [sq_abs (ω.1 0), sq_abs (ω.2 0 0), sq_nonneg (2 * |ω.1 0| - |ω.2 0 0|),
    sq_nonneg (2 * |ω.1 0| - 1), sq_nonneg (|ω.2 0 0| - 1)]

private lemma not_thm_discrete_kl_algorithm1_qp_aux :
    let pT : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let μ := jointNoiseMeasure pT 1
    let p0 := μ.map fun ω ↦ discreteGuidedTrajectory (fun _ _ ↦ 0) (fun _ ↦ 1)
      (fun _ _ _ ↦ 0) 1 1 ω.1 (noiseSeqOfVec ω.2) 0
    let pSafe0 := μ.map fun ω ↦ discreteGuidedTrajectory (fun _ _ ↦ 0) (fun _ ↦ 1)
      algo1Control1D 1 1 ω.1 (noiseSeqOfVec ω.2) 0
    let atomPt : EuclideanSpace ℝ (Fin 1) := (1 / 20 : ℝ) • e0Fin1
    (∀ ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)),
      ω.1 0 < 0 → ω.2 0 0 < 0 →
      discreteGuidedTrajectory (fun _ _ ↦ 0) (fun _ ↦ 1) algo1Control1D 1 1 ω.1
        (noiseSeqOfVec ω.2) 0 = atomPt) ∧
      0 < pSafe0 {atomPt} ∧ p0 {atomPt} = 0 ∧ klDiv pSafe0 p0 = ⊤ ∧
      Integrable (fun ω ↦ discreteGuidedControlEnergy (fun _ _ ↦ 0) (fun _ ↦ 1)
        algo1Control1D 1 1 ω.1 (noiseSeqOfVec ω.2)) μ ∧
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ ω, discreteGuidedControlEnergy (fun _ _ ↦ 0) (fun _ ↦ 1)
        algo1Control1D 1 1 ω.1 (noiseSeqOfVec ω.2) ∂μ) < klDiv pSafe0 p0 := by
  intro pT μ p0 pSafe0 atomPt
  have hatom_on_neg : ∀ ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)),
      ω.1 0 < 0 → ω.2 0 0 < 0 →
      discreteGuidedTrajectory (fun _ _ ↦ 0) (fun _ ↦ 1) algo1Control1D 1 1 ω.1
        (noiseSeqOfVec ω.2) 0 = atomPt := by
    intro ω hx hξ; rw [algo1Control1D_traj_eq]
    have hmax1 : max 0 (-ω.1 0) = -ω.1 0 := max_eq_right (neg_nonneg.mpr hx.le)
    have hb_neg : (1 / 2 : ℝ) * (ω.1 0 + -ω.1 0) - (-ω.1 0) + ω.2 0 0 - 1 / 20 < 0 := by linarith
    have hsc : algo1FeedbackScalar ω = ω.1 0 + ω.2 0 0 - 1 / 20 := by
      dsimp only [algo1FeedbackScalar]; rw [hmax1, min_eq_right hb_neg.le]; ring
    ext i; rw [Subsingleton.elim i 0]; simp [hsc, e0Fin1, atomPt]; ring
  have hIio_pos : 0 < (gaussianReal 0 1) (Set.Iio (0 : ℝ)) := by
    rw [pos_iff_ne_zero]; intro h0
    have hvol := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) h0
    rw [Real.volume_Iio] at hvol; exact ENNReal.top_ne_zero hvol
  have hneg_pos : 0 < μ {ω | ω.1 0 < 0 ∧ ω.2 0 0 < 0} := by
    have hpre : ({ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) |
        ω.1 0 < 0 ∧ ω.2 0 0 < 0}) =
        (fun ω ↦ (ω.1 0, ω.2 0 0)) ⁻¹' (Set.Iio 0 ×ˢ Set.Iio 0) := rfl
    rw [hpre, ← Measure.map_apply (measurable_jointFst0.prodMk measurable_jointSnd0)
        (measurableSet_Iio.prod measurableSet_Iio),
      measurePreserving_jointPair_one.map_eq, Measure.prod_prod]
    exact ENNReal.mul_pos hIio_pos.ne' hIio_pos.ne'
  have htraj_meas : Measurable (fun ω : EuclideanSpace ℝ (Fin 1) ×
      (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦
      discreteGuidedTrajectory (fun _ _ ↦ 0) (fun _ ↦ 1) algo1Control1D 1 1 ω.1
        (noiseSeqOfVec ω.2) 0) := by
    simp_rw [algo1Control1D_traj_eq]
    exact (measurable_fst.sub (continuous_algo1FeedbackScalar.measurable.smul_const e0Fin1)).add
      measurable_jointSnd
  have hpSafe_atom : 0 < pSafe0 {atomPt} := by
    dsimp only [pSafe0]
    rw [Measure.map_apply htraj_meas (measurableSet_singleton atomPt)]
    exact lt_of_lt_of_le hneg_pos
      (measure_mono fun ω hω ↦ Set.mem_singleton_iff.mpr (hatom_on_neg ω hω.1 hω.2))
  have hp0_atom : p0 {atomPt} = 0 := by
    have hsub : ({atomPt} : Set (EuclideanSpace ℝ (Fin 1))) ⊆
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' {1 / 20} := fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]; simp [atomPt, e0Fin1]
    have hnull : (p0.map (fun x ↦ x 0)) {1 / 20} = 0 := by
      rw [show p0.map (fun x ↦ x 0) = gaussianReal 0 2 from map_unconstrained_one_eq]
      have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (by norm_num : (2 : ℝ≥0) ≠ 0)
      exact measure_singleton _
    exact le_antisymm ((measure_mono hsub).trans_eq (by
      rw [← Measure.map_apply measurable_coord0 (measurableSet_singleton (1 / 20 : ℝ)), hnull]))
      zero_le
  have hkl_top : klDiv pSafe0 p0 = ⊤ := klDiv_of_not_ac fun hac ↦ hpSafe_atom.ne' (hac hp0_atom)
  have hx_sq_int : Integrable (fun ω ↦ (ω.1 0) ^ 2) μ :=
    (measurePreserving_eval0_std.comp measurePreserving_fst).integrable_comp_of_integrable
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq)
  have hxi_sq_int : Integrable (fun ω ↦ (ω.2 0 0) ^ 2) μ :=
    ((measurePreserving_eval0_std.comp
      (measurePreserving_eval (fun _ : Fin 1 ↦ pT) 0)).comp
      measurePreserving_snd).integrable_comp_of_integrable
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq)
  have hdom_int : Integrable (fun ω ↦ 3 * (4 * (ω.1 0) ^ 2 + (ω.2 0 0) ^ 2 + 1)) μ :=
    (((hx_sq_int.const_mul 4).add hxi_sq_int).add (integrable_const 1)).const_mul 3
  have henergy_aesm : AEStronglyMeasurable (fun ω ↦ discreteGuidedControlEnergy
      (fun _ _ ↦ 0) (fun _ ↦ 1) algo1Control1D 1 1 ω.1 (noiseSeqOfVec ω.2)) μ := by
    simp_rw [algo1Control1D_energy_eq]
    exact (continuous_algo1FeedbackScalar.pow 2).aestronglyMeasurable
  have hInt : Integrable (fun ω ↦ discreteGuidedControlEnergy (fun _ _ ↦ 0) (fun _ ↦ 1)
      algo1Control1D 1 1 ω.1 (noiseSeqOfVec ω.2)) μ :=
    hdom_int.mono' henergy_aesm (.of_forall fun ω ↦ by
      rw [algo1Control1D_energy_eq, Real.norm_eq_abs, abs_of_nonneg (algo1Control1D_energy_le ω).1]
      exact (algo1Control1D_energy_le ω).2)
  refine ⟨hatom_on_neg, hpSafe_atom, hp0_atom, hkl_top, hInt, ?_⟩
  rw [hkl_top]; exact ENNReal.ofReal_lt_top

/-- **Case-2 Formal Refutation 2 (Algorithm 1's actual QP controller `discreteQpControl`)**:
with `n = 1, T = 1, K = 1, pT = N(0, 1), fθ = 0, g = 1`, `h(y) = y 0`, `α = 1 / 2`, and
`linearConstriction 1 (1 / 10) h`, negative pairs `ω.1 0 < 0 ∧ ω.2 0 0 < 0` land at
`(1 / 20 : ℝ) • e₀`, creating an atom so `klDiv pSafe0 p0 = ⊤` while control energy is finite. -/
theorem not_thm_discrete_kl_algorithm1_qp :
    let pT : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let μ := jointNoiseMeasure pT 1
    let fθ : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let g : ℝ → ℝ := fun _ ↦ 1
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0
    let ε := linearConstriction 1 (1 / 10) h
    let u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ →
        EuclideanSpace ℝ (Fin 1) :=
      fun x ξ t ↦ discreteQpControl fθ g h ε
        (fun _ ↦ (initialViolation h x + 1 / 10) / 1) (1 / 2)
        (guidedSamplingStepSize 1 1) x x ξ t
    let p0 := μ.map fun ω ↦
      discreteGuidedTrajectory fθ g (fun _ _ _ ↦ 0) 1 1 ω.1 (noiseSeqOfVec ω.2) 0
    let pSafe0 := μ.map fun ω ↦
      discreteGuidedTrajectory fθ g u 1 1 ω.1 (noiseSeqOfVec ω.2) 0
    let atomPt : EuclideanSpace ℝ (Fin 1) := (1 / 20 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    (∀ ω : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)),
      ω.1 0 < 0 → ω.2 0 0 < 0 →
      discreteGuidedTrajectory fθ g u 1 1 ω.1 (noiseSeqOfVec ω.2) 0 = atomPt) ∧
      0 < pSafe0 {atomPt} ∧ p0 {atomPt} = 0 ∧ klDiv pSafe0 p0 = ⊤ ∧
      Integrable (fun ω ↦ discreteGuidedControlEnergy fθ g u 1 1 ω.1 (noiseSeqOfVec ω.2)) μ ∧
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ ω,
        discreteGuidedControlEnergy fθ g u 1 1 ω.1 (noiseSeqOfVec ω.2) ∂μ) <
        klDiv pSafe0 p0 :=
  not_thm_discrete_kl_algorithm1_qp_aux

/-- **Non-vacuity of the standing hypotheses of `eqn:guided-discrete` and `thm:discrete-kl`**. -/
theorem discrete_guidedSampling_hypotheses_nonvacuous :
    let pT : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let fθ : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let g : ℝ → ℝ := fun _ ↦ 1
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0
    let ε := linearConstriction 1 (1 / 10) h
    let uSmooth : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ →
        EuclideanSpace ℝ (Fin 1) := fun x ξ _ ↦ (9 / 10 : ℝ) • (x + ξ)
    (1 : ℕ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      IsProbabilityMeasure pT ∧ IsProbabilityMeasure (jointNoiseMeasure pT 1) ∧
      Continuous (Function.uncurry fθ) ∧ Continuous g ∧ (∀ t : ℝ, 0 < g t) ∧
      Continuous (fun p :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦ uSmooth p.1 p.2.1 p.2.2) ∧
      Integrable (fun ω ↦ discreteGuidedControlEnergy fθ g uSmooth 1 1 ω.1 (noiseSeqOfVec ω.2))
        (jointNoiseMeasure pT 1) ∧
      (∀ xK : EuclideanSpace ℝ (Fin 1),
        IsConstrictingBarrier 1 h ε xK (fun _ ↦ (initialViolation h xK + 1 / 10) / 1)) ∧
      (∀ (xK : EuclideanSpace ℝ (Fin 1)) (ξ : ℕ → EuclideanSpace ℝ (Fin 1)),
        guidedSamplingOutput fθ g h ε (fun _ ↦ (initialViolation h xK + 1 / 10) / 1)
          (1 / 2) 1 1 xK ξ ∈ Dynamics.safeSet h) := by
  intro pT fθ g h ε uSmooth
  obtain ⟨_, _, _, hInt, _, _⟩ := not_thm_discrete_kl_smooth
  refine ⟨le_rfl, zero_lt_one, Matrix.PosDef.one, inferInstance, inferInstance,
    continuous_const, continuous_const, fun _ ↦ zero_lt_one, by fun_prop, hInt,
    fun xK ↦ isConstrictingBarrier_linearConstriction zero_lt_one (by norm_num) h xK, ?_⟩
  intro xK ξ
  have hdt : (1 / 2 : ℝ) * guidedSamplingStepSize 1 1 ≤ 1 := by
    rw [guidedSamplingStepSize_def]; norm_num
  have hdt_ne : guidedSamplingStepSize 1 1 ≠ 0 := by rw [guidedSamplingStepSize_def]; norm_num
  have hfd_ne (x : EuclideanSpace ℝ (Fin 1)) : fderiv ℝ h x ≠ 0 := by
    rw [fderiv_coord0]; intro h0
    have hv := ContinuousLinearMap.ext_iff.mp h0 e0Fin1
    simp [coord0CLM_apply, e0Fin1] at hv
  refine guidedSamplingOutput_mem_safeSet le_rfl
    (isConstrictingBarrier_linearConstriction zero_lt_one (by norm_num) h xK) hdt ?_
  intro k hk1 hkK _
  dsimp only
  refine ⟨Or.inr ⟨hdt_ne, hfd_ne _⟩, ?_⟩
  rw [guidedSamplingTrajectory_step fθ g h ε _ (1 / 2) 1 1 xK ξ hk1 hkK,
    guidedSamplingTime_sub_one 1 1 k hk1 hkK]
  dsimp only [ε]
  rw [linearizedNextBarrier_apply, fderiv_coord0, constrictingBarrier_apply,
    constrictingBarrier_apply, linearConstriction_apply, linearConstriction_apply]
  simp only [coord0CLM_apply, PiLp.sub_apply, h, div_one]
  ring_nf; exact le_rfl

end DiscreteNoiseControlRefutation

end Papers.arxiv_2602_21429

end
