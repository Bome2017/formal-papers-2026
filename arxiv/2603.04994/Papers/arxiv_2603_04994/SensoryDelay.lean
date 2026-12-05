module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Berret, Frédéric Jean,
   "Stochastic Optimal Feedforward-Feedback Control for Partially Observable Sensorimotor
   Systems", arXiv:2603.04994 (v1), https://arxiv.org/abs/2603.04994. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2603_04994.ProblemFormulation

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sensory Feedback Delay Augmentation and Small-Delay Asymptotics

This module formalizes the state-augmentation reduction for sensorimotor systems with modality-
specific sensory feedback delays and internal integration noise under standard Lean axioms:

1. **Delayed Sensorimotor SDE (`DelayedSensorimotorSDE`)**:
   Coupled physical plant
   $ds_t = \tilde{f}(t, s_t, u_t)\,dt + \tilde{G}(t, s_t, u_t)\,d\tilde{w}_t$,
   low-pass delayed sensory state
   $dz_t = D^{-1}(\tilde{g}(s_t) - z_t)\,dt + G^z(t, s_t)\,dw^z_t$ with
   $D = \mathrm{diag}(\Delta_1, \dots, \Delta_p)$ ($\Delta_i > 0$) and $z_0 = \tilde{g}(s_0)$,
   and noisy sensory observation $dy_t = z_t\,dt + H(t, s_t, z_t)\,dv_t$.
2. **State-Space Embedding into `PartiallyObservedSDE`**:
   Extended state $x_t = (s_t, z_t) \in \mathbb{R}^{n_s + p}$, block-diagonal diffusion
   $\mathrm{diag}(\tilde{G}, G^z)$, preservation of observation-diffusion invertibility,
   exact Itô SDE decomposition under split Brownian motions $(\tilde{w}, w^z, v)$, and
   block Fréchet observation Jacobian $C(t) = [0_{p \times n_s} \;\; I_p]$.
3. **Exponential Low-Pass Filter and Small-Delay Asymptotics**:
   Closed-form solution $z_\Delta(t) = e^{-t/\Delta} s_i(0) +
   \Delta^{-1} \int_0^t e^{-(t-r)/\Delta} s_i(r)\,dr$ of
   $z_\Delta'(t) = \Delta^{-1}(s_i(t) - z_\Delta(t))$ and proof that
   $\lim_{\Delta \to 0^+} z_\Delta(t) = s_i(t)$ for every $t > 0$.

## Main declarations

* `Papers.«arxiv-2603.04994».DelayedSensorimotorSDE`,
  `Papers.«arxiv-2603.04994».DelayedSensorimotorSDE.IsValidDelay`,
  `Papers.«arxiv-2603.04994».physState`, `Papers.«arxiv-2603.04994».delayedFeedback`,
  `Papers.«arxiv-2603.04994».extendState`,
  `Papers.«arxiv-2603.04994».DelayedSensorimotorSDE.toPartiallyObservedSDE`,
  `Papers.«arxiv-2603.04994».DelayedSensorimotorSDE.isInvertibleObsDiff_toPartiallyObservedSDE`.
* `Papers.«arxiv-2603.04994».DelayedSensorimotorSDE.extendInit`,
  `Papers.«arxiv-2603.04994».DelayedSensorimotorSDE.isControlledPartiallyObservedSol_decomp`,
  `Papers.«arxiv-2603.04994».DelayedSensorimotorSDE.linObsMat_toPartiallyObservedSDE`.
* `Papers.«arxiv-2603.04994».expLowPassFilter`,
  `Papers.«arxiv-2603.04994».hasDerivAt_expLowPassFilter`,
  `Papers.«arxiv-2603.04994».tendsto_expLowPassFilter_nhdsGT_zero`.

## Source correspondence

* `draft_natcompsci.tex`, Section "Modeling sensory feedback delay"
  (`\label{se:delays}`, lines 291–323).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_04994

open Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Extended State Decomposition and Delayed Sensorimotor SDE -/

section DelayedSystem

variable {n_s m p k_s : ℕ}

/-- Projection of an extended state $x = (s, z) \in \mathbb{R}^{n_s + p}$ onto its physical
state coordinates $s \in \mathbb{R}^{n_s}$. -/
def physState (x : Fin (n_s + p) → ℝ) : Fin n_s → ℝ :=
  fun i ↦ x (Fin.castAdd p i)

theorem physState_def (x : Fin (n_s + p) → ℝ) :
    physState x = fun i ↦ x (Fin.castAdd p i) := by rfl

@[simp, grind =]
theorem physState_apply (x : Fin (n_s + p) → ℝ) (i : Fin n_s) :
    physState x i = x (Fin.castAdd p i) := by rfl

/-- Projection of an extended state $x = (s, z) \in \mathbb{R}^{n_s + p}$ onto its delayed
sensory feedback coordinates $z \in \mathbb{R}^p$. -/
def delayedFeedback (x : Fin (n_s + p) → ℝ) : Fin p → ℝ :=
  fun i ↦ x (Fin.natAdd n_s i)

theorem delayedFeedback_def (x : Fin (n_s + p) → ℝ) :
    delayedFeedback x = fun i ↦ x (Fin.natAdd n_s i) := by rfl

@[simp, grind =]
theorem delayedFeedback_apply (x : Fin (n_s + p) → ℝ) (i : Fin p) :
    delayedFeedback x i = x (Fin.natAdd n_s i) := by rfl

/-- Assembly of a physical state $s \in \mathbb{R}^{n_s}$ and delayed sensory feedback
$z \in \mathbb{R}^p$ into the extended state $x = (s, z) \in \mathbb{R}^{n_s + p}$. -/
def extendState (s : Fin n_s → ℝ) (z : Fin p → ℝ) : Fin (n_s + p) → ℝ :=
  Fin.append s z

theorem extendState_def (s : Fin n_s → ℝ) (z : Fin p → ℝ) :
    extendState s z = Fin.append s z := by rfl

@[simp, grind =]
theorem extendState_apply_castAdd (s : Fin n_s → ℝ) (z : Fin p → ℝ) (i : Fin n_s) :
    extendState s z (Fin.castAdd p i) = s i := by
  rw [extendState_def, Fin.append_left]

@[simp, grind =]
theorem extendState_apply_natAdd (s : Fin n_s → ℝ) (z : Fin p → ℝ) (i : Fin p) :
    extendState s z (Fin.natAdd n_s i) = z i := by
  rw [extendState_def, Fin.append_right]

@[simp]
theorem physState_extendState (s : Fin n_s → ℝ) (z : Fin p → ℝ) :
    physState (extendState s z) = s := by
  ext i; simp [physState_apply, extendState_apply_castAdd]

@[simp]
theorem delayedFeedback_extendState (s : Fin n_s → ℝ) (z : Fin p → ℝ) :
    delayedFeedback (extendState s z) = z := by
  ext i; simp [delayedFeedback_apply, extendState_apply_natAdd]

@[simp]
theorem extendState_phys_delayed (x : Fin (n_s + p) → ℝ) :
    extendState (physState x) (delayedFeedback x) = x := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · simp [extendState_apply_castAdd, physState_apply]
  · simp [extendState_apply_natAdd, delayedFeedback_apply]

/-- Continuous-time sensorimotor stochastic control system with modality-specific sensory feedback
delays $\Delta_1, \dots, \Delta_p > 0$ and internal sensory integration noise:
- Physical plant: $ds_t = \tilde{f}(t, s_t, u_t)\,dt + \tilde{G}(t, s_t, u_t)\,d\tilde{w}_t$,
- Delayed sensory integration: $dz_t = D^{-1}(\tilde{g}(s_t) - z_t)\,dt + G^z(t, s_t)\,dw^z_t$
  where $D = \mathrm{diag}(\Delta_1, \dots, \Delta_p)$,
- Noisy observation: $dy_t = z_t\,dt + H(t, s_t, z_t)\,dv_t$. -/
@[ext]
structure DelayedSensorimotorSDE (n_s m p k_s : ℕ) where
  /-- Physical state drift $\tilde{f} : \mathbb{R} \times \mathbb{R}^{n_s} \times \mathbb{R}^m
  \to \mathbb{R}^{n_s}$. -/
  physDrift : ℝ → (Fin n_s → ℝ) → (Fin m → ℝ) → (Fin n_s → ℝ)
  /-- Physical state diffusion $\tilde{G} : \mathbb{R} \times \mathbb{R}^{n_s} \times \mathbb{R}^m
  \to M_{n_s, k_s}(\mathbb{R})$. -/
  physDiff : ℝ → (Fin n_s → ℝ) → (Fin m → ℝ) → Matrix (Fin n_s) (Fin k_s) ℝ
  /-- Instantaneous sensory signal $\tilde{g} : \mathbb{R}^{n_s} \to \mathbb{R}^p$. -/
  sensorySignal : (Fin n_s → ℝ) → (Fin p → ℝ)
  /-- Modality-specific sensory feedback delays $\Delta_i > 0$ forming
  $D = \mathrm{diag}(\Delta_1, \dots, \Delta_p)$. -/
  delay : Fin p → ℝ
  /-- Internal sensory integration diffusion $G^z : \mathbb{R} \times \mathbb{R}^{n_s}
  \to M_{p, p}(\mathbb{R})$. -/
  sensoryInternalDiff : ℝ → (Fin n_s → ℝ) → Matrix (Fin p) (Fin p) ℝ
  /-- Observation noise diffusion $H : \mathbb{R} \times \mathbb{R}^{n_s} \times \mathbb{R}^p
  \to M_{p, p}(\mathbb{R})$. -/
  obsDiff : ℝ → (Fin n_s → ℝ) → (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ

/-- Positivity condition $\Delta_i > 0$ for every sensory modality $i \in \{1, \dots, p\}$. -/
def DelayedSensorimotorSDE.IsValidDelay (dsde : DelayedSensorimotorSDE n_s m p k_s) : Prop :=
  ∀ i : Fin p, 0 < dsde.delay i

theorem DelayedSensorimotorSDE.isValidDelay_def (dsde : DelayedSensorimotorSDE n_s m p k_s) :
    dsde.IsValidDelay = ∀ i : Fin p, 0 < dsde.delay i := by rfl

@[simp, grind =]
theorem DelayedSensorimotorSDE.isValidDelay_iff (dsde : DelayedSensorimotorSDE n_s m p k_s) :
    dsde.IsValidDelay ↔ ∀ i : Fin p, 0 < dsde.delay i := by rfl

/-- State-augmentation reduction embedding a `DelayedSensorimotorSDE n_s m p k_s` into a
standard `PartiallyObservedSDE (n_s + p) m p (k_s + p)` on $x_t = (s_t, z_t)$ with
$f(t, x, u) = (\tilde{f}(t, s, u), D^{-1}(\tilde{g}(s) - z))$,
$G(t, x, u) = \mathrm{diag}(\tilde{G}(t, s, u), G^z(t, s))$,
$g(t, x) = z$, and $H(t, x) = H(t, s, z)$. -/
def DelayedSensorimotorSDE.toPartiallyObservedSDE
    (dsde : DelayedSensorimotorSDE n_s m p k_s) :
    PartiallyObservedSDE (n_s + p) m p (k_s + p) where
  drift t x u :=
    extendState (dsde.physDrift t (physState x) u)
      (fun i ↦ (dsde.sensorySignal (physState x) i - delayedFeedback x i) / dsde.delay i)
  diff t x u :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (dsde.physDiff t (physState x) u) 0 0
        (dsde.sensoryInternalDiff t (physState x)))
  obsDrift _ x := delayedFeedback x
  obsDiff t x := dsde.obsDiff t (physState x) (delayedFeedback x)

theorem DelayedSensorimotorSDE.toPartiallyObservedSDE_def
    (dsde : DelayedSensorimotorSDE n_s m p k_s) :
    dsde.toPartiallyObservedSDE =
      { drift := fun t x u ↦
          extendState (dsde.physDrift t (physState x) u)
            (fun i ↦ (dsde.sensorySignal (physState x) i - delayedFeedback x i) / dsde.delay i)
        diff := fun t x u ↦
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (dsde.physDiff t (physState x) u) 0 0
              (dsde.sensoryInternalDiff t (physState x)))
        obsDrift := fun _ x ↦ delayedFeedback x
        obsDiff := fun t x ↦ dsde.obsDiff t (physState x) (delayedFeedback x) } := by rfl

@[simp, grind =]
theorem DelayedSensorimotorSDE.toPartiallyObservedSDE_drift
    (dsde : DelayedSensorimotorSDE n_s m p k_s) (t : ℝ) (x : Fin (n_s + p) → ℝ)
    (u : Fin m → ℝ) :
    dsde.toPartiallyObservedSDE.drift t x u =
      extendState (dsde.physDrift t (physState x) u)
        (fun i ↦ (dsde.sensorySignal (physState x) i - delayedFeedback x i) / dsde.delay i) := by
  rfl

@[simp, grind =]
theorem DelayedSensorimotorSDE.toPartiallyObservedSDE_diff
    (dsde : DelayedSensorimotorSDE n_s m p k_s) (t : ℝ) (x : Fin (n_s + p) → ℝ)
    (u : Fin m → ℝ) :
    dsde.toPartiallyObservedSDE.diff t x u =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (dsde.physDiff t (physState x) u) 0 0
          (dsde.sensoryInternalDiff t (physState x))) := by rfl

@[simp, grind =]
theorem DelayedSensorimotorSDE.toPartiallyObservedSDE_obsDrift
    (dsde : DelayedSensorimotorSDE n_s m p k_s) (t : ℝ) (x : Fin (n_s + p) → ℝ) :
    dsde.toPartiallyObservedSDE.obsDrift t x = delayedFeedback x := by rfl

@[simp, grind =]
theorem DelayedSensorimotorSDE.toPartiallyObservedSDE_obsDiff
    (dsde : DelayedSensorimotorSDE n_s m p k_s) (t : ℝ) (x : Fin (n_s + p) → ℝ) :
    dsde.toPartiallyObservedSDE.obsDiff t x =
      dsde.obsDiff t (physState x) (delayedFeedback x) := by rfl

/-- Pointwise invertibility of the observation noise diffusion $H(t, s, z)$ for all
$(t, s, z) \in \mathbb{R} \times \mathbb{R}^{n_s} \times \mathbb{R}^p$. -/
def DelayedSensorimotorSDE.IsInvertibleObsDiff
    (dsde : DelayedSensorimotorSDE n_s m p k_s) : Prop :=
  ∀ (t : ℝ) (s : Fin n_s → ℝ) (z : Fin p → ℝ), IsUnit (dsde.obsDiff t s z)

theorem DelayedSensorimotorSDE.isInvertibleObsDiff_def
    (dsde : DelayedSensorimotorSDE n_s m p k_s) :
    dsde.IsInvertibleObsDiff =
      ∀ (t : ℝ) (s : Fin n_s → ℝ) (z : Fin p → ℝ), IsUnit (dsde.obsDiff t s z) := by rfl

@[simp, grind =]
theorem DelayedSensorimotorSDE.isInvertibleObsDiff_iff
    (dsde : DelayedSensorimotorSDE n_s m p k_s) :
    dsde.IsInvertibleObsDiff ↔
      ∀ (t : ℝ) (s : Fin n_s → ℝ) (z : Fin p → ℝ), IsUnit (dsde.obsDiff t s z) := by rfl

/-- Pointwise invertibility of `dsde.obsDiff` implies `IsInvertibleObsDiff` for the augmented
`PartiallyObservedSDE`. -/
theorem DelayedSensorimotorSDE.isInvertibleObsDiff_toPartiallyObservedSDE
    {dsde : DelayedSensorimotorSDE n_s m p k_s} (h : dsde.IsInvertibleObsDiff) :
    dsde.toPartiallyObservedSDE.IsInvertibleObsDiff :=
  fun t x ↦ h t (physState x) (delayedFeedback x)

/-! ### 2. Extended Initial Condition, Coupled Itô SDE Decomposition, and Observation Jacobian -/

/-- Extended initial state $\xi(\omega) = (\tilde{\xi}(\omega), \tilde{g}(\tilde{\xi}(\omega)))$
initializing the delayed sensory state at the instantaneous sensory signal
$z_0 = \tilde{g}(s_0)$. -/
def DelayedSensorimotorSDE.extendInit {Ω : Type*}
    (dsde : DelayedSensorimotorSDE n_s m p k_s) (ξ_tilde : Ω → Fin n_s → ℝ) :
    Ω → Fin (n_s + p) → ℝ :=
  fun ω ↦ extendState (ξ_tilde ω) (dsde.sensorySignal (ξ_tilde ω))

theorem DelayedSensorimotorSDE.extendInit_def {Ω : Type*}
    (dsde : DelayedSensorimotorSDE n_s m p k_s) (ξ_tilde : Ω → Fin n_s → ℝ) :
    dsde.extendInit ξ_tilde =
      fun ω ↦ extendState (ξ_tilde ω) (dsde.sensorySignal (ξ_tilde ω)) := by rfl

@[simp, grind =]
theorem DelayedSensorimotorSDE.extendInit_apply {Ω : Type*}
    (dsde : DelayedSensorimotorSDE n_s m p k_s) (ξ_tilde : Ω → Fin n_s → ℝ) (ω : Ω) :
    dsde.extendInit ξ_tilde ω =
      extendState (ξ_tilde ω) (dsde.sensorySignal (ξ_tilde ω)) := by rfl

private lemma isCrossOrthogonalBrownian_comp_injective {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ι κ : Type*} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ c : ι, IsFilteredPreBrownianReal ℱ (W c) P}
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {f : κ → ι} (hf : Function.Injective f) :
    IsCrossOrthogonalBrownian ℱ (fun k ↦ W (f k)) P (fun k ↦ hW (f k)) := by
  rw [isCrossOrthogonalBrownian_iff] at hW_orth ⊢
  intro k₁ k₂ hne
  exact hW_orth (f k₁) (f k₂) (fun heq ↦ hne (hf heq))

private lemma split_brownian_inl_injective (k_s p : ℕ) :
    Function.Injective (fun j : Fin k_s ↦
      (Sum.inl (finSumFinEquiv (Sum.inl j)) : Fin (k_s + p) ⊕ Fin p)) := by
  intro j₁ j₂ h
  exact Sum.inl.inj (finSumFinEquiv.injective (Sum.inl.inj h))

private lemma split_brownian_inr_injective (k_s p : ℕ) :
    Function.Injective (fun i : Fin p ↦
      (Sum.inl (finSumFinEquiv (Sum.inr i)) : Fin (k_s + p) ⊕ Fin p)) := by
  intro i₁ i₂ h
  exact Sum.inr.inj (finSumFinEquiv.injective (Sum.inl.inj h))

private lemma sum_itoIntegral_state_split {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : (Fin (k_s + p) ⊕ Fin p) → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ c : Fin (k_s + p) ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P}
    (hW_cont : ∀ c, ∀ᵐ ω ∂P, Continuous (fun t ↦ W c t ω))
    {b : (Fin (k_s + p) ⊕ Fin p) → ℝ≥0 → Ω → ℝ}
    (hb_inr : ∀ l : Fin p, b (Sum.inr l) = 0)
    (hb_inl_inr : ∀ i : Fin p, b (Sum.inl (finSumFinEquiv (Sum.inr i))) = 0)
    (t : ℝ≥0) :
    (fun ω ↦ ∑ c : Fin (k_s + p) ⊕ Fin p, (hW c).itoIntegral (b c) t ω) =ᵐ[P]
      fun ω ↦ ∑ j : Fin k_s,
        (hW (Sum.inl (finSumFinEquiv (Sum.inl j)))).itoIntegral
          (b (Sum.inl (finSumFinEquiv (Sum.inl j)))) t ω := by
  have hzero_r : ∀ᵐ ω ∂P, ∀ l : Fin p, (hW (Sum.inr l)).itoIntegral (b (Sum.inr l)) t ω = 0 := by
    refine ae_all_iff.mpr fun l ↦ ?_
    rw [hb_inr l]
    exact ((hW (Sum.inr l)).itoIntegral_zero_indist (hW_cont (Sum.inr l))).ae_eq_eval t
  have hzero_li : ∀ᵐ ω ∂P, ∀ i : Fin p,
      (hW (Sum.inl (finSumFinEquiv (Sum.inr i)))).itoIntegral
        (b (Sum.inl (finSumFinEquiv (Sum.inr i)))) t ω = 0 := by
    refine ae_all_iff.mpr fun i ↦ ?_
    rw [hb_inl_inr i]
    exact ((hW (Sum.inl (finSumFinEquiv (Sum.inr i)))).itoIntegral_zero_indist
      (hW_cont (Sum.inl (finSumFinEquiv (Sum.inr i))))).ae_eq_eval t
  filter_upwards [hzero_r, hzero_li] with ω hzr hzli
  rw [Fintype.sum_sum_type]
  have hsum_r : ∑ l : Fin p, (hW (Sum.inr l)).itoIntegral (b (Sum.inr l)) t ω = 0 :=
    Finset.sum_eq_zero fun l _ ↦ hzr l
  rw [hsum_r, add_zero, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hsum_li : ∑ i : Fin p,
      (hW (Sum.inl (finSumFinEquiv (Sum.inr i)))).itoIntegral
        (b (Sum.inl (finSumFinEquiv (Sum.inr i)))) t ω = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hzli i
  rw [hsum_li, add_zero]

private lemma sum_itoIntegral_sensory_split {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : (Fin (k_s + p) ⊕ Fin p) → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ c : Fin (k_s + p) ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P}
    (hW_cont : ∀ c, ∀ᵐ ω ∂P, Continuous (fun t ↦ W c t ω))
    {b : (Fin (k_s + p) ⊕ Fin p) → ℝ≥0 → Ω → ℝ}
    (hb_inr : ∀ l : Fin p, b (Sum.inr l) = 0)
    (hb_inl_inl : ∀ j : Fin k_s, b (Sum.inl (finSumFinEquiv (Sum.inl j))) = 0)
    (t : ℝ≥0) :
    (fun ω ↦ ∑ c : Fin (k_s + p) ⊕ Fin p, (hW c).itoIntegral (b c) t ω) =ᵐ[P]
      fun ω ↦ ∑ i : Fin p,
        (hW (Sum.inl (finSumFinEquiv (Sum.inr i)))).itoIntegral
          (b (Sum.inl (finSumFinEquiv (Sum.inr i)))) t ω := by
  have hzero_r : ∀ᵐ ω ∂P, ∀ l : Fin p, (hW (Sum.inr l)).itoIntegral (b (Sum.inr l)) t ω = 0 := by
    refine ae_all_iff.mpr fun l ↦ ?_
    rw [hb_inr l]
    exact ((hW (Sum.inr l)).itoIntegral_zero_indist (hW_cont (Sum.inr l))).ae_eq_eval t
  have hzero_ll : ∀ᵐ ω ∂P, ∀ j : Fin k_s,
      (hW (Sum.inl (finSumFinEquiv (Sum.inl j)))).itoIntegral
        (b (Sum.inl (finSumFinEquiv (Sum.inl j)))) t ω = 0 := by
    refine ae_all_iff.mpr fun j ↦ ?_
    rw [hb_inl_inl j]
    exact ((hW (Sum.inl (finSumFinEquiv (Sum.inl j)))).itoIntegral_zero_indist
      (hW_cont (Sum.inl (finSumFinEquiv (Sum.inl j))))).ae_eq_eval t
  filter_upwards [hzero_r, hzero_ll] with ω hzr hzll
  rw [Fintype.sum_sum_type]
  have hsum_r : ∑ l : Fin p, (hW (Sum.inr l)).itoIntegral (b (Sum.inr l)) t ω = 0 :=
    Finset.sum_eq_zero fun l _ ↦ hzr l
  rw [hsum_r, add_zero, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hsum_ll : ∑ j : Fin k_s,
      (hW (Sum.inl (finSumFinEquiv (Sum.inl j)))).itoIntegral
        (b (Sum.inl (finSumFinEquiv (Sum.inl j)))) t ω = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hzll j
  rw [hsum_ll, zero_add]

private lemma sum_itoIntegral_obs_split {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : (Fin (k_s + p) ⊕ Fin p) → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ c : Fin (k_s + p) ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P}
    (hW_cont : ∀ c, ∀ᵐ ω ∂P, Continuous (fun t ↦ W c t ω))
    {b : (Fin (k_s + p) ⊕ Fin p) → ℝ≥0 → Ω → ℝ}
    (hb_inl : ∀ idx : Fin (k_s + p), b (Sum.inl idx) = 0)
    (t : ℝ≥0) :
    (fun ω ↦ ∑ c : Fin (k_s + p) ⊕ Fin p, (hW c).itoIntegral (b c) t ω) =ᵐ[P]
      fun ω ↦ ∑ l : Fin p, (hW (Sum.inr l)).itoIntegral (b (Sum.inr l)) t ω := by
  have hzero_l : ∀ᵐ ω ∂P, ∀ idx : Fin (k_s + p),
      (hW (Sum.inl idx)).itoIntegral (b (Sum.inl idx)) t ω = 0 := by
    refine ae_all_iff.mpr fun idx ↦ ?_
    rw [hb_inl idx]
    exact ((hW (Sum.inl idx)).itoIntegral_zero_indist (hW_cont (Sum.inl idx))).ae_eq_eval t
  filter_upwards [hzero_l] with ω hzl
  rw [Fintype.sum_sum_type]
  have hsum_l : ∑ idx : Fin (k_s + p),
      (hW (Sum.inl idx)).itoIntegral (b (Sum.inl idx)) t ω = 0 :=
    Finset.sum_eq_zero fun idx _ ↦ hzl idx
  rw [hsum_l, zero_add]

/-- **Coupled Itô SDE decomposition for delayed sensory feedback:**
any controlled solution `(x, y)` of `dsde.toPartiallyObservedSDE` initialized at
`dsde.extendInit ξ_tilde` decomposes into the coupled physical plant SDE
$ds_t = \tilde{f}(t, s_t, u_t)\,dt + \tilde{G}(t, s_t, u_t)\,d\tilde{w}_t$ ($s_0 = \tilde{\xi}$),
the delayed sensory integration SDE
$dz_t = D^{-1}(\tilde{g}(s_t) - z_t)\,dt + G^z(t, s_t)\,dw^z_t$ ($z_0 = \tilde{g}(\tilde{\xi})$),
and the observation SDE $dy_t = z_t\,dt + H(t, s_t, z_t)\,dv_t$ ($y_0 = 0$) driven by the
mutually cross-orthogonal split Brownian motions $\tilde{w}_t = (w_{t, j})_{j < k_s}$,
$w^z_t = (w_{t, k_s + i})_{i < p}$, and $v_t$. -/
theorem DelayedSensorimotorSDE.isControlledPartiallyObservedSol_decomp
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (dsde : DelayedSensorimotorSDE n_s m p k_s)
    (ℱ : Filtration ℝ≥0 mΩ) (W : (Fin (k_s + p) ⊕ Fin p) → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ c : Fin (k_s + p) ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P)
    (hW_cont : ∀ c, ∀ᵐ ω ∂P, Continuous (fun t ↦ W c t ω))
    (ξ_tilde : Ω → Fin n_s → ℝ) (x : ℝ≥0 → Ω → Fin (n_s + p) → ℝ)
    (y : ℝ≥0 → Ω → Fin p → ℝ) (u : ℝ≥0 → Ω → Fin m → ℝ)
    (hsol : IsControlledPartiallyObservedSol dsde.toPartiallyObservedSDE ℱ W P hW
      (dsde.extendInit ξ_tilde) x y u) :
    let s : ℝ≥0 → Ω → Fin n_s → ℝ := fun τ ω ↦ physState (x τ ω)
    let z : ℝ≥0 → Ω → Fin p → ℝ := fun τ ω ↦ delayedFeedback (x τ ω)
    let w_tilde : Fin k_s → ℝ≥0 → Ω → ℝ := fun j ↦ W (Sum.inl (finSumFinEquiv (Sum.inl j)))
    let w_z : Fin p → ℝ≥0 → Ω → ℝ := fun i ↦ W (Sum.inl (finSumFinEquiv (Sum.inr i)))
    let v : Fin p → ℝ≥0 → Ω → ℝ := fun l ↦ W (Sum.inr l)
    let hw_tilde : ∀ j, IsFilteredPreBrownianReal ℱ (w_tilde j) P := fun _ ↦ hW _
    let hw_z : ∀ i, IsFilteredPreBrownianReal ℱ (w_z i) P := fun _ ↦ hW _
    let hv : ∀ l, IsFilteredPreBrownianReal ℱ (v l) P := fun _ ↦ hW _
    IsCrossOrthogonalBrownian ℱ w_tilde P hw_tilde ∧
      IsCrossOrthogonalBrownian ℱ w_z P hw_z ∧
      IsCrossOrthogonalBrownian ℱ v P hv ∧
      IsVectorMultiItoProcess ℱ w_tilde P hw_tilde
        (fun τ ω ↦ WithLp.toLp 2 (s τ ω))
        (fun ω ↦ WithLp.toLp 2 (ξ_tilde ω))
        (fun τ ω ↦ WithLp.toLp 2 (dsde.physDrift (τ : ℝ) (s τ ω) (u τ ω)))
        (fun j τ ω ↦ WithLp.toLp 2 fun r ↦ dsde.physDiff (τ : ℝ) (s τ ω) (u τ ω) r j) ∧
      IsVectorMultiItoProcess ℱ w_z P hw_z
        (fun τ ω ↦ WithLp.toLp 2 (z τ ω))
        (fun ω ↦ WithLp.toLp 2 (dsde.sensorySignal (ξ_tilde ω)))
        (fun τ ω ↦ WithLp.toLp 2 fun i ↦
          (dsde.sensorySignal (s τ ω) i - z τ ω i) / dsde.delay i)
        (fun l τ ω ↦ WithLp.toLp 2 fun i ↦ dsde.sensoryInternalDiff (τ : ℝ) (s τ ω) i l) ∧
      IsVectorMultiItoProcess ℱ v P hv
        (fun τ ω ↦ WithLp.toLp 2 (y τ ω)) 0
        (fun τ ω ↦ WithLp.toLp 2 (z τ ω))
        (fun l τ ω ↦ WithLp.toLp 2 fun i ↦ dsde.obsDiff (τ : ℝ) (s τ ω) (z τ ω) i l) := by
  intro s z w_tilde w_z v hw_tilde hw_z hv
  obtain ⟨hW_orth, hx_ito, hy_ito⟩ := hsol
  refine ⟨isCrossOrthogonalBrownian_comp_injective hW_orth (split_brownian_inl_injective k_s p),
    isCrossOrthogonalBrownian_comp_injective hW_orth (split_brownian_inr_injective k_s p),
    isCrossOrthogonalBrownian_comp_injective hW_orth Sum.inr_injective, ?_, ?_, ?_⟩
  · rw [isVectorMultiItoProcess_iff]
    intro r
    have hc := hx_ito.coord (Fin.castAdd p r)
    rw [isMultiItoProcess_iff] at hc ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
    have hb_inl_inr : ∀ i : Fin p,
        (fun (τ : ℝ≥0) (ω : Ω) ↦
          (stateNoiseDiffCol dsde.toPartiallyObservedSDE x u
            (Sum.inl (finSumFinEquiv (Sum.inr i))) τ ω).ofLp (Fin.castAdd p r)) = 0 := by
      intro i; ext τ ω
      simp [stateNoiseDiffCol_inl, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd]
    have hb_inl_inl : ∀ j : Fin k_s,
        (fun (τ : ℝ≥0) (ω : Ω) ↦
          (stateNoiseDiffCol dsde.toPartiallyObservedSDE x u
            (Sum.inl (finSumFinEquiv (Sum.inl j))) τ ω).ofLp (Fin.castAdd p r)) =
        fun (τ : ℝ≥0) (ω : Ω) ↦ dsde.physDiff (τ : ℝ) (s τ ω) (u τ ω) r j := by
      intro j; ext τ ω
      simp [stateNoiseDiffCol_inl, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd, s]
    simp only [DelayedSensorimotorSDE.extendInit_apply,
      extendState_apply_castAdd, DelayedSensorimotorSDE.toPartiallyObservedSDE_drift, s]
      at h1 h2 h6 ⊢
    refine ⟨h1, h2, h3, h4, h5, h6, fun j ↦ ?_, fun τ ↦ ?_⟩
    · rw [← hb_inl_inl j]
      exact h7 (Sum.inl (finSumFinEquiv (Sum.inl j)))
    · have hsplit := sum_itoIntegral_state_split (hW := hW) hW_cont
        (b := fun c τ' ω ↦ (stateNoiseDiffCol dsde.toPartiallyObservedSDE x u c τ' ω).ofLp
          (Fin.castAdd p r))
        (fun l ↦ rfl) hb_inl_inr τ
      filter_upwards [h8 τ, hsplit] with ω hω1 hω2
      have hω1' : x τ ω (Fin.castAdd p r) =
          dsde.extendInit ξ_tilde ω (Fin.castAdd p r) +
            (∫ r' in Set.Ioc 0 τ,
              (dsde.toPartiallyObservedSDE.drift (r' : ℝ) (x r' ω) (u r' ω))
                (Fin.castAdd p r) ∂nnvolume) +
            ∑ c : Fin (k_s + p) ⊕ Fin p,
              (hW c).itoIntegral
                (fun r' ω' ↦ (stateNoiseDiffCol dsde.toPartiallyObservedSDE x u c r' ω').ofLp
                  (Fin.castAdd p r)) τ ω := hω1
      simp only [physState_apply]
      rw [hω1', hω2]
      simp only [DelayedSensorimotorSDE.extendInit_apply,
        extendState_apply_castAdd, DelayedSensorimotorSDE.toPartiallyObservedSDE_drift]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hb_inl_inl j]
  · rw [isVectorMultiItoProcess_iff]
    intro i
    have hc := hx_ito.coord (Fin.natAdd n_s i)
    rw [isMultiItoProcess_iff] at hc ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
    have hb_inl_inl : ∀ j : Fin k_s,
        (fun (τ : ℝ≥0) (ω : Ω) ↦
          (stateNoiseDiffCol dsde.toPartiallyObservedSDE x u
            (Sum.inl (finSumFinEquiv (Sum.inl j))) τ ω).ofLp (Fin.natAdd n_s i)) = 0 := by
      intro j; ext τ ω
      simp [stateNoiseDiffCol_inl, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd]
    have hb_inl_inr : ∀ l : Fin p,
        (fun (τ : ℝ≥0) (ω : Ω) ↦
          (stateNoiseDiffCol dsde.toPartiallyObservedSDE x u
            (Sum.inl (finSumFinEquiv (Sum.inr l))) τ ω).ofLp (Fin.natAdd n_s i)) =
        fun (τ : ℝ≥0) (ω : Ω) ↦ dsde.sensoryInternalDiff (τ : ℝ) (s τ ω) i l := by
      intro l; ext τ ω
      simp [stateNoiseDiffCol_inl, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, s]
    simp only [DelayedSensorimotorSDE.extendInit_apply,
      extendState_apply_natAdd, DelayedSensorimotorSDE.toPartiallyObservedSDE_drift, s, z]
      at h1 h2 h6 ⊢
    refine ⟨h1, h2, h3, h4, h5, h6, fun l ↦ ?_, fun τ ↦ ?_⟩
    · rw [← hb_inl_inr l]
      exact h7 (Sum.inl (finSumFinEquiv (Sum.inr l)))
    · have hsplit := sum_itoIntegral_sensory_split (hW := hW) hW_cont
        (b := fun c τ' ω ↦ (stateNoiseDiffCol dsde.toPartiallyObservedSDE x u c τ' ω).ofLp
          (Fin.natAdd n_s i))
        (fun l ↦ rfl) hb_inl_inl τ
      filter_upwards [h8 τ, hsplit] with ω hω1 hω2
      have hω1' : x τ ω (Fin.natAdd n_s i) =
          dsde.extendInit ξ_tilde ω (Fin.natAdd n_s i) +
            (∫ r' in Set.Ioc 0 τ,
              (dsde.toPartiallyObservedSDE.drift (r' : ℝ) (x r' ω) (u r' ω))
                (Fin.natAdd n_s i) ∂nnvolume) +
            ∑ c : Fin (k_s + p) ⊕ Fin p,
              (hW c).itoIntegral
                (fun r' ω' ↦ (stateNoiseDiffCol dsde.toPartiallyObservedSDE x u c r' ω').ofLp
                  (Fin.natAdd n_s i)) τ ω := hω1
      simp only [delayedFeedback_apply]
      rw [hω1', hω2]
      simp only [DelayedSensorimotorSDE.extendInit_apply, extendState_apply_natAdd,
        DelayedSensorimotorSDE.toPartiallyObservedSDE_drift]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hb_inl_inr l]
  · rw [isVectorMultiItoProcess_iff]
    intro i
    have hc := hy_ito.coord i
    rw [isMultiItoProcess_iff] at hc ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
    refine ⟨h1, h2, h3, h4, h5, h6, fun l ↦ h7 (Sum.inr l), fun τ ↦ ?_⟩
    have hsplit := sum_itoIntegral_obs_split (hW := hW) hW_cont
      (b := fun c τ' ω ↦ (obsNoiseDiffCol dsde.toPartiallyObservedSDE x c τ' ω).ofLp i)
      (fun idx ↦ rfl) τ
    filter_upwards [h8 τ, hsplit] with ω hω1 hω2
    have hω1' : y τ ω i =
        (0 : EuclideanSpace ℝ (Fin p)).ofLp i +
          (∫ r' in Set.Ioc 0 τ,
            (dsde.toPartiallyObservedSDE.obsDrift (r' : ℝ) (x r' ω)) i ∂nnvolume) +
          ∑ c : Fin (k_s + p) ⊕ Fin p,
            (hW c).itoIntegral
              (fun r' ω' ↦ (obsNoiseDiffCol dsde.toPartiallyObservedSDE x c r' ω').ofLp i) τ ω :=
      hω1
    rw [hω1', hω2]
    rfl

private def delayedFeedbackCLM (n_s p : ℕ) : (Fin (n_s + p) → ℝ) →L[ℝ] (Fin p → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.natAdd n_s i)

@[simp]
private lemma delayedFeedbackCLM_apply (n_s p : ℕ) (x : Fin (n_s + p) → ℝ) :
    delayedFeedbackCLM n_s p x = delayedFeedback x := rfl

private def zeroIdObsBlock (n_s p : ℕ) : Matrix (Fin p) (Fin (n_s + p)) ℝ :=
  Matrix.reindex (Equiv.refl (Fin p)) finSumFinEquiv
    (Matrix.of fun i : Fin p ↦ Sum.elim (fun _ : Fin n_s ↦ (0 : ℝ))
      (fun l : Fin p ↦ (1 : Matrix (Fin p) (Fin p) ℝ) i l))

private lemma zeroIdObsBlock_mulVec (n_s p : ℕ) (v : Fin (n_s + p) → ℝ) :
    zeroIdObsBlock n_s p *ᵥ v = delayedFeedback v := by
  ext i
  simp only [zeroIdObsBlock, mulVec, dotProduct, Matrix.reindex_apply, Equiv.refl_symm,
    Equiv.refl_apply, Matrix.submatrix_apply, Matrix.of_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp [delayedFeedback_apply, Matrix.one_apply]

/-- **Block Fréchet Jacobian of the augmented observation drift:**
because $g(t, (s, z)) = z$, the linearized observation matrix $C(t) = \frac{\partial g}{\partial x}
(t, m^{\mathrm{ol}}(t))$ equals the $p \times (n_s + p)$ block matrix
$[0_{p \times n_s} \;\; I_p]$ everywhere. -/
theorem DelayedSensorimotorSDE.linObsMat_toPartiallyObservedSDE
    (dsde : DelayedSensorimotorSDE n_s m p k_s) (m_ol : ℝ → Fin (n_s + p) → ℝ) (t : ℝ) :
    linObsMat dsde.toPartiallyObservedSDE m_ol t =
      Matrix.reindex (Equiv.refl (Fin p)) finSumFinEquiv
        (Matrix.of fun i : Fin p ↦ Sum.elim (fun _ : Fin n_s ↦ (0 : ℝ))
          (fun l : Fin p ↦ (1 : Matrix (Fin p) (Fin p) ℝ) i l)) := by
  have hderiv : HasFDerivAt (fun x ↦ dsde.toPartiallyObservedSDE.obsDrift t x)
      (delayedFeedbackCLM n_s p) (m_ol t) :=
    (delayedFeedbackCLM n_s p).hasFDerivAt
  ext i k
  have hmul : (linObsMat dsde.toPartiallyObservedSDE m_ol t *ᵥ Pi.single k (1 : ℝ)) i =
      (zeroIdObsBlock n_s p *ᵥ Pi.single k (1 : ℝ)) i := by
    rw [linObsMat_mulVec_of_hasFDerivAt dsde.toPartiallyObservedSDE m_ol t hderiv,
      zeroIdObsBlock_mulVec, delayedFeedbackCLM_apply]
  simpa only [zeroIdObsBlock, mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hmul

@[simp]
theorem DelayedSensorimotorSDE.linObsMat_toPartiallyObservedSDE_castAdd
    (dsde : DelayedSensorimotorSDE n_s m p k_s) (m_ol : ℝ → Fin (n_s + p) → ℝ)
    (t : ℝ) (i : Fin p) (j : Fin n_s) :
    linObsMat dsde.toPartiallyObservedSDE m_ol t i (Fin.castAdd p j) = 0 := by
  rw [dsde.linObsMat_toPartiallyObservedSDE]
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd]

@[simp]
theorem DelayedSensorimotorSDE.linObsMat_toPartiallyObservedSDE_natAdd
    (dsde : DelayedSensorimotorSDE n_s m p k_s) (m_ol : ℝ → Fin (n_s + p) → ℝ)
    (t : ℝ) (i l : Fin p) :
    linObsMat dsde.toPartiallyObservedSDE m_ol t i (Fin.natAdd n_s l) =
      (1 : Matrix (Fin p) (Fin p) ℝ) i l := by
  rw [dsde.linObsMat_toPartiallyObservedSDE]
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd]

end DelayedSystem

/-! ### 3. Exponential Low-Pass Sensory Filter and Vanishing-Delay Limit -/

section ExponentialFilter

/-- Exact deterministic low-pass exponential filter solution
$$z_\Delta(t) = e^{-t/\Delta} \mathrm{sig}(0) +
  \Delta^{-1} \int_0^t e^{-(t - r)/\Delta} \mathrm{sig}(r)\,dr$$
for a continuous sensory signal $\mathrm{sig} : \mathbb{R} \to \mathbb{R}$ and sensory delay
$\Delta > 0$. -/
def expLowPassFilter (sig : ℝ → ℝ) (Δ t : ℝ) : ℝ :=
  Real.exp (-t / Δ) * sig 0 + Δ⁻¹ * ∫ r in (0 : ℝ)..t, Real.exp (-(t - r) / Δ) * sig r

theorem expLowPassFilter_def (sig : ℝ → ℝ) (Δ t : ℝ) :
    expLowPassFilter sig Δ t =
      Real.exp (-t / Δ) * sig 0 + Δ⁻¹ * ∫ r in (0 : ℝ)..t, Real.exp (-(t - r) / Δ) * sig r := by
  rfl

@[simp, grind =]
theorem expLowPassFilter_apply (sig : ℝ → ℝ) (Δ t : ℝ) :
    expLowPassFilter sig Δ t =
      Real.exp (-t / Δ) * sig 0 + Δ⁻¹ * ∫ r in (0 : ℝ)..t, Real.exp (-(t - r) / Δ) * sig r := by
  rfl

/-- At $t = 0$, the exponential low-pass filter equals the initial sensory signal
$\mathrm{sig}(0)$. -/
theorem expLowPassFilter_zero (sig : ℝ → ℝ) (Δ : ℝ) :
    expLowPassFilter sig Δ 0 = sig 0 := by
  simp only [expLowPassFilter_def, neg_zero, zero_div, Real.exp_zero, one_mul,
    intervalIntegral.integral_same, mul_zero, add_zero]

private lemma continuous_exp_sub_div (t Δ : ℝ) :
    Continuous (fun r : ℝ ↦ Real.exp (-(t - r) / Δ)) :=
  Real.continuous_exp.comp (((continuous_const.sub continuous_id).neg).div_const Δ)

private lemma expLowPassFilter_factor (sig : ℝ → ℝ) (Δ t : ℝ) :
    expLowPassFilter sig Δ t =
      Real.exp (-t / Δ) * (sig 0 + Δ⁻¹ * ∫ r in (0 : ℝ)..t, Real.exp (r / Δ) * sig r) := by
  have hint_eq : (∫ r in (0 : ℝ)..t, Real.exp (-(t - r) / Δ) * sig r) =
      Real.exp (-t / Δ) * ∫ r in (0 : ℝ)..t, Real.exp (r / Δ) * sig r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have harg : -(t - r) / Δ = -t / Δ + r / Δ := by ring
    rw [harg, Real.exp_add, mul_assoc]
  rw [expLowPassFilter_def, hint_eq]
  ring

/-- **Exact ODE solution property:** for any continuous signal $\mathrm{sig} : \mathbb{R} \to
\mathbb{R}$ and $\Delta \in \mathbb{R}$, $z_\Delta(t) = \mathrm{expLowPassFilter}\,\mathrm{sig}\,
\Delta\,t$ satisfies $z_\Delta'(t) = \Delta^{-1}(\mathrm{sig}(t) - z_\Delta(t))$ at every
$t \in \mathbb{R}$. -/
theorem hasDerivAt_expLowPassFilter {sig : ℝ → ℝ} (hsig : Continuous sig)
    (Δ t : ℝ) :
    HasDerivAt (expLowPassFilter sig Δ) (Δ⁻¹ * (sig t - expLowPassFilter sig Δ t)) t := by
  have hfun : expLowPassFilter sig Δ =
      fun τ ↦ Real.exp (-τ / Δ) *
        (sig 0 + Δ⁻¹ * ∫ r in (0 : ℝ)..τ, Real.exp (r / Δ) * sig r) :=
    funext (expLowPassFilter_factor sig Δ)
  rw [hfun]
  have hint_cont : Continuous (fun r ↦ Real.exp (r / Δ) * sig r) :=
    (Real.continuous_exp.comp (continuous_id.div_const Δ)).mul hsig
  have hderiv_int : HasDerivAt (fun τ ↦ ∫ r in (0 : ℝ)..τ, Real.exp (r / Δ) * sig r)
      (Real.exp (t / Δ) * sig t) t :=
    intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable 0 t)
      (hint_cont.stronglyMeasurableAtFilter _ _) hint_cont.continuousAt
  have hderiv_F : HasDerivAt (fun τ ↦ sig 0 + Δ⁻¹ * ∫ r in (0 : ℝ)..τ, Real.exp (r / Δ) * sig r)
      (Δ⁻¹ * (Real.exp (t / Δ) * sig t)) t :=
    (hderiv_int.const_mul Δ⁻¹).const_add (sig 0)
  have hderiv_lin : HasDerivAt (fun τ ↦ -τ / Δ) (-Δ⁻¹) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -τ) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt (fun τ : ℝ ↦ (-τ) / Δ) ((-1) / Δ) t := h1.div_const Δ
    refine h2.congr_deriv ?_
    ring
  have hderiv_exp := (Real.hasDerivAt_exp (-t / Δ)).comp t hderiv_lin
  have hprod := hderiv_exp.mul hderiv_F
  refine hprod.congr_deriv ?_
  have hexp_cancel : Real.exp (-t / Δ) * Real.exp (t / Δ) = 1 := by
    rw [← Real.exp_add]
    have h0 : -t / Δ + t / Δ = 0 := by ring
    rw [h0, Real.exp_zero]
  rw [← hfun, expLowPassFilter_factor sig Δ t]
  calc Real.exp (-t / Δ) * (-Δ⁻¹) *
        (sig 0 + Δ⁻¹ * ∫ r in (0 : ℝ)..t, Real.exp (r / Δ) * sig r) +
        Real.exp (-t / Δ) * (Δ⁻¹ * (Real.exp (t / Δ) * sig t))
      = Δ⁻¹ * ((Real.exp (-t / Δ) * Real.exp (t / Δ)) * sig t -
          Real.exp (-t / Δ) * (sig 0 + Δ⁻¹ * ∫ r in (0 : ℝ)..t, Real.exp (r / Δ) * sig r)) := by
          ring
    _ = Δ⁻¹ * (sig t -
          Real.exp (-t / Δ) * (sig 0 + Δ⁻¹ * ∫ r in (0 : ℝ)..t, Real.exp (r / Δ) * sig r)) := by
          rw [hexp_cancel, one_mul]

private lemma intervalIntegral_exp_kernel_eq (Δ a b t : ℝ) :
    Δ⁻¹ * ∫ r in a..b, Real.exp (-(t - r) / Δ) =
      Real.exp (-(t - b) / Δ) - Real.exp (-(t - a) / Δ) := by
  have hderiv : ∀ r ∈ Set.uIcc a b,
      HasDerivAt (fun u ↦ Real.exp (-(t - u) / Δ)) (Δ⁻¹ * Real.exp (-(t - r) / Δ)) r := by
    intro r _
    have hlin : HasDerivAt (fun u ↦ -(t - u) / Δ) Δ⁻¹ r := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -(t - u)) (-(0 - 1)) r :=
        ((hasDerivAt_const r t).sub (hasDerivAt_id r)).neg
      have h2 : HasDerivAt (fun u : ℝ ↦ -(t - u) / Δ) ((-(0 - 1)) / Δ) r := h1.div_const Δ
      refine h2.congr_deriv ?_
      ring
    exact ((Real.hasDerivAt_exp (-(t - r) / Δ)).comp r hlin).congr_deriv (mul_comm _ _)
  have hint_cont : Continuous (fun r ↦ Δ⁻¹ * Real.exp (-(t - r) / Δ)) :=
    continuous_const.mul (continuous_exp_sub_div t Δ)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_cont.intervalIntegrable a b)

private lemma tendsto_exp_neg_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun Δ : ℝ ↦ Real.exp (-c / Δ)) (𝓝[>] 0) (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have hinv : Tendsto Inv.inv (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hneg : Tendsto (fun Δ : ℝ ↦ (-c) * Δ⁻¹) (𝓝[>] 0) atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) hinv
  convert hneg using 1
  ext Δ
  exact div_eq_mul_inv (-c) Δ

/-- **Small-delay recovery of instantaneous sensory feedback:**
for any continuous signal $\mathrm{sig} : \mathbb{R} \to \mathbb{R}$ and any positive time $t > 0$,
$$\lim_{\Delta \to 0^+} z_\Delta(t) = \mathrm{sig}(t).$$ -/
theorem tendsto_expLowPassFilter_nhdsGT_zero {sig : ℝ → ℝ} (hsig : Continuous sig)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun Δ ↦ expLowPassFilter sig Δ t) (𝓝[>] 0) (𝓝 (sig t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp (hsig.continuousAt (x := t)) (ε / 2)
    (half_pos hε)
  set δ₁ : ℝ := min (η / 2) (t / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hη_pos) (half_pos ht)
  have hδ₁_lt_t : δ₁ < t := (min_le_right _ _).trans_lt (half_lt_self ht)
  have hδ₁_lt_η : δ₁ < η := (min_le_left _ _).trans_lt (half_lt_self hη_pos)
  have hcont_diff : ContinuousOn (fun r ↦ |sig r - sig t|) (Set.Icc 0 t) :=
    (hsig.sub continuous_const).norm.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_diff
  set M : ℝ := max (|sig 0 - sig t| + max B 0) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM0 : |sig 0 - sig t| ≤ M :=
    (le_add_of_nonneg_right (le_max_right B 0)).trans (le_max_left _ _)
  have hMB : ∀ r ∈ Set.Icc 0 t, |sig r - sig t| ≤ M := by
    intro r hr
    have h1 : |sig r - sig t| ≤ B := by
      simpa only [Real.norm_eq_abs, abs_abs] using hB r hr
    exact (h1.trans (le_max_left B 0)).trans
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_max_left _ _))
  have hev₁ : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), Real.exp (-t / Δ) < ε / (4 * M) :=
    (tendsto_exp_neg_div_nhdsGT_zero ht).eventually (gt_mem_nhds (by positivity))
  have hev₂ : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), Real.exp (-δ₁ / Δ) < ε / (4 * M) :=
    (tendsto_exp_neg_div_nhdsGT_zero hδ₁_pos).eventually (gt_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, hev₁, hev₂] with Δ (hΔ_pos : 0 < Δ) hΔ₁ hΔ₂
  rw [Real.dist_eq]
  have hker_full := intervalIntegral_exp_kernel_eq Δ 0 t t
  have hker_zero : -(t - t) / Δ = 0 := by simp
  have hker_t : -(t - 0) / Δ = -t / Δ := by simp
  rw [hker_zero, hker_t, Real.exp_zero] at hker_full
  have hdecomp : expLowPassFilter sig Δ t - sig t =
      Real.exp (-t / Δ) * (sig 0 - sig t) +
        Δ⁻¹ * ∫ r in (0 : ℝ)..t, Real.exp (-(t - r) / Δ) * (sig r - sig t) := by
    have hint_diff : (∫ r in (0 : ℝ)..t, Real.exp (-(t - r) / Δ) * (sig r - sig t)) =
        (∫ r in (0 : ℝ)..t, Real.exp (-(t - r) / Δ) * sig r) -
          (∫ r in (0 : ℝ)..t, Real.exp (-(t - r) / Δ)) * sig t := by
      have hc₁ : Continuous (fun r ↦ Real.exp (-(t - r) / Δ) * sig r) :=
        (continuous_exp_sub_div t Δ).mul hsig
      have hc₂ : Continuous (fun r ↦ Real.exp (-(t - r) / Δ) * sig t) :=
        (continuous_exp_sub_div t Δ).mul continuous_const
      have hsub : (fun r ↦ Real.exp (-(t - r) / Δ) * (sig r - sig t)) =
          fun r ↦ Real.exp (-(t - r) / Δ) * sig r - Real.exp (-(t - r) / Δ) * sig t := by
        ext r; ring
      rw [hsub, intervalIntegral.integral_sub (hc₁.intervalIntegrable 0 t)
        (hc₂.intervalIntegrable 0 t), intervalIntegral.integral_mul_const]
    rw [expLowPassFilter_def, hint_diff, mul_sub]
    have hker_mul : Δ⁻¹ * ((∫ r in (0 : ℝ)..t, Real.exp (-(t - r) / Δ)) * sig t) =
        (1 - Real.exp (-t / Δ)) * sig t := by
      rw [← mul_assoc, hker_full]
    linarith
  have hsplit_int :
      (∫ r in (0 : ℝ)..t, Real.exp (-(t - r) / Δ) * (sig r - sig t)) =
        (∫ r in (0 : ℝ)..(t - δ₁), Real.exp (-(t - r) / Δ) * (sig r - sig t)) +
          (∫ r in (t - δ₁)..t, Real.exp (-(t - r) / Δ) * (sig r - sig t)) := by
    have hc : Continuous (fun r ↦ Real.exp (-(t - r) / Δ) * (sig r - sig t)) :=
      (continuous_exp_sub_div t Δ).mul (hsig.sub continuous_const)
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (t - δ₁)) (hc.intervalIntegrable (t - δ₁) t)).symm
  have hle_left :
      |∫ r in (0 : ℝ)..(t - δ₁), Real.exp (-(t - r) / Δ) * (sig r - sig t)| ≤
        M * ∫ r in (0 : ℝ)..(t - δ₁), Real.exp (-(t - r) / Δ) := by
    have h0_le : 0 ≤ t - δ₁ := sub_nonneg.mpr hδ₁_lt_t.le
    have hc₁ : Continuous (fun r ↦ Real.exp (-(t - r) / Δ) * (sig r - sig t)) :=
      (continuous_exp_sub_div t Δ).mul (hsig.sub continuous_const)
    have hc₂ : Continuous (fun r ↦ M * Real.exp (-(t - r) / Δ)) :=
      continuous_const.mul (continuous_exp_sub_div t Δ)
    rw [← Real.norm_eq_abs]
    calc ‖∫ r in (0 : ℝ)..(t - δ₁), Real.exp (-(t - r) / Δ) * (sig r - sig t)‖
        ≤ ∫ r in (0 : ℝ)..(t - δ₁), ‖Real.exp (-(t - r) / Δ) * (sig r - sig t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm h0_le
      _ ≤ ∫ r in (0 : ℝ)..(t - δ₁), M * Real.exp (-(t - r) / Δ) := by
          refine intervalIntegral.integral_mono_on h0_le
            (hc₁.norm.intervalIntegrable 0 (t - δ₁)) (hc₂.intervalIntegrable 0 (t - δ₁)) ?_
          intro r hr
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          exact mul_le_mul_of_nonneg_right
            (hMB r ⟨hr.1, hr.2.trans (sub_le_self t hδ₁_pos.le)⟩) (Real.exp_pos _).le
      _ = M * ∫ r in (0 : ℝ)..(t - δ₁), Real.exp (-(t - r) / Δ) :=
          intervalIntegral.integral_const_mul M _
  have hle_right :
      |∫ r in (t - δ₁)..t, Real.exp (-(t - r) / Δ) * (sig r - sig t)| ≤
        (ε / 2) * ∫ r in (t - δ₁)..t, Real.exp (-(t - r) / Δ) := by
    have hle_t : t - δ₁ ≤ t := sub_le_self t hδ₁_pos.le
    have hc₁ : Continuous (fun r ↦ Real.exp (-(t - r) / Δ) * (sig r - sig t)) :=
      (continuous_exp_sub_div t Δ).mul (hsig.sub continuous_const)
    have hc₂ : Continuous (fun r ↦ (ε / 2) * Real.exp (-(t - r) / Δ)) :=
      continuous_const.mul (continuous_exp_sub_div t Δ)
    rw [← Real.norm_eq_abs]
    calc ‖∫ r in (t - δ₁)..t, Real.exp (-(t - r) / Δ) * (sig r - sig t)‖
        ≤ ∫ r in (t - δ₁)..t, ‖Real.exp (-(t - r) / Δ) * (sig r - sig t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle_t
      _ ≤ ∫ r in (t - δ₁)..t, (ε / 2) * Real.exp (-(t - r) / Δ) := by
          refine intervalIntegral.integral_mono_on hle_t
            (hc₁.norm.intervalIntegrable (t - δ₁) t) (hc₂.intervalIntegrable (t - δ₁) t) ?_
          intro r hr
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          have hdist : dist r t < η := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.2)]
            linarith [hr.1]
          exact mul_le_mul_of_nonneg_right (le_of_lt (hη hdist)) (Real.exp_pos _).le
      _ = (ε / 2) * ∫ r in (t - δ₁)..t, Real.exp (-(t - r) / Δ) :=
          intervalIntegral.integral_const_mul (ε / 2) _
  have hker_left := intervalIntegral_exp_kernel_eq Δ 0 (t - δ₁) t
  have harg_l1 : -(t - (t - δ₁)) / Δ = -δ₁ / Δ := by ring
  have harg_l2 : -(t - 0) / Δ = -t / Δ := by simp
  rw [harg_l1, harg_l2] at hker_left
  have hker_right := intervalIntegral_exp_kernel_eq Δ (t - δ₁) t t
  have harg_r1 : -(t - t) / Δ = 0 := by simp
  have harg_r2 : -(t - (t - δ₁)) / Δ = -δ₁ / Δ := by ring
  rw [harg_r1, harg_r2, Real.exp_zero] at hker_right
  have hbound₁ : |Real.exp (-t / Δ) * (sig 0 - sig t)| < ε / 4 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-t / Δ) * |sig 0 - sig t|
        ≤ Real.exp (-t / Δ) * M := mul_le_mul_of_nonneg_left hM0 (Real.exp_pos _).le
      _ < (ε / (4 * M)) * M := mul_lt_mul_of_pos_right hΔ₁ hM_pos
      _ = ε / 4 := by field_simp [hM_pos.ne']
  have hbound₂ : Δ⁻¹ * (M * ∫ r in (0 : ℝ)..(t - δ₁), Real.exp (-(t - r) / Δ)) < ε / 4 := by
    have hmul_eq : Δ⁻¹ * (M * ∫ r in (0 : ℝ)..(t - δ₁), Real.exp (-(t - r) / Δ)) =
        M * (Δ⁻¹ * ∫ r in (0 : ℝ)..(t - δ₁), Real.exp (-(t - r) / Δ)) := by ring
    rw [hmul_eq, hker_left]
    have hsub_le : Real.exp (-δ₁ / Δ) - Real.exp (-t / Δ) ≤ Real.exp (-δ₁ / Δ) :=
      sub_le_self _ (Real.exp_pos _).le
    calc M * (Real.exp (-δ₁ / Δ) - Real.exp (-t / Δ))
        ≤ M * Real.exp (-δ₁ / Δ) := mul_le_mul_of_nonneg_left hsub_le hM_pos.le
      _ < M * (ε / (4 * M)) := mul_lt_mul_of_pos_left hΔ₂ hM_pos
      _ = ε / 4 := by field_simp [hM_pos.ne']
  have hbound₃ : Δ⁻¹ * ((ε / 2) * ∫ r in (t - δ₁)..t, Real.exp (-(t - r) / Δ)) ≤ ε / 2 := by
    have hmul_eq : Δ⁻¹ * ((ε / 2) * ∫ r in (t - δ₁)..t, Real.exp (-(t - r) / Δ)) =
        (ε / 2) * (Δ⁻¹ * ∫ r in (t - δ₁)..t, Real.exp (-(t - r) / Δ)) := by ring
    rw [hmul_eq, hker_right]
    have hsub_le : 1 - Real.exp (-δ₁ / Δ) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
    calc (ε / 2) * (1 - Real.exp (-δ₁ / Δ))
        ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hsub_le (half_pos hε).le
      _ = ε / 2 := mul_one _
  have hsum_le : |∫ r in (0 : ℝ)..t, Real.exp (-(t - r) / Δ) * (sig r - sig t)| ≤
      (M * ∫ r in (0 : ℝ)..(t - δ₁), Real.exp (-(t - r) / Δ)) +
        (ε / 2) * ∫ r in (t - δ₁)..t, Real.exp (-(t - r) / Δ) := by
    rw [hsplit_int]
    exact (abs_add_le _ _).trans (add_le_add hle_left hle_right)
  have hprod_le := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hΔ_pos.le)
  have hdist :
      Δ⁻¹ * ((M * ∫ r in (0 : ℝ)..(t - δ₁), Real.exp (-(t - r) / Δ)) +
        (ε / 2) * ∫ r in (t - δ₁)..t, Real.exp (-(t - r) / Δ)) =
      Δ⁻¹ * (M * ∫ r in (0 : ℝ)..(t - δ₁), Real.exp (-(t - r) / Δ)) +
        Δ⁻¹ * ((ε / 2) * ∫ r in (t - δ₁)..t, Real.exp (-(t - r) / Δ)) := by
    rw [mul_add]
  calc |expLowPassFilter sig Δ t - sig t|
      = |Real.exp (-t / Δ) * (sig 0 - sig t) +
          Δ⁻¹ * ∫ r in (0 : ℝ)..t, Real.exp (-(t - r) / Δ) * (sig r - sig t)| := by rw [hdecomp]
    _ ≤ |Real.exp (-t / Δ) * (sig 0 - sig t)| +
          |Δ⁻¹ * ∫ r in (0 : ℝ)..t, Real.exp (-(t - r) / Δ) * (sig r - sig t)| :=
        abs_add_le _ _
    _ = |Real.exp (-t / Δ) * (sig 0 - sig t)| +
          Δ⁻¹ * |∫ r in (0 : ℝ)..t, Real.exp (-(t - r) / Δ) * (sig r - sig t)| := by
        rw [abs_mul Δ⁻¹, abs_of_pos (inv_pos.mpr hΔ_pos)]
    _ < ε / 4 + (ε / 4 + ε / 2) := by linarith
    _ = ε := by ring

end ExponentialFilter

end Papers.arxiv_2603_04994
