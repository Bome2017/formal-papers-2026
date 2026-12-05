module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakhar Godara, Pang Shiang Tay, Marcelo G.
   Mattar, "Beyond DSA: Conjugacy-based Comparison of Dynamical Systems", arXiv:2607.04493 (v1),
   https://arxiv.org/abs/2607.04493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Dynamics.Semigroup.Koopman
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2607_04493.CSAAndDSA
public import Papers.arxiv_2607_04493.ConjugacyKoopman
public import Papers.arxiv_2607_04493.EmpiricalProjection
public import TauCeti.Probability.Distributions.Uniform.Finite

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Controlled Conjugacies, Pairwise Diagnostics, Delay-Embedding Krylov SVD, and Convergence

This module formalizes Section 5 and Appendices D, F, G, I.2, and J of Godara, Tay, and Mattar,
*"Beyond DSA: Conjugacy-based Comparison of Dynamical Systems"* (`arXiv:2607.04493v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Section 5 (`\label{sec:results_edmd}`, `\label{sec:CSA_krylov}`)**:
  `Papers.«arxiv-2607.04493».logisticMap`, `Papers.«arxiv-2607.04493».logisticMapIcc`,
  `Papers.«arxiv-2607.04493».sineConjugacy`, `Papers.«arxiv-2607.04493».sineHomeomorph`,
  `Papers.«arxiv-2607.04493».sineTwinLogistic`, `Papers.«arxiv-2607.04493».linearContraction`,
  `Papers.«arxiv-2607.04493».oscConjugacy`, `Papers.«arxiv-2607.04493».oscHomeomorph`,
  `Papers.«arxiv-2607.04493».oscTwinContraction`, and topological conjugacies
  `isTopConjugate_logisticMapIcc_sineTwinLogistic` and
  `isTopConjugate_linearContractionIcc_oscTwinContraction`.
* **Appendices D & F (`\label{app:distance_matrices}`, `\label{app:intra_pairwise_distances}`)**:
  `Papers.«arxiv-2607.04493».pairwiseDistMatrix`,
  `Papers.«arxiv-2607.04493».symmetrizedBaseline`, `Papers.«arxiv-2607.04493».upperTriFinset`,
  `Papers.«arxiv-2607.04493».affineAlignSSE`, `Papers.«arxiv-2607.04493».affineNRMSE`, and exact
  invariance (`affineNRMSE_affine_eq_zero`, `pearsonCorr_affine_eq_one`,
  `upperTri_affine_invariance`).
* **Appendices G, I.2 & J (`\label{app:krylov}`, `\label{app:pseudocode}`,
  `\label{sec:convergence}`)**:
  `Papers.«arxiv-2607.04493».delayHankelMatrix`, `Papers.«arxiv-2607.04493».krylovSubspace`,
  `Papers.«arxiv-2607.04493».truncatedRightSingularBasis`,
  `Papers.«arxiv-2607.04493».projectedKrylovObs`, `Papers.«arxiv-2607.04493».svdCapturedEnergy`,
  `Papers.«arxiv-2607.04493».delayCurrentMatrix`, `Papers.«arxiv-2607.04493».delayNextMatrix`,
  `Papers.«arxiv-2607.04493».hankelKoopmanMatrix`, `Papers.«arxiv-2607.04493».krylovFeatureObs`,
  `Papers.«arxiv-2607.04493».csaKrylovTransferMatrix`,
  `Papers.«arxiv-2607.04493».statePredictionResidual`, and rank-2 exactness of linear contractions
  (`krylovSubspace_linearContraction_eq`, `statePredictionResidual_linearContraction_eq_zero`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Matrix Topology

namespace Papers.arxiv_2607_04493

/-! ### 1. Section 5: Controlled Dynamical Systems and Smooth Conjugacies -/

section ControlledDynamics

/-- Logistic map $f_k(x) = k x (1 - x)$ (`\label{sec:results_edmd}`). -/
def logisticMap (k x : ℝ) : ℝ :=
  k * x * (1 - x)

theorem logisticMap_def (k x : ℝ) : logisticMap k x = k * x * (1 - x) := by
  rfl

@[simp, grind =]
theorem logisticMap_apply (k x : ℝ) : logisticMap k x = k * x * (1 - x) := by
  rfl

/-- For $k \in [0, 4]$, the logistic map maps $[0, 1]$ into $[0, 1]$. -/
theorem logisticMap_mapsTo_Icc {k : ℝ} (hk : k ∈ Set.Icc 0 4) :
    Set.MapsTo (logisticMap k) (Set.Icc 0 1) (Set.Icc 0 1) := by
  rintro x ⟨hx0, hx1⟩
  rw [Set.mem_Icc, logisticMap_apply]
  have hprod_nonneg : 0 ≤ x * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr hx1)
  have hprod_le : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  exact ⟨by nlinarith [hk.1], by nlinarith [hk.2]⟩

/-- Contracting linear map $f_r(y) = \frac{1}{2} + r (y - \frac{1}{2})$
(`\label{sec:CSA_krylov}`). -/
noncomputable def linearContraction (r y : ℝ) : ℝ :=
  1 / 2 + r * (y - 1 / 2)

theorem linearContraction_def (r y : ℝ) :
    linearContraction r y = 1 / 2 + r * (y - 1 / 2) := by
  rfl

@[simp, grind =]
theorem linearContraction_apply (r y : ℝ) :
    linearContraction r y = 1 / 2 + r * (y - 1 / 2) := by
  rfl

/-- For $r \in [0, 1]$, `linearContraction r` maps $[0, 1]$ into $[0, 1]$. -/
theorem linearContraction_mapsTo_Icc {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    Set.MapsTo (linearContraction r) (Set.Icc 0 1) (Set.Icc 0 1) := by
  rintro y ⟨hy0, hy1⟩
  rw [Set.mem_Icc, linearContraction_apply]
  exact ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩

/-- For $r \ne 1$, $y = \frac{1}{2}$ is the unique fixed point of `linearContraction r`. -/
theorem linearContraction_fixedPoint_iff {r : ℝ} (hr : r ≠ 1) (y : ℝ) :
    linearContraction r y = y ↔ y = 1 / 2 := by
  rw [linearContraction_apply]
  constructor
  · intro h
    have hmul : (r - 1) * (y - 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact False.elim (hr (sub_eq_zero.mp h1))
    · linarith
  · rintro rfl
    ring

/-- Closed-form $t$-step iterate of `linearContraction r`:
$f_r^{[t]}(y) = \frac{1}{2} + r^t (y - \frac{1}{2})$. -/
theorem linearContraction_iterate (r : ℝ) (t : ℕ) (y : ℝ) :
    (linearContraction r)^[t] y = 1 / 2 + r ^ t * (y - 1 / 2) := by
  induction t generalizing y with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, linearContraction_apply]
    ring

/-- Sine-perturbed smooth conjugacy family $h_\theta(x) = x + \theta \sin(\pi x)$
(`\label{sec:results_edmd_transform}`). -/
noncomputable def sineConjugacy (θ x : ℝ) : ℝ :=
  x + θ * Real.sin (Real.pi * x)

theorem sineConjugacy_def (θ x : ℝ) :
    sineConjugacy θ x = x + θ * Real.sin (Real.pi * x) := by
  rfl

@[simp, grind =]
theorem sineConjugacy_apply (θ x : ℝ) :
    sineConjugacy θ x = x + θ * Real.sin (Real.pi * x) := by
  rfl

theorem sineConjugacy_zero_right (θ : ℝ) : sineConjugacy θ 0 = 0 := by
  simp [sineConjugacy_apply]

theorem sineConjugacy_one_right (θ : ℝ) : sineConjugacy θ 1 = 1 := by
  simp [sineConjugacy_apply]

theorem contDiff_sineConjugacy (θ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (sineConjugacy θ) :=
  contDiff_id.add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

theorem continuous_sineConjugacy (θ : ℝ) : Continuous (sineConjugacy θ) :=
  (contDiff_sineConjugacy θ).continuous

theorem hasDerivAt_sineConjugacy (θ x : ℝ) :
    HasDerivAt (sineConjugacy θ) (1 + θ * Real.pi * Real.cos (Real.pi * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) (Real.pi * 1) x :=
    (hasDerivAt_id x).const_mul Real.pi
  rw [mul_one] at h1
  have h2 := ((Real.hasDerivAt_sin (Real.pi * x)).comp x h1).const_mul θ
  have h3 := (hasDerivAt_id x).add h2
  convert h3 using 1
  · ext y
    simp [sineConjugacy_apply]
  · ring

theorem deriv_sineConjugacy (θ x : ℝ) :
    deriv (sineConjugacy θ) x = 1 + θ * Real.pi * Real.cos (Real.pi * x) :=
  (hasDerivAt_sineConjugacy θ x).deriv

theorem deriv_sineConjugacy_ge (θ x : ℝ) :
    1 - |θ| * Real.pi ≤ deriv (sineConjugacy θ) x := by
  rw [deriv_sineConjugacy]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbd : |θ * Real.pi * Real.cos (Real.pi * x)| ≤ |θ| * Real.pi := by
    rw [abs_mul, abs_mul, abs_of_pos hpi]
    calc
      |θ| * Real.pi * |Real.cos (Real.pi * x)| ≤ |θ| * Real.pi * 1 := by
        gcongr; exact Real.abs_cos_le_one _
      _ = |θ| * Real.pi := mul_one _
  linarith [neg_abs_le (θ * Real.pi * Real.cos (Real.pi * x))]

theorem deriv_sineConjugacy_pos {θ : ℝ} (hθ : |θ| < 1 / Real.pi) (x : ℝ) :
    0 < deriv (sineConjugacy θ) x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul : |θ| * Real.pi < 1 := by
    calc
      |θ| * Real.pi < (1 / Real.pi) * Real.pi := by gcongr
      _ = 1 := one_div_mul_cancel hpi.ne'
  linarith [deriv_sineConjugacy_ge θ x]

theorem strictMono_sineConjugacy {θ : ℝ} (hθ : |θ| < 1 / Real.pi) :
    StrictMono (sineConjugacy θ) :=
  strictMono_of_deriv_pos (deriv_sineConjugacy_pos hθ)

theorem bijOn_sineConjugacy {θ : ℝ} (hθ : |θ| < 1 / Real.pi) :
    Set.BijOn (sineConjugacy θ) (Set.Icc 0 1) (Set.Icc 0 1) := by
  have hmono := (strictMono_sineConjugacy hθ).monotone
  have h0 : sineConjugacy θ 0 = 0 := sineConjugacy_zero_right θ
  have h1 : sineConjugacy θ 1 = 1 := sineConjugacy_one_right θ
  refine ⟨fun x hx ↦ ⟨h0 ▸ hmono hx.1, h1 ▸ hmono hx.2⟩,
    (strictMono_sineConjugacy hθ).injective.injOn, fun y hy ↦ ?_⟩
  have hivt := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (continuous_sineConjugacy θ).continuousOn
  rw [h0, h1] at hivt
  exact hivt hy

/-- Homeomorphism of $[0, 1]$ induced by `sineConjugacy θ` for $|\theta| < 1 / \pi$
(`\label{sec:results_edmd_transform}`). -/
noncomputable def sineHomeomorph (θ : ℝ) (hθ : |θ| < 1 / Real.pi) :
    Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 := by
  let e : Set.Icc (0 : ℝ) 1 ≃ Set.Icc (0 : ℝ) 1 := (bijOn_sineConjugacy hθ).equiv
  have he : Continuous e :=
    ((continuous_sineConjugacy θ).comp continuous_subtype_val).subtype_mk _
  exact e.toHomeomorphOfContinuousClosed he he.isClosedMap

@[simp]
theorem sineHomeomorph_apply_coe (θ : ℝ) (hθ : |θ| < 1 / Real.pi)
    (x : Set.Icc (0 : ℝ) 1) :
    ((sineHomeomorph θ hθ x : Set.Icc (0 : ℝ) 1) : ℝ) = sineConjugacy θ x.1 := by
  rfl

/-- Restriction of `logisticMap k` ($k \in [0, 4]$) to a self-map of $[0, 1]$. -/
def logisticMapIcc (k : ℝ) (hk : k ∈ Set.Icc 0 4) :
    Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
  (logisticMap_mapsTo_Icc hk).restrict _ _ _

@[simp]
theorem logisticMapIcc_apply_coe (k : ℝ) (hk : k ∈ Set.Icc 0 4)
    (x : Set.Icc (0 : ℝ) 1) :
    ((logisticMapIcc k hk x : Set.Icc (0 : ℝ) 1) : ℝ) = logisticMap k x.1 := by
  rfl

/-- Conjugate twin $\tilde f_{k,\theta} = h_\theta \circ f_k \circ h_\theta^{-1}$ on $[0, 1]$
for $k \in [0, 4]$ and $|\theta| < 1/\pi$ (`\label{sec:results_edmd_transform}`, line 333). -/
noncomputable def sineTwinLogistic {k θ : ℝ}
    (hk : k ∈ Set.Icc 0 4) (hθ : |θ| < 1 / Real.pi) :
    Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
  fun y ↦ sineHomeomorph θ hθ (logisticMapIcc k hk ((sineHomeomorph θ hθ).symm y))

theorem sineTwinLogistic_def {k θ : ℝ}
    (hk : k ∈ Set.Icc 0 4) (hθ : |θ| < 1 / Real.pi) :
    sineTwinLogistic hk hθ =
      fun y ↦ sineHomeomorph θ hθ (logisticMapIcc k hk ((sineHomeomorph θ hθ).symm y)) := by
  rfl

theorem semiconj_sineHomeomorph_logisticMapIcc {k θ : ℝ}
    (hk : k ∈ Set.Icc 0 4) (hθ : |θ| < 1 / Real.pi) :
    Function.Semiconj (sineHomeomorph θ hθ)
      (logisticMapIcc k hk) (sineTwinLogistic hk hθ) :=
  fun x ↦ by simp [sineTwinLogistic]

/-- `logisticMapIcc k hk` and its smooth twin `sineTwinLogistic hk hθ` are topologically
conjugate (`IsTopConjugate`) on $[0, 1]$. -/
theorem isTopConjugate_logisticMapIcc_sineTwinLogistic {k θ : ℝ}
    (hk : k ∈ Set.Icc 0 4) (hθ : |θ| < 1 / Real.pi) :
    IsTopConjugate (logisticMapIcc k hk) (sineTwinLogistic hk hθ) :=
  (isTopConjugate_iff _ _).mpr
    ⟨sineHomeomorph θ hθ, semiconj_sineHomeomorph_logisticMapIcc hk hθ⟩

/-- Two-parameter $C^\infty$ oscillatory bijection family
$h_{a,n}(x) = x - \frac{a}{2\pi n}\sin(2\pi n (x - \frac{1}{2}))$ (`\label{sec:CSA_krylov}`). -/
noncomputable def oscConjugacy (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  x - (a / (2 * Real.pi * (n : ℝ))) * Real.sin (2 * Real.pi * (n : ℝ) * (x - 1 / 2))

theorem oscConjugacy_def (a : ℝ) (n : ℕ) (x : ℝ) :
    oscConjugacy a n x =
      x - (a / (2 * Real.pi * (n : ℝ))) * Real.sin (2 * Real.pi * (n : ℝ) * (x - 1 / 2)) := by
  rfl

@[simp, grind =]
theorem oscConjugacy_apply (a : ℝ) (n : ℕ) (x : ℝ) :
    oscConjugacy a n x =
      x - (a / (2 * Real.pi * (n : ℝ))) * Real.sin (2 * Real.pi * (n : ℝ) * (x - 1 / 2)) := by
  rfl

/-- `oscConjugacy a n` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_oscConjugacy (a : ℝ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (oscConjugacy a n) :=
  contDiff_id.sub
    (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

theorem continuous_oscConjugacy (a : ℝ) (n : ℕ) : Continuous (oscConjugacy a n) :=
  (contDiff_oscConjugacy a n).continuous

theorem oscConjugacy_zero (a : ℝ) (n : ℕ) : oscConjugacy a n 0 = 0 := by
  rw [oscConjugacy_apply]
  have harg : 2 * Real.pi * (n : ℝ) * ((0 : ℝ) - 1 / 2) = -((n : ℝ) * Real.pi) := by
    ring
  rw [harg, Real.sin_neg, Real.sin_nat_mul_pi]
  ring

theorem oscConjugacy_half (a : ℝ) (n : ℕ) : oscConjugacy a n (1 / 2) = 1 / 2 := by
  simp [oscConjugacy_apply]

theorem oscConjugacy_one (a : ℝ) (n : ℕ) : oscConjugacy a n 1 = 1 := by
  rw [oscConjugacy_apply]
  have harg : 2 * Real.pi * (n : ℝ) * ((1 : ℝ) - 1 / 2) = ((n : ℤ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [harg, Real.sin_int_mul_pi]
  ring

theorem hasDerivAt_oscConjugacy {n : ℕ} (hn : 1 ≤ n) (a x : ℝ) :
    HasDerivAt (oscConjugacy a n)
      (1 - a * Real.cos (2 * Real.pi * (n : ℝ) * (x - 1 / 2))) x := by
  set c : ℝ := 2 * Real.pi * (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mp hn |> Nat.pos_of_ne_zero)
  have hc_ne : c ≠ 0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    exact (show 0 < 2 * Real.pi * (n : ℝ) by positivity).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t - 1 / 2)) (c * 1) x :=
    ((hasDerivAt_id x).sub_const (1 / 2)).const_mul c
  rw [mul_one] at hlin
  have hsin := ((Real.hasDerivAt_sin (c * (x - 1 / 2))).comp x hlin).const_mul (a / c)
  have hsub := (hasDerivAt_id x).sub hsin
  convert hsub using 1
  · ext y
    simp only [oscConjugacy_apply, Pi.sub_apply, id_eq, Function.comp_apply, c]
  · field_simp [hc_ne]

theorem deriv_oscConjugacy {n : ℕ} (hn : 1 ≤ n) (a x : ℝ) :
    deriv (oscConjugacy a n) x = 1 - a * Real.cos (2 * Real.pi * (n : ℝ) * (x - 1 / 2)) :=
  (hasDerivAt_oscConjugacy hn a x).deriv

theorem deriv_oscConjugacy_ge_abs {n : ℕ} (hn : 1 ≤ n) (a x : ℝ) :
    1 - |a| ≤ deriv (oscConjugacy a n) x := by
  rw [deriv_oscConjugacy hn]
  have hbd : |a * Real.cos (2 * Real.pi * (n : ℝ) * (x - 1 / 2))| ≤ |a| := by
    rw [abs_mul]
    calc
      |a| * |Real.cos (2 * Real.pi * (n : ℝ) * (x - 1 / 2))| ≤ |a| * 1 := by
        gcongr; exact Real.abs_cos_le_one _
      _ = |a| := mul_one _
  linarith [le_abs_self (a * Real.cos (2 * Real.pi * (n : ℝ) * (x - 1 / 2)))]

/-- Derivative bound $h'_{a,n}(x) = 1 - a \cos(2\pi n(x - 1/2)) \ge 1 - a > 0$ for $n \ge 1$ and
$a \in [0, 1)$ (`\label{sec:CSA_krylov}`, line 385). -/
theorem deriv_oscConjugacy_ge {a : ℝ} {n : ℕ} (hn : 1 ≤ n) (ha : a ∈ Set.Ico 0 1) (x : ℝ) :
    1 - a ≤ deriv (oscConjugacy a n) x ∧ 0 < 1 - a := by
  refine ⟨?_, sub_pos.mpr ha.2⟩
  simpa only [abs_of_nonneg ha.1] using deriv_oscConjugacy_ge_abs hn a x

theorem deriv_oscConjugacy_pos {a : ℝ} {n : ℕ} (hn : 1 ≤ n) (ha : |a| < 1) (x : ℝ) :
    0 < deriv (oscConjugacy a n) x := by
  linarith [deriv_oscConjugacy_ge_abs hn a x]

theorem strictMono_oscConjugacy {a : ℝ} {n : ℕ} (hn : 1 ≤ n) (ha : |a| < 1) :
    StrictMono (oscConjugacy a n) :=
  strictMono_of_deriv_pos (deriv_oscConjugacy_pos hn ha)

theorem bijOn_oscConjugacy {a : ℝ} {n : ℕ} (hn : 1 ≤ n) (ha : |a| < 1) :
    Set.BijOn (oscConjugacy a n) (Set.Icc 0 1) (Set.Icc 0 1) := by
  have hmono := (strictMono_oscConjugacy hn ha).monotone
  have h0 : oscConjugacy a n 0 = 0 := oscConjugacy_zero a n
  have h1 : oscConjugacy a n 1 = 1 := oscConjugacy_one a n
  refine ⟨fun x hx ↦ ⟨h0 ▸ hmono hx.1, h1 ▸ hmono hx.2⟩,
    (strictMono_oscConjugacy hn ha).injective.injOn, fun y hy ↦ ?_⟩
  have hivt := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (continuous_oscConjugacy a n).continuousOn
  rw [h0, h1] at hivt
  exact hivt hy

theorem bijOn_oscConjugacy_of_mem_Ico {a : ℝ} {n : ℕ} (hn : 1 ≤ n) (ha : a ∈ Set.Ico 0 1) :
    Set.BijOn (oscConjugacy a n) (Set.Icc 0 1) (Set.Icc 0 1) :=
  bijOn_oscConjugacy hn (by rw [abs_of_nonneg ha.1]; exact ha.2)

/-- Homeomorphism of $[0, 1]$ induced by `oscConjugacy a n` for $n \ge 1$ and $|a| < 1$. -/
noncomputable def oscHomeomorph {a : ℝ} {n : ℕ} (hn : 1 ≤ n) (ha : |a| < 1) :
    Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 := by
  let e : Set.Icc (0 : ℝ) 1 ≃ Set.Icc (0 : ℝ) 1 := (bijOn_oscConjugacy hn ha).equiv
  have he : Continuous e :=
    ((continuous_oscConjugacy a n).comp continuous_subtype_val).subtype_mk _
  exact e.toHomeomorphOfContinuousClosed he he.isClosedMap

@[simp]
theorem oscHomeomorph_apply_coe {a : ℝ} {n : ℕ} (hn : 1 ≤ n) (ha : |a| < 1)
    (x : Set.Icc (0 : ℝ) 1) :
    ((oscHomeomorph hn ha x : Set.Icc (0 : ℝ) 1) : ℝ) = oscConjugacy a n x.1 := by
  rfl

/-- Restriction of `linearContraction r` ($r \in [0, 1]$) to a self-map of $[0, 1]$. -/
noncomputable def linearContractionIcc (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
  (linearContraction_mapsTo_Icc hr).restrict _ _ _

@[simp]
theorem linearContractionIcc_apply_coe (r : ℝ) (hr : r ∈ Set.Icc 0 1)
    (y : Set.Icc (0 : ℝ) 1) :
    ((linearContractionIcc r hr y : Set.Icc (0 : ℝ) 1) : ℝ) = linearContraction r y.1 := by
  rfl

/-- Conjugate twin $g^{(r)}_{a,n} = h_{a,n}^{-1} \circ f_r \circ h_{a,n}$ of
`linearContractionIcc r hr` on $[0, 1]$ (`\label{sec:CSA_krylov}`, line 385). -/
noncomputable def oscTwinContraction {r a : ℝ} {n : ℕ}
    (hr : r ∈ Set.Icc 0 1) (hn : 1 ≤ n) (ha : |a| < 1) :
    Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
  fun x ↦ (oscHomeomorph hn ha).symm (linearContractionIcc r hr (oscHomeomorph hn ha x))

theorem oscTwinContraction_def {r a : ℝ} {n : ℕ}
    (hr : r ∈ Set.Icc 0 1) (hn : 1 ≤ n) (ha : |a| < 1) :
    oscTwinContraction hr hn ha =
      fun x ↦ (oscHomeomorph hn ha).symm (linearContractionIcc r hr (oscHomeomorph hn ha x)) := by
  rfl

theorem semiconj_oscHomeomorph_oscTwinContraction {r a : ℝ} {n : ℕ}
    (hr : r ∈ Set.Icc 0 1) (hn : 1 ≤ n) (ha : |a| < 1) :
    Function.Semiconj (oscHomeomorph hn ha)
      (oscTwinContraction hr hn ha) (linearContractionIcc r hr) :=
  fun _ ↦ (oscHomeomorph hn ha).apply_symm_apply _

/-- `linearContractionIcc r hr` and its oscillatory twin `oscTwinContraction hr hn ha` are
topologically conjugate (`IsTopConjugate`) on $[0, 1]$. -/
theorem isTopConjugate_linearContractionIcc_oscTwinContraction {r a : ℝ} {n : ℕ}
    (hr : r ∈ Set.Icc 0 1) (hn : 1 ≤ n) (ha : |a| < 1) :
    IsTopConjugate (linearContractionIcc r hr) (oscTwinContraction hr hn ha) :=
  IsTopConjugate.symm ((isTopConjugate_iff _ _).mpr
    ⟨oscHomeomorph hn ha, semiconj_oscHomeomorph_oscTwinContraction hr hn ha⟩)

end ControlledDynamics

/-! ### 2. Appendices D & F: Pairwise Distance Matrices, Affine nRMSE, and Pearson Correlation -/

section PairwiseDiagnostics

/-- Pairwise distance matrix $D^M[\mathrm{cfg}_1, \mathrm{cfg}_2]_{ij} = d(\mathrm{cfg}_1(i),
\mathrm{cfg}_2(j))$ across $N$ parameter configurations (`\label{app:distance_matrices}`,
`\label{app:intra_pairwise_distances}`). -/
def pairwiseDistMatrix {N : ℕ} {K : Type*} (d : K → K → ℝ) (cfg₁ cfg₂ : Fin N → K) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ d (cfg₁ i) (cfg₂ j)

theorem pairwiseDistMatrix_def {N : ℕ} {K : Type*} (d : K → K → ℝ) (cfg₁ cfg₂ : Fin N → K) :
    pairwiseDistMatrix d cfg₁ cfg₂ = Matrix.of fun i j ↦ d (cfg₁ i) (cfg₂ j) := by
  rfl

@[simp, grind =]
theorem pairwiseDistMatrix_apply {N : ℕ} {K : Type*} (d : K → K → ℝ) (cfg₁ cfg₂ : Fin N → K)
    (i j : Fin N) :
    pairwiseDistMatrix d cfg₁ cfg₂ i j = d (cfg₁ i) (cfg₂ j) := by
  rfl

/-- Matched intra-configuration reference matrix (`\label{app:intra_pairwise_distances}`) is
symmetric whenever the comparison rule $d$ is symmetric. -/
theorem pairwiseDistMatrix_self_transpose {N : ℕ} {K : Type*} {d : K → K → ℝ}
    (hd : ∀ x y, d x y = d y x) (cfg : Fin N → K) :
    (pairwiseDistMatrix d cfg cfg)ᵀ = pairwiseDistMatrix d cfg cfg := by
  ext i j
  rw [Matrix.transpose_apply, pairwiseDistMatrix_apply, pairwiseDistMatrix_apply, hd]

/-- State-space transformation invariance of comparison vs. reference matrices
(`\label{app:distance_matrices}`): if transforming the right argument preserves distances, the
comparison matrix $D$ equals the matched reference matrix $B$. -/
theorem pairwiseDistMatrix_eq_ref_of_invariant {N : ℕ} {K : Type*} (d : K → K → ℝ)
    (cfg₀ cfg_θ : Fin N → K) (hinv : ∀ i j, d (cfg₀ i) (cfg_θ j) = d (cfg₀ i) (cfg₀ j)) :
    pairwiseDistMatrix d cfg₀ cfg_θ = pairwiseDistMatrix d cfg₀ cfg₀ := by
  ext i j
  exact hinv i j

/-- Cross-dictionary symmetrized within-dictionary baseline
$B = \frac{1}{2}(B_1 + B_2)$ (`\label{app:distance_matrices}`). -/
noncomputable def symmetrizedBaseline {N : ℕ}
    (B₁ B₂ : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • (B₁ + B₂)

theorem symmetrizedBaseline_def {N : ℕ} (B₁ B₂ : Matrix (Fin N) (Fin N) ℝ) :
    symmetrizedBaseline B₁ B₂ = (1 / 2 : ℝ) • (B₁ + B₂) := by
  rfl

@[simp, grind =]
theorem symmetrizedBaseline_apply {N : ℕ} (B₁ B₂ : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    symmetrizedBaseline B₁ B₂ i j = (1 / 2 : ℝ) * (B₁ i j + B₂ i j) := by
  rfl

theorem symmetrizedBaseline_comm {N : ℕ} (B₁ B₂ : Matrix (Fin N) (Fin N) ℝ) :
    symmetrizedBaseline B₁ B₂ = symmetrizedBaseline B₂ B₁ := by
  rw [symmetrizedBaseline_def, symmetrizedBaseline_def, add_comm]

@[simp]
theorem symmetrizedBaseline_self {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    symmetrizedBaseline B B = B := by
  ext i j
  simp [symmetrizedBaseline_apply]
  ring

theorem symmetrizedBaseline_transpose {N : ℕ} {B₁ B₂ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : B₁ᵀ = B₁) (h₂ : B₂ᵀ = B₂) :
    (symmetrizedBaseline B₁ B₂)ᵀ = symmetrizedBaseline B₁ B₂ := by
  rw [symmetrizedBaseline_def, Matrix.transpose_smul, Matrix.transpose_add, h₁, h₂]

/-- Upper-triangular index set $\{(i, j) \in \mathrm{Fin}\,N \times \mathrm{Fin}\,N \mid i \le j\}$
used to flatten pairwise distance matrices (`\label{app:distance_matrices}`). -/
def upperTriFinset (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≤ p.2

theorem upperTriFinset_def (N : ℕ) :
    upperTriFinset N = Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≤ p.2 := by
  rfl

@[simp, grind =]
theorem mem_upperTriFinset_iff {N : ℕ} (p : Fin N × Fin N) :
    p ∈ upperTriFinset N ↔ p.1 ≤ p.2 := by
  simp [upperTriFinset_def]

theorem upperTriFinset_nonempty {N : ℕ} (hN : 0 < N) : (upperTriFinset N).Nonempty :=
  ⟨(⟨0, hN⟩, ⟨0, hN⟩), by simp⟩

/-- Sum of squared errors $\sum_{e \in S} (d_e - (\alpha b_e + \beta))^2$ for affine least-squares
alignment of flattened entries (`\label{app:distance_matrices}`). -/
def affineAlignSSE {ι : Type*} (S : Finset ι) (b d : ι → ℝ) (α β : ℝ) : ℝ :=
  ∑ e ∈ S, (d e - (α * b e + β)) ^ 2

theorem affineAlignSSE_def {ι : Type*} (S : Finset ι) (b d : ι → ℝ) (α β : ℝ) :
    affineAlignSSE S b d α β = ∑ e ∈ S, (d e - (α * b e + β)) ^ 2 := by
  rfl

theorem affineAlignSSE_nonneg {ι : Type*} (S : Finset ι) (b d : ι → ℝ) (α β : ℝ) :
    0 ≤ affineAlignSSE S b d α β :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma isProbabilityMeasure_uniformOfFinset {ι : Type*}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {S : Finset ι} (hS : S.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset S) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hS.card_ne_zero) (ENNReal.natCast_ne_top _)

private lemma memLp_two_uniformOfFinset {ι : Type*}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (S : Finset ι) (f : ι → ℝ) :
    MemLp f 2 (Measure.uniformOfFinset S) := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    memLp_two_iff_integrable_sq (Finset.aemeasurable_uniformOn_finset S f).aestronglyMeasurable]
  exact Finset.integrable_uniformOn_finset S (fun e ↦ f e ^ 2)

private lemma integral_uniformOfFinset_eq {ι : Type*}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (S : Finset ι) (f : ι → ℝ) :
    ∫ e, f e ∂Measure.uniformOfFinset S = (S.card : ℝ)⁻¹ * ∑ e ∈ S, f e := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.integral_uniformOn_finset,
    smul_eq_mul]

/-- Optimal ordinary-least-squares slope $\hat\alpha = \mathrm{cov}_S(b, d) / \mathrm{Var}_S(b)$
under `Measure.uniformOfFinset S`. -/
noncomputable def olsSlope {ι : Type*} [MeasurableSpace ι]
    (S : Finset ι) (b d : ι → ℝ) : ℝ :=
  cov[b, d; Measure.uniformOfFinset S] / Var[b; Measure.uniformOfFinset S]

theorem olsSlope_def {ι : Type*} [MeasurableSpace ι]
    (S : Finset ι) (b d : ι → ℝ) :
    olsSlope S b d = cov[b, d; Measure.uniformOfFinset S] / Var[b; Measure.uniformOfFinset S] := by
  rfl

/-- Optimal ordinary-least-squares intercept $\hat\beta(\alpha) = \mathbb{E}_S[d] - \alpha
\mathbb{E}_S[b]$ under `Measure.uniformOfFinset S`. -/
noncomputable def olsIntercept {ι : Type*} [MeasurableSpace ι]
    (S : Finset ι) (b d : ι → ℝ) (α : ℝ) : ℝ :=
  (∫ e, d e ∂Measure.uniformOfFinset S) - α * (∫ e, b e ∂Measure.uniformOfFinset S)

theorem olsIntercept_def {ι : Type*} [MeasurableSpace ι]
    (S : Finset ι) (b d : ι → ℝ) (α : ℝ) :
    olsIntercept S b d α =
      (∫ e, d e ∂Measure.uniformOfFinset S) - α * (∫ e, b e ∂Measure.uniformOfFinset S) := by
  rfl

/-- Exact variance-covariance decomposition of the empirical mean affine alignment MSE
$|S|^{-1} \sum_{e \in S} (d_e - (\alpha b_e + \beta))^2$. -/
theorem mean_affineAlignSSE_eq {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {S : Finset ι} (hS : S.Nonempty) (b d : ι → ℝ) (α β : ℝ) :
    (S.card : ℝ)⁻¹ * affineAlignSSE S b d α β =
      Var[d; Measure.uniformOfFinset S] -
        2 * α * cov[b, d; Measure.uniformOfFinset S] +
        α ^ 2 * Var[b; Measure.uniformOfFinset S] +
        (olsIntercept S b d α - β) ^ 2 := by
  set μ := Measure.uniformOfFinset S
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOfFinset hS
  have hb : MemLp b 2 μ := memLp_two_uniformOfFinset S b
  have hd : MemLp d 2 μ := memLp_two_uniformOfFinset S d
  set z : ι → ℝ := d - α • b
  have hz : MemLp z 2 μ := hd.sub (hb.const_smul α)
  have hz_int : Integrable z μ := hz.integrable one_le_two
  have hmean_z : ∫ e, z e ∂μ = olsIntercept S b d α := by
    change ∫ e, (d e - (α • b) e) ∂μ = olsIntercept S b d α
    rw [integral_sub (hd.integrable one_le_two) ((hb.const_smul α).integrable one_le_two)]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, olsIntercept_def, μ]
  have hvar_z :
      Var[z; μ] = Var[d; μ] - 2 * α * cov[b, d; μ] + α ^ 2 * Var[b; μ] := by
    rw [variance_sub hd (hb.const_smul α), variance_smul, covariance_smul_right,
      covariance_comm d b]
    ring
  rw [affineAlignSSE_def, ← integral_uniformOfFinset_eq]
  change ∫ e, (d e - (α * b e + β)) ^ 2 ∂μ =
    Var[d; μ] - 2 * α * cov[b, d; μ] + α ^ 2 * Var[b; μ] + (olsIntercept S b d α - β) ^ 2
  set c := olsIntercept S b d α - β
  have hpt : ∀ e : ι, (d e - (α * b e + β)) ^ 2 =
      ((z e - ∫ x, z x ∂μ) ^ 2 + 2 * c * (z e - ∫ x, z x ∂μ)) + c ^ 2 := fun e ↦ by
    rw [hmean_z]
    simp only [z, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hpt]
  have hcent : Integrable (fun e ↦ z e - ∫ x, z x ∂μ) μ := hz_int.sub (integrable_const _)
  have hcent_sq : Integrable (fun e ↦ (z e - ∫ x, z x ∂μ) ^ 2) μ :=
    (hz.sub (memLp_const _)).integrable_sq
  rw [integral_add _ (integrable_const _)]
  · rw [integral_add hcent_sq (hcent.const_mul (2 * c)), integral_const_mul]
    simp [← variance_eq_integral hz.aemeasurable, hvar_z, integral_sub hz_int (integrable_const _)]
  · exact hcent_sq.add (hcent.const_mul (2 * c))

private lemma quad_opt_val {vb vd cbd : ℝ} (hcs : cbd ^ 2 ≤ vb * vd) :
    vd - 2 * (cbd / vb) * cbd + (cbd / vb) ^ 2 * vb + 0 ^ 2 = vd - cbd ^ 2 / vb := by
  by_cases hVb : vb = 0
  · have hcov0 : cbd = 0 := by
      rw [hVb, zero_mul] at hcs
      nlinarith [sq_nonneg cbd]
    rw [hVb, hcov0]
    ring
  · field_simp [hVb]
    ring

private lemma quad_opt_le {vb vd cbd : ℝ} (hvb : 0 ≤ vb) (hcs : cbd ^ 2 ≤ vb * vd) (α r : ℝ) :
    vd - cbd ^ 2 / vb ≤ vd - 2 * α * cbd + α ^ 2 * vb + r ^ 2 := by
  by_cases hVb : vb = 0
  · have hcov0 : cbd = 0 := by
      rw [hVb, zero_mul] at hcs
      nlinarith [sq_nonneg cbd]
    rw [hVb, hcov0]
    nlinarith [sq_nonneg r]
  · have hVb_pos : 0 < vb := hvb.lt_of_ne' hVb
    have hdiff :
        vd - 2 * α * cbd + α ^ 2 * vb - (vd - cbd ^ 2 / vb) = vb * (α - cbd / vb) ^ 2 := by
      field_simp [hVb]
      ring
    nlinarith [sq_nonneg (α - cbd / vb), sq_nonneg r]

/-- `(olsSlope S b d, olsIntercept S b d (olsSlope S b d))` globally minimizes `affineAlignSSE`
for every nonempty `S`, achieving minimum mean squared residual
$\mathrm{Var}_S(d) - \mathrm{cov}_S(b, d)^2 / \mathrm{Var}_S(b)$. -/
theorem iInf_mean_affineAlignSSE_eq {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {S : Finset ι} (hS : S.Nonempty) (b d : ι → ℝ) :
    let α₀ := olsSlope S b d
    let β₀ := olsIntercept S b d α₀
    (S.card : ℝ)⁻¹ * affineAlignSSE S b d α₀ β₀ =
        Var[d; Measure.uniformOfFinset S] -
          cov[b, d; Measure.uniformOfFinset S] ^ 2 / Var[b; Measure.uniformOfFinset S] ∧
      (⨅ p : ℝ × ℝ, (S.card : ℝ)⁻¹ * affineAlignSSE S b d p.1 p.2) =
        (S.card : ℝ)⁻¹ * affineAlignSSE S b d α₀ β₀ := by
  dsimp only
  have hprob : IsProbabilityMeasure (Measure.uniformOfFinset S) :=
    isProbabilityMeasure_uniformOfFinset hS
  have hb : MemLp b 2 (Measure.uniformOfFinset S) := memLp_two_uniformOfFinset S b
  have hd : MemLp d 2 (Measure.uniformOfFinset S) := memLp_two_uniformOfFinset S d
  have hcs : cov[b, d; Measure.uniformOfFinset S] ^ 2 ≤
      Var[b; Measure.uniformOfFinset S] * Var[d; Measure.uniformOfFinset S] :=
    covariance_sq_le_variance_mul hb hd
  have hval :
      (S.card : ℝ)⁻¹ * affineAlignSSE S b d (olsSlope S b d)
          (olsIntercept S b d (olsSlope S b d)) =
        Var[d; Measure.uniformOfFinset S] -
          cov[b, d; Measure.uniformOfFinset S] ^ 2 / Var[b; Measure.uniformOfFinset S] := by
    rw [mean_affineAlignSSE_eq hS b d (olsSlope S b d) (olsIntercept S b d (olsSlope S b d)),
      sub_self, olsSlope_def]
    exact quad_opt_val hcs
  have hle : ∀ p : ℝ × ℝ,
      (S.card : ℝ)⁻¹ * affineAlignSSE S b d (olsSlope S b d)
          (olsIntercept S b d (olsSlope S b d)) ≤
        (S.card : ℝ)⁻¹ * affineAlignSSE S b d p.1 p.2 := by
    rintro ⟨α, β⟩
    rw [hval, mean_affineAlignSSE_eq hS b d α β]
    exact quad_opt_le (variance_nonneg b (Measure.uniformOfFinset S)) hcs α
      (olsIntercept S b d α - β)
  have hbdd : BddBelow (Set.range fun p : ℝ × ℝ ↦
      (S.card : ℝ)⁻¹ * affineAlignSSE S b d p.1 p.2) :=
    ⟨0, Set.forall_mem_range.mpr fun p ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (affineAlignSSE_nonneg S b d p.1 p.2)⟩
  exact ⟨hval, le_antisymm
    (ciInf_le hbdd (olsSlope S b d, olsIntercept S b d (olsSlope S b d))) (le_ciInf hle)⟩

/-- Normalized affine RMSE (`\label{app:distance_matrices}`, `\label{sec:results_edmd}`):
square-root minimum mean squared affine residual normalized by target standard deviation. -/
noncomputable def affineNRMSE {ι : Type*} [MeasurableSpace ι]
    (S : Finset ι) (b d : ι → ℝ) : ℝ :=
  Real.sqrt ((⨅ p : ℝ × ℝ, (S.card : ℝ)⁻¹ * affineAlignSSE S b d p.1 p.2) /
    Var[d; Measure.uniformOfFinset S])

theorem affineNRMSE_def {ι : Type*} [MeasurableSpace ι]
    (S : Finset ι) (b d : ι → ℝ) :
    affineNRMSE S b d =
      Real.sqrt ((⨅ p : ℝ × ℝ, (S.card : ℝ)⁻¹ * affineAlignSSE S b d p.1 p.2) /
        Var[d; Measure.uniformOfFinset S]) := by
  rfl

/-- Closed-form identity `affineNRMSE S b d = √(1 - pearsonCorr²)` when both variances are
positive (matching the exact values reported in Section 5.1.2, e.g. $0.212^2 + 0.977^2 \approx 1$
and $0.741^2 + 0.671^2 \approx 1$). -/
theorem affineNRMSE_eq_sqrt_one_sub_pearsonCorr_sq {ι : Type*}
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {S : Finset ι} (hS : S.Nonempty) {b d : ι → ℝ}
    (hVb : 0 < Var[b; Measure.uniformOfFinset S])
    (hVd : 0 < Var[d; Measure.uniformOfFinset S]) :
    affineNRMSE S b d =
      Real.sqrt (1 - pearsonCorr b d (Measure.uniformOfFinset S) ^ 2) := by
  set μ := Measure.uniformOfFinset S
  set vb := Var[b; μ]
  set vd := Var[d; μ]
  set cbd := cov[b, d; μ]
  have hiInf := iInf_mean_affineAlignSSE_eq hS b d
  rw [affineNRMSE_def, hiInf.2, hiInf.1, pearsonCorr_def]
  change Real.sqrt ((vd - cbd ^ 2 / vb) / vd) = Real.sqrt (1 - (cbd / (√vb * √vd)) ^ 2)
  rw [div_pow, mul_pow, Real.sq_sqrt hVb.le, Real.sq_sqrt hVd.le]
  congr 1
  field_simp [hVb.ne', hVd.ne']

/-- **Exact affine invariance of `affineNRMSE`**: if $d_e = a b_e + c$, the best affine fit has
zero residual, so `affineNRMSE S b (fun e ↦ a * b e + c) = 0`. -/
theorem affineNRMSE_affine_eq_zero {ι : Type*} [MeasurableSpace ι]
    (S : Finset ι) (b : ι → ℝ) (a c : ℝ) :
    affineNRMSE S b (fun e ↦ a * b e + c) = 0 := by
  have h0 : (⨅ p : ℝ × ℝ, (S.card : ℝ)⁻¹ * affineAlignSSE S b (fun e ↦ a * b e + c) p.1 p.2) =
      0 := by
    refine le_antisymm ?_ (Real.iInf_nonneg fun p ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (affineAlignSSE_nonneg S b _ p.1 p.2))
    have hbdd : BddBelow (Set.range fun p : ℝ × ℝ ↦
        (S.card : ℝ)⁻¹ * affineAlignSSE S b (fun e ↦ a * b e + c) p.1 p.2) :=
      ⟨0, Set.forall_mem_range.mpr fun p ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (affineAlignSSE_nonneg S b _ p.1 p.2)⟩
    have hle := ciInf_le hbdd (a, c)
    simpa [affineAlignSSE_def] using hle
  rw [affineNRMSE_def, h0, zero_div, Real.sqrt_zero]

/-- **Exact positive-affine invariance of Pearson correlation** under `Measure.uniformOfFinset S`:
whenever $d_e = a b_e + c$ with $a > 0$ and $\mathrm{Var}_S(b) > 0$,
`pearsonCorr b (fun e ↦ a * b e + c) (Measure.uniformOfFinset S) = 1`. -/
theorem pearsonCorr_affine_eq_one {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {S : Finset ι} {b : ι → ℝ} {a : ℝ} (ha : 0 < a) (c : ℝ)
    (hVb : 0 < Var[b; Measure.uniformOfFinset S]) :
    pearsonCorr b (fun e ↦ a * b e + c) (Measure.uniformOfFinset S) = 1 := by
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp [Measure.uniformOfFinset] at hVb
  have : IsProbabilityMeasure (Measure.uniformOfFinset S) :=
    isProbabilityMeasure_uniformOfFinset hS
  have hb : MemLp b 2 (Measure.uniformOfFinset S) := memLp_two_uniformOfFinset S b
  have h1 : pearsonCorr (fun e ↦ 1 * b e + 0) (fun e ↦ a * b e + c)
      (Measure.uniformOfFinset S) = pearsonCorr b b (Measure.uniformOfFinset S) :=
    pearsonCorr_affine_pos hb hb zero_lt_one ha 0 c
  simpa only [one_mul, add_zero, pearsonCorr_self hb hVb] using h1

/-- Upper-triangular normalized affine RMSE between matrices $B$ and $D$
(`\label{app:distance_matrices}`). -/
noncomputable def upperTriAffineNRMSE {N : ℕ} (B D : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  affineNRMSE (upperTriFinset N) (fun p ↦ B p.1 p.2) (fun p ↦ D p.1 p.2)

theorem upperTriAffineNRMSE_def {N : ℕ} (B D : Matrix (Fin N) (Fin N) ℝ) :
    upperTriAffineNRMSE B D =
      affineNRMSE (upperTriFinset N) (fun p ↦ B p.1 p.2) (fun p ↦ D p.1 p.2) := by
  rfl

/-- Upper-triangular Pearson correlation between matrices $B$ and $D$
(`\label{app:distance_matrices}`). -/
noncomputable def upperTriPearsonCorr {N : ℕ} (B D : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  pearsonCorr (fun p ↦ B p.1 p.2) (fun p ↦ D p.1 p.2)
    (Measure.uniformOfFinset (upperTriFinset N))

theorem upperTriPearsonCorr_def {N : ℕ} (B D : Matrix (Fin N) (Fin N) ℝ) :
    upperTriPearsonCorr B D =
      pearsonCorr (fun p ↦ B p.1 p.2) (fun p ↦ D p.1 p.2)
        (Measure.uniformOfFinset (upperTriFinset N)) := by
  rfl

/-- Matrix-level exact invariance: when $D = a B + c \mathbf{1}$ with $a > 0$ and non-degenerate
upper-triangular reference variance, `upperTriAffineNRMSE B D = 0` and
`upperTriPearsonCorr B D = 1`. -/
theorem upperTri_affine_invariance {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    {a : ℝ} (ha : 0 < a) (c : ℝ)
    (hVB : 0 < Var[fun p : Fin N × Fin N ↦ B p.1 p.2;
      Measure.uniformOfFinset (upperTriFinset N)]) :
    let D : Matrix (Fin N) (Fin N) ℝ := a • B + Matrix.of fun _ _ ↦ c
    upperTriAffineNRMSE B D = 0 ∧ upperTriPearsonCorr B D = 1 := by
  dsimp only
  refine ⟨affineNRMSE_affine_eq_zero (upperTriFinset N) (fun p ↦ B p.1 p.2) a c,
    pearsonCorr_affine_eq_one ha c hVB⟩

end PairwiseDiagnostics

/-! ### 3. Appendices G & J: Delay-Embedding Hankel Matrix, Krylov Subspace, SVD, and Residual -/

section KrylovAndDiagnostics

/-- Delay-embedding Hankel matrix $H_{t, j} = x_{t + j} \in R^{N \times d}$
(`\label{eq:hankel}`). -/
def delayHankelMatrix {R : Type*} (N d : ℕ) (x : ℕ → R) : Matrix (Fin N) (Fin d) R :=
  Matrix.of fun t j ↦ x (t.1 + j.1)

theorem delayHankelMatrix_def {R : Type*} (N d : ℕ) (x : ℕ → R) :
    delayHankelMatrix N d x = Matrix.of fun t j ↦ x (t.1 + j.1) := by
  rfl

@[simp, grind =]
theorem delayHankelMatrix_apply {R : Type*} (N d : ℕ) (x : ℕ → R) (t : Fin N) (j : Fin d) :
    delayHankelMatrix N d x t j = x (t.1 + j.1) := by
  rfl

/-- Iterates of `Dynamics.Semigroup.discreteKoopmanOp f` evaluate along forward iterates of $f$:
$(\mathcal{U}^j g)(z) = g(f^{[j]}(z))$. -/
@[simp]
theorem discreteKoopmanOp_iterate_apply {X R : Type*} (f : X → X) (g : X → R) (j : ℕ) (z : X) :
    ((Dynamics.Semigroup.discreteKoopmanOp f)^[j] g) z = g ((f^[j]) z) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Dynamics.Semigroup.discreteKoopmanOp_apply, ih,
      ← Function.iterate_succ_apply]

/-- Along an orbit $x_t = f^{[t]}(x_0)$ with observable $g$, entry $(t, j)$ of the delay-embedding
Hankel matrix equals $(\mathcal{U}^j g)(x_t)$ (`\label{app:krylov}`). -/
theorem delayHankelMatrix_orbit_apply {X R : Type*} (N d : ℕ) (f : X → X) (g : X → R)
    {x : ℕ → X} {x₀ : X} (horb : ∀ t, x t = (f^[t]) x₀) (t : Fin N) (j : Fin d) :
    delayHankelMatrix N d (fun k ↦ g (x k)) t j =
      ((Dynamics.Semigroup.discreteKoopmanOp f)^[j.1] g) (x t.1) := by
  rw [delayHankelMatrix_apply, discreteKoopmanOp_iterate_apply, horb (t.1 + j.1), horb t.1,
    add_comm t.1 j.1, Function.iterate_add_apply]

/-- Data-driven order-$d$ Krylov subspace
$\mathcal{K}_d(\mathcal{U}, g) = \mathrm{span}\{g, \mathcal{U}g, \dots, \mathcal{U}^{d-1}g\}$
(`\label{app:krylov}`, line 908). -/
def krylovSubspace {X : Type*} (f : X → X) (g : X → ℝ) (d : ℕ) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ ((fun j : Fin d ↦ (Dynamics.Semigroup.discreteKoopmanOp f)^[j.1] g) ''
    Set.univ)

theorem krylovSubspace_def {X : Type*} (f : X → X) (g : X → ℝ) (d : ℕ) :
    krylovSubspace f g d =
      Submodule.span ℝ ((fun j : Fin d ↦ (Dynamics.Semigroup.discreteKoopmanOp f)^[j.1] g) ''
        Set.univ) := by
  rfl

theorem iterate_discreteKoopmanOp_mem_krylovSubspace {X : Type*} (f : X → X) (g : X → ℝ)
    {d : ℕ} (j : Fin d) :
    (Dynamics.Semigroup.discreteKoopmanOp f)^[j.1] g ∈ krylovSubspace f g d :=
  Submodule.subset_span ⟨j, Set.mem_univ j, rfl⟩

/-- Every column (and every column-space vector $H w$) of the orbit Hankel matrix is the orbit
evaluation of an observable in `krylovSubspace f g d` (`\label{app:krylov}`). -/
theorem delayHankelMatrix_mulVec_mem_krylovSubspace {X : Type*} (N d : ℕ)
    (f : X → X) (g : X → ℝ) {x : ℕ → X} {x₀ : X} (horb : ∀ t, x t = (f^[t]) x₀)
    (w : Fin d → ℝ) :
    ∃ h ∈ krylovSubspace f g d,
      (delayHankelMatrix N d (fun k ↦ g (x k))).mulVec w = fun t : Fin N ↦ h (x t.1) := by
  refine ⟨∑ j : Fin d, w j • (Dynamics.Semigroup.discreteKoopmanOp f)^[j.1] g,
    Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (w j) (iterate_discreteKoopmanOp_mem_krylovSubspace f g j), ?_⟩
  ext t
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    delayHankelMatrix_orbit_apply N d f g horb t]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Leading-$r$ right-singular basis $V_r = V_{:, 1:r} \in \mathbb{R}^{d \times r}$
(`\label{eq:Vr}`). -/
def truncatedRightSingularBasis {N d r : ℕ} (D : Matrix.CompactSVD N d d) (hr : r ≤ d) :
    Matrix (Fin d) (Fin r) ℝ :=
  D.V.submatrix id (Fin.castLE hr)

theorem truncatedRightSingularBasis_def {N d r : ℕ} (D : Matrix.CompactSVD N d d) (hr : r ≤ d) :
    truncatedRightSingularBasis D hr = D.V.submatrix id (Fin.castLE hr) := by
  rfl

@[simp, grind =]
theorem truncatedRightSingularBasis_apply {N d r : ℕ} (D : Matrix.CompactSVD N d d) (hr : r ≤ d)
    (i : Fin d) (j : Fin r) :
    truncatedRightSingularBasis D hr i j = D.V i (Fin.castLE hr j) := by
  rfl

/-- For any compact SVD `D.IsCompactSVD H`, the truncated basis `V_r` has orthonormal columns
(`V_r ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)`). -/
theorem truncatedRightSingularBasis_mem_stiefelMatrixSet {N d r : ℕ}
    {D : Matrix.CompactSVD N d d} {H : Matrix (Fin N) (Fin d) ℝ}
    (hD : D.IsCompactSVD H) (hr : r ≤ d) :
    truncatedRightSingularBasis D hr ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  have hVtV : D.Vᵀ * D.V = 1 := ((Matrix.CompactSVD.isCompactSVD_iff D H).mp hD).2.1
  ext i j
  have hij := congrFun (congrFun hVtV (Fin.castLE hr i)) (Fin.castLE hr j)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, truncatedRightSingularBasis_apply,
    Matrix.one_apply, Fin.castLE_inj] using hij

/-- Projected Krylov observable $\phi(z) = V_r^\top z \in \mathbb{R}^r$ (`\label{eq:proj}`). -/
def projectedKrylovObs {d r : ℕ} (V_r : Matrix (Fin d) (Fin r) ℝ) (z : Fin d → ℝ) : Fin r → ℝ :=
  V_rᵀ.mulVec z

theorem projectedKrylovObs_def {d r : ℕ} (V_r : Matrix (Fin d) (Fin r) ℝ) (z : Fin d → ℝ) :
    projectedKrylovObs V_r z = V_rᵀ.mulVec z := by
  rfl

@[simp, grind =]
theorem projectedKrylovObs_apply {d r : ℕ} (V_r : Matrix (Fin d) (Fin r) ℝ) (z : Fin d → ℝ)
    (k : Fin r) :
    projectedKrylovObs V_r z k = (V_rᵀ.mulVec z) k := by
  rfl

/-- Current-step delay block $Z = (z_0, \dots, z_{N-2})^\top \in \mathbb{R}^{(N-1)\times d}$
(`\label{app:krylov}`). -/
def delayCurrentMatrix {R : Type*} (N d : ℕ) (x : ℕ → R) : Matrix (Fin (N - 1)) (Fin d) R :=
  Matrix.of fun t j ↦ x (t.1 + j.1)

theorem delayCurrentMatrix_def {R : Type*} (N d : ℕ) (x : ℕ → R) :
    delayCurrentMatrix N d x = Matrix.of fun t j ↦ x (t.1 + j.1) := by
  rfl

@[simp, grind =]
theorem delayCurrentMatrix_apply {R : Type*} (N d : ℕ) (x : ℕ → R)
    (t : Fin (N - 1)) (j : Fin d) :
    delayCurrentMatrix N d x t j = x (t.1 + j.1) := by
  rfl

/-- Next-step delay block $Z' = (z_1, \dots, z_{N-1})^\top \in \mathbb{R}^{(N-1)\times d}$
(`\label{app:krylov}`). -/
def delayNextMatrix {R : Type*} (N d : ℕ) (x : ℕ → R) : Matrix (Fin (N - 1)) (Fin d) R :=
  Matrix.of fun t j ↦ x (t.1 + 1 + j.1)

theorem delayNextMatrix_def {R : Type*} (N d : ℕ) (x : ℕ → R) :
    delayNextMatrix N d x = Matrix.of fun t j ↦ x (t.1 + 1 + j.1) := by
  rfl

@[simp, grind =]
theorem delayNextMatrix_apply {R : Type*} (N d : ℕ) (x : ℕ → R)
    (t : Fin (N - 1)) (j : Fin d) :
    delayNextMatrix N d x t j = x (t.1 + 1 + j.1) := by
  rfl

/-- Row `t` of `delayCurrentMatrix N d x * V_r` equals the projected observable
`projectedKrylovObs V_r (delayHankelMatrix N d x ⟨t.1, _⟩)`. -/
theorem delayCurrentMatrix_mul_row {N d r : ℕ} (x : ℕ → ℝ) (V_r : Matrix (Fin d) (Fin r) ℝ)
    (t : Fin (N - 1)) :
    (delayCurrentMatrix N d x * V_r) t =
      projectedKrylovObs V_r (delayHankelMatrix N d x ⟨t.1, by omega⟩) := by
  ext k
  simp only [projectedKrylovObs_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    delayCurrentMatrix_apply, delayHankelMatrix_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Row `t` of `delayNextMatrix N d x * V_r` equals the shifted projected observable
`projectedKrylovObs V_r (delayHankelMatrix N d x ⟨t.1 + 1, _⟩)`. -/
theorem delayNextMatrix_mul_row {N d r : ℕ} (x : ℕ → ℝ) (V_r : Matrix (Fin d) (Fin r) ℝ)
    (t : Fin (N - 1)) :
    (delayNextMatrix N d x * V_r) t =
      projectedKrylovObs V_r (delayHankelMatrix N d x ⟨t.1 + 1, by omega⟩) := by
  ext k
  simp only [projectedKrylovObs_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    delayNextMatrix_apply, delayHankelMatrix_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Regularized Hankel-DMD Koopman matrix $K \in \mathbb{R}^{r \times r}$ defined by
$K^\top = (A^\top A + \lambda I_r)^{-1} A^\top B$ with $A = Z V_r$ and $B = Z' V_r$
(`\label{eq:koopman_fit}`). -/
noncomputable def hankelKoopmanMatrix {N d r : ℕ} (lam : ℝ)
    (V_r : Matrix (Fin d) (Fin r) ℝ) (Z Z' : Matrix (Fin (N - 1)) (Fin d) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  (ridgeEstimator lam (Z * V_r) (Z' * V_r))ᵀ

theorem hankelKoopmanMatrix_def {N d r : ℕ} (lam : ℝ)
    (V_r : Matrix (Fin d) (Fin r) ℝ) (Z Z' : Matrix (Fin (N - 1)) (Fin d) ℝ) :
    hankelKoopmanMatrix lam V_r Z Z' = (ridgeEstimator lam (Z * V_r) (Z' * V_r))ᵀ := by
  rfl

@[simp]
theorem hankelKoopmanMatrix_transpose_eq_ridgeEstimator {N d r : ℕ} (lam : ℝ)
    (V_r : Matrix (Fin d) (Fin r) ℝ) (Z Z' : Matrix (Fin (N - 1)) (Fin d) ℝ) :
    (hankelKoopmanMatrix lam V_r Z Z')ᵀ = ridgeEstimator lam (Z * V_r) (Z' * V_r) := by
  rw [hankelKoopmanMatrix_def, Matrix.transpose_transpose]

/-- For $\lambda > 0$, `(hankelKoopmanMatrix lam V_r Z Z')ᵀ` uniquely minimizes the regularized
Hankel least-squares loss $\|A K^\top - B\|_F^2 + \lambda \|K^\top\|_F^2$
(`\label{eq:koopman_fit}`). -/
theorem ridgeLoss_hankelKoopmanMatrix_le {N d r : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (V_r : Matrix (Fin d) (Fin r) ℝ) (Z Z' : Matrix (Fin (N - 1)) (Fin d) ℝ)
    (K : Matrix (Fin r) (Fin r) ℝ) :
    ridgeLoss lam (Z * V_r) (Z' * V_r) (hankelKoopmanMatrix lam V_r Z Z')ᵀ ≤
      ridgeLoss lam (Z * V_r) (Z' * V_r) Kᵀ := by
  rw [hankelKoopmanMatrix_transpose_eq_ridgeEstimator]
  exact ridgeLoss_ridgeEstimator_le (Z * V_r) (Z' * V_r) hlam Kᵀ

/-- Unprojected Krylov feature vector $(g(x), g(f(x)), \dots, g(f^{d-1}(x)))^\top \in
\mathbb{R}^d$ (`\label{app:krylov}`, `\label{app:pseudocode}`). -/
def krylovFeatureVec {X : Type*} (f : X → X) (g : X → ℝ) (d : ℕ) (x : X) : Fin d → ℝ :=
  fun j ↦ g ((f^[j.1]) x)

theorem krylovFeatureVec_def {X : Type*} (f : X → X) (g : X → ℝ) (d : ℕ) (x : X) :
    krylovFeatureVec f g d x = fun j ↦ g ((f^[j.1]) x) := by
  rfl

@[simp, grind =]
theorem krylovFeatureVec_apply {X : Type*} (f : X → X) (g : X → ℝ) (d : ℕ) (x : X) (j : Fin d) :
    krylovFeatureVec f g d x j = g ((f^[j.1]) x) := by
  rfl

/-- Pointwise projected Krylov observable $\phi(x) = V_r^\top (g(x), g(f(x)), \dots,
g(f^{d-1}(x)))^\top \in \mathbb{R}^r$ (`\label{eq:phi1}`, `\label{eq:phi2}`,
`\label{app:pseudocode}`). -/
def krylovFeatureObs {X : Type*} {d r : ℕ} (f : X → X) (g : X → ℝ)
    (V_r : Matrix (Fin d) (Fin r) ℝ) (x : X) : Fin r → ℝ :=
  projectedKrylovObs V_r (krylovFeatureVec f g d x)

theorem krylovFeatureObs_def {X : Type*} {d r : ℕ} (f : X → X) (g : X → ℝ)
    (V_r : Matrix (Fin d) (Fin r) ℝ) (x : X) :
    krylovFeatureObs f g V_r x = projectedKrylovObs V_r (krylovFeatureVec f g d x) := by
  rfl

@[simp, grind =]
theorem krylovFeatureObs_apply {X : Type*} {d r : ℕ} (f : X → X) (g : X → ℝ)
    (V_r : Matrix (Fin d) (Fin r) ℝ) (x : X) (k : Fin r) :
    krylovFeatureObs f g V_r x k = (V_rᵀ.mulVec (krylovFeatureVec f g d x)) k := by
  rfl

/-- Along any orbit $x_t = f^{[t]}(x_0)$, `krylovFeatureObs` agrees with the projected delay
Hankel row `projectedKrylovObs V_r (delayHankelMatrix N d (fun k ↦ g (x k)) t)`. -/
theorem krylovFeatureObs_orbit_eq {X : Type*} {N d r : ℕ} (f : X → X) (g : X → ℝ)
    (V_r : Matrix (Fin d) (Fin r) ℝ) {x : ℕ → X} {x₀ : X}
    (horb : ∀ t, x t = (f^[t]) x₀) (t : Fin N) :
    krylovFeatureObs f g V_r (x t.1) =
      projectedKrylovObs V_r (delayHankelMatrix N d (fun k ↦ g (x k)) t) := by
  rw [krylovFeatureObs_def]
  congr 1
  ext j
  rw [krylovFeatureVec_apply, delayHankelMatrix_apply, horb (t.1 + j.1), horb t.1,
    add_comm t.1 j.1, Function.iterate_add_apply]

/-- Evaluation matrix $[\phi(x_1), \dots, \phi(x_M)]^\top \in \mathbb{R}^{M \times r}$
(`\label{eq:phi1}`, `\label{eq:phi2}`). -/
def obsEvalMatrix {X : Type*} {M r : ℕ} (φ : X → Fin r → ℝ) (x : Fin M → X) :
    Matrix (Fin M) (Fin r) ℝ :=
  Matrix.of fun ℓ k ↦ φ (x ℓ) k

theorem obsEvalMatrix_def {X : Type*} {M r : ℕ} (φ : X → Fin r → ℝ) (x : Fin M → X) :
    obsEvalMatrix φ x = Matrix.of fun ℓ k ↦ φ (x ℓ) k := by
  rfl

@[simp, grind =]
theorem obsEvalMatrix_apply {X : Type*} {M r : ℕ} (φ : X → Fin r → ℝ) (x : Fin M → X)
    (ℓ : Fin M) (k : Fin r) :
    obsEvalMatrix φ x ℓ k = φ (x ℓ) k := by
  rfl

/-- CSA-Krylov basis-transfer matrix $P_\theta = [(\Phi_1^\top \Phi_1 + \lambda I_r)^{-1}
\Phi_1^\top \Phi_2]^\top \in \mathbb{R}^{r \times r}$ (`\label{eq:P_regression}`). -/
noncomputable def csaKrylovTransferMatrix {X Y : Type*} {M d₁ d₂ r : ℕ} (lam : ℝ)
    (f₁ : X → X) (f₂ : Y → Y) (g₁ : X → ℝ) (g₂ : Y → ℝ)
    (V₁ : Matrix (Fin d₁) (Fin r) ℝ) (V₂ : Matrix (Fin d₂) (Fin r) ℝ)
    (h : X → Y) (x : Fin M → X) : Matrix (Fin r) (Fin r) ℝ :=
  csaAlgTransferMatrix lam
    (obsEvalMatrix (krylovFeatureObs f₁ g₁ V₁) x)
    (obsEvalMatrix (krylovFeatureObs f₂ g₂ V₂ ∘ h) x)

theorem csaKrylovTransferMatrix_def {X Y : Type*} {M d₁ d₂ r : ℕ} (lam : ℝ)
    (f₁ : X → X) (f₂ : Y → Y) (g₁ : X → ℝ) (g₂ : Y → ℝ)
    (V₁ : Matrix (Fin d₁) (Fin r) ℝ) (V₂ : Matrix (Fin d₂) (Fin r) ℝ)
    (h : X → Y) (x : Fin M → X) :
    csaKrylovTransferMatrix lam f₁ f₂ g₁ g₂ V₁ V₂ h x =
      csaAlgTransferMatrix lam
        (obsEvalMatrix (krylovFeatureObs f₁ g₁ V₁) x)
        (obsEvalMatrix (krylovFeatureObs f₂ g₂ V₂ ∘ h) x) := by
  rfl

/-- Fraction of total SVD energy $\sum_{i=1}^r \sigma_i^2 / \sum_{i=1}^d \sigma_i^2$ captured at
truncation rank $r \le d$ (`\label{app:krylov}`, line 932). -/
noncomputable def svdCapturedEnergy {N d r : ℕ} (D : Matrix.CompactSVD N d d) (hr : r ≤ d) : ℝ :=
  (∑ i : Fin r, D.s (Fin.castLE hr i) ^ 2) / (∑ i : Fin d, D.s i ^ 2)

theorem svdCapturedEnergy_def {N d r : ℕ} (D : Matrix.CompactSVD N d d) (hr : r ≤ d) :
    svdCapturedEnergy D hr =
      (∑ i : Fin r, D.s (Fin.castLE hr i) ^ 2) / (∑ i : Fin d, D.s i ^ 2) := by
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Total SVD energy $\sum_{i=1}^d \sigma_i^2$ equals $\|H\|_F^2$. -/
theorem sum_singularValues_sq_eq_frobenius_sq {N d : ℕ} {D : Matrix.CompactSVD N d d}
    {H : Matrix (Fin N) (Fin d) ℝ} (hD : D.IsCompactSVD H) :
    ∑ i : Fin d, D.s i ^ 2 = ‖H‖ ^ 2 := by
  rw [hD.sum_sq_eq_trace_transpose_mul_self, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq]

private lemma sum_castLE_sq_le {d r₁ r₂ : ℕ} (s : Fin d → ℝ) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ ≤ d) :
    ∑ i : Fin r₁, s (Fin.castLE (hr₁₂.trans hr₂) i) ^ 2 ≤
      ∑ i : Fin r₂, s (Fin.castLE hr₂ i) ^ 2 := by
  have heq : (∑ i : Fin r₁, s (Fin.castLE (hr₁₂.trans hr₂) i) ^ 2) =
      ∑ j ∈ Finset.univ.map (Fin.castLEEmb hr₁₂), s (Fin.castLE hr₂ j) ^ 2 := by
    rw [Finset.sum_map]
    rfl
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- Captured SVD energy fraction lies in $[0, 1]$. -/
theorem svdCapturedEnergy_mem_Icc {N d r : ℕ} (D : Matrix.CompactSVD N d d) (hr : r ≤ d) :
    svdCapturedEnergy D hr ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc, svdCapturedEnergy_def]
  have hnum : 0 ≤ ∑ i : Fin r, D.s (Fin.castLE hr i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden : 0 ≤ ∑ i : Fin d, D.s i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : ∑ i : Fin r, D.s (Fin.castLE hr i) ^ 2 ≤ ∑ i : Fin d, D.s i ^ 2 := by
    simpa only [Fin.castLE_refl, id_eq] using sum_castLE_sq_le D.s hr (le_refl d)
  exact ⟨div_nonneg hnum hden, div_le_one_of_le₀ hle hden⟩

/-- Captured SVD energy fraction is monotone in the truncation rank $r$. -/
theorem svdCapturedEnergy_mono {N d r₁ r₂ : ℕ} (D : Matrix.CompactSVD N d d)
    (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ ≤ d) :
    svdCapturedEnergy D (hr₁₂.trans hr₂) ≤ svdCapturedEnergy D hr₂ := by
  rw [svdCapturedEnergy_def, svdCapturedEnergy_def]
  exact div_le_div_of_nonneg_right (sum_castLE_sq_le D.s hr₁₂ hr₂)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- At full rank $r = d$ with positive total energy, captured SVD energy equals $1$. -/
theorem svdCapturedEnergy_self {N d : ℕ} (D : Matrix.CompactSVD N d d)
    (hpos : 0 < ∑ i : Fin d, D.s i ^ 2) :
    svdCapturedEnergy D (le_refl d) = 1 := by
  rw [svdCapturedEnergy_def]
  simp only [Fin.castLE_refl]
  exact div_self hpos.ne'

/-- Readout least-squares loss $\sum_t (x_t - c^\top \Phi(x_t))^2$ (`\label{sec:convergence}`). -/
def readoutSqLoss {T r : ℕ} (Φ : ℝ → Fin r → ℝ) (x : Fin T → ℝ) (c : Fin r → ℝ) : ℝ :=
  ∑ t : Fin T, (x t - dotProduct c (Φ (x t))) ^ 2

theorem readoutSqLoss_def {T r : ℕ} (Φ : ℝ → Fin r → ℝ) (x : Fin T → ℝ) (c : Fin r → ℝ) :
    readoutSqLoss Φ x c = ∑ t : Fin T, (x t - dotProduct c (Φ (x t))) ^ 2 := by
  rfl

/-- Held-out state-prediction residual
$\rho_x(K, f) = \sum_t (f(x_t) - c^\top K \Phi(x_t))^2 / \sum_t f(x_t)^2$
(`\label{sec:convergence}`, line 1441). -/
noncomputable def statePredictionResidual {T r : ℕ}
    (Φ : ℝ → Fin r → ℝ) (K : Matrix (Fin r) (Fin r) ℝ) (f : ℝ → ℝ)
    (x : Fin T → ℝ) (c : Fin r → ℝ) : ℝ :=
  (∑ t : Fin T, (f (x t) - dotProduct c (K.mulVec (Φ (x t)))) ^ 2) /
    (∑ t : Fin T, f (x t) ^ 2)

theorem statePredictionResidual_def {T r : ℕ}
    (Φ : ℝ → Fin r → ℝ) (K : Matrix (Fin r) (Fin r) ℝ) (f : ℝ → ℝ)
    (x : Fin T → ℝ) (c : Fin r → ℝ) :
    statePredictionResidual Φ K f x c =
      (∑ t : Fin T, (f (x t) - dotProduct c (K.mulVec (Φ (x t)))) ^ 2) /
        (∑ t : Fin T, f (x t) ^ 2) := by
  rfl

theorem statePredictionResidual_nonneg {T r : ℕ}
    (Φ : ℝ → Fin r → ℝ) (K : Matrix (Fin r) (Fin r) ℝ) (f : ℝ → ℝ)
    (x : Fin T → ℝ) (c : Fin r → ℝ) :
    0 ≤ statePredictionResidual Φ K f x c :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Rank-2 affine observable dictionary $\Phi(y) = (1, y - \frac{1}{2})^\top$ for
`linearContraction r` (`\label{sec:convergence}`, line 1451). -/
noncomputable def contractionBasis2 (y : ℝ) : Fin 2 → ℝ :=
  ![1, y - 1 / 2]

theorem contractionBasis2_def (y : ℝ) : contractionBasis2 y = ![1, y - 1 / 2] := by
  rfl

@[simp]
theorem contractionBasis2_zero (y : ℝ) : contractionBasis2 y 0 = 1 := by
  rfl

@[simp]
theorem contractionBasis2_one (y : ℝ) : contractionBasis2 y 1 = y - 1 / 2 := by
  rfl

/-- Exact $2 \times 2$ Koopman matrix $\mathrm{diag}(1, r)$ of `linearContraction r` in
`contractionBasis2`. -/
def contractionKoopman2 (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, r]

theorem contractionKoopman2_def (r : ℝ) : contractionKoopman2 r = Matrix.diagonal ![1, r] := by
  rfl

/-- Exact state readout vector $c = (\frac{1}{2}, 1)^\top$ recovering $y = c^\top \Phi(y)$. -/
noncomputable def contractionReadout2 : Fin 2 → ℝ :=
  ![1 / 2, 1]

theorem contractionReadout2_def : contractionReadout2 = ![1 / 2, 1] := by
  rfl

/-- Exact Koopman invariance $\Phi(f_r(y)) = K \Phi(y)$ at rank $2$. -/
theorem contractionBasis2_linearContraction (r y : ℝ) :
    contractionBasis2 (linearContraction r y) =
      (contractionKoopman2 r).mulVec (contractionBasis2 y) := by
  ext i
  fin_cases i <;>
    simp [contractionBasis2_def, contractionKoopman2_def, linearContraction_apply,
      Matrix.mulVec, dotProduct]

/-- Exact state recovery $c^\top \Phi(y) = y$. -/
theorem dotProduct_contractionReadout2_contractionBasis2 (y : ℝ) :
    dotProduct contractionReadout2 (contractionBasis2 y) = y := by
  simp [contractionReadout2_def, contractionBasis2_def]

/-- For $d \ge 2$ and $r \ne 1$, the order-$d$ Krylov subspace of `linearContraction r` with
identity observable equals the 2-dimensional subspace `dictSpan contractionBasis2`
(`\label{sec:convergence}`, line 1451). -/
theorem krylovSubspace_linearContraction_eq {r : ℝ} (hr : r ≠ 1) {d : ℕ} (hd : 2 ≤ d) :
    krylovSubspace (linearContraction r) id d = dictSpan contractionBasis2 := by
  refine le_antisymm ?_ ?_
  · rw [krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, _, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, mem_dictSpan_iff]
    refine ⟨![1 / 2, r ^ j.1], ?_⟩
    ext y
    simp only [discreteKoopmanOp_iterate_apply, linearContraction_iterate, id_eq,
      reconstructObs_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, contractionBasis2_zero, contractionBasis2_one]
    ring
  · rw [dictSpan_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    let j₀ : Fin d := ⟨0, by omega⟩
    let j₁ : Fin d := ⟨1, by omega⟩
    have hg₀ : (id : ℝ → ℝ) ∈ krylovSubspace (linearContraction r) id d :=
      iterate_discreteKoopmanOp_mem_krylovSubspace (linearContraction r) id j₀
    have hg₁ : linearContraction r ∈ krylovSubspace (linearContraction r) id d :=
      iterate_discreteKoopmanOp_mem_krylovSubspace (linearContraction r) id j₁
    have hone : (fun _ : ℝ ↦ (1 : ℝ)) ∈ krylovSubspace (linearContraction r) id d := by
      have h1mr : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
      have heq : (fun _ : ℝ ↦ (1 : ℝ)) = (2 / (1 - r)) • (linearContraction r - r • id) := by
        ext y
        simp only [Pi.smul_apply, Pi.sub_apply, id_eq, linearContraction_apply, smul_eq_mul]
        field_simp [h1mr]
        ring
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hg₁ (Submodule.smul_mem _ r hg₀))
    fin_cases i
    · dsimp only
      exact hone
    · dsimp only
      have heq : (fun y : ℝ ↦ contractionBasis2 y ⟨1, by omega⟩) =
          id - (1 / 2 : ℝ) • fun _ ↦ (1 : ℝ) := by
        ext y
        simp only [Pi.sub_apply, id_eq, Pi.smul_apply, smul_eq_mul, mul_one]
        rfl
      rw [SetLike.mem_coe, heq]
      exact Submodule.sub_mem _ hg₀ (Submodule.smul_mem _ (1 / 2) hone)

/-- **Appendix J rank-2 saturation**: in the 2-dimensional affine basis `contractionBasis2`,
`contractionReadout2` achieves zero training readout error (`readoutSqLoss = 0`) and **zero**
held-out state-prediction residual $\rho_x(K, f_r) = 0$ on every evaluation batch $x$ (with
strictly positive denominator whenever some $f_r(x_t) \ne 0$). -/
theorem statePredictionResidual_linearContraction_eq_zero {T : ℕ} (r : ℝ) (x : Fin T → ℝ) :
    readoutSqLoss contractionBasis2 x contractionReadout2 = 0 ∧
      statePredictionResidual contractionBasis2 (contractionKoopman2 r)
        (linearContraction r) x contractionReadout2 = 0 ∧
      ((∃ t : Fin T, linearContraction r (x t) ≠ 0) →
        0 < ∑ t : Fin T, linearContraction r (x t) ^ 2) := by
  have hread : readoutSqLoss contractionBasis2 x contractionReadout2 = 0 := by
    simp [readoutSqLoss_def, contractionReadout2_def, contractionBasis2_def]
  have hpred : statePredictionResidual contractionBasis2 (contractionKoopman2 r)
      (linearContraction r) x contractionReadout2 = 0 := by
    rw [statePredictionResidual_def]
    simp only [← contractionBasis2_linearContraction,
      dotProduct_contractionReadout2_contractionBasis2, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_div]
  refine ⟨hread, hpred, ?_⟩
  rintro ⟨t₀, ht₀⟩
  exact lt_of_lt_of_le (sq_pos_of_ne_zero ht₀)
    (Finset.single_le_sum (f := fun t : Fin T ↦ linearContraction r (x t) ^ 2)
      (fun t _ ↦ sq_nonneg _) (Finset.mem_univ t₀))

end KrylovAndDiagnostics

end Papers.arxiv_2607_04493
