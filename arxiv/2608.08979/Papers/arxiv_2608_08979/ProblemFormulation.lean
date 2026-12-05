module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspar Robert, Gianluca Bianchin, "Direct
   Search Methods for Online Nonconvex Optimization Under Inexact Bandit Feedback",
   arXiv:2608.08979, https://arxiv.org/abs/2608.08979. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08979/README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Problem Formulation, Drift, and Inexact Oracle Models

Formalization of Section 2 of
*Direct Search Methods for Online Nonconvex Optimization Under Inexact Bandit Feedback*
(`arXiv:2608.08979`):

* One-step objective drift `d_t = sup_u |Φ_{t+1}(u) - Φ_t(u)|` and cumulative drift
  `D_T = ∑_{t=0}^{T-1} d_t` (`\eqref{eq:objective_drift}`).
* One-step oracle error `b_t = sup_u |Φ̃_t(u) - Φ_t(u)|` and cumulative oracle error
  `B_T = ∑_{t=0}^{T-1} b_t` (`\eqref{as:inexact_oracle}`).
* Illustrative drift models (Example 2.2, unlabelled in Section 2), including a counterexample
  witness satisfying Assumption 2.1 whose unconstrained drift on `ℝ^p`
  for non-constant linear perturbations is unbounded above (`README.md#formalization-notes`),
  together with its
  bounded-domain repair.
* Illustrative oracle-error models (Example 2.3):
  smoothing oracle, transient feedback oracle, and adversarial corruption.

## Main declarations

* `Papers.arxiv_2608_08979.oneStepDrift`, `Papers.arxiv_2608_08979.cumDrift`.
* `Papers.arxiv_2608_08979.oracleError`, `Papers.arxiv_2608_08979.cumOracleError`.
* `Papers.arxiv_2608_08979.oneStepDrift_exogenous_le`,
  `Papers.arxiv_2608_08979.not_bddAbove_linear_perturbation`,
  `Papers.arxiv_2608_08979.linear_perturbation_counterexample_witness`,
  `Papers.arxiv_2608_08979.boundedDomainDrift_linear_perturbation_le`,
  `Papers.arxiv_2608_08979.oneStepDrift_moving_minimizer_le`: Example 2.2.
* `Papers.arxiv_2608_08979.oracleError_smoothing_le`,
  `Papers.arxiv_2608_08979.oracleError_adversarial_le`: Example 2.3.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2608_08979

/-! ### Temporal Drift and Inexact Oracle Errors -/

section DriftAndOracle

variable {E : Type*}

/-- One-step temporal drift `d_t = sup_{u} |Φ_{t+1}(u) - Φ_t(u)|`, used together with
`BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|)`. -/
def oneStepDrift (Φ : ℕ → E → ℝ) (t : ℕ) : ℝ :=
  sSup (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|)

/-- Defining formula for `oneStepDrift`. -/
theorem oneStepDrift_def (Φ : ℕ → E → ℝ) (t : ℕ) :
    oneStepDrift Φ t = sSup (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|) := rfl

/-- Pointwise bound on `|Φ (t + 1) u - Φ t u|` by `oneStepDrift Φ t` when bounded above. -/
theorem abs_sub_le_oneStepDrift {Φ : ℕ → E → ℝ} {t : ℕ}
    (hbdd : BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|)) (u : E) :
    |Φ (t + 1) u - Φ t u| ≤ oneStepDrift Φ t :=
  le_csSup hbdd ⟨u, rfl⟩

/-- Nonnegativity of `oneStepDrift Φ t` when `E` is nonempty. -/
theorem oneStepDrift_nonneg [Nonempty E] (Φ : ℕ → E → ℝ) (t : ℕ) :
    0 ≤ oneStepDrift Φ t := by
  obtain ⟨u⟩ := ‹Nonempty E›
  exact Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)

/-- Cumulative temporal drift `D_T = ∑_{t=0}^{T-1} d_t`. -/
def cumDrift (Φ : ℕ → E → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, oneStepDrift Φ t

/-- Defining formula for `cumDrift`. -/
theorem cumDrift_def (Φ : ℕ → E → ℝ) (T : ℕ) :
    cumDrift Φ T = ∑ t ∈ Finset.range T, oneStepDrift Φ t := rfl

/-- Nonnegativity of `cumDrift Φ T`. -/
theorem cumDrift_nonneg [Nonempty E] (Φ : ℕ → E → ℝ) (T : ℕ) :
    0 ≤ cumDrift Φ T :=
  Finset.sum_nonneg fun t _ ↦ oneStepDrift_nonneg Φ t

/-- If `Φ` is time-invariant (`∀ t u, Φ (t + 1) u = Φ t u`), `oneStepDrift Φ t = 0`. -/
theorem oneStepDrift_eq_zero_of_const [Nonempty E] {Φ : ℕ → E → ℝ}
    (hconst : ∀ t u, Φ (t + 1) u = Φ t u) (t : ℕ) :
    oneStepDrift Φ t = 0 := by
  have hrange : (Set.range fun u : E ↦ |Φ (t + 1) u - Φ t u|) = {0} := by
    ext x
    simp [hconst]
  rw [oneStepDrift_def, hrange, csSup_singleton]

/-- If `Φ` is time-invariant, `cumDrift Φ T = 0`. -/
theorem cumDrift_eq_zero_of_const [Nonempty E] {Φ : ℕ → E → ℝ}
    (hconst : ∀ t u, Φ (t + 1) u = Φ t u) (T : ℕ) :
    cumDrift Φ T = 0 := by
  simp [cumDrift_def, oneStepDrift_eq_zero_of_const hconst]

/-- One-step uniform oracle error `b_t = sup_u |Φ̃_t(u) - Φ_t(u)|`, used together with
`BddAbove (Set.range fun u ↦ |Φtilde t u - Φ t u|)`. -/
def oracleError (Φ Φtilde : ℕ → E → ℝ) (t : ℕ) : ℝ :=
  sSup (Set.range fun u ↦ |Φtilde t u - Φ t u|)

/-- Defining formula for `oracleError`. -/
theorem oracleError_def (Φ Φtilde : ℕ → E → ℝ) (t : ℕ) :
    oracleError Φ Φtilde t = sSup (Set.range fun u ↦ |Φtilde t u - Φ t u|) := rfl

/-- Pointwise bound on `|Φtilde t u - Φ t u|` by `oracleError Φ Φtilde t` when bounded above. -/
theorem abs_oracle_sub_le_oracleError {Φ Φtilde : ℕ → E → ℝ} {t : ℕ}
    (hbdd : BddAbove (Set.range fun u ↦ |Φtilde t u - Φ t u|)) (u : E) :
    |Φtilde t u - Φ t u| ≤ oracleError Φ Φtilde t :=
  le_csSup hbdd ⟨u, rfl⟩

/-- Nonnegativity of `oracleError Φ Φtilde t`. -/
theorem oracleError_nonneg (Φ Φtilde : ℕ → E → ℝ) (t : ℕ) :
    0 ≤ oracleError Φ Φtilde t :=
  Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)

/-- Cumulative oracle error `B_T = ∑_{t=0}^{T-1} b_t`. -/
def cumOracleError (Φ Φtilde : ℕ → E → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, oracleError Φ Φtilde t

/-- Defining formula for `cumOracleError`. -/
theorem cumOracleError_def (Φ Φtilde : ℕ → E → ℝ) (T : ℕ) :
    cumOracleError Φ Φtilde T = ∑ t ∈ Finset.range T, oracleError Φ Φtilde t := rfl

/-- Nonnegativity of `cumOracleError Φ Φtilde T`. -/
theorem cumOracleError_nonneg (Φ Φtilde : ℕ → E → ℝ) (T : ℕ) :
    0 ≤ cumOracleError Φ Φtilde T :=
  Finset.sum_nonneg fun t _ ↦ oracleError_nonneg Φ Φtilde t

/-- For an exact oracle (`Φtilde = Φ`), `oracleError Φ Φ t = 0`. -/
theorem oracleError_self [Nonempty E] (Φ : ℕ → E → ℝ) (t : ℕ) :
    oracleError Φ Φ t = 0 := by
  have hrange : (Set.range fun u : E ↦ |Φ t u - Φ t u|) = {0} := by
    ext x; simp
  rw [oracleError_def, hrange, csSup_singleton]

/-- For an exact oracle (`Φtilde = Φ`), `cumOracleError Φ Φ T = 0`. -/
theorem cumOracleError_self [Nonempty E] (Φ : ℕ → E → ℝ) (T : ℕ) :
    cumOracleError Φ Φ T = 0 := by
  simp [cumOracleError_def, oracleError_self]

end DriftAndOracle

/-! ### Illustrative Drift Models (Example 2.2) -/

section IllustrativeDrift

/-- Exogenous signal `Φ_t(u) = Ψ(u, w_t)` with `Ψ` `L_{Ψ,w}`-Lipschitz in its second argument
satisfies `d_t ≤ L_{Ψ,w} ‖w_{t+1} - w_t‖`. -/
theorem oneStepDrift_exogenous_le {E W : Type*} [Nonempty E] [NormedAddCommGroup W]
    {Ψ : E → W → ℝ} {w : ℕ → W} {LΨw : ℝ}
    (hLip : ∀ u w₁ w₂, |Ψ u w₁ - Ψ u w₂| ≤ LΨw * ‖w₁ - w₂‖) (t : ℕ) :
    BddAbove (Set.range fun u ↦ |Ψ u (w (t + 1)) - Ψ u (w t)|) ∧
      oneStepDrift (fun s u ↦ Ψ u (w s)) t ≤ LΨw * ‖w (t + 1) - w t‖ := by
  have hbdd : BddAbove (Set.range fun u ↦ |Ψ u (w (t + 1)) - Ψ u (w t)|) :=
    ⟨LΨw * ‖w (t + 1) - w t‖, Set.forall_mem_range.mpr fun u ↦ hLip u (w (t + 1)) (w t)⟩
  refine ⟨hbdd, csSup_le (Set.range_nonempty _) ?_⟩
  rintro _ ⟨u, rfl⟩
  exact hLip u (w (t + 1)) (w t)

/-- Unbounded drift counterexample for time-varying linear perturbations: for
`Φ_t(u) = Φ₀(u) + ⟪a_t, u⟫` on a real inner product space, whenever `a (t + 1) ≠ a t`, the set of
pointwise drift differences `|Φ_{t+1}(u) - Φ_t(u)|` is not bounded above. -/
theorem not_bddAbove_linear_perturbation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Φ₀ : E → ℝ) {a : ℕ → E} {t : ℕ} (hne : a (t + 1) ≠ a t) :
    ¬ BddAbove (Set.range fun u : E ↦ |(Φ₀ u + ⟪a (t + 1), u⟫) - (Φ₀ u + ⟪a t, u⟫)|) := by
  intro ⟨M, hM⟩
  let d : E := a (t + 1) - a t
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  let c : ℝ := (|M| + 1) / ‖d‖ ^ 2
  have hc_pos : 0 < c := by positivity
  have hmem := hM ⟨c • d, rfl⟩
  have heval : |(Φ₀ (c • d) + ⟪a (t + 1), c • d⟫) - (Φ₀ (c • d) + ⟪a t, c • d⟫)| = |M| + 1 := by
    have hsub : (Φ₀ (c • d) + ⟪a (t + 1), c • d⟫) - (Φ₀ (c • d) + ⟪a t, c • d⟫) =
        ⟪d, c • d⟫ := by
      dsimp only [d]
      rw [inner_sub_left]
      ring
    rw [hsub, real_inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp only [c]
    rw [div_mul_cancel₀ _ hd_pos.ne', abs_of_pos (by positivity)]
  linarith [le_abs_self M]

/-- Concrete witness on `EuclideanSpace ℝ (Fin p)` (`p ≥ 1`) satisfying uniform smoothness
(`HasLipschitzGrad 1`) and uniform lower boundedness (`≥ -1 / 2`) while failing finite unconstrained
one-step drift for the time-varying linear perturbation `Φ_t(u) = ‖u‖^2 / 2 + ⟪a_t, u⟫`. -/
theorem linear_perturbation_counterexample_witness (p : ℕ) [NeZero p] :
    let a : ℕ → EuclideanSpace ℝ (Fin p) := fun t ↦ if t = 0 then 0 else EuclideanSpace.single 0 1
    let Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ := fun t u ↦ ‖u‖ ^ 2 / 2 + ⟪a t, u⟫
    let gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun t u ↦ u + a t
    (∀ t, TauCeti.HasLipschitzGrad 1 (Φ t) (gradΦ t)) ∧
      (∀ t u, (-1 / 2 : ℝ) ≤ Φ t u) ∧
      a 1 ≠ a 0 ∧
      ¬ BddAbove (Set.range fun u : EuclideanSpace ℝ (Fin p) ↦ |Φ 1 u - Φ 0 u|) := by
  intro a Φ gradΦ
  have hSmooth : ∀ t, TauCeti.HasLipschitzGrad 1 (Φ t) (gradΦ t) := fun t ↦ by
    refine ⟨zero_le_one, fun u ↦ ?_, fun u₁ u₂ ↦ ?_⟩
    · have hf1 := (TauCeti.hasLipschitzGrad_half_norm_sq
        (E := EuclideanSpace ℝ (Fin p))).hasFDerivAt u
      have hf2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪a t, x⟫)
          (innerSL ℝ (a t)) u := (innerSL ℝ (a t)).hasFDerivAt
      have hadd := hf1.add hf2
      refine hadd.congr_fderiv ?_
      ext x
      simp [gradΦ, real_inner_comm]
    · have hsub : gradΦ t u₁ - gradΦ t u₂ = u₁ - u₂ := by
        dsimp only [gradΦ]
        abel
      rw [hsub, one_mul]
  have ha_norm : ∀ t, ‖a t‖ ≤ 1 := fun t ↦ by
    dsimp only [a]
    split_ifs
    · simp
    · rw [PiLp.norm_single, norm_one]
  have hLow : ∀ t u, (-1 / 2 : ℝ) ≤ Φ t u := fun t u ↦ by
    dsimp only [Φ]
    have hcs : -⟪a t, u⟫ ≤ ‖a t‖ * ‖u‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm (a t) u)
    have hnorm : ‖a t‖ * ‖u‖ ≤ ‖u‖ := by
      simpa using mul_le_mul_of_nonneg_right (ha_norm t) (norm_nonneg u)
    have hsq : 0 ≤ (‖u‖ - 1) ^ 2 / 2 := by positivity
    linarith
  have hne : a 1 ≠ a 0 := by
    intro heq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z 0) heq
    simp [a] at h0
  exact ⟨hSmooth, hLow, hne, not_bddAbove_linear_perturbation (fun u ↦ ‖u‖ ^ 2 / 2) hne⟩

/-- Bounded-domain repair for time-varying linear perturbations: restricting `u` to
`Metric.closedBall 0 R` (`0 ≤ R`) gives
`sup_{‖u‖ ≤ R} |(Φ₀(u) + ⟪a_{t+1}, u⟫) - (Φ₀(u) + ⟪a_t, u⟫)| ≤ R * ‖a_{t+1} - a_t‖`. -/
theorem boundedDomainDrift_linear_perturbation_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Φ₀ : E → ℝ) (a : ℕ → E) (t : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    sSup ((fun u : E ↦ |(Φ₀ u + ⟪a (t + 1), u⟫) - (Φ₀ u + ⟪a t, u⟫)|) ''
        Metric.closedBall 0 R) ≤ R * ‖a (t + 1) - a t‖ := by
  refine csSup_le ⟨0, ⟨0, Metric.mem_closedBall_self hR, by simp⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  have hsub : (Φ₀ u + ⟪a (t + 1), u⟫) - (Φ₀ u + ⟪a t, u⟫) = ⟪a (t + 1) - a t, u⟫ := by
    rw [inner_sub_left]; ring
  dsimp only
  rw [hsub]
  have hcs := abs_real_inner_le_norm (a (t + 1) - a t) u
  have hu_norm : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  calc
    |⟪a (t + 1) - a t, u⟫| ≤ ‖a (t + 1) - a t‖ * ‖u‖ := hcs
    _ ≤ ‖a (t + 1) - a t‖ * R := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
    _ = R * ‖a (t + 1) - a t‖ := mul_comm _ _

/-- Moving minimizer objective `Φ_t(u) = φ(u - u_t^⋆)` with `L_φ`-Lipschitz `φ` satisfies
`d_t ≤ L_φ ‖u_{t+1}^⋆ - u_t^⋆‖`. -/
theorem oneStepDrift_moving_minimizer_le {E : Type*} [NormedAddCommGroup E] [Nonempty E]
    {φ : E → ℝ} {uStar : ℕ → E} {Lφ : ℝ}
    (hLip : ∀ x y, |φ x - φ y| ≤ Lφ * ‖x - y‖) (t : ℕ) :
    BddAbove (Set.range fun u ↦ |φ (u - uStar (t + 1)) - φ (u - uStar t)|) ∧
      oneStepDrift (fun s u ↦ φ (u - uStar s)) t ≤ Lφ * ‖uStar (t + 1) - uStar t‖ := by
  have hpt : ∀ u : E, |φ (u - uStar (t + 1)) - φ (u - uStar t)| ≤
      Lφ * ‖uStar (t + 1) - uStar t‖ := fun u ↦ by
    have h := hLip (u - uStar (t + 1)) (u - uStar t)
    have hsub : (u - uStar (t + 1)) - (u - uStar t) = -(uStar (t + 1) - uStar t) := by abel
    rwa [hsub, norm_neg] at h
  refine ⟨⟨Lφ * ‖uStar (t + 1) - uStar t‖, Set.forall_mem_range.mpr hpt⟩, ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩
  exact hpt u

end IllustrativeDrift

/-! ### Illustrative Oracle-Error Models (Example 2.3) -/

section IllustrativeOracles

/-- Gradient-free smoothing oracle `Φ̃_t(u) = ∫ v, Φ_t(u + δ • v) ∂μ` when `Φ_t` is `L`-Lipschitz
and `δ ≥ 0` satisfies `b_t ≤ L * δ * ∫ v, ‖v‖ ∂μ`. -/
theorem oracleError_smoothing_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {Φ : ℕ → E → ℝ} {L δ : ℝ} (hδ : 0 ≤ δ) (hIntNorm : Integrable (fun v : E ↦ ‖v‖) μ)
    (t : ℕ) (hLip : ∀ x y, |Φ t x - Φ t y| ≤ L * ‖x - y‖)
    (hIntShift : ∀ u, Integrable (fun v : E ↦ Φ t (u + δ • v)) μ) :
    let Φtilde : ℕ → E → ℝ := fun s u ↦ ∫ v, Φ s (u + δ • v) ∂μ
    BddAbove (Set.range fun u ↦ |Φtilde t u - Φ t u|) ∧
      oracleError Φ Φtilde t ≤ L * δ * ∫ v, ‖v‖ ∂μ := by
  intro Φtilde
  have hpt : ∀ u : E, |Φtilde t u - Φ t u| ≤ L * δ * ∫ v, ‖v‖ ∂μ := fun u ↦ by
    have hsub : Φtilde t u - Φ t u = ∫ v, (Φ t (u + δ • v) - Φ t u) ∂μ := by
      dsimp only [Φtilde]
      rw [integral_sub (hIntShift u) (integrable_const _), integral_const, probReal_univ,
        one_smul]
    rw [hsub]
    calc
      |∫ v, (Φ t (u + δ • v) - Φ t u) ∂μ|
          ≤ ∫ v, |Φ t (u + δ • v) - Φ t u| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ v, (L * δ) * ‖v‖ ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (hIntNorm.const_mul _) (ae_of_all _ fun v ↦ ?_)
        have h := hLip (u + δ • v) u
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ] at h
        linarith
      _ = L * δ * ∫ v, ‖v‖ ∂μ := integral_const_mul _ _
  refine ⟨⟨L * δ * ∫ v, ‖v‖ ∂μ, Set.forall_mem_range.mpr hpt⟩, ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩
  exact hpt u

/-- Adversarial oracle corruption `Φ̃_t(u) = Φ_t(u) + Δ_t(u)` with `|Δ_t(u)| ≤ β_t` satisfies
`b_t ≤ β_t`. -/
theorem oracleError_adversarial_le {E : Type*} [Nonempty E]
    (Φ Δ : ℕ → E → ℝ) {β : ℕ → ℝ} (hΔ : ∀ t u, |Δ t u| ≤ β t) (t : ℕ) :
    BddAbove (Set.range fun u ↦ |(Φ t u + Δ t u) - Φ t u|) ∧
      oracleError Φ (fun s u ↦ Φ s u + Δ s u) t ≤ β t := by
  have hpt : ∀ u : E, |(Φ t u + Δ t u) - Φ t u| ≤ β t := fun u ↦ by
    simpa [add_sub_cancel_left] using hΔ t u
  refine ⟨⟨β t, Set.forall_mem_range.mpr hpt⟩, ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩
  exact hpt u

end IllustrativeOracles

end Papers.arxiv_2608_08979

end
