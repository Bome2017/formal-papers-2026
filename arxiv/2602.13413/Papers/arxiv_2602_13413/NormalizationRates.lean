module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, James Demmel, Javad Lavaei,
   "Why is Normalization Preferred? A Worst-Case Complexity Theory for Stochastically
   Preconditioned SGD under Heavy-Tailed Noise", arXiv:2602.13413 (v1),
   https://arxiv.org/abs/2602.13413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13413.Normalization

/-!
# Worst-Case Convergence Rates for Normalized Stochastically Preconditioned SGD

This module formalizes the worst-case first-order stationarity convergence rates for Algorithm 1
(SPSGD with step normalization and momentum) under heavy-tailed `p`-BCM gradient noise and
bounded-condition-number stochastic preconditioners in both the parameter-known and
parameter-unknown hyperparameter regimes for `arXiv:2602.13413v1` (*Why is Normalization
Preferred? A Worst-Case Complexity Theory for Stochastically Preconditioned SGD under Heavy-Tailed
Noise*, Yuchen Fang, James Demmel, and Javad Lavaei), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_13413.spsgd_known_params_rate`: worst-case first-order stationarity rate
  `O((Δ L)^(1/2) / T^(1/2) + σ / T^((p - 1)/(2p - 1)) + (Δ L)^((p - 1)/(3p - 2)) σ^(p/(3p - 2))`
  `/ T^((p - 1)/(3p - 2)))` when problem parameters are known (explicit factor `8 √κ_D`).
* `Papers.arxiv_2602_13413.spsgd_unknown_params_rate`: worst-case first-order stationarity rate
  `O((Δ + L) / T^(1/4) + σ / T^((p - 1)/(2p)))` when problem parameters are unknown (explicit
  factor `6 √κ_D`).

## Source correspondence

* `sec/3_algo_design.tex` (`arXiv:2602.13413v1`): `\label{thm:full-main}` (lines 70–81),
  `\label{thm:none-main}` (lines 98–108).
* `sec/appendix_B.tex` (`arXiv:2602.13413v1`): proofs of `\label{thm:full-main}` (lines 101–116)
  and `\label{thm:none-main}` (lines 119–124).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_13413

open Filter Finset Function Matrix MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

section MainConvergenceRates

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
private lemma spsgdIterates_zero_stepsize (x₁ : EuclideanSpace ℝ ι) (θ : ℝ)
    (gBar : ℕ → Ω → EuclideanSpace ℝ ι) (D : ℕ → Ω → Matrix ι ι ℝ) (k : ℕ) (ω : Ω) :
    spsgdIterates x₁ θ 0 gBar D k ω = x₁ := by
  induction k with
  | zero => exact spsgdIterates_zero x₁ θ 0 gBar D ω
  | succ n ih =>
    cases n with
    | zero =>
      rw [Nat.zero_add]
      exact spsgdIterates_one x₁ θ 0 gBar D ω
    | succ m =>
      rw [spsgdIterates_succ_of_pos x₁ θ 0 gBar D (Nat.succ_pos m) ω, ih,
        spsgdNormStep_def, zero_div, zero_smul, sub_zero]

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hnn : 0 ≤ Real.sqrt a + Real.sqrt b := add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have hprod : 0 ≤ 2 * (Real.sqrt a * Real.sqrt b) := by positivity
  calc
    a + b ≤ a + b + 2 * (Real.sqrt a * Real.sqrt b) := le_add_of_nonneg_right hprod
    _ = (Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2 + 2 * (Real.sqrt a * Real.sqrt b) := by
        rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ = (Real.sqrt a + Real.sqrt b) ^ 2 := by ring

/-- Parameter-known worst-case convergence rate for normalized SPSGD under heavy-tailed `p`-BCM
noise and bounded-condition-number stochastic preconditioners:
`T⁻¹ ∑_{k=1}^T 𝔼[‖∇f(x_k)‖] ≤ 8 √κ_D ((Δ L)^(1/2) / T^(1/2) + σ / T^((p - 1)/(2p - 1))`
`+ (Δ L)^((p - 1)/(3p - 2)) σ^(p/(3p - 2)) / T^((p - 1)/(3p - 2)))`. -/
theorem spsgd_known_params_rate {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ ι → ℝ} {L p σ κ_D : ℝ}
    (hbdd : BddBelow (Set.range f)) (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) {x₁ : EuclideanSpace ℝ ι}
    {gBar : ℕ → Ω → EuclideanSpace ℝ ι} {D : ℕ → Ω → Matrix ι ι ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hPBCM : IsFilteredPBCM μ ℱ f
      (spsgdIterates x₁ (knownParamMomentum (initGap f x₁) L σ p T)
        (knownParamStepsize (initGap f x₁) L
          (knownParamMomentum (initGap f x₁) L σ p T) T) gBar D)
      gBar p σ T)
    (hD : IsBoundedCondPrecond ℱ D κ_D T) :
    (1 / (T : ℝ)) * ∑ k ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (spsgdIterates x₁
          (knownParamMomentum (initGap f x₁) L σ p T)
          (knownParamStepsize (initGap f x₁) L
            (knownParamMomentum (initGap f x₁) L σ p T) T)
          gBar D k ω)‖ ∂μ ≤
      8 * Real.sqrt κ_D *
        ((initGap f x₁ * L) ^ (1 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) +
          σ / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) +
          (initGap f x₁ * L) ^ ((p - 1) / (3 * p - 2)) * σ ^ (p / (3 * p - 2)) /
            (T : ℝ) ^ ((p - 1) / (3 * p - 2))) := by
  obtain ⟨hp₁, hp₂, hσ, _⟩ := isFilteredPBCM_iff.mp hPBCM
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hT_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hΔ_nn : 0 ≤ initGap f x₁ := initGap_nonneg hbdd x₁
  rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
  · have hη0 : knownParamStepsize (initGap f x₁) L
        (knownParamMomentum (initGap f x₁) L σ p T) T = 0 := by
      rw [knownParamStepsize_def, ← hΔ0, mul_zero, zero_div, Real.sqrt_zero]
    have hg0 : gradient f x₁ = 0 := gradient_eq_zero_of_initGap_eq_zero hbdd hsmooth hΔ0.symm
    have hlhs : (1 / (T : ℝ)) * ∑ k ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (spsgdIterates x₁
          (knownParamMomentum (initGap f x₁) L σ p T)
          (knownParamStepsize (initGap f x₁) L
            (knownParamMomentum (initGap f x₁) L σ p T) T)
          gBar D k ω)‖ ∂μ = 0 := by
      rw [hη0]
      simp [spsgdIterates_zero_stepsize, hg0]
    rw [hlhs]
    have hΔL_nn : 0 ≤ initGap f x₁ * L := mul_nonneg hΔ_nn hL.le
    positivity
  · rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · have hθ0 : knownParamMomentum (initGap f x₁) L 0 p T = 0 :=
        knownParamMomentum_zero_sigma _ _ _ _
      set η := knownParamStepsize (initGap f x₁) L 0 T
      have hη_eq : η = Real.sqrt (initGap f x₁ / (L * (T : ℝ))) := by
        simp [η]
      have hη_pos : 0 < η := by
        rw [hη_eq]; exact Real.sqrt_pos.mpr (div_pos hΔ_pos (mul_pos hL hT_pos))
      have hacc := spsgd_accumulated_grad_bound hbdd hsmooth le_rfl zero_lt_one hη_pos hT
        (by simpa only [hθ0] using hPBCM) hD
      rw [hθ0]
      have hdiv := mul_le_mul_of_nonneg_left hacc (by positivity : 0 ≤ 1 / (T : ℝ))
      refine hdiv.trans ?_
      have hη_sq : η ^ 2 = initGap f x₁ / (L * (T : ℝ)) := by
        rw [hη_eq, Real.sq_sqrt (div_nonneg hΔ_pos.le (mul_pos hL hT_pos).le)]
      have hbal : initGap f x₁ / η = η * L * (T : ℝ) := by
        apply mul_right_cancel₀ hη_pos.ne'
        rw [div_mul_cancel₀ _ hη_pos.ne']
        calc
          initGap f x₁ = (initGap f x₁ / (L * (T : ℝ))) * (L * (T : ℝ)) := by
            rw [div_mul_cancel₀ _ (mul_pos hL hT_pos).ne']
          _ = η ^ 2 * (L * (T : ℝ)) := by rw [← hη_sq]
          _ = (η * L * (T : ℝ)) * η := by ring
      have hrate : η * L = (initGap f x₁ * L) ^ (1 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) := by
        rw [hη_eq]
        conv_lhs => arg 2; rw [← Real.sqrt_sq hL.le]
        rw [← Real.sqrt_mul (div_nonneg hΔ_pos.le (mul_pos hL hT_pos).le)]
        have h1 : initGap f x₁ / (L * (T : ℝ)) * L ^ 2 = initGap f x₁ * L / (T : ℝ) := by
          field_simp [hL.ne', hT_pos.ne']
        rw [h1, Real.sqrt_div (mul_nonneg hΔ_pos.le hL.le), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      have h3p2 : 0 < p / (3 * p - 2) := div_pos (zero_lt_one.trans hp₁) (by linarith)
      have hbrack :
          (1 / (T : ℝ)) * (Real.sqrt κ_D *
            (initGap f x₁ / η + 2 * 0 / (1 - 0) +
              (2 : ℝ) ^ (2 / p) * 0 * (1 - 0) ^ (1 - 1 / p) * (T : ℝ) +
              2 * η * L * (T : ℝ) / (1 - 0))) =
            3 * Real.sqrt κ_D * ((initGap f x₁ * L) ^ (1 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [hbal]
        calc
          (1 / (T : ℝ)) * (Real.sqrt κ_D *
              (η * L * (T : ℝ) + 2 * 0 / (1 - 0) +
                (2 : ℝ) ^ (2 / p) * 0 * (1 - 0) ^ (1 - 1 / p) * (T : ℝ) +
                2 * η * L * (T : ℝ) / (1 - 0)))
            = 3 * Real.sqrt κ_D * (η * L) := by field_simp [hT_pos.ne']; ring
          _ = 3 * Real.sqrt κ_D *
              ((initGap f x₁ * L) ^ (1 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ)) := by rw [hrate]
      rw [hbrack, Real.zero_rpow h3p2.ne', mul_zero, zero_div, add_zero, zero_div, add_zero]
      have hnn : 0 ≤ Real.sqrt κ_D *
          ((initGap f x₁ * L) ^ (1 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ)) := by positivity
      linarith
    · set Δ := initGap f x₁
      set θ := knownParamMomentum Δ L σ p T
      set η := knownParamStepsize Δ L θ T
      have hp_pos : 0 < p := zero_lt_one.trans hp₁
      have h2p1_pos : 0 < 2 * p - 1 := by linarith
      have h3p2_pos : 0 < 3 * p - 2 := by linarith
      set A := Δ * L / (σ ^ 2 * (T : ℝ))
      have hA_pos : 0 < A := div_pos (mul_pos hΔ_pos hL) (mul_pos (sq_pos_of_pos hσ_pos) hT_pos)
      set V := A ^ (p / (3 * p - 2))
      set U := (T : ℝ) ^ (-p / (2 * p - 1))
      have hV_pos : 0 < V := Real.rpow_pos_of_pos hA_pos _
      have hU_pos : 0 < U := Real.rpow_pos_of_pos hT_pos _
      set M := max V U
      have hM_pos : 0 < M := lt_max_of_lt_left hV_pos
      have hθ_eq : θ = 1 - min 1 M := knownParamMomentum_of_pos Δ L hσ_pos p T
      have hsub_eq : 1 - θ = min 1 M := by linarith
      have hθ₀ : 0 ≤ θ := by rw [hθ_eq]; linarith [min_le_left 1 M]
      have hsub_pos : 0 < 1 - θ := by rw [hsub_eq]; exact lt_min zero_lt_one hM_pos
      have hθ₁ : θ < 1 := by linarith
      have hη_pos : 0 < η := by
        dsimp only [η]
        rw [knownParamStepsize_def]
        exact Real.sqrt_pos.mpr (div_pos (mul_pos hsub_pos hΔ_pos) (mul_pos hL hT_pos))
      have hacc := spsgd_accumulated_grad_bound hbdd hsmooth hθ₀ hθ₁ hη_pos hT hPBCM hD
      have hdiv := mul_le_mul_of_nonneg_left hacc (by positivity : 0 ≤ 1 / (T : ℝ))
      refine hdiv.trans ?_
      have hinv_sub_le : 1 / (1 - θ) ≤ 1 + 1 / M := by
        rw [hsub_eq]
        rcases le_total 1 M with h1M | hM1
        · rw [min_eq_left h1M, div_one]
          linarith [div_pos zero_lt_one hM_pos]
        · rw [min_eq_right hM1]
          linarith
      have hinv_sub_V : 1 / (1 - θ) ≤ 1 + 1 / V :=
        hinv_sub_le.trans (add_le_add le_rfl
          (div_le_div_of_nonneg_left zero_le_one hV_pos (le_max_left V U)))
      have hinv_sub_U : 1 / (1 - θ) ≤ 1 + 1 / U :=
        hinv_sub_le.trans (add_le_add le_rfl
          (div_le_div_of_nonneg_left zero_le_one hU_pos (le_max_right V U)))
      have hU_le_one : U ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hT_one
          (div_nonpos_of_nonpos_of_nonneg (by linarith) h2p1_pos.le)
      have hone_le_inv_U : 1 ≤ 1 / U := (one_le_div hU_pos).mpr hU_le_one
      have hη_sq : η ^ 2 = (1 - θ) * Δ / (L * (T : ℝ)) := by
        dsimp only [η]
        rw [knownParamStepsize_def,
          Real.sq_sqrt (div_nonneg (mul_nonneg hsub_pos.le hΔ_pos.le) (mul_pos hL hT_pos).le)]
      have hbal : Δ / η + 2 * η * L * (T : ℝ) / (1 - θ) =
          3 * Real.sqrt (Δ * L * (T : ℝ) / (1 - θ)) := by
        have h1 : Δ / η = η * L * (T : ℝ) / (1 - θ) := by
          apply mul_right_cancel₀ hη_pos.ne'
          rw [div_mul_cancel₀ _ hη_pos.ne']
          have h2 : (η * L * (T : ℝ) / (1 - θ)) * η =
              η ^ 2 * (L * (T : ℝ)) / (1 - θ) := by ring
          rw [h2, hη_sq]
          field_simp [(mul_pos hL hT_pos).ne', hsub_pos.ne']
        have hsq_term : (η * L * (T : ℝ) / (1 - θ)) ^ 2 = Δ * L * (T : ℝ) / (1 - θ) := by
          rw [div_pow, mul_pow, mul_pow, hη_sq]
          field_simp [hL.ne', hT_pos.ne', hsub_pos.ne']
        have hsqrt_term : η * L * (T : ℝ) / (1 - θ) =
            Real.sqrt (Δ * L * (T : ℝ) / (1 - θ)) := by
          rw [← hsq_term, Real.sqrt_sq (by positivity)]
        have h2_eq : 2 * η * L * (T : ℝ) / (1 - θ) = 2 * (η * L * (T : ℝ) / (1 - θ)) := by ring
        rw [h1, h2_eq, hsqrt_term]; ring
      -- Bound Term A: 3 * √(Δ L T / (1 - θ)) / T
      have hterm_sqrt :
          Real.sqrt (Δ * L * (T : ℝ) / (1 - θ)) / (T : ℝ) ≤
            (Δ * L) ^ (1 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) +
              (Δ * L) ^ ((p - 1) / (3 * p - 2)) * σ ^ (p / (3 * p - 2)) /
                (T : ℝ) ^ ((p - 1) / (3 * p - 2)) := by
        have hle1 : Δ * L * (T : ℝ) / (1 - θ) ≤ Δ * L * (T : ℝ) + Δ * L * (T : ℝ) / V := by
          have hm := mul_le_mul_of_nonneg_left hinv_sub_V
            (mul_nonneg (mul_nonneg hΔ_pos.le hL.le) hT_pos.le)
          calc
            Δ * L * (T : ℝ) / (1 - θ) = Δ * L * (T : ℝ) * (1 / (1 - θ)) := by ring
            _ ≤ Δ * L * (T : ℝ) * (1 + 1 / V) := hm
            _ = Δ * L * (T : ℝ) + Δ * L * (T : ℝ) / V := by ring
        have hle2 : Real.sqrt (Δ * L * (T : ℝ) / (1 - θ)) ≤
            Real.sqrt (Δ * L * (T : ℝ)) + Real.sqrt (Δ * L * (T : ℝ) / V) :=
          (Real.sqrt_le_sqrt hle1).trans
            (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity))
        have hpart1 : Real.sqrt (Δ * L * (T : ℝ)) / (T : ℝ) =
            (Δ * L) ^ (1 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_mul (mul_nonneg hΔ_pos.le hL.le), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
          conv_lhs => arg 2; rw [← Real.rpow_one (T : ℝ)]
          rw [mul_div_assoc, ← Real.rpow_sub hT_pos]
          have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by ring
          rw [hexp, Real.rpow_neg hT_pos.le, ← div_eq_mul_inv]
        have hpart2 : Real.sqrt (Δ * L * (T : ℝ) / V) / (T : ℝ) =
            (Δ * L) ^ ((p - 1) / (3 * p - 2)) * σ ^ (p / (3 * p - 2)) /
              (T : ℝ) ^ ((p - 1) / (3 * p - 2)) := by
          have hT_sq : Real.sqrt (Δ * L * (T : ℝ) / V) / (T : ℝ) =
              Real.sqrt (σ ^ 2 * (A / V)) := by
            conv_lhs => arg 2; rw [← Real.sqrt_sq hT_pos.le]
            rw [← Real.sqrt_div (by positivity)]
            congr 1
            dsimp only [A]
            field_simp [hV_pos.ne', hT_pos.ne', hσ_pos.ne']
          have hAV : A / V = A ^ (2 * ((p - 1) / (3 * p - 2))) := by
            dsimp only [V]
            conv_lhs => arg 1; rw [← Real.rpow_one A]
            rw [← Real.rpow_sub hA_pos]
            congr 1
            apply mul_right_cancel₀ h3p2_pos.ne'
            rw [sub_mul, one_mul, div_mul_cancel₀ _ h3p2_pos.ne',
              mul_assoc, div_mul_cancel₀ _ h3p2_pos.ne']
            ring
          have hsqrt_AV : Real.sqrt (σ ^ 2 * (A / V)) =
              σ * A ^ ((p - 1) / (3 * p - 2)) := by
            rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ_pos.le, hAV, Real.sqrt_eq_rpow,
              ← Real.rpow_mul hA_pos.le]
            congr 2; ring
          rw [hT_sq, hsqrt_AV]
          dsimp only [A]
          rw [Real.div_rpow (mul_nonneg hΔ_pos.le hL.le) (by positivity),
            Real.mul_rpow (sq_nonneg σ) hT_pos.le, ← Real.rpow_natCast σ 2,
            ← Real.rpow_mul hσ_pos.le]
          have hσ_split : σ = σ ^ (p / (3 * p - 2)) *
              σ ^ (((2 : ℕ) : ℝ) * ((p - 1) / (3 * p - 2))) := by
            rw [← Real.rpow_add hσ_pos]
            have hexp : p / (3 * p - 2) + ((2 : ℕ) : ℝ) * ((p - 1) / (3 * p - 2)) = 1 := by
              push_cast
              apply mul_right_cancel₀ h3p2_pos.ne'
              rw [add_mul, mul_assoc, div_mul_cancel₀ _ h3p2_pos.ne',
                div_mul_cancel₀ _ h3p2_pos.ne', one_mul]
              ring
            rw [hexp, Real.rpow_one]
          conv_lhs => arg 1; rw [hσ_split]
          have hσ_pow_ne : σ ^ (((2 : ℕ) : ℝ) * ((p - 1) / (3 * p - 2))) ≠ 0 :=
            (Real.rpow_pos_of_pos hσ_pos _).ne'
          have hT_pow_ne : (T : ℝ) ^ ((p - 1) / (3 * p - 2)) ≠ 0 :=
            (Real.rpow_pos_of_pos hT_pos _).ne'
          field_simp [hσ_pow_ne, hT_pow_ne]
        have hdiv_le := div_le_div_of_nonneg_right hle2 hT_pos.le
        rw [add_div, hpart1, hpart2] at hdiv_le
        exact hdiv_le
      -- Bound Term B: (2 σ / (1 - θ)) / T ≤ 4 σ / T^((p - 1)/(2p - 1))
      have hterm_sig :
          (2 * σ / (1 - θ)) / (T : ℝ) ≤ 4 * σ / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := by
        have h1 : 1 / (1 - θ) ≤ 2 / U := by
          rw [show (2 : ℝ) / U = 1 / U + 1 / U by ring]
          linarith
        have h2 : 2 * σ / (1 - θ) ≤ 4 * σ / U := by
          have hm := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hσ_pos.le)
          calc
            2 * σ / (1 - θ) = (2 * σ) * (1 / (1 - θ)) := by ring
            _ ≤ (2 * σ) * (2 / U) := hm
            _ = 4 * σ / U := by ring
        have hU_T : U * (T : ℝ) = (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := by
          dsimp only [U]
          conv_lhs => arg 2; rw [← Real.rpow_one (T : ℝ)]
          rw [← Real.rpow_add hT_pos]
          congr 1
          apply mul_right_cancel₀ h2p1_pos.ne'
          rw [add_mul, div_mul_cancel₀ _ h2p1_pos.ne', div_mul_cancel₀ _ h2p1_pos.ne']
          ring
        calc
          (2 * σ / (1 - θ)) / (T : ℝ)
            ≤ (4 * σ / U) / (T : ℝ) := div_le_div_of_nonneg_right h2 hT_pos.le
          _ = 4 * σ / (U * (T : ℝ)) := div_div _ _ _
          _ = 4 * σ / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := by rw [hU_T]
      -- Bound Term C: (2^(2/p) σ (1 - θ)^(1 - 1/p) T) / T
      have hterm_noise :
          ((2 : ℝ) ^ (2 / p) * σ * (1 - θ) ^ (1 - 1 / p) * (T : ℝ)) / (T : ℝ) ≤
            4 * (σ / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) +
              (Δ * L) ^ ((p - 1) / (3 * p - 2)) * σ ^ (p / (3 * p - 2)) /
                (T : ℝ) ^ ((p - 1) / (3 * p - 2))) := by
        rw [mul_div_cancel_right₀ _ hT_pos.ne']
        have h2p_le_4 : (2 : ℝ) ^ (2 / p) ≤ 4 := by
          have hlt2 : 2 / p ≤ 2 := (div_le_iff₀ hp_pos).mpr (by linarith)
          calc
            (2 : ℝ) ^ (2 / p) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hlt2
            _ = 4 := by norm_num
        have hexp_p : 1 - 1 / p = (p - 1) / p := by field_simp [hp_pos.ne']
        have hp1_pos : 0 < (p - 1) / p := div_pos (by linarith) hp_pos
        have hM_rpow : (1 - θ) ^ (1 - 1 / p) ≤ V ^ ((p - 1) / p) + U ^ ((p - 1) / p) := by
          rw [hexp_p, hsub_eq]
          have hmin_le : (min 1 M) ^ ((p - 1) / p) ≤ M ^ ((p - 1) / p) :=
            Real.rpow_le_rpow (le_min zero_le_one hM_pos.le) (min_le_right 1 M) hp1_pos.le
          have hmax_le : M ^ ((p - 1) / p) ≤ V ^ ((p - 1) / p) + U ^ ((p - 1) / p) := by
            dsimp only [M]
            rcases le_total V U with hVU | hUV
            · rw [max_eq_right hVU]
              linarith [Real.rpow_nonneg hV_pos.le ((p - 1) / p)]
            · rw [max_eq_left hUV]
              linarith [Real.rpow_nonneg hU_pos.le ((p - 1) / p)]
          exact hmin_le.trans hmax_le
        have hU_rpow : σ * U ^ ((p - 1) / p) = σ / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := by
          dsimp only [U]
          rw [← Real.rpow_mul hT_pos.le]
          have hexp : (-p / (2 * p - 1)) * ((p - 1) / p) = -((p - 1) / (2 * p - 1)) := by
            field_simp [hp_pos.ne', h2p1_pos.ne']
          rw [hexp, Real.rpow_neg hT_pos.le, ← div_eq_mul_inv]
        have hV_rpow : σ * V ^ ((p - 1) / p) =
            (Δ * L) ^ ((p - 1) / (3 * p - 2)) * σ ^ (p / (3 * p - 2)) /
              (T : ℝ) ^ ((p - 1) / (3 * p - 2)) := by
          dsimp only [V]
          rw [← Real.rpow_mul hA_pos.le]
          have hexp : (p / (3 * p - 2)) * ((p - 1) / p) = (p - 1) / (3 * p - 2) := by
            field_simp [hp_pos.ne', h3p2_pos.ne']
          rw [hexp]
          dsimp only [A]
          rw [Real.div_rpow (mul_nonneg hΔ_pos.le hL.le) (by positivity),
            Real.mul_rpow (sq_nonneg σ) hT_pos.le, ← Real.rpow_natCast σ 2,
            ← Real.rpow_mul hσ_pos.le]
          have hσ_split : σ = σ ^ (p / (3 * p - 2)) *
              σ ^ (((2 : ℕ) : ℝ) * ((p - 1) / (3 * p - 2))) := by
            rw [← Real.rpow_add hσ_pos]
            have hexp2 : p / (3 * p - 2) + ((2 : ℕ) : ℝ) * ((p - 1) / (3 * p - 2)) = 1 := by
              push_cast
              apply mul_right_cancel₀ h3p2_pos.ne'
              rw [add_mul, mul_assoc, div_mul_cancel₀ _ h3p2_pos.ne',
                div_mul_cancel₀ _ h3p2_pos.ne', one_mul]
              ring
            rw [hexp2, Real.rpow_one]
          conv_lhs => arg 1; rw [hσ_split]
          have hσ_pow_ne : σ ^ (((2 : ℕ) : ℝ) * ((p - 1) / (3 * p - 2))) ≠ 0 :=
            (Real.rpow_pos_of_pos hσ_pos _).ne'
          have hT_pow_ne : (T : ℝ) ^ ((p - 1) / (3 * p - 2)) ≠ 0 :=
            (Real.rpow_pos_of_pos hT_pos _).ne'
          field_simp [hσ_pow_ne, hT_pow_ne]
        calc
          (2 : ℝ) ^ (2 / p) * σ * (1 - θ) ^ (1 - 1 / p)
            ≤ 4 * σ * (V ^ ((p - 1) / p) + U ^ ((p - 1) / p)) := by
              have hm1 := mul_le_mul_of_nonneg_right h2p_le_4 hσ_pos.le
              have hm2 := mul_le_mul hm1 hM_rpow (Real.rpow_nonneg hsub_pos.le _)
                (mul_nonneg (by norm_num) hσ_pos.le)
              exact hm2
          _ = 4 * (σ * U ^ ((p - 1) / p) + σ * V ^ ((p - 1) / p)) := by ring
          _ = 4 * (σ / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) +
                (Δ * L) ^ ((p - 1) / (3 * p - 2)) * σ ^ (p / (3 * p - 2)) /
                  (T : ℝ) ^ ((p - 1) / (3 * p - 2))) := by rw [hU_rpow, hV_rpow]
      -- Combine all three terms inside √κ_D
      have hcomb_all :
          (1 / (T : ℝ)) * (Δ / η + 2 * σ / (1 - θ) +
              (2 : ℝ) ^ (2 / p) * σ * (1 - θ) ^ (1 - 1 / p) * (T : ℝ) +
              2 * η * L * (T : ℝ) / (1 - θ)) ≤
            8 * ((Δ * L) ^ (1 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) +
              σ / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) +
              (Δ * L) ^ ((p - 1) / (3 * p - 2)) * σ ^ (p / (3 * p - 2)) /
                (T : ℝ) ^ ((p - 1) / (3 * p - 2))) := by
        have hsplit :
            (1 / (T : ℝ)) * (Δ / η + 2 * σ / (1 - θ) +
                (2 : ℝ) ^ (2 / p) * σ * (1 - θ) ^ (1 - 1 / p) * (T : ℝ) +
                2 * η * L * (T : ℝ) / (1 - θ)) =
              3 * (Real.sqrt (Δ * L * (T : ℝ) / (1 - θ)) / (T : ℝ)) +
                (2 * σ / (1 - θ)) / (T : ℝ) +
                ((2 : ℝ) ^ (2 / p) * σ * (1 - θ) ^ (1 - 1 / p) * (T : ℝ)) / (T : ℝ) := by
          have hre : Δ / η + 2 * σ / (1 - θ) +
              (2 : ℝ) ^ (2 / p) * σ * (1 - θ) ^ (1 - 1 / p) * (T : ℝ) +
              2 * η * L * (T : ℝ) / (1 - θ) =
            (Δ / η + 2 * η * L * (T : ℝ) / (1 - θ)) + 2 * σ / (1 - θ) +
              (2 : ℝ) ^ (2 / p) * σ * (1 - θ) ^ (1 - 1 / p) * (T : ℝ) := by ring
          rw [hre, hbal]
          ring
        conv at hterm_sig => rhs; rw [mul_div_assoc]
        rw [hsplit]
        have ht1_nn : 0 ≤ (Δ * L) ^ (1 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) := by positivity
        have ht3_nn : 0 ≤ (Δ * L) ^ ((p - 1) / (3 * p - 2)) * σ ^ (p / (3 * p - 2)) /
            (T : ℝ) ^ ((p - 1) / (3 * p - 2)) := by positivity
        linarith
      have hmul_κ := mul_le_mul_of_nonneg_left hcomb_all (Real.sqrt_nonneg κ_D)
      calc
        (1 / (T : ℝ)) * (Real.sqrt κ_D *
            (Δ / η + 2 * σ / (1 - θ) +
              (2 : ℝ) ^ (2 / p) * σ * (1 - θ) ^ (1 - 1 / p) * (T : ℝ) +
              2 * η * L * (T : ℝ) / (1 - θ)))
          = Real.sqrt κ_D * ((1 / (T : ℝ)) *
              (Δ / η + 2 * σ / (1 - θ) +
                (2 : ℝ) ^ (2 / p) * σ * (1 - θ) ^ (1 - 1 / p) * (T : ℝ) +
                2 * η * L * (T : ℝ) / (1 - θ))) := by ring
        _ ≤ Real.sqrt κ_D * (8 *
              ((Δ * L) ^ (1 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) +
                σ / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) +
                (Δ * L) ^ ((p - 1) / (3 * p - 2)) * σ ^ (p / (3 * p - 2)) /
                  (T : ℝ) ^ ((p - 1) / (3 * p - 2)))) := hmul_κ
        _ = 8 * Real.sqrt κ_D *
              ((Δ * L) ^ (1 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) +
                σ / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) +
                (Δ * L) ^ ((p - 1) / (3 * p - 2)) * σ ^ (p / (3 * p - 2)) /
                  (T : ℝ) ^ ((p - 1) / (3 * p - 2))) := by ring

/-- Parameter-unknown worst-case convergence rate for normalized SPSGD under heavy-tailed `p`-BCM
noise and bounded-condition-number stochastic preconditioners:
`T⁻¹ ∑_{k=1}^T 𝔼[‖∇f(x_k)‖] ≤ 6 √κ_D ((Δ + L) / T^(1/4) + σ / T^((p - 1)/(2p)))`. -/
theorem spsgd_unknown_params_rate {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ ι → ℝ} {L p σ κ_D : ℝ}
    (hbdd : BddBelow (Set.range f)) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    {x₁ : EuclideanSpace ℝ ι} {gBar : ℕ → Ω → EuclideanSpace ℝ ι}
    {D : ℕ → Ω → Matrix ι ι ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hPBCM : IsFilteredPBCM μ ℱ f
      (spsgdIterates x₁ (unknownParamMomentum T) (unknownParamStepsize T) gBar D)
      gBar p σ T)
    (hD : IsBoundedCondPrecond ℱ D κ_D T) :
    (1 / (T : ℝ)) * ∑ k ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (spsgdIterates x₁ (unknownParamMomentum T) (unknownParamStepsize T)
          gBar D k ω)‖ ∂μ ≤
      6 * Real.sqrt κ_D *
        ((initGap f x₁ + L) / (T : ℝ) ^ (1 / 4 : ℝ) +
          σ / (T : ℝ) ^ ((p - 1) / (2 * p))) := by
  obtain ⟨hp₁, _, hσ, _⟩ := isFilteredPBCM_iff.mp hPBCM
  have hp_pos : 0 < p := zero_lt_one.trans hp₁
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hT_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hΔ_nn : 0 ≤ initGap f x₁ := initGap_nonneg hbdd x₁
  have hL_nn : 0 ≤ L := hsmooth.nonneg
  have hsub_eq : 1 - unknownParamMomentum T = (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [unknownParamMomentum_def]; ring
  have hθ₀ : 0 ≤ unknownParamMomentum T := by
    rw [unknownParamMomentum_def]
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hT_one (by norm_num : -(1 / 2 : ℝ) ≤ 0)]
  have hθ₁ : unknownParamMomentum T < 1 := by
    have hpos : 0 < (T : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hT_pos _
    linarith
  have hη_pos : 0 < unknownParamStepsize T := by
    rw [unknownParamStepsize_def]
    exact Real.rpow_pos_of_pos hT_pos _
  have hacc := spsgd_accumulated_grad_bound hbdd hsmooth hθ₀ hθ₁ hη_pos hT hPBCM hD
  have hdiv := mul_le_mul_of_nonneg_left hacc (by positivity : 0 ≤ 1 / (T : ℝ))
  refine hdiv.trans ?_
  have ht1 : (initGap f x₁ / unknownParamStepsize T) / (T : ℝ) =
      initGap f x₁ / (T : ℝ) ^ (1 / 4 : ℝ) := by
    rw [unknownParamStepsize_def, Real.rpow_neg hT_pos.le, div_inv_eq_mul, mul_div_assoc]
    congr 1
    conv_lhs => arg 2; rw [← Real.rpow_one (T : ℝ)]
    rw [← Real.rpow_sub hT_pos]
    have hexp : (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) := by ring
    rw [hexp, Real.rpow_neg hT_pos.le, ← one_div]
  have ht4 : (2 * unknownParamStepsize T * L * (T : ℝ) / (1 - unknownParamMomentum T)) / (T : ℝ) =
      2 * L / (T : ℝ) ^ (1 / 4 : ℝ) := by
    rw [unknownParamStepsize_def, hsub_eq]
    have h1 : (2 * (T : ℝ) ^ (-(3 / 4 : ℝ)) * L * (T : ℝ) /
        (T : ℝ) ^ (-(1 / 2 : ℝ))) / (T : ℝ) =
        2 * L * ((T : ℝ) ^ (-(3 / 4 : ℝ)) / (T : ℝ) ^ (-(1 / 2 : ℝ))) := by
      field_simp [hT_pos.ne', (Real.rpow_pos_of_pos hT_pos _).ne']
    rw [h1, ← Real.rpow_sub hT_pos]
    have hexp : -(3 / 4 : ℝ) - -(1 / 2 : ℝ) = -(1 / 4 : ℝ) := by ring
    rw [hexp, Real.rpow_neg hT_pos.le, ← div_eq_mul_inv]
  have ht2 : (2 * σ / (1 - unknownParamMomentum T)) / (T : ℝ) ≤
      2 * σ / (T : ℝ) ^ ((p - 1) / (2 * p)) := by
    rw [hsub_eq, Real.rpow_neg hT_pos.le, div_inv_eq_mul, mul_div_assoc]
    have h1 : (T : ℝ) ^ (1 / 2 : ℝ) / (T : ℝ) = 1 / (T : ℝ) ^ (1 / 2 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_sub hT_pos]
      have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by ring
      rw [hexp, Real.rpow_neg hT_pos.le, ← one_div]
    rw [h1, mul_one_div]
    have hexp_le : (p - 1) / (2 * p) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    have hrpow_le : (T : ℝ) ^ ((p - 1) / (2 * p)) ≤ (T : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT_one hexp_le
    exact div_le_div_of_nonneg_left (mul_nonneg zero_le_two hσ)
      (Real.rpow_pos_of_pos hT_pos _) hrpow_le
  have ht3 : ((2 : ℝ) ^ (2 / p) * σ * (1 - unknownParamMomentum T) ^ (1 - 1 / p) * (T : ℝ)) /
      (T : ℝ) ≤ 4 * σ / (T : ℝ) ^ ((p - 1) / (2 * p)) := by
    rw [mul_div_cancel_right₀ _ hT_pos.ne', hsub_eq, ← Real.rpow_mul hT_pos.le]
    have hexp : -(1 / 2 : ℝ) * (1 - 1 / p) = -((p - 1) / (2 * p)) := by
      field_simp [hp_pos.ne']
    rw [hexp, Real.rpow_neg hT_pos.le, ← div_eq_mul_inv]
    have h2p_le_4 : (2 : ℝ) ^ (2 / p) ≤ 4 := by
      have hlt2 : 2 / p ≤ 2 := (div_le_iff₀ hp_pos).mpr (by linarith)
      calc
        (2 : ℝ) ^ (2 / p) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hlt2
        _ = 4 := by norm_num
    refine div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2p_le_4 hσ) (Real.rpow_nonneg hT_pos.le _)
  have hcomb :
      (1 / (T : ℝ)) * (initGap f x₁ / unknownParamStepsize T +
          2 * σ / (1 - unknownParamMomentum T) +
          (2 : ℝ) ^ (2 / p) * σ * (1 - unknownParamMomentum T) ^ (1 - 1 / p) * (T : ℝ) +
          2 * unknownParamStepsize T * L * (T : ℝ) / (1 - unknownParamMomentum T)) ≤
        6 * ((initGap f x₁ + L) / (T : ℝ) ^ (1 / 4 : ℝ) +
          σ / (T : ℝ) ^ ((p - 1) / (2 * p))) := by
    have hsplit :
        (1 / (T : ℝ)) * (initGap f x₁ / unknownParamStepsize T +
            2 * σ / (1 - unknownParamMomentum T) +
            (2 : ℝ) ^ (2 / p) * σ * (1 - unknownParamMomentum T) ^ (1 - 1 / p) * (T : ℝ) +
            2 * unknownParamStepsize T * L * (T : ℝ) / (1 - unknownParamMomentum T)) =
          (initGap f x₁ / unknownParamStepsize T) / (T : ℝ) +
            (2 * σ / (1 - unknownParamMomentum T)) / (T : ℝ) +
            ((2 : ℝ) ^ (2 / p) * σ * (1 - unknownParamMomentum T) ^ (1 - 1 / p) * (T : ℝ)) /
              (T : ℝ) +
            (2 * unknownParamStepsize T * L * (T : ℝ) / (1 - unknownParamMomentum T)) /
              (T : ℝ) := by ring
    conv at ht2 => rhs; rw [mul_div_assoc]
    conv at ht3 => rhs; rw [mul_div_assoc]
    conv at ht4 => rhs; rw [mul_div_assoc]
    rw [hsplit, ht1, ht4]
    have hΔ_div_nn : 0 ≤ initGap f x₁ / (T : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hL_div_nn : 0 ≤ L / (T : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hadd_div : (initGap f x₁ + L) / (T : ℝ) ^ (1 / 4 : ℝ) =
        initGap f x₁ / (T : ℝ) ^ (1 / 4 : ℝ) + L / (T : ℝ) ^ (1 / 4 : ℝ) := add_div _ _ _
    linarith
  have hmul_κ := mul_le_mul_of_nonneg_left hcomb (Real.sqrt_nonneg κ_D)
  calc
    (1 / (T : ℝ)) * (Real.sqrt κ_D *
        (initGap f x₁ / unknownParamStepsize T +
          2 * σ / (1 - unknownParamMomentum T) +
          (2 : ℝ) ^ (2 / p) * σ * (1 - unknownParamMomentum T) ^ (1 - 1 / p) * (T : ℝ) +
          2 * unknownParamStepsize T * L * (T : ℝ) / (1 - unknownParamMomentum T)))
      = Real.sqrt κ_D * ((1 / (T : ℝ)) *
          (initGap f x₁ / unknownParamStepsize T +
            2 * σ / (1 - unknownParamMomentum T) +
            (2 : ℝ) ^ (2 / p) * σ * (1 - unknownParamMomentum T) ^ (1 - 1 / p) * (T : ℝ) +
            2 * unknownParamStepsize T * L * (T : ℝ) / (1 - unknownParamMomentum T))) := by ring
    _ ≤ Real.sqrt κ_D * (6 * ((initGap f x₁ + L) / (T : ℝ) ^ (1 / 4 : ℝ) +
          σ / (T : ℝ) ^ ((p - 1) / (2 * p)))) := hmul_κ
    _ = 6 * Real.sqrt κ_D * ((initGap f x₁ + L) / (T : ℝ) ^ (1 / 4 : ℝ) +
          σ / (T : ℝ) ^ ((p - 1) / (2 * p))) := by ring

end MainConvergenceRates

end Papers.arxiv_2602_13413

end
