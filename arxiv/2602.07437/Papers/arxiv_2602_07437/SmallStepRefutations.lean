module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmen Scalone, Nicola Guglielmi,
   "Convergence of a Low-Rank Strang Splitting for Stiff Matrix Differential Equations",
   arXiv:2602.07437v1, https://arxiv.org/abs/2602.07437v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07437.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2602_07437.Counterexamples
import Papers.arxiv_2602_07437.StrangErrorBound
import Papers.arxiv_2602_07437.StrangFullRank

/-!
# Small-Step Refutations, Horizon Bounds, and Adaptive Rank Truncation (`arXiv:2602.07437v1`)

This module complements `Counterexamples` and `StrangErrorBound` by establishing:
1. Joint non-vacuity witnesses (`exists_full_standing_witness`, `exists_full_standing_witness_loc`)
   simultaneously inhabiting `StandingHypotheses`, `Assumption1`, `IsNonlinearFlow`, and
   `IsMidpointBugOperator` on non-degenerate problems.
2. Small-step-threshold refutations (`not_globerr_small_step`, `not_locerr_small_step`,
   `not_locerr_uniform_small_step`) showing that `Proposition \ref{globerr}` and
   `Lemma \ref{locerr}` remain false even when restricted to arbitrarily small steps `0 < τ ≤ τ₀`.
3. Horizon-uniform small-`δ` `E^n_δ` propagation bounds (`errDelta_horizon_bound_of_small_delta`,
   `errDelta_horizon_bound_of_small_delta_nonneg`).
4. Factor-level adaptive SVD truncation error bound (`isAdaptiveRankTrunc_factor_error`), linear
   subproblem ODE verification (`isMatrixOdeSol_phiA`), and rank preservation of the low-rank
   Strang step (`rank_lowRankStrangStepAt_le`).
-/

public section

namespace Papers.arxiv_2602_07437

open Filter MeasureTheory Set
open scoped Matrix Papers.arxiv_2602_07437.FrobAnalysis

/-! ### 1. Joint Standing-Hypothesis Non-Vacuity Witnesses -/

section FullWitnesses

/-- Joint non-vacuity witness simultaneously inhabiting `StandingHypotheses 2 1`,
`Assumption1 S`, `IsNonlinearFlow S.G phiG`, and `IsMidpointBugOperator 1 S.G phiTildeG`
with non-zero stiff operator `S.A ≠ 0` and distinct trajectories `S.X ≠ S.Y`. -/
theorem exists_full_standing_witness :
    ∃ (S : StandingHypotheses 2 1) (_ : Assumption1 S)
      (phiG phiTildeG : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      IsNonlinearFlow S.G phiG ∧
      IsMidpointBugOperator 1 S.G phiTildeG ∧
      S.A ≠ 0 ∧ S.X ≠ S.Y := by
  obtain ⟨phiG, hphiG⟩ := exists_nonlinearFlow_witnessS
  obtain ⟨phiTildeG, hbug⟩ := exists_midpointBugOp_witnessS
  obtain ⟨hA, _, _, _, hX, hY, _⟩ := witnessS_params
  refine ⟨witnessS, witnessA1, phiG, phiTildeG, hphiG, hbug, ?_, ?_⟩
  · intro h
    rw [hA] at h
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp at h0
  · intro h
    have h1 := congrArg (fun X : ℝ → Matrix (Fin 2) (Fin 2) ℂ ↦ X 1 1 1) h
    rw [hX 1, hY 1] at h1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e00_apply, e11_apply,
      Fin.isValue, one_ne_zero, and_self, ↓reduceIte, mul_one, zero_add] at h1
    have hne : ((1 - Real.exp (-2 * 1)) / 2 : ℝ) ≠ 0 := by
      have hexp : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    exact hne (Complex.ofReal_injective (by simpa using h1))

/-- Joint non-vacuity witness for the local-error counterexample family (`witnessLocS`,
`witnessLocA1 ε hε`) for any prescribed `ε > 0`. -/
theorem exists_full_standing_witness_loc {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : StandingHypotheses 2 1) (A1 : Assumption1 S)
      (phiG phiTildeG : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      IsNonlinearFlow S.G phiG ∧
      IsMidpointBugOperator 1 S.G phiTildeG ∧
      A1.ε = ε := by
  obtain ⟨phiG, hphiG⟩ := exists_nonlinearFlow_witnessLocS
  obtain ⟨phiTildeG, hbug⟩ := exists_midpointBugOp_witnessLocS
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hεA⟩ := witnessLoc_params ε hε
  exact ⟨witnessLocS, witnessLocA1 ε hε, phiG, phiTildeG, hphiG, hbug, hεA⟩

end FullWitnesses

/-! ### 2. Small-Step-Threshold Refutations of `globerr` and `locerr` -/

section SmallStepCounterexamples

private lemma norm_entry_le_matrixFrobNorm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (i : m) (j : n) :
    ‖M i j‖ ≤ Matrix.matrixFrobNorm M := by
  rw [Matrix.matrixFrobNorm_eq_frobenius_norm]
  exact Matrix.norm_apply_le_frobenius_norm M i j

/-- Small-step-threshold refutation of `Proposition \ref{globerr}` (`ultima_versione.tex:879-885`):
even when restricted to arbitrarily small time steps `0 < τ ≤ τ₀`, `‖E^n_lr‖_F ≤ C₁ ε τ + C₂ τ²`
fails on `(witnessS, witnessA1)`. -/
theorem not_globerr_small_step :
    ¬ (∀ (m r : ℕ) (S : StandingHypotheses m r) (A1 : Assumption1 S)
      (phiG phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ),
      IsNonlinearFlow S.G phiG →
      IsMidpointBugOperator r S.G phiTildeG →
      ∃ τ₀ > 0, ∃ C₁ C₂ : ℝ,
        ∀ (τ : ℝ) (n : ℕ), 0 < τ → τ ≤ τ₀ → S.t₀ + (n : ℝ) * τ ≤ S.T →
          Matrix.matrixFrobNorm (errLr S phiG phiTildeG τ n) ≤
            C₁ * A1.ε * τ + C₂ * τ ^ 2) := by
  intro hall
  obtain ⟨phiG, hphiG⟩ := exists_nonlinearFlow_witnessS
  obtain ⟨phiTildeG, hbug⟩ := exists_midpointBugOp_witnessS
  obtain ⟨τ₀, hτ₀, C₁, C₂, hbound⟩ :=
    hall 2 1 witnessS witnessA1 phiG phiTildeG hphiG hbug
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / τ₀) ((|C₁| + |C₂|) / Real.exp (-2)))
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    have hle : (N : ℝ) ≤ max (1 / τ₀) ((|C₁| + |C₂|) / Real.exp (-2)) := by
      rw [hN0]; simp only [Nat.cast_zero, le_max_iff]
      exact Or.inl (div_nonneg zero_le_one hτ₀.le)
    linarith
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
  let τ : ℝ := 1 / (N : ℝ)
  have hτ_pos : 0 < τ := div_pos zero_lt_one hN_real
  have hτ_le : τ ≤ τ₀ := by
    have h1 : 1 / τ₀ < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    rw [div_lt_iff₀ hτ₀] at h1
    exact (div_le_iff₀ hN_real).mpr (by linarith)
  obtain ⟨_, ht0, hT, _, _, _, he⟩ := witnessS_params
  have hNT : witnessS.t₀ + (N : ℝ) * τ ≤ witnessS.T := by
    rw [ht0, hT, zero_add, mul_one_div_cancel hN_real.ne']
  have hb := hbound τ N hτ_pos hτ_le hNT
  obtain ⟨a, ha_le, ha_eq⟩ := strangIterate_witnessS_entry11 hphiG hτ_pos N
  obtain ⟨c, _, hc_eq⟩ := lowRankStrangIterate_witnessS_eq hbug hτ_pos N
  have hnt : (N : ℝ) * τ = 1 := mul_one_div_cancel hN_real.ne'
  have ha_ge : Real.exp (-2) ≤ a := by
    simpa [hnt] using ha_le
  have hlhs : Real.exp (-2) ≤ Matrix.matrixFrobNorm (errLr witnessS phiG phiTildeG τ N) := by
    have hnorm := norm_entry_le_matrixFrobNorm (errLr witnessS phiG phiTildeG τ N) 1 1
    have h11 : (errLr witnessS phiG phiTildeG τ N) 1 1 = (a : ℂ) := by
      rw [errLr_def, Matrix.sub_apply, ht0, ha_eq, hc_eq]
      simp [e00_apply]
    rw [h11, Complex.norm_real, Real.norm_of_nonneg (le_trans hexp_pos.le ha_ge)] at hnorm
    exact le_trans ha_ge hnorm
  have hrhs : C₁ * witnessA1.ε * τ + C₂ * τ ^ 2 ≤ (|C₁| + |C₂|) / (N : ℝ) := by
    rw [he, mul_one]
    have hτ_le1 : τ ^ 2 ≤ τ := by
      have h1 : τ ≤ 1 := div_le_one_of_le₀ hN_ge1 hN_real.le
      nlinarith [hτ_pos]
    have h1 : C₁ * τ ≤ |C₁| * τ := mul_le_mul_of_nonneg_right (le_abs_self C₁) hτ_pos.le
    have h2 : C₂ * τ ^ 2 ≤ |C₂| * τ :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) (sq_nonneg τ)).trans
        (mul_le_mul_of_nonneg_left hτ_le1 (abs_nonneg C₂))
    have h3 : |C₁| * τ + |C₂| * τ = (|C₁| + |C₂|) / (N : ℝ) := by dsimp [τ]; ring
    linarith
  have hlt : (|C₁| + |C₂|) / (N : ℝ) < Real.exp (-2) := by
    have h2 : (|C₁| + |C₂|) / Real.exp (-2) < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hN
    exact (div_lt_iff₀ hN_real).mpr ((div_lt_iff₀ hexp_pos).mp h2 |>.trans_eq (mul_comm _ _))
  linarith

/-- Small-step-threshold refutation of `Lemma \ref{locerr}` (`ultima_versione.tex:855-861`),
allowing the step-size threshold `τ₀ > 0` to depend arbitrarily on `A1` (including `ε`). -/
theorem not_locerr_small_step :
    ¬ (∀ (m r : ℕ) (S : StandingHypotheses m r)
      (ω Cs γ L B Ccomp : ℝ)
      (M R : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
      (phiG phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ),
      IsNonlinearFlow S.G phiG →
      IsMidpointBugOperator r S.G phiTildeG →
      ∃ C : ℝ, ∀ (A1 : Assumption1 S),
        A1.ω = ω → A1.Cs = Cs → A1.γ = γ → A1.L = L → A1.B = B → A1.Ccomp = Ccomp →
        A1.M = M → A1.R = R →
        ∃ τ₀ > 0, ∀ (τ : ℝ) (n : ℕ), 1 ≤ n → 0 < τ → τ ≤ τ₀ → S.t₀ + (n : ℝ) * τ ≤ S.T →
          ∀ Yprev ∈ lowRankManifold m r,
            Matrix.matrixFrobNorm (Yprev - S.Y (S.t₀ + ((n - 1 : ℕ) : ℝ) * τ)) ≤ A1.γ →
            Matrix.matrixFrobNorm
              (strangStepAt S.A phiG (S.t₀ + ((n - 1 : ℕ) : ℝ) * τ) τ Yprev -
                lowRankStrangStepAt S.A phiTildeG
                  (S.t₀ + ((n - 1 : ℕ) : ℝ) * τ) τ Yprev) ≤
              C * τ * (τ ^ 2 + A1.ε)) := by
  intro hall
  obtain ⟨phiG, hphiG⟩ := exists_nonlinearFlow_witnessLocS
  obtain ⟨phiTildeG, hbug⟩ := exists_midpointBugOp_witnessLocS
  obtain ⟨C, hbound⟩ := hall 2 1 witnessLocS 0 1 1 1 1 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    phiG phiTildeG hphiG hbug
  let ε : ℝ := 1 / (20 * (|C| + 1))
  have hε : 0 < ε := by positivity
  let A1 := witnessLocA1 ε hε
  obtain ⟨hA, ht0, hT, hY, hω, hCs, hgam, hL, hB, hCcomp, hM, hR, hεA⟩ := witnessLoc_params ε hε
  obtain ⟨τ₀, hτ₀, hτ_bound⟩ := hbound A1 hω hCs hgam hL hB hCcomp hM hR
  let τ : ℝ := min (1 / 2) (min (Real.sqrt ε) τ₀)
  have hτ_pos : 0 < τ := lt_min (by norm_num) (lt_min (Real.sqrt_pos.mpr hε) hτ₀)
  have hτ_le1 : τ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hτ_le_τ₀ : τ ≤ τ₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hτ_sq : τ ^ 2 ≤ ε :=
    (pow_le_pow_left₀ hτ_pos.le ((min_le_right _ _).trans (min_le_left _ _)) 2).trans_eq
      (Real.sq_sqrt hε.le)
  let Yprev : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 1 / 2], ![0, 0]]
  have hYprev_rk : Yprev ∈ lowRankManifold 2 1 := by
    rw [mem_lowRankManifold_iff]
    let u : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![0]]
    let v : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 1 / 2]]
    have hfact : Yprev = u * v := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Yprev, u, v, Matrix.mul_apply]
    have hle : Yprev.rank ≤ 1 := by
      rw [hfact]
      exact (Matrix.rank_mul_le_left u v).trans (by simpa using u.rank_le_card_width)
    have hpos : 0 < Yprev.rank :=
      Matrix.minPosSingularValue_pos_iff_rank_pos.mp
        (Matrix.minPosSingularValue_pos_iff.mpr fun h0 ↦ by
          simpa [Yprev] using congrArg (fun M ↦ M 0 0) h0)
    omega
  have hYprev_near : Matrix.matrixFrobNorm
      (Yprev - witnessLocS.Y (witnessLocS.t₀ + ((1 - 1 : ℕ) : ℝ) * τ)) ≤ A1.γ := by
    rw [hY, hgam]
    have hnorm : Matrix.matrixFrobNorm (Yprev - e00) = 1 / 2 := by
      rw [Matrix.matrixFrobNorm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Yprev, e00_apply]
    rw [hnorm]
    norm_num
  have htime : witnessLocS.t₀ + ((1 - 1 : ℕ) : ℝ) * τ = 0 := by rw [ht0]; simp
  have hb := hτ_bound τ 1 le_rfl hτ_pos hτ_le_τ₀
    (by rw [ht0, hT]; norm_num; exact hτ_le1) Yprev hYprev_rk hYprev_near
  have hphi0 (Z : Matrix (Fin 2) (Fin 2) ℂ) :
      phiA (0 : Matrix (Fin 2) (Fin 2) ℂ) (τ / 2) Z = Z := by
    open scoped Matrix.Norms.L2Operator in simp [phiA_def]
  have hstr : strangStepAt witnessLocS.A phiG
      (witnessLocS.t₀ + ((1 - 1 : ℕ) : ℝ) * τ) τ Yprev =
      Matrix.of ![![(1 : ℂ), 1 / 2], ![0, (τ : ℂ) / 2]] := by
    rw [strangStepAt_def, hA, htime, hphi0, nonlinearFlow_witnessLocS_eq hphiG hτ_pos.le, hphi0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Yprev, witnessLocLin_apply, e11_apply]
    ring
  have hlrs : (lowRankStrangStepAt witnessLocS.A phiTildeG
      (witnessLocS.t₀ + ((1 - 1 : ℕ) : ℝ) * τ) τ Yprev).rank ≤ 1 := by
    rw [lowRankStrangStepAt_def, hA, htime, hphi0, hphi0]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, htrunc⟩ :=
      hbug 0 τ hτ_pos.le Yprev hYprev_rk
    exact htrunc.1
  have hgap := fin_two_rank_le_one_gap hτ_pos hτ_le1 hlrs
  rw [← hstr] at hgap
  have hupper : C * τ * (τ ^ 2 + A1.ε) ≤ |C| * τ * (2 * ε) := by
    rw [hεA]
    have h1 : C * τ * (τ ^ 2 + ε) ≤ |C| * τ * (τ ^ 2 + ε) := by
      have hp : 0 ≤ τ * (τ ^ 2 + ε) := by positivity
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) hp
    have h2 : |C| * τ * (τ ^ 2 + ε) ≤ |C| * τ * (ε + ε) :=
      mul_le_mul_of_nonneg_left (add_le_add hτ_sq le_rfl) (by positivity)
    linarith
  have hstrict : |C| * τ * (2 * ε) < τ / 10 := by
    have hlt : 2 * |C| * ε < 1 / 10 := by
      dsimp [ε]
      have hpos : 0 < |C| + 1 := by positivity
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [abs_nonneg C]
    calc |C| * τ * (2 * ε) = (2 * |C| * ε) * τ := by ring
      _ < (1 / 10) * τ := mul_lt_mul_of_pos_right hlt hτ_pos
      _ = τ / 10 := by ring
  exact (hgap.trans hb |>.trans hupper |>.trans_lt hstrict).false

/-- Small-step-threshold refutation of `Lemma \ref{locerr}` with step-size threshold `τ₀ > 0`
independent of `A1` (`ε`). -/
theorem not_locerr_uniform_small_step :
    ¬ (∀ (m r : ℕ) (S : StandingHypotheses m r)
      (ω Cs γ L B Ccomp : ℝ)
      (M R : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
      (phiG phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ),
      IsNonlinearFlow S.G phiG →
      IsMidpointBugOperator r S.G phiTildeG →
      ∃ τ₀ > 0, ∃ C : ℝ, ∀ (A1 : Assumption1 S),
        A1.ω = ω → A1.Cs = Cs → A1.γ = γ → A1.L = L → A1.B = B → A1.Ccomp = Ccomp →
        A1.M = M → A1.R = R →
        ∀ (τ : ℝ) (n : ℕ), 1 ≤ n → 0 < τ → τ ≤ τ₀ → S.t₀ + (n : ℝ) * τ ≤ S.T →
          ∀ Yprev ∈ lowRankManifold m r,
            Matrix.matrixFrobNorm (Yprev - S.Y (S.t₀ + ((n - 1 : ℕ) : ℝ) * τ)) ≤ A1.γ →
            Matrix.matrixFrobNorm
              (strangStepAt S.A phiG (S.t₀ + ((n - 1 : ℕ) : ℝ) * τ) τ Yprev -
                lowRankStrangStepAt S.A phiTildeG
                  (S.t₀ + ((n - 1 : ℕ) : ℝ) * τ) τ Yprev) ≤
              C * τ * (τ ^ 2 + A1.ε)) := by
  intro hall
  refine not_locerr_small_step fun m r S ω Cs γ L B Ccomp M R phiG phiTildeG hphi hbug ↦ ?_
  obtain ⟨τ₀, hτ₀, C, hC⟩ := hall m r S ω Cs γ L B Ccomp M R phiG phiTildeG hphi hbug
  exact ⟨C, fun A1 h1 h2 h3 h4 h5 h6 h7 h8 ↦
    ⟨τ₀, hτ₀, hC A1 h1 h2 h3 h4 h5 h6 h7 h8⟩⟩

end SmallStepCounterexamples

/-! ### 3. Horizon-Uniform `E^n_δ` Bounds, Adaptive Truncation, and Rank Preservation -/

section HorizonAndTruncationBounds

variable {m r : ℕ}

/-- Horizon-uniform small-`τ`, small-`δ` `E^n_δ` propagation bound for general `L + ω ∈ ℝ`:
`‖E^n_δ‖_F ≤ exp (max (L + ω) 0 * (T - t₀)) * δ` (Section `\label{final_proof}`, L938–941). -/
theorem errDelta_horizon_bound_of_small_delta_nonneg {S : StandingHypotheses m r}
    (A1 : Assumption1 S)
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hphiG : IsNonlinearFlow S.G phiG) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, τ ∈ Ioc 0 τ₀ →
      S.delta ≤ A1.γ / (8 * Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀))) →
      ∀ {n : ℕ}, S.t₀ + (n : ℝ) * τ ≤ S.T →
        Matrix.matrixFrobNorm (errDelta S phiG τ n) ≤
          Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀)) * S.delta := by
  obtain ⟨τ₀, hτ₀, hbound⟩ := errDelta_bound_of_small_delta A1 hphiG
  refine ⟨τ₀, hτ₀, fun {τ} hτ hδ {n} hn ↦ ?_⟩
  refine (hbound hτ hδ hn).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) S.hdelta_nonneg
  calc (A1.L + A1.ω) * ((n : ℝ) * τ)
      ≤ max (A1.L + A1.ω) 0 * ((n : ℝ) * τ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg _) hτ.1.le)
    _ ≤ max (A1.L + A1.ω) 0 * (S.T - S.t₀) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)

/-- Horizon-uniform small-`τ`, small-`δ` `E^n_δ` propagation bound when `0 ≤ L + ω`:
`‖E^n_δ‖_F ≤ exp ((L + ω) * (T - t₀)) * δ` (Section `\label{final_proof}`, L940). -/
theorem errDelta_horizon_bound_of_small_delta {S : StandingHypotheses m r}
    (A1 : Assumption1 S) (hLω : 0 ≤ A1.L + A1.ω)
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hphiG : IsNonlinearFlow S.G phiG) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, τ ∈ Ioc 0 τ₀ →
      S.delta ≤ A1.γ / (8 * Real.exp ((A1.L + A1.ω) * (S.T - S.t₀))) →
      ∀ {n : ℕ}, S.t₀ + (n : ℝ) * τ ≤ S.T →
        Matrix.matrixFrobNorm (errDelta S phiG τ n) ≤
          Real.exp ((A1.L + A1.ω) * (S.T - S.t₀)) * S.delta := by
  have hmax : max (A1.L + A1.ω) 0 = A1.L + A1.ω := max_eq_left hLω
  simpa only [hmax] using errDelta_horizon_bound_of_small_delta_nonneg A1 hphiG

/-- Factor-level adaptive SVD truncation error bound (Section 2.3.2,
Eq. `\eqref{adaptive_formula}`): if `Ubar` and `Vbar` have orthonormal columns and `Sbar1`
satisfies `IsAdaptiveRankTrunc θ r₁ Sbar1`, then truncating `Sbar1` to rank `r₁` yields
`Y₁ = Ubar * bestRankApprox r₁ Sbar1 * Vbarᴴ` with `Y₁.rank ≤ r₁` and
`‖Ubar * Sbar1 * Vbarᴴ - Y₁‖_F ≤ θ`. -/
theorem isAdaptiveRankTrunc_factor_error {m rBarU rBarV : ℕ} {θ : ℝ} {r₁ : ℕ}
    {Ubar : Matrix (Fin m) (Fin rBarU) ℂ} {Vbar : Matrix (Fin m) (Fin rBarV) ℂ}
    (hUbar : Ubarᴴ * Ubar = 1) (hVbar : Vbarᴴ * Vbar = 1)
    {Sbar1 : Matrix (Fin rBarU) (Fin rBarV) ℂ}
    (hadapt : IsAdaptiveRankTrunc θ r₁ Sbar1) :
    let S₁ := Matrix.bestRankApprox r₁ Sbar1
    let Y₁ := Ubar * S₁ * Vbarᴴ
    Y₁.rank ≤ r₁ ∧
      Matrix.matrixFrobNorm (Ubar * Sbar1 * Vbarᴴ - Y₁) ≤ θ := by
  intro S₁ Y₁
  refine ⟨?_, ?_⟩
  · exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_bestRankApprox_le r₁ Sbar1))
  · have hdiff : Ubar * Sbar1 * Vbarᴴ - Y₁ = Ubar * (Sbar1 - S₁) * Vbarᴴ := by
      simp only [Y₁, Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff, matrixFrobNorm_orth_mul hUbar hVbar]
    exact matrixFrobNorm_sub_bestRankApprox_le_of_isAdaptiveRankTrunc hadapt

/-- Exact linear flow `t ↦ Φ_{t - t₀}^A(X₀)` solves the homogeneous Sylvester subproblems
`\eqref{sub1}` and `\eqref{sub3}` (`IsMatrixOdeSol A (fun _ _ ↦ 0) t₀ T X₀`). -/
theorem isMatrixOdeSol_phiA (A : Matrix (Fin m) (Fin m) ℂ) (t₀ T : ℝ)
    (X₀ : Matrix (Fin m) (Fin m) ℂ) :
    IsMatrixOdeSol A (fun _ _ ↦ 0) t₀ T X₀ (fun t ↦ phiA A (t - t₀) X₀) := by
  refine ⟨by simp, ?_, fun t _ ↦ ?_⟩
  · exact continuous_frob_to_pi.comp_continuousOn
      ((open scoped Matrix.Norms.Frobenius in (contDiff_phiA_time A X₀).continuous).comp
        (continuous_id.sub continuous_const)).continuousOn
  · have hu : HasDerivWithinAt (fun x : ℝ ↦ x - t₀) 1 (Icc t₀ T) t :=
      ((hasDerivAt_id' t).sub_const t₀).hasDerivWithinAt
    have hc : HasDerivWithinAt (fun _ : ℝ ↦ X₀) (0 : Matrix (Fin m) (Fin m) ℂ) (Icc t₀ T) t := by
      change HasDerivWithinAt (fun _ : ℝ ↦ fun (i : Fin m) (j : Fin m) ↦ X₀ i j)
        (fun (i : Fin m) (j : Fin m) ↦ (0 : ℂ)) (Icc t₀ T) t
      rw [hasDerivWithinAt_pi]; intro i; rw [hasDerivWithinAt_pi]; intro j
      exact hasDerivWithinAt_const t (Icc t₀ T) (X₀ i j)
    have hd := hasDerivWithinAt_phiA_comp A hu hc
    rw [one_smul, add_zero, phiA_sylvesterOp_comm] at hd
    simpa only [add_zero] using hd

/-- Rank preservation of one step of the low-rank Strang splitting: if `Y ∈ lowRankManifold m r`,
then `(lowRankStrangStepAt A phiTildeG t τ Y).rank ≤ r`. -/
theorem rank_lowRankStrangStepAt_le (A : Matrix (Fin m) (Fin m) ℂ)
    {G : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    {phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hbug : IsMidpointBugOperator r G phiTildeG)
    (t : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y ∈ lowRankManifold m r) :
    (lowRankStrangStepAt A phiTildeG t τ Y).rank ≤ r := by
  rw [lowRankStrangStepAt_def, rank_phiA]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, htrunc⟩ :=
    hbug t τ hτ (phiA A (τ / 2) Y) (phiA_mem_lowRankManifold A (τ / 2) hY)
  exact htrunc.1

end HorizonAndTruncationBounds

end Papers.arxiv_2602_07437
