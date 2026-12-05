module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ligia Liani Barz, José Rafael Santos Furlanetto, and Fernando Deeke Sasse, "Compartmental
Epidemiological Models: Discussing Fundamental Elements via the SIR Model", arXiv:2609.21904,
https://arxiv.org/abs/2609.21904 (Letters in Biomathematics 13(3), 224-242 (2026)).
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2609_21904.Transmission

/-!
# Least-Squares Parameter Estimation for the Discrete Frequency-Dependent SIR Model

This module formalizes Section 10 (`\label{sec_estimation}`) of Barz, Furlanetto, and Sasse,
*Compartmental Epidemiological Models: Discussing Fundamental Elements via the SIR Model*
(`arXiv:2609.21904`, Letters in Biomathematics 13(3), 224–242, 2026), treating least-squares
parameter estimation for the basic discrete frequency-dependent SIR model from prevalence data:

1. **Initial conditions and predicted trajectory** (`\label{sec_estimation}`, lines 919–928):
   Defines `estInitState N R₀ I_obs = ⟨N - I_obs 0 - R₀, I_obs 0, R₀⟩` with total-population and
   simplex membership lemmas, together with the predicted discrete frequency-dependent SIR
   trajectory `freqDiscreteSIRPred`, explicit step-1 formulas, and continuity of all three
   compartment trajectories in `(β', γ) ∈ ℝ × ℝ`.
2. **Least-squares objective and feasible domain**
   (`\label{eq_obj_ls}`, `\label{eq_estimacao_min}`):
   Defines the prevalence sum-of-squared-residuals objective `sirLeastSquaresObj` and the
   estimation domain `estimationDomain = Ici 0 ×ˢ Icc 0 1`, proving nonnegativity, zero-residual
   characterization, continuity, and closedness.
3. **Unconditional existence of global minimizers** (`\label{eq_estimacao_min}`):
   Proves trajectory independence from `β'` in degenerate cases (`S₀ = 0 ∨ I₀ = 0 ∨ N = 0`),
   establishes a coercivity lower bound as `β' → ∞` uniformly in `γ ∈ [0, 1]` whenever `1 ≤ n`
   and `S₀, I₀, N ≠ 0`, and deduces unconditional existence of a global minimizer on
   `estimationDomain` (`exists_isMinOn_sirLeastSquaresObj`), as well as optimality of exact-match
   parameters (`isMinOn_sirLeastSquaresObj_of_eq`).
4. **Identifiability, uniqueness, and degenerate non-identifiability**
   (`\label{sec_estimation}`, lines 944–945):
   Proves that exact noise-free prevalence data with `2 ≤ n`, `0 < N`, `0 < S₀`, `0 < I₀`, and
   `0 < I₁` uniquely identify `(β'₀, γ₀)` inside `estimationDomain`
   (`freqDiscreteSIRPred_unique_of_eq_zero`, `freqDiscreteSIRPred_unique_of_isMinOn`), whereas
   `I_obs 0 = 0` renders the objective independent of `(β', γ)`
   (`sirLeastSquaresObj_eq_const_of_init_I_eq_zero`).
5. **1978 boarding-school scale and synthetic global-minimizer witness** (line 946):
   Defines `boardingSchoolPop := 763`, instantiates simplex membership and global minimizer
   existence at scale `N = 763`, and constructs a concrete synthetic trajectory at `N = 763`,
   `I₀ = 1`, `R₀ = 0`, `(β'₀, γ₀) = (1, 1 / 2)`, `n = 2` where `(1, 1 / 2)` is the unique global
   minimizer with value `0` while `(0, 0)` has strictly positive objective value.

## Main declarations

- `Papers.arxiv_2609_21904.estInitState`, `Papers.arxiv_2609_21904.estInitState_def`,
  `Papers.arxiv_2609_21904.totalPop_estInitState`, `Papers.arxiv_2609_21904.estInitState_inSimplex`:
  estimation initial state `⟨N - I_obs 0 - R₀, I_obs 0, R₀⟩` and simplex conditions.
- `Papers.arxiv_2609_21904.freqDiscreteSIRPred`, `Papers.arxiv_2609_21904.freqDiscreteSIRPred_def`,
  `totalPop_freqDiscreteSIRPred`, `inSimplex_freqDiscreteSIRPred`,
  `Papers.arxiv_2609_21904.continuous_freqDiscreteSIRPred_S`,
  `Papers.arxiv_2609_21904.continuous_freqDiscreteSIRPred_I`,
  `Papers.arxiv_2609_21904.continuous_freqDiscreteSIRPred_R`:
  predicted discrete frequency-dependent SIR trajectory and continuity in `(β', γ)`.
- `Papers.arxiv_2609_21904.sirLeastSquaresObj`, `Papers.arxiv_2609_21904.sirLeastSquaresObj_def`,
  `sirLeastSquaresObj_zero`, `sirLeastSquaresObj_succ`,
  `sirLeastSquaresObj_nonneg`, `sirLeastSquaresObj_eq_zero_iff`,
  `Papers.arxiv_2609_21904.continuous_sirLeastSquaresObj`,
  `Papers.arxiv_2609_21904.single_sq_le_sirLeastSquaresObj`:
  least-squares objective function and basic properties.
- `Papers.arxiv_2609_21904.estimationDomain`, `Papers.arxiv_2609_21904.estimationDomain_def`,
  `mem_estimationDomain_iff`, `nonempty_estimationDomain`,
  `Papers.arxiv_2609_21904.isClosed_estimationDomain`:
  feasible parameter domain `Ici 0 ×ˢ Icc 0 1`.
- `Papers.arxiv_2609_21904.freqDiscreteSIRPred_eq_zero_beta_of_degenerate`,
  `Papers.arxiv_2609_21904.sirLeastSquaresObj_eq_zero_beta_of_degenerate`,
  `Papers.arxiv_2609_21904.exists_coercive_bound_sirLeastSquaresObj`,
  `Papers.arxiv_2609_21904.exists_isMinOn_sirLeastSquaresObj`,
  `Papers.arxiv_2609_21904.isMinOn_sirLeastSquaresObj_of_eq`:
  degenerate independence, coercivity, and unconditional existence of global minimizers.
- `Papers.arxiv_2609_21904.freqDiscreteSIRPred_unique_of_eq_zero`,
  `Papers.arxiv_2609_21904.freqDiscreteSIRPred_unique_of_isMinOn`,
  `Papers.arxiv_2609_21904.sirLeastSquaresObj_eq_const_of_init_I_eq_zero`:
  exact-data parameter identifiability and degenerate non-identifiability.
- `Papers.arxiv_2609_21904.boardingSchoolPop`, `Papers.arxiv_2609_21904.boardingSchoolPop_def`,
  `Papers.arxiv_2609_21904.boardingSchool_estInitState_inSimplex`,
  `Papers.arxiv_2609_21904.boardingSchool_exists_isMinOn`,
  `boardingSchoolSynthObs`, `boardingSchoolSynth_isMinOn`,
  `Papers.arxiv_2609_21904.boardingSchoolSynth_unique_isMinOn`,
  `Papers.arxiv_2609_21904.boardingSchoolSynth_zero_pos`:
  1978 boarding-school population scale and synthetic global-minimizer witness.

## Source correspondence

- Source preprint: `arXiv:2609.21904` (Barz, Furlanetto, Sasse, 2026), Section 10
  (`\label{sec_estimation}`, lines 911–957).
- Initial conditions and predicted trajectory (lines 919–928):
  `Papers.arxiv_2609_21904.estInitState`, `Papers.arxiv_2609_21904.estInitState_inSimplex`,
  `freqDiscreteSIRPred`, `continuous_freqDiscreteSIRPred_S`,
  `Papers.arxiv_2609_21904.continuous_freqDiscreteSIRPred_I`,
  `Papers.arxiv_2609_21904.continuous_freqDiscreteSIRPred_R`.
- `\label{eq_obj_ls}` (lines 930–935):
  `Papers.arxiv_2609_21904.sirLeastSquaresObj`, `Papers.arxiv_2609_21904.sirLeastSquaresObj_nonneg`,
  `Papers.arxiv_2609_21904.sirLeastSquaresObj_eq_zero_iff`,
  `Papers.arxiv_2609_21904.continuous_sirLeastSquaresObj`.
- `\label{eq_estimacao_min}` (lines 937–942):
  `estimationDomain`, `exists_isMinOn_sirLeastSquaresObj`,
  `Papers.arxiv_2609_21904.isMinOn_sirLeastSquaresObj_of_eq`.
- Identifiability and initial-condition sensitivity (lines 944–945):
  `Papers.arxiv_2609_21904.freqDiscreteSIRPred_unique_of_eq_zero`,
  `Papers.arxiv_2609_21904.freqDiscreteSIRPred_unique_of_isMinOn`,
  `Papers.arxiv_2609_21904.sirLeastSquaresObj_eq_const_of_init_I_eq_zero`.
- 1978 English boarding-school outbreak (`N = 763`, line 946):
  `boardingSchoolPop`, `boardingSchool_estInitState_inSimplex`,
  `boardingSchool_exists_isMinOn`, `boardingSchoolSynthObs`,
  `Papers.arxiv_2609_21904.boardingSchoolSynth_isMinOn`,
  `Papers.arxiv_2609_21904.boardingSchoolSynth_unique_isMinOn`,
  `Papers.arxiv_2609_21904.boardingSchoolSynth_zero_pos`.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2609_21904

/-! ## 1. Initial Conditions and Predicted Trajectory -/

section Prediction

/-- Initial SIR state `⟨N - I_obs 0 - R₀, I_obs 0, R₀⟩` constructed from total population `N`,
initial recovered count `R₀`, and observed prevalence series `I_obs`. -/
def estInitState (N R₀ : ℝ) (I_obs : ℕ → ℝ) : SIRState :=
  ⟨N - I_obs 0 - R₀, I_obs 0, R₀⟩

/-- Defining equality for `Epidemiology.SIR.estInitState`. -/
theorem estInitState_def (N R₀ : ℝ) (I_obs : ℕ → ℝ) :
    estInitState N R₀ I_obs = ⟨N - I_obs 0 - R₀, I_obs 0, R₀⟩ := rfl

/-- Susceptible component of `Epidemiology.SIR.estInitState`. -/
@[simp, grind =]
theorem estInitState_S (N R₀ : ℝ) (I_obs : ℕ → ℝ) :
    (estInitState N R₀ I_obs).S = N - I_obs 0 - R₀ := rfl

/-- Infectious component of `Epidemiology.SIR.estInitState`. -/
@[simp, grind =]
theorem estInitState_I (N R₀ : ℝ) (I_obs : ℕ → ℝ) :
    (estInitState N R₀ I_obs).I = I_obs 0 := rfl

/-- Recovered component of `Epidemiology.SIR.estInitState`. -/
@[simp, grind =]
theorem estInitState_R (N R₀ : ℝ) (I_obs : ℕ → ℝ) :
    (estInitState N R₀ I_obs).R = R₀ := rfl

/-- Total population of `Epidemiology.SIR.estInitState` equals `N`. -/
@[simp, grind =]
theorem totalPop_estInitState (N R₀ : ℝ) (I_obs : ℕ → ℝ) :
    (estInitState N R₀ I_obs).totalPop = N := by
  rw [estInitState_def, SIRState.totalPop_mk]
  ring

/-- `Epidemiology.SIR.estInitState N R₀ I_obs` lies in `SIRState.InSimplex N` whenever
`0 ≤ I_obs 0`, `0 ≤ R₀`, and `I_obs 0 + R₀ ≤ N`. -/
theorem estInitState_inSimplex {N R₀ : ℝ} {I_obs : ℕ → ℝ} (hI : 0 ≤ I_obs 0) (hR : 0 ≤ R₀)
    (hle : I_obs 0 + R₀ ≤ N) : (estInitState N R₀ I_obs).InSimplex N := by
  rw [SIRState.inSimplex_iff, SIRState.isNonneg_iff, totalPop_estInitState, estInitState_S,
    estInitState_I, estInitState_R]
  exact ⟨⟨by linarith, hI, hR⟩, rfl⟩

/-- Predicted discrete frequency-dependent SIR trajectory at step `k` starting from
`estInitState N R₀ I_obs` under parameter pair `(β', γ)`. -/
noncomputable def freqDiscreteSIRPred (N R₀ : ℝ) (I_obs : ℕ → ℝ) (β' γ : ℝ) (k : ℕ) : SIRState :=
  freqDiscreteSIR β' γ N (estInitState N R₀ I_obs) k

/-- Defining equality for `Epidemiology.SIR.freqDiscreteSIRPred`. -/
theorem freqDiscreteSIRPred_def (N R₀ : ℝ) (I_obs : ℕ → ℝ) (β' γ : ℝ) (k : ℕ) :
    freqDiscreteSIRPred N R₀ I_obs β' γ k =
      freqDiscreteSIR β' γ N (estInitState N R₀ I_obs) k := rfl

/-- Step `0` of `Epidemiology.SIR.freqDiscreteSIRPred` is `estInitState N R₀ I_obs`. -/
@[simp, grind =]
theorem freqDiscreteSIRPred_zero (N R₀ : ℝ) (I_obs : ℕ → ℝ) (β' γ : ℝ) :
    freqDiscreteSIRPred N R₀ I_obs β' γ 0 = estInitState N R₀ I_obs := by
  rw [freqDiscreteSIRPred_def, freqDiscreteSIR_zero]

/-- Step `k + 1` of `Epidemiology.SIR.freqDiscreteSIRPred` applies `freqDiscreteSIRStep`. -/
@[simp, grind =]
theorem freqDiscreteSIRPred_succ (N R₀ : ℝ) (I_obs : ℕ → ℝ) (β' γ : ℝ) (k : ℕ) :
    freqDiscreteSIRPred N R₀ I_obs β' γ (k + 1) =
      freqDiscreteSIRStep β' γ N (freqDiscreteSIRPred N R₀ I_obs β' γ k) := by
  rw [freqDiscreteSIRPred_def, freqDiscreteSIR_succ, freqDiscreteSIRPred_def]

/-- Total population is conserved along `Epidemiology.SIR.freqDiscreteSIRPred`. -/
@[simp, grind =]
theorem totalPop_freqDiscreteSIRPred (N R₀ : ℝ) (I_obs : ℕ → ℝ) (β' γ : ℝ) (k : ℕ) :
    (freqDiscreteSIRPred N R₀ I_obs β' γ k).totalPop = N := by
  rw [freqDiscreteSIRPred_def, totalPop_freqDiscreteSIR, totalPop_estInitState]

/-- Forward invariance of `SIRState.InSimplex N` along `Epidemiology.SIR.freqDiscreteSIRPred`
when `0 < N`, `0 ≤ I_obs 0`, `0 ≤ R₀`, `I_obs 0 + R₀ ≤ N`, `β' ∈ [0, 1]`, and `γ ∈ [0, 1]`. -/
theorem inSimplex_freqDiscreteSIRPred {N R₀ : ℝ} {I_obs : ℕ → ℝ} (hN : 0 < N)
    (hI : 0 ≤ I_obs 0) (hR : 0 ≤ R₀) (hle : I_obs 0 + R₀ ≤ N) {β' γ : ℝ} (hβ0 : 0 ≤ β')
    (hβ1 : β' ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    (freqDiscreteSIRPred N R₀ I_obs β' γ k).InSimplex N := by
  rw [freqDiscreteSIRPred_def]
  exact inSimplex_freqDiscreteSIR (estInitState_inSimplex hI hR hle) hN hβ0 hβ1 hγ0 hγ1 k

/-- Explicit formula for the susceptible compartment at step `1` of
`Epidemiology.SIR.freqDiscreteSIRPred`. -/
theorem freqDiscreteSIRPred_one_S (N R₀ : ℝ) (I_obs : ℕ → ℝ) (β' γ : ℝ) :
    (freqDiscreteSIRPred N R₀ I_obs β' γ 1).S =
      (N - I_obs 0 - R₀) - β' * (N - I_obs 0 - R₀) * I_obs 0 / N := by
  rw [freqDiscreteSIRPred_succ, freqDiscreteSIRPred_zero, freqDiscreteSIRStep_S,
    estInitState_S, estInitState_I]

/-- Explicit formula for the infectious compartment at step `1` of
`Epidemiology.SIR.freqDiscreteSIRPred`. -/
theorem freqDiscreteSIRPred_one_I (N R₀ : ℝ) (I_obs : ℕ → ℝ) (β' γ : ℝ) :
    (freqDiscreteSIRPred N R₀ I_obs β' γ 1).I =
      I_obs 0 + β' * (N - I_obs 0 - R₀) * I_obs 0 / N - γ * I_obs 0 := by
  rw [freqDiscreteSIRPred_succ, freqDiscreteSIRPred_zero, freqDiscreteSIRStep_I,
    estInitState_S, estInitState_I]

private lemma continuous_freqDiscreteSIRPred_components (N R₀ : ℝ) (I_obs : ℕ → ℝ) (k : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ (freqDiscreteSIRPred N R₀ I_obs p.1 p.2 k).S) ∧
      Continuous (fun p : ℝ × ℝ ↦ (freqDiscreteSIRPred N R₀ I_obs p.1 p.2 k).I) ∧
      Continuous (fun p : ℝ × ℝ ↦ (freqDiscreteSIRPred N R₀ I_obs p.1 p.2 k).R) := by
  induction k with
  | zero =>
    simp only [freqDiscreteSIRPred_zero, estInitState_S, estInitState_I, estInitState_R]
    exact ⟨continuous_const, continuous_const, continuous_const⟩
  | succ k ih =>
    rcases ih with ⟨hS, hI, hR⟩
    simp only [freqDiscreteSIRPred_succ, freqDiscreteSIRStep_S, freqDiscreteSIRStep_I,
      freqDiscreteSIRStep_R]
    refine ⟨?_, ?_, ?_⟩
    · exact hS.sub (((continuous_fst.mul hS).mul hI).div_const N)
    · exact (hI.add (((continuous_fst.mul hS).mul hI).div_const N)).sub (continuous_snd.mul hI)
    · exact hR.add (continuous_snd.mul hI)

/-- Continuity of the predicted susceptible trajectory at step `k` in `(β', γ) : ℝ × ℝ`. -/
theorem continuous_freqDiscreteSIRPred_S (N R₀ : ℝ) (I_obs : ℕ → ℝ) (k : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ (freqDiscreteSIRPred N R₀ I_obs p.1 p.2 k).S) :=
  (continuous_freqDiscreteSIRPred_components N R₀ I_obs k).1

/-- Continuity of the predicted infectious trajectory at step `k` in `(β', γ) : ℝ × ℝ`. -/
theorem continuous_freqDiscreteSIRPred_I (N R₀ : ℝ) (I_obs : ℕ → ℝ) (k : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ (freqDiscreteSIRPred N R₀ I_obs p.1 p.2 k).I) :=
  (continuous_freqDiscreteSIRPred_components N R₀ I_obs k).2.1

/-- Continuity of the predicted recovered trajectory at step `k` in `(β', γ) : ℝ × ℝ`. -/
theorem continuous_freqDiscreteSIRPred_R (N R₀ : ℝ) (I_obs : ℕ → ℝ) (k : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ (freqDiscreteSIRPred N R₀ I_obs p.1 p.2 k).R) :=
  (continuous_freqDiscreteSIRPred_components N R₀ I_obs k).2.2

end Prediction

/-! ## 2. Least-Squares Objective and Feasible Domain -/

section ObjectiveAndDomain

/-- Sum-of-squared-residuals least-squares objective `J(β', γ)` over steps `0..n` comparing
the predicted infectious counts `(freqDiscreteSIRPred N R₀ I_obs β' γ k).I` to `I_obs k`. -/
noncomputable def sirLeastSquaresObj (N R₀ : ℝ) (I_obs : ℕ → ℝ) (n : ℕ) (β' γ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((freqDiscreteSIRPred N R₀ I_obs β' γ k).I - I_obs k) ^ 2

/-- Defining equality for `Epidemiology.SIR.sirLeastSquaresObj`. -/
theorem sirLeastSquaresObj_def (N R₀ : ℝ) (I_obs : ℕ → ℝ) (n : ℕ) (β' γ : ℝ) :
    sirLeastSquaresObj N R₀ I_obs n β' γ =
      ∑ k ∈ Finset.range (n + 1), ((freqDiscreteSIRPred N R₀ I_obs β' γ k).I - I_obs k) ^ 2 :=
  rfl

/-- At horizon `n = 0`, `sirLeastSquaresObj` vanishes identically because
`I_pred(0) = I_obs(0)`. -/
@[simp, grind =]
theorem sirLeastSquaresObj_zero (N R₀ : ℝ) (I_obs : ℕ → ℝ) (β' γ : ℝ) :
    sirLeastSquaresObj N R₀ I_obs 0 β' γ = 0 := by
  rw [sirLeastSquaresObj_def, Finset.sum_range_one, freqDiscreteSIRPred_zero, estInitState_I,
    sub_self, sq, mul_zero]

/-- Step-by-step recurrence for `Epidemiology.SIR.sirLeastSquaresObj`. -/
theorem sirLeastSquaresObj_succ (N R₀ : ℝ) (I_obs : ℕ → ℝ) (n : ℕ) (β' γ : ℝ) :
    sirLeastSquaresObj N R₀ I_obs (n + 1) β' γ =
      sirLeastSquaresObj N R₀ I_obs n β' γ +
        ((freqDiscreteSIRPred N R₀ I_obs β' γ (n + 1)).I - I_obs (n + 1)) ^ 2 := by
  rw [sirLeastSquaresObj_def, sirLeastSquaresObj_def, Finset.sum_range_succ]

/-- `Epidemiology.SIR.sirLeastSquaresObj` is nonnegative everywhere. -/
theorem sirLeastSquaresObj_nonneg (N R₀ : ℝ) (I_obs : ℕ → ℝ) (n : ℕ) (β' γ : ℝ) :
    0 ≤ sirLeastSquaresObj N R₀ I_obs n β' γ := by
  rw [sirLeastSquaresObj_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `Epidemiology.SIR.sirLeastSquaresObj` vanishes if and only if the predicted infectious
trajectory agrees exactly with `I_obs` at every step `k ≤ n`. -/
theorem sirLeastSquaresObj_eq_zero_iff (N R₀ : ℝ) (I_obs : ℕ → ℝ) (n : ℕ) (β' γ : ℝ) :
    sirLeastSquaresObj N R₀ I_obs n β' γ = 0 ↔
      ∀ k ≤ n, (freqDiscreteSIRPred N R₀ I_obs β' γ k).I = I_obs k := by
  rw [sirLeastSquaresObj_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h k hk
    have hsq := h k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h k hk
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), sub_self, sq, mul_zero]

/-- Continuity of `sirLeastSquaresObj` in `(β', γ) : ℝ × ℝ`. -/
theorem continuous_sirLeastSquaresObj (N R₀ : ℝ) (I_obs : ℕ → ℝ) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ sirLeastSquaresObj N R₀ I_obs n p.1 p.2) := by
  simp only [sirLeastSquaresObj_def]
  refine continuous_finsetSum (Finset.range (n + 1)) fun k _ ↦ ?_
  exact ((continuous_freqDiscreteSIRPred_I N R₀ I_obs k).sub continuous_const).pow 2

/-- Every squared residual at step `k ≤ n` is bounded above by `sirLeastSquaresObj`. -/
theorem single_sq_le_sirLeastSquaresObj (N R₀ : ℝ) (I_obs : ℕ → ℝ) {k n : ℕ} (hk : k ≤ n)
    (β' γ : ℝ) :
    ((freqDiscreteSIRPred N R₀ I_obs β' γ k).I - I_obs k) ^ 2 ≤
      sirLeastSquaresObj N R₀ I_obs n β' γ := by
  rw [sirLeastSquaresObj_def]
  exact Finset.single_le_sum
    (fun k _ ↦ sq_nonneg ((freqDiscreteSIRPred N R₀ I_obs β' γ k).I - I_obs k))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Feasible parameter domain `{ (β', γ) | 0 ≤ β' ∧ 0 ≤ γ ∧ γ ≤ 1 } = Ici 0 ×ˢ Icc 0 1` for
the least-squares estimation problem. -/
def estimationDomain : Set (ℝ × ℝ) :=
  Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1

/-- Defining equality for `Epidemiology.SIR.estimationDomain`. -/
theorem estimationDomain_def : estimationDomain = Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1 := rfl

/-- Membership characterization for `Epidemiology.SIR.estimationDomain`. -/
@[simp, grind =]
theorem mem_estimationDomain_iff (p : ℝ × ℝ) :
    p ∈ estimationDomain ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rw [estimationDomain_def, Set.mem_prod, Set.mem_Ici, Set.mem_Icc]

/-- `Epidemiology.SIR.estimationDomain` is nonempty (contains `(0, 0)`). -/
theorem nonempty_estimationDomain : estimationDomain.Nonempty :=
  ⟨(0, 0), by simp⟩

/-- `Epidemiology.SIR.estimationDomain` is closed in `ℝ × ℝ`. -/
theorem isClosed_estimationDomain : IsClosed estimationDomain := by
  rw [estimationDomain_def]
  exact isClosed_Ici.prod isClosed_Icc

end ObjectiveAndDomain

/-! ## 3. Unconditional Existence of Global Minimizers -/

section GlobalExistence

/-- In the degenerate cases `N - I_obs 0 - R₀ = 0`, `I_obs 0 = 0`, or `N = 0`, the predicted
trajectory `freqDiscreteSIRPred` is independent of the transmission coefficient `β'`. -/
theorem freqDiscreteSIRPred_eq_zero_beta_of_degenerate {N R₀ : ℝ} {I_obs : ℕ → ℝ}
    (hdeg : N - I_obs 0 - R₀ = 0 ∨ I_obs 0 = 0 ∨ N = 0) (β' γ : ℝ) (k : ℕ) :
    freqDiscreteSIRPred N R₀ I_obs β' γ k = freqDiscreteSIRPred N R₀ I_obs 0 γ k := by
  rcases hdeg with hS0 | hI0 | hN0
  · have hstep : ∀ m,
        freqDiscreteSIRPred N R₀ I_obs β' γ m = freqDiscreteSIRPred N R₀ I_obs 0 γ m ∧
          (freqDiscreteSIRPred N R₀ I_obs 0 γ m).S = 0 := by
      intro m
      induction m with
      | zero =>
        rw [freqDiscreteSIRPred_zero, freqDiscreteSIRPred_zero, estInitState_S]
        exact ⟨rfl, hS0⟩
      | succ m ih =>
        rcases ih with ⟨heq, hSm⟩
        rw [freqDiscreteSIRPred_succ, freqDiscreteSIRPred_succ, heq]
        refine ⟨?_, ?_⟩
        · ext <;> simp [hSm]
        · simp [hSm]
    exact (hstep k).1
  · have hconst : ∀ a m, freqDiscreteSIRPred N R₀ I_obs a γ m = estInitState N R₀ I_obs := by
      intro a m
      induction m with
      | zero => exact freqDiscreteSIRPred_zero N R₀ I_obs a γ
      | succ m ih =>
        rw [freqDiscreteSIRPred_succ, ih]
        ext <;> simp [hI0]
    exact (hconst β' k).trans (hconst 0 k).symm
  · induction k with
    | zero => rfl
    | succ k ih =>
      rw [freqDiscreteSIRPred_succ, freqDiscreteSIRPred_succ, ih]
      ext <;> simp [hN0]

/-- In the degenerate cases `N - I_obs 0 - R₀ = 0`, `I_obs 0 = 0`, or `N = 0`, the least-squares
objective `sirLeastSquaresObj` is independent of `β'`. -/
theorem sirLeastSquaresObj_eq_zero_beta_of_degenerate {N R₀ : ℝ} {I_obs : ℕ → ℝ}
    (hdeg : N - I_obs 0 - R₀ = 0 ∨ I_obs 0 = 0 ∨ N = 0) (n : ℕ) (β' γ : ℝ) :
    sirLeastSquaresObj N R₀ I_obs n β' γ = sirLeastSquaresObj N R₀ I_obs n 0 γ := by
  simp only [sirLeastSquaresObj_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [freqDiscreteSIRPred_eq_zero_beta_of_degenerate hdeg β' γ k]

/-- **Coercivity in `β'` uniformly over `γ ∈ [0, 1]`**: whenever `1 ≤ n` and the nondegeneracy
conditions `(estInitState N R₀ I_obs).S ≠ 0`, `(estInitState N R₀ I_obs).I ≠ 0`, and `N ≠ 0`
hold, there exists `B ≥ 0` such that `sirLeastSquaresObj ... n 0 0 ≤ sirLeastSquaresObj ... n β' γ`
for all `γ ∈ Icc 0 1` and `B < β'`. -/
theorem exists_coercive_bound_sirLeastSquaresObj {N R₀ : ℝ} {I_obs : ℕ → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hS : (estInitState N R₀ I_obs).S ≠ 0)
    (hI : (estInitState N R₀ I_obs).I ≠ 0) (hN : N ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ β' γ : ℝ, γ ∈ Icc (0 : ℝ) 1 → B < β' →
      sirLeastSquaresObj N R₀ I_obs n 0 0 ≤ sirLeastSquaresObj N R₀ I_obs n β' γ := by
  set M : ℝ := sirLeastSquaresObj N R₀ I_obs n 0 0
  have hM : 0 ≤ M := sirLeastSquaresObj_nonneg N R₀ I_obs n 0 0
  set S₀ : ℝ := (estInitState N R₀ I_obs).S
  set I₀ : ℝ := (estInitState N R₀ I_obs).I
  have hI₀_eq : I₀ = I_obs 0 := estInitState_I N R₀ I_obs
  have hS₀_eq : S₀ = N - I_obs 0 - R₀ := estInitState_S N R₀ I_obs
  set c : ℝ := S₀ * I₀ / N
  have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero hS hI) hN
  have hc_pos : 0 < |c| := abs_pos.mpr hc_ne
  refine ⟨(M + 1 + |I₀| + |I_obs 1|) / |c|, by positivity, fun β' γ hγ hβ ↦ ?_⟩
  have hmul_gt : M + 1 + |I₀| + |I_obs 1| < |c| * β' := by
    have hlt := mul_lt_mul_of_pos_left hβ hc_pos
    rwa [mul_div_cancel₀ _ hc_pos.ne'] at hlt
  have hγ_abs : |1 - γ| ≤ 1 := abs_le.mpr ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
  have hβ_nonneg : 0 ≤ β' := by
    have hB : 0 ≤ (M + 1 + |I₀| + |I_obs 1|) / |c| := by positivity
    exact hB.trans hβ.le
  set d : ℝ := (freqDiscreteSIRPred N R₀ I_obs β' γ 1).I - I_obs 1
  have hd_eq : d = c * β' + ((1 - γ) * I₀ - I_obs 1) := by
    dsimp only [d, c]
    rw [freqDiscreteSIRPred_one_I, hS₀_eq, hI₀_eq]
    ring
  have hrem : |(1 - γ) * I₀ - I_obs 1| ≤ |I₀| + |I_obs 1| := by
    have h1 : |(1 - γ) * I₀| ≤ |I₀| := by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_right hγ_abs (abs_nonneg I₀)
    exact (abs_sub _ _).trans (by linarith)
  have hd_abs_gt : M + 1 < |d| := by
    have htri : |c * β'| - |(1 - γ) * I₀ - I_obs 1| ≤ |d| := by
      have hsub := abs_sub_abs_le_abs_sub (c * β') (-((1 - γ) * I₀ - I_obs 1))
      simpa only [sub_neg_eq_add, abs_neg, ← hd_eq] using hsub
    have hcb : |c * β'| = |c| * β' := by rw [abs_mul, abs_of_nonneg hβ_nonneg]
    linarith
  have hsq : M ≤ d ^ 2 := by
    have h1 : (M + 1) ^ 2 ≤ |d| ^ 2 :=
      pow_le_pow_left₀ (by linarith) hd_abs_gt.le 2
    have h2 : M ≤ (M + 1) ^ 2 := by nlinarith
    rw [sq_abs] at h1
    exact h2.trans h1
  exact hsq.trans (single_sq_le_sirLeastSquaresObj N R₀ I_obs hn β' γ)

/-- **Unconditional existence of a global least-squares minimizer** (`\label{eq_estimacao_min}`):
for every total population `N`, initial recovered count `R₀`, observed prevalence sequence `I_obs`,
and horizon `n : ℕ`, `sirLeastSquaresObj` attains a global minimum on `estimationDomain`. -/
theorem exists_isMinOn_sirLeastSquaresObj (N R₀ : ℝ) (I_obs : ℕ → ℝ) (n : ℕ) :
    ∃ p ∈ estimationDomain,
      IsMinOn (fun q : ℝ × ℝ ↦ sirLeastSquaresObj N R₀ I_obs n q.1 q.2) estimationDomain p := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨(0, 0), by simp, ?_⟩
    rw [isMinOn_iff]
    intro q _
    simp [sirLeastSquaresObj_zero]
  · have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
    by_cases hdeg : N - I_obs 0 - R₀ = 0 ∨ I_obs 0 = 0 ∨ N = 0
    · let K : Set (ℝ × ℝ) := ({(0 : ℝ)} : Set ℝ) ×ˢ Icc (0 : ℝ) 1
      have hK_cpt : IsCompact K := isCompact_singleton.prod isCompact_Icc
      have hK_ne : K.Nonempty := ⟨(0, 0), by simp [K]⟩
      obtain ⟨p, hpK, hpmin⟩ := hK_cpt.exists_isMinOn hK_ne
        (continuous_sirLeastSquaresObj N R₀ I_obs n).continuousOn
      rw [isMinOn_iff] at hpmin
      have hp_dom : p ∈ estimationDomain := by
        rw [mem_estimationDomain_iff]
        dsimp only [K] at hpK
        rw [Set.mem_prod, Set.mem_singleton_iff, Set.mem_Icc] at hpK
        exact ⟨le_of_eq hpK.1.symm, hpK.2.1, hpK.2.2⟩
      refine ⟨p, hp_dom, ?_⟩
      rw [isMinOn_iff]
      intro q hq
      rw [mem_estimationDomain_iff] at hq
      have hq0 : (0, q.2) ∈ K := by
        dsimp only [K]
        rw [Set.mem_prod, Set.mem_singleton_iff, Set.mem_Icc]
        exact ⟨rfl, hq.2.1, hq.2.2⟩
      have hle : sirLeastSquaresObj N R₀ I_obs n p.1 p.2 ≤
          sirLeastSquaresObj N R₀ I_obs n 0 q.2 := hpmin (0, q.2) hq0
      rwa [← sirLeastSquaresObj_eq_zero_beta_of_degenerate hdeg n q.1 q.2] at hle
    · push Not at hdeg
      rcases hdeg with ⟨hS0, hI0, hN0⟩
      have hS : (estInitState N R₀ I_obs).S ≠ 0 := by simpa [estInitState_S] using hS0
      have hI : (estInitState N R₀ I_obs).I ≠ 0 := by simpa [estInitState_I] using hI0
      obtain ⟨B, hB0, hcoerc⟩ := exists_coercive_bound_sirLeastSquaresObj hn1 hS hI hN0
      let K : Set (ℝ × ℝ) := Icc (0 : ℝ) B ×ˢ Icc (0 : ℝ) 1
      have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
      have hK_ne : K.Nonempty := ⟨(0, 0), by
        dsimp only [K]
        rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
        exact ⟨⟨le_rfl, hB0⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
      obtain ⟨p, hpK, hpmin⟩ := hK_cpt.exists_isMinOn hK_ne
        (continuous_sirLeastSquaresObj N R₀ I_obs n).continuousOn
      rw [isMinOn_iff] at hpmin
      have hp_dom : p ∈ estimationDomain := by
        rw [mem_estimationDomain_iff]
        dsimp only [K] at hpK
        rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hpK
        exact ⟨hpK.1.1, hpK.2.1, hpK.2.2⟩
      refine ⟨p, hp_dom, ?_⟩
      rw [isMinOn_iff]
      intro q hq
      rw [mem_estimationDomain_iff] at hq
      by_cases hqB : q.1 ≤ B
      · have hqK : q ∈ K := by
          dsimp only [K]
          rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
          exact ⟨⟨hq.1, hqB⟩, ⟨hq.2.1, hq.2.2⟩⟩
        exact hpmin q hqK
      · have h0K : (0, 0) ∈ K := by
          dsimp only [K]
          rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
          exact ⟨⟨le_rfl, hB0⟩, ⟨le_rfl, zero_le_one⟩⟩
        have h00 : sirLeastSquaresObj N R₀ I_obs n p.1 p.2 ≤
            sirLeastSquaresObj N R₀ I_obs n 0 0 := hpmin (0, 0) h0K
        exact h00.trans (hcoerc q.1 q.2 ⟨hq.2.1, hq.2.2⟩ (lt_of_not_ge hqB))

/-- Any parameter pair `(β', γ)` that exactly reproduces `I_obs` on `0..n` is a global minimizer
of `sirLeastSquaresObj` on `estimationDomain`. -/
theorem isMinOn_sirLeastSquaresObj_of_eq (N R₀ : ℝ) (I_obs : ℕ → ℝ) (n : ℕ) {β' γ : ℝ}
    (heq : ∀ k ≤ n, (freqDiscreteSIRPred N R₀ I_obs β' γ k).I = I_obs k) :
    IsMinOn (fun q : ℝ × ℝ ↦ sirLeastSquaresObj N R₀ I_obs n q.1 q.2) estimationDomain (β', γ) := by
  rw [isMinOn_iff]
  intro q _
  dsimp only
  rw [(sirLeastSquaresObj_eq_zero_iff N R₀ I_obs n β' γ).mpr heq]
  exact sirLeastSquaresObj_nonneg N R₀ I_obs n q.1 q.2

end GlobalExistence

/-! ## 4. Exact-Data Identifiability and Degenerate Non-Identifiability -/

section Identifiability

/-- **Exact-data identifiability (zero-residual form)**: if `2 ≤ n`, `0 < N`,
`0 < (estInitState N R₀ I_obs).S`, `0 < I_obs 0`, the step-1 infectious count at `(β'₀, γ₀)` is
strictly positive, `(β'₀, γ₀) ∈ estimationDomain`, `I_obs` matches the trajectory of `(β'₀, γ₀)`
on `0..n`, and `(β', γ) ∈ estimationDomain` has zero least-squares objective, then `β' = β'₀` and
`γ = γ₀`. -/
theorem freqDiscreteSIRPred_unique_of_eq_zero {N R₀ : ℝ} {I_obs : ℕ → ℝ} {n : ℕ}
    {β'₀ γ₀ β' γ : ℝ} (hn : 2 ≤ n) (hN : 0 < N)
    (hS₀ : 0 < (estInitState N R₀ I_obs).S) (hI₀ : 0 < I_obs 0)
    (hI₁ : 0 < (freqDiscreteSIRPred N R₀ I_obs β'₀ γ₀ 1).I)
    (hp₀ : (β'₀, γ₀) ∈ estimationDomain)
    (hobs : ∀ k ≤ n, (freqDiscreteSIRPred N R₀ I_obs β'₀ γ₀ k).I = I_obs k)
    (hp : (β', γ) ∈ estimationDomain)
    (hzero : sirLeastSquaresObj N R₀ I_obs n β' γ = 0) :
    β' = β'₀ ∧ γ = γ₀ := by
  have hmatch := (sirLeastSquaresObj_eq_zero_iff N R₀ I_obs n β' γ).mp hzero
  have h1_eq : (freqDiscreteSIRPred N R₀ I_obs β' γ 1).I =
      (freqDiscreteSIRPred N R₀ I_obs β'₀ γ₀ 1).I :=
    (hmatch 1 (by omega)).trans (hobs 1 (by omega)).symm
  have h2_eq : (freqDiscreteSIRPred N R₀ I_obs β' γ 2).I =
      (freqDiscreteSIRPred N R₀ I_obs β'₀ γ₀ 2).I :=
    (hmatch 2 hn).trans (hobs 2 hn).symm
  have hstep1 : β' * (estInitState N R₀ I_obs).S / N - γ =
      β'₀ * (estInitState N R₀ I_obs).S / N - γ₀ := by
    have hmul : I_obs 0 * (β' * (estInitState N R₀ I_obs).S / N - γ) =
        I_obs 0 * (β'₀ * (estInitState N R₀ I_obs).S / N - γ₀) := by
      have hexp := h1_eq
      rw [freqDiscreteSIRPred_one_I, freqDiscreteSIRPred_one_I, ← estInitState_S] at hexp
      linarith [show I_obs 0 * (β' * (estInitState N R₀ I_obs).S / N - γ) =
        I_obs 0 + β' * (estInitState N R₀ I_obs).S * I_obs 0 / N - γ * I_obs 0 - I_obs 0 by
        ring, show I_obs 0 * (β'₀ * (estInitState N R₀ I_obs).S / N - γ₀) =
        I_obs 0 + β'₀ * (estInitState N R₀ I_obs).S * I_obs 0 / N - γ₀ * I_obs 0 - I_obs 0 by
        ring]
    exact mul_left_cancel₀ hI₀.ne' hmul
  have h2_factor : ∀ a b : ℝ,
      (freqDiscreteSIRPred N R₀ I_obs a b 2).I =
        (freqDiscreteSIRPred N R₀ I_obs a b 1).I *
          (1 + a * (freqDiscreteSIRPred N R₀ I_obs a b 1).S / N - b) := by
    intro a b
    rw [show (2 : ℕ) = 1 + 1 by rfl, freqDiscreteSIRPred_succ, freqDiscreteSIRStep_I]
    ring
  have hstep2 : β' * (freqDiscreteSIRPred N R₀ I_obs β' γ 1).S / N - γ =
      β'₀ * (freqDiscreteSIRPred N R₀ I_obs β'₀ γ₀ 1).S / N - γ₀ := by
    have hmul : (freqDiscreteSIRPred N R₀ I_obs β'₀ γ₀ 1).I *
        (1 + β' * (freqDiscreteSIRPred N R₀ I_obs β' γ 1).S / N - γ) =
        (freqDiscreteSIRPred N R₀ I_obs β'₀ γ₀ 1).I *
          (1 + β'₀ * (freqDiscreteSIRPred N R₀ I_obs β'₀ γ₀ 1).S / N - γ₀) := by
      rw [← h1_eq, ← h2_factor β' γ, h1_eq, ← h2_factor β'₀ γ₀]
      exact h2_eq
    linarith [mul_left_cancel₀ hI₁.ne' hmul]
  have hdiff : β' ^ 2 * ((estInitState N R₀ I_obs).S * I_obs 0 / N ^ 2) =
      β'₀ ^ 2 * ((estInitState N R₀ I_obs).S * I_obs 0 / N ^ 2) := by
    have hsub : (β' * (freqDiscreteSIRPred N R₀ I_obs β' γ 1).S / N - γ) -
        (β' * (estInitState N R₀ I_obs).S / N - γ) =
        (β'₀ * (freqDiscreteSIRPred N R₀ I_obs β'₀ γ₀ 1).S / N - γ₀) -
        (β'₀ * (estInitState N R₀ I_obs).S / N - γ₀) := by
      rw [hstep2, hstep1]
    rw [freqDiscreteSIRPred_one_S, freqDiscreteSIRPred_one_S, ← estInitState_S] at hsub
    have hL : (β' * ((estInitState N R₀ I_obs).S -
        β' * (estInitState N R₀ I_obs).S * I_obs 0 / N) / N - γ) -
        (β' * (estInitState N R₀ I_obs).S / N - γ) =
        -(β' ^ 2 * ((estInitState N R₀ I_obs).S * I_obs 0 / N ^ 2)) := by
      field_simp [hN.ne']
      ring
    have hR : (β'₀ * ((estInitState N R₀ I_obs).S -
        β'₀ * (estInitState N R₀ I_obs).S * I_obs 0 / N) / N - γ₀) -
        (β'₀ * (estInitState N R₀ I_obs).S / N - γ₀) =
        -(β'₀ ^ 2 * ((estInitState N R₀ I_obs).S * I_obs 0 / N ^ 2)) := by
      field_simp [hN.ne']
      ring
    linarith
  have hfac_pos : 0 < (estInitState N R₀ I_obs).S * I_obs 0 / N ^ 2 := by positivity
  have hsq : β' ^ 2 = β'₀ ^ 2 := mul_right_cancel₀ hfac_pos.ne' hdiff
  rw [mem_estimationDomain_iff] at hp hp₀
  have hβ_eq : β' = β'₀ := (sq_eq_sq₀ hp.1 hp₀.1).mp hsq
  refine ⟨hβ_eq, ?_⟩
  rw [hβ_eq] at hstep1
  linarith

/-- **Exact-data identifiability (global-minimizer form)**: any global minimizer `(β', γ)` of
`sirLeastSquaresObj` on `estimationDomain` under the exact-data hypotheses of
`freqDiscreteSIRPred_unique_of_eq_zero` satisfies `β' = β'₀` and `γ = γ₀`. -/
theorem freqDiscreteSIRPred_unique_of_isMinOn {N R₀ : ℝ} {I_obs : ℕ → ℝ} {n : ℕ}
    {β'₀ γ₀ β' γ : ℝ} (hn : 2 ≤ n) (hN : 0 < N)
    (hS₀ : 0 < (estInitState N R₀ I_obs).S) (hI₀ : 0 < I_obs 0)
    (hI₁ : 0 < (freqDiscreteSIRPred N R₀ I_obs β'₀ γ₀ 1).I)
    (hp₀ : (β'₀, γ₀) ∈ estimationDomain)
    (hobs : ∀ k ≤ n, (freqDiscreteSIRPred N R₀ I_obs β'₀ γ₀ k).I = I_obs k)
    (hp : (β', γ) ∈ estimationDomain)
    (hmin : IsMinOn (fun q : ℝ × ℝ ↦ sirLeastSquaresObj N R₀ I_obs n q.1 q.2)
      estimationDomain (β', γ)) :
    β' = β'₀ ∧ γ = γ₀ := by
  rw [isMinOn_iff] at hmin
  have hle : sirLeastSquaresObj N R₀ I_obs n β' γ ≤ sirLeastSquaresObj N R₀ I_obs n β'₀ γ₀ :=
    hmin (β'₀, γ₀) hp₀
  have h0 : sirLeastSquaresObj N R₀ I_obs n β'₀ γ₀ = 0 :=
    (sirLeastSquaresObj_eq_zero_iff N R₀ I_obs n β'₀ γ₀).mpr hobs
  have hnonneg : 0 ≤ sirLeastSquaresObj N R₀ I_obs n β' γ :=
    sirLeastSquaresObj_nonneg N R₀ I_obs n β' γ
  exact freqDiscreteSIRPred_unique_of_eq_zero hn hN hS₀ hI₀ hI₁ hp₀ hobs hp (by linarith)

/-- When `I_obs 0 = 0`, the predicted trajectory `freqDiscreteSIRPred` stays fixed at
`estInitState N R₀ I_obs` for all `β'`, `γ`, and `k`. -/
theorem freqDiscreteSIRPred_eq_init_of_init_I_eq_zero (N R₀ : ℝ) {I_obs : ℕ → ℝ}
    (hI0 : I_obs 0 = 0) (β' γ : ℝ) (k : ℕ) :
    freqDiscreteSIRPred N R₀ I_obs β' γ k = estInitState N R₀ I_obs := by
  induction k with
  | zero => exact freqDiscreteSIRPred_zero N R₀ I_obs β' γ
  | succ k ih =>
    rw [freqDiscreteSIRPred_succ, ih]
    ext <;> simp [hI0]

/-- When `I_obs 0 = 0`, `sirLeastSquaresObj N R₀ I_obs n β' γ` equals
`∑ k ∈ Finset.range (n + 1), (I_obs k) ^ 2`. -/
theorem sirLeastSquaresObj_eq_sum_sq_of_init_I_eq_zero (N R₀ : ℝ) {I_obs : ℕ → ℝ}
    (hI0 : I_obs 0 = 0) (n : ℕ) (β' γ : ℝ) :
    sirLeastSquaresObj N R₀ I_obs n β' γ = ∑ k ∈ Finset.range (n + 1), (I_obs k) ^ 2 := by
  rw [sirLeastSquaresObj_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [freqDiscreteSIRPred_eq_init_of_init_I_eq_zero N R₀ hI0 β' γ k, estInitState_I, hI0,
    zero_sub, neg_sq]

/-- **Non-identifiability at zero initial prevalence**: when `I_obs 0 = 0`, the least-squares
objective `sirLeastSquaresObj` is completely independent of `(β', γ)`. -/
theorem sirLeastSquaresObj_eq_const_of_init_I_eq_zero (N R₀ : ℝ) {I_obs : ℕ → ℝ}
    (hI0 : I_obs 0 = 0) (n : ℕ) (β' γ β'₁ γ₁ : ℝ) :
    sirLeastSquaresObj N R₀ I_obs n β' γ = sirLeastSquaresObj N R₀ I_obs n β'₁ γ₁ :=
  (sirLeastSquaresObj_eq_sum_sq_of_init_I_eq_zero N R₀ hI0 n β' γ).trans
    (sirLeastSquaresObj_eq_sum_sq_of_init_I_eq_zero N R₀ hI0 n β'₁ γ₁).symm

end Identifiability

/-! ## 5. 1978 Boarding-School Scale and Synthetic Global-Minimizer Witness -/

section BoardingSchoolWitness

/-- Closed student population `N = 763` of the 1978 English boarding-school influenza outbreak
cited in Section 10. -/
def boardingSchoolPop : ℝ := 763

/-- Defining equality for `Epidemiology.SIR.boardingSchoolPop`. -/
theorem boardingSchoolPop_def : boardingSchoolPop = 763 := rfl

/-- Any initial data `(R₀, I_obs)` with `0 ≤ I_obs 0`, `0 ≤ R₀`, and `I_obs 0 + R₀ ≤ 763` yields
an initial state in `SIRState.InSimplex boardingSchoolPop`. -/
theorem boardingSchool_estInitState_inSimplex {R₀ : ℝ} {I_obs : ℕ → ℝ}
    (hI : 0 ≤ I_obs 0) (hR : 0 ≤ R₀) (hle : I_obs 0 + R₀ ≤ boardingSchoolPop) :
    (estInitState boardingSchoolPop R₀ I_obs).InSimplex boardingSchoolPop :=
  estInitState_inSimplex hI hR hle

/-- Global minimizer existence for `sirLeastSquaresObj` at the 1978 boarding-school population
scale `boardingSchoolPop = 763`. -/
theorem boardingSchool_exists_isMinOn (R₀ : ℝ) (I_obs : ℕ → ℝ) (n : ℕ) :
    ∃ p ∈ estimationDomain,
      IsMinOn (fun q : ℝ × ℝ ↦ sirLeastSquaresObj boardingSchoolPop R₀ I_obs n q.1 q.2)
        estimationDomain p :=
  exists_isMinOn_sirLeastSquaresObj boardingSchoolPop R₀ I_obs n

/-- Synthetic prevalence observation sequence at the 1978 boarding-school scale `N = 763`,
starting from `(S₀, I₀, R₀) = (762, 1, 0)` with parameters `(β'₀, γ₀) = (1, 1 / 2)`. -/
noncomputable def boardingSchoolSynthObs (k : ℕ) : ℝ :=
  (freqDiscreteSIR 1 (1 / 2) boardingSchoolPop ⟨762, 1, 0⟩ k).I

/-- Defining equality for `Epidemiology.SIR.boardingSchoolSynthObs`. -/
theorem boardingSchoolSynthObs_def (k : ℕ) :
    boardingSchoolSynthObs k =
      (freqDiscreteSIR 1 (1 / 2) boardingSchoolPop ⟨762, 1, 0⟩ k).I := rfl

/-- Initial prevalence of `Epidemiology.SIR.boardingSchoolSynthObs` is `1`. -/
@[simp, grind =]
theorem boardingSchoolSynthObs_zero : boardingSchoolSynthObs 0 = 1 := by
  rw [boardingSchoolSynthObs_def, freqDiscreteSIR_zero]

/-- Initial state reconstructed for `boardingSchoolSynthObs` with `R₀ = 0` equals `⟨762, 1, 0⟩`. -/
theorem boardingSchoolSynth_initState :
    estInitState boardingSchoolPop 0 boardingSchoolSynthObs = ⟨762, 1, 0⟩ := by
  rw [estInitState_def, boardingSchoolPop_def, boardingSchoolSynthObs_zero]
  ext <;> norm_num

/-- `estInitState boardingSchoolPop 0 boardingSchoolSynthObs` lies in
`SIRState.InSimplex boardingSchoolPop`. -/
theorem boardingSchoolSynth_initState_inSimplex :
    (estInitState boardingSchoolPop 0 boardingSchoolSynthObs).InSimplex boardingSchoolPop :=
  boardingSchool_estInitState_inSimplex
    (by rw [boardingSchoolSynthObs_zero]; norm_num)
    (by norm_num)
    (by rw [boardingSchoolSynthObs_zero, boardingSchoolPop_def]; norm_num)

/-- The predicted trajectory for `boardingSchoolSynthObs` at `(1, 1 / 2)` stays in
`SIRState.InSimplex boardingSchoolPop` for every step `k`. -/
theorem boardingSchoolSynth_inSimplex (k : ℕ) :
    (freqDiscreteSIRPred boardingSchoolPop 0 boardingSchoolSynthObs 1 (1 / 2) k).InSimplex
      boardingSchoolPop :=
  inSimplex_freqDiscreteSIRPred
    (by rw [boardingSchoolPop_def]; norm_num)
    (by rw [boardingSchoolSynthObs_zero]; norm_num)
    (by norm_num)
    (by rw [boardingSchoolSynthObs_zero, boardingSchoolPop_def]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) k

private lemma boardingSchoolSynthPred_eq_obs (k : ℕ) :
    (freqDiscreteSIRPred boardingSchoolPop 0 boardingSchoolSynthObs 1 (1 / 2) k).I =
      boardingSchoolSynthObs k := by
  rw [freqDiscreteSIRPred_def, boardingSchoolSynth_initState, boardingSchoolSynthObs_def]

private lemma boardingSchoolSynthObs_one : boardingSchoolSynthObs 1 = 2287 / 1526 := by
  rw [boardingSchoolSynthObs_def, freqDiscreteSIR_succ, freqDiscreteSIR_zero,
    freqDiscreteSIRStep_I, boardingSchoolPop_def]
  norm_num

/-- The objective `sirLeastSquaresObj` on `boardingSchoolSynthObs` at horizon `n = 2` vanishes at
`(1, 1 / 2)`. -/
theorem boardingSchoolSynth_obj_eq_zero :
    sirLeastSquaresObj boardingSchoolPop 0 boardingSchoolSynthObs 2 1 (1 / 2) = 0 :=
  (sirLeastSquaresObj_eq_zero_iff boardingSchoolPop 0 boardingSchoolSynthObs 2 1 (1 / 2)).mpr
    fun k _ ↦ boardingSchoolSynthPred_eq_obs k

/-- `(1, 1 / 2)` belongs to `Epidemiology.SIR.estimationDomain`. -/
theorem boardingSchoolSynth_mem_estimationDomain :
    ((1 : ℝ), (1 / 2 : ℝ)) ∈ estimationDomain := by
  rw [mem_estimationDomain_iff]
  norm_num

/-- `(1, 1 / 2)` is a global minimizer of `sirLeastSquaresObj` on `estimationDomain` for the
synthetic `N = 763` boarding-school trajectory at horizon `n = 2`. -/
theorem boardingSchoolSynth_isMinOn :
    IsMinOn (fun q : ℝ × ℝ ↦
      sirLeastSquaresObj boardingSchoolPop 0 boardingSchoolSynthObs 2 q.1 q.2)
      estimationDomain (1, 1 / 2) :=
  isMinOn_sirLeastSquaresObj_of_eq boardingSchoolPop 0 boardingSchoolSynthObs 2
    fun k _ ↦ boardingSchoolSynthPred_eq_obs k

/-- `(1, 1 / 2)` is the unique global minimizer of `sirLeastSquaresObj` on `estimationDomain` for
the synthetic `N = 763` boarding-school trajectory at horizon `n = 2`. -/
theorem boardingSchoolSynth_unique_isMinOn {p : ℝ × ℝ} (hp : p ∈ estimationDomain)
    (hmin : IsMinOn (fun q : ℝ × ℝ ↦
      sirLeastSquaresObj boardingSchoolPop 0 boardingSchoolSynthObs 2 q.1 q.2)
      estimationDomain p) :
    p = (1, 1 / 2) := by
  have h1_eq : (freqDiscreteSIRPred boardingSchoolPop 0 boardingSchoolSynthObs 1 (1 / 2) 1).I =
      2287 / 1526 := by
    rw [boardingSchoolSynthPred_eq_obs 1, boardingSchoolSynthObs_one]
  have huniq := freqDiscreteSIRPred_unique_of_isMinOn (n := 2) (β'₀ := 1) (γ₀ := 1 / 2)
    (β' := p.1) (γ := p.2) le_rfl (by rw [boardingSchoolPop_def]; norm_num)
    (by rw [boardingSchoolSynth_initState]; norm_num)
    (by rw [boardingSchoolSynthObs_zero]; norm_num)
    (by rw [h1_eq]; norm_num)
    boardingSchoolSynth_mem_estimationDomain
    (fun k _ ↦ boardingSchoolSynthPred_eq_obs k)
    hp hmin
  ext
  · exact huniq.1
  · exact huniq.2

/-- Non-triviality witness: at `(β', γ) = (0, 0)`, the synthetic `N = 763` boarding-school
objective at horizon `n = 2` is strictly positive. -/
theorem boardingSchoolSynth_zero_pos :
    0 < sirLeastSquaresObj boardingSchoolPop 0 boardingSchoolSynthObs 2 0 0 := by
  have h1 : (freqDiscreteSIRPred boardingSchoolPop 0 boardingSchoolSynthObs 0 0 1).I = 1 := by
    rw [freqDiscreteSIRPred_one_I, boardingSchoolSynthObs_zero]
    ring
  have hsq : 0 < ((freqDiscreteSIRPred boardingSchoolPop 0 boardingSchoolSynthObs 0 0 1).I -
      boardingSchoolSynthObs 1) ^ 2 := by
    rw [h1, boardingSchoolSynthObs_one]
    norm_num
  exact hsq.trans_le (single_sq_le_sirLeastSquaresObj boardingSchoolPop 0 boardingSchoolSynthObs
    (by norm_num : 1 ≤ 2) 0 0)

end BoardingSchoolWitness

end Papers.arxiv_2609_21904
