module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sucheol Lee, Donghwan Kim, "Accelerated
   Algorithms for Stochastic Monotone Inclusions with Fixed Queries", arXiv:2609.35631,
   https://arxiv.org/abs/2609.35631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35631.RAINSubroutine

import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# RAIN Second-Moment Convergence and Oracle Complexity (Proposition A.1)

Constructive first-principles formalization under standard Lean axioms of the Recursive
Anchored Inexact Extragradient (RAIN) method and Proposition A.1
(`\label{prop:rain-squared-residual}`) from *Accelerated Algorithms for Stochastic Monotone
Inclusions with Fixed Queries* (`arXiv:2609.35631`, Appendix A.1).

Built on `Papers.arxiv_2609_35631.RAINSubroutine`, this module constructs the complete
multi-stage RAIN algorithm (`rainNumStages`, `rainStageSteps`, `rainStageStepSize`,
`rainStageOffset`, `rainTotalQueries`, `rainStageIterate`, `rainOutput`) and proves the
squared-residual convergence guarantee (`rain_squared_residual_accuracy`), explicit
non-asymptotic oracle complexity bound (`rain_oracle_complexity_bound`), and combined
Proposition A.1 (`rain_squared_residual_proposition`).

## Main declarations

- `Papers.arxiv_2609_35631.rainOuterLambda`, `Papers.arxiv_2609_35631.rainInnerDelta`,
  `Papers.arxiv_2609_35631.rainSubM`, `Papers.arxiv_2609_35631.rainNumStages`,
  `Papers.arxiv_2609_35631.rainStageMu`, `Papers.arxiv_2609_35631.rainStageLip`,
  `Papers.arxiv_2609_35631.rainStageTol`, `Papers.arxiv_2609_35631.rainStageStepSize`,
  `Papers.arxiv_2609_35631.rainStageSteps`, `Papers.arxiv_2609_35631.rainStageOffset`,
  `Papers.arxiv_2609_35631.rainTotalQueries`, `Papers.arxiv_2609_35631.rainStageIterate`,
  `Papers.arxiv_2609_35631.rainOutput`
- `Papers.arxiv_2609_35631.rain_squared_residual_accuracy`
- `Papers.arxiv_2609_35631.rain_oracle_complexity_bound`
- `Papers.arxiv_2609_35631.rain_squared_residual_proposition`

## Source correspondence

Anchored to `appendices/rain.tex` (Appendix A.1):
- `\label{prop:rain-squared-residual}`: `rain_squared_residual_accuracy`,
  `rain_oracle_complexity_bound`, `rain_squared_residual_proposition`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2609_35631

/-! ### Complete Constructive RAIN Algorithm and Proposition A.1 -/

section ConstructiveRAIN

/-- Outer Tikhonov regularization parameter $\lambda_0 = \sqrt{\varepsilon} / (2 D)$. -/
noncomputable def rainOuterLambda (D ε : ℝ) : ℝ := Real.sqrt ε / (2 * D)

/-- Inner regularized residual target $\delta = \sqrt{\varepsilon} / 2$. -/
noncomputable def rainInnerDelta (ε : ℝ) : ℝ := Real.sqrt ε / 2

/-- Lipschitz constant $M = L + \lambda_0$ of the outer regularized operator $G$. -/
noncomputable def rainSubM (L D ε : ℝ) : ℝ := L + rainOuterLambda D ε

/-- Number of RAIN stages $S(L, D, \varepsilon)$ ($0$ if $L D \le \sqrt{\varepsilon}$). -/
noncomputable def rainNumStages (L D ε : ℝ) : ℕ :=
  if L * D ≤ Real.sqrt ε then 0
  else Nat.clog 2 (Nat.ceil (rainSubM L D ε / rainOuterLambda D ε)) + 1

/-- Strong monotonicity modulus $\mu_s = 2^s \lambda_0$ of the stage-$s$ subproblem. -/
noncomputable def rainStageMu (D ε : ℝ) (s : ℕ) : ℝ :=
  rainLambda (rainOuterLambda D ε) s

/-- Lipschitz constant upper bound $M_s = M + 2 \mu_s$ of the stage-$s$ subproblem. -/
noncomputable def rainStageLip (L D ε : ℝ) (s : ℕ) : ℝ :=
  rainSubM L D ε + 2 * rainStageMu D ε s

/-- Per-stage RMS error tolerance $\tau_s = \delta / (\mu_s S)$ for stage $s$. -/
noncomputable def rainStageTol (L D ε : ℝ) (s : ℕ) : ℝ :=
  rainInnerDelta ε / (rainStageMu D ε s * (rainNumStages L D ε : ℝ))

/-- Step size $\eta_s$ for stage $s$ of RAIN. -/
noncomputable def rainStageStepSize (L D σ ε : ℝ) (s : ℕ) : ℝ :=
  (3 * rainStageLip L D ε s +
    15 * σ ^ 2 / (4 * rainStageMu D ε s * rainStageTol L D ε s ^ 2))⁻¹

/-- Inner SEG iteration budget $K_s$ for stage $s$ of RAIN. -/
noncomputable def rainStageSteps (L D σ ε : ℝ) (s : ℕ) : ℕ :=
  let η := rainStageStepSize L D σ ε s
  let μ := rainStageMu D ε s
  let S := rainNumStages L D ε
  if s = 0 then Nat.ceil ((3 / (4 * η * μ)) * Real.log (8 * (S : ℝ) ^ 2))
  else Nat.ceil ((3 / (4 * η * μ)) * Real.log 8)

/-- Cumulative inner SEG step offset $\sum_{j < s} K_j$ prior to stage $s$. -/
noncomputable def rainStageOffset (L D σ ε : ℝ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => rainStageOffset L D σ ε s + rainStageSteps L D σ ε s

/-- Total stochastic oracle query count of RAIN (`2` queries per inner SEG step). -/
noncomputable def rainTotalQueries (L D σ ε : ℝ) : ℕ :=
  2 * ∑ s ∈ Finset.range (rainNumStages L D ε), rainStageSteps L D σ ε s

/-- Constructive multi-stage RAIN state producing the prefix of stage iterates `0, ..., s`. -/
noncomputable def rainStageIterate {Ξ H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (Fξ : Ξ → H → H) (z₀ : H) (L D σ ε : ℝ) (ξ ζ : ℕ → Ξ) : ℕ → (ℕ → H)
  | 0 => fun _ ↦ z₀
  | s + 1 =>
    let zPrev := rainStageIterate Fξ z₀ L D σ ε ξ ζ s
    let lam₀ := rainOuterLambda D ε
    let off := rainStageOffset L D σ ε s
    let η := rainStageStepSize L D σ ε s
    let K := rainStageSteps L D σ ε s
    let Gξ_s : Ξ → H → H := fun a x ↦
      Fξ a x + lam₀ • (x - z₀) + ∑ j ∈ Finset.range s, rainLambda lam₀ j • (x - zPrev (j + 1))
    let zNext := segIter Gξ_s η (zPrev s) (fun j ↦ ξ (off + j)) (fun j ↦ ζ (off + j)) K
    fun k ↦ if k ≤ s then zPrev k else zNext

/-- Constructive RAIN output $z_S$. -/
noncomputable def rainOutput {Ξ H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (Fξ : Ξ → H → H) (z₀ : H) (L D σ ε : ℝ) (ξ ζ : ℕ → Ξ) : H :=
  rainStageIterate Fξ z₀ L D σ ε ξ ζ (rainNumStages L D ε) (rainNumStages L D ε)

private lemma rainStageIterate_eq_of_le {Ξ H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (Fξ : Ξ → H → H) (z₀ : H) (L D σ ε : ℝ) (ξ ζ : ℕ → Ξ) {s t k : ℕ}
    (hk : k ≤ s) (hst : s ≤ t) :
    rainStageIterate Fξ z₀ L D σ ε ξ ζ t k = rainStageIterate Fξ z₀ L D σ ε ξ ζ s k := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    have hkt : k ≤ t := hk.trans hst
    simp [rainStageIterate, hkt, ih]

private lemma rainStageIterate_succ_self {Ξ H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (Fξ : Ξ → H → H) (z₀ : H) (L D σ ε : ℝ) (ξ ζ : ℕ → Ξ) (s : ℕ) :
    rainStageIterate Fξ z₀ L D σ ε ξ ζ (s + 1) (s + 1) =
      let zPrev := rainStageIterate Fξ z₀ L D σ ε ξ ζ s
      let lam₀ := rainOuterLambda D ε
      let off := rainStageOffset L D σ ε s
      let η := rainStageStepSize L D σ ε s
      let K := rainStageSteps L D σ ε s
      let Gξ_s : Ξ → H → H := fun a x ↦
        Fξ a x + lam₀ • (x - z₀) + ∑ j ∈ Finset.range s, rainLambda lam₀ j • (x - zPrev (j + 1))
      segIter Gξ_s η (zPrev s) (fun j ↦ ξ (off + j)) (fun j ↦ ζ (off + j)) K := by
  simp [rainStageIterate]

section AccuracyAndComplexity

private lemma rainOuterLambda_pos {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    0 < rainOuterLambda D ε := div_pos (Real.sqrt_pos.mpr hε) (by positivity)

private lemma rainSubM_pos {L D ε : ℝ} (hL : 0 < L) (hD : 0 < D) (hε : 0 < ε) :
    0 < rainSubM L D ε := add_pos hL (rainOuterLambda_pos hD hε)

private lemma rainNumStages_ge_two {L D ε : ℝ} (hL : 0 < L) (hD : 0 < D) (hε : 0 < ε)
    (hgt : Real.sqrt ε < L * D) : 2 ≤ rainNumStages L D ε := by
  have hnot : ¬ (L * D ≤ Real.sqrt ε) := not_le.mpr hgt
  rw [rainNumStages, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
  have hlam : 0 < rainOuterLambda D ε := rainOuterLambda_pos hD hε
  have hratio : 1 < rainSubM L D ε / rainOuterLambda D ε := by
    rw [one_lt_div hlam, rainSubM]
    linarith
  have hceil : 1 < Nat.ceil (rainSubM L D ε / rainOuterLambda D ε) :=
    Nat.one_lt_cast.mp (hratio.trans_le (Nat.le_ceil _))
  have hclog : 1 ≤ Nat.clog 2 (Nat.ceil (rainSubM L D ε / rainOuterLambda D ε)) :=
    Nat.clog_pos (by norm_num) hceil
  omega

private lemma rainSubM_le_rainStageMu_pred {L D ε : ℝ} (hD : 0 < D) (hε : 0 < ε)
    (hgt : Real.sqrt ε < L * D) :
    rainSubM L D ε ≤ rainStageMu D ε (rainNumStages L D ε - 1) := by
  have hnot : ¬ (L * D ≤ Real.sqrt ε) := not_le.mpr hgt
  have hS : rainNumStages L D ε - 1 =
      Nat.clog 2 (Nat.ceil (rainSubM L D ε / rainOuterLambda D ε)) := by
    rw [rainNumStages, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]; omega
  rw [rainStageMu, rainLambda_def, hS]
  have hlam : 0 < rainOuterLambda D ε := rainOuterLambda_pos hD hε
  have hpow : (Nat.ceil (rainSubM L D ε / rainOuterLambda D ε) : ℝ) ≤
      (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (rainSubM L D ε / rainOuterLambda D ε)) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) _
  have hdiv : rainSubM L D ε / rainOuterLambda D ε ≤
      (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (rainSubM L D ε / rainOuterLambda D ε)) :=
    (Nat.le_ceil _).trans hpow
  exact (div_le_iff₀ hlam).mp hdiv

private lemma rainStageMu_pos {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) (s : ℕ) :
    0 < rainStageMu D ε s := rainLambda_pos (rainOuterLambda_pos hD hε) s

private lemma two_mul_rainStageMu_le_rainStageLip {L D ε : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hε : 0 < ε) (s : ℕ) :
    2 * rainStageMu D ε s ≤ rainStageLip L D ε s := by
  rw [rainStageLip]
  linarith [rainSubM_pos hL hD hε]

private lemma rainStageTol_pos {L D ε : ℝ} (hL : 0 < L) (hD : 0 < D) (hε : 0 < ε)
    (hgt : Real.sqrt ε < L * D) (s : ℕ) : 0 < rainStageTol L D ε s := by
  have hS : 0 < (rainNumStages L D ε : ℝ) := by
    exact_mod_cast (by linarith [rainNumStages_ge_two hL hD hε hgt] : 0 < rainNumStages L D ε)
  have hδ : 0 < rainInnerDelta ε := by rw [rainInnerDelta]; positivity [Real.sqrt_pos.mpr hε]
  exact div_pos hδ (mul_pos (rainStageMu_pos hD hε s) hS)

private lemma rainStageStepSize_pos {L D σ ε : ℝ} (hL : 0 < L) (hD : 0 < D) (_hσ : 0 ≤ σ)
    (hε : 0 < ε) (hgt : Real.sqrt ε < L * D) (s : ℕ) :
    0 < rainStageStepSize L D σ ε s := by
  have hM : 0 < rainStageLip L D ε s :=
    lt_of_lt_of_le (by positivity [rainStageMu_pos hD hε s])
      (two_mul_rainStageMu_le_rainStageLip hL hD hε s)
  have hμ : 0 < rainStageMu D ε s := rainStageMu_pos hD hε s
  have hτ : 0 < rainStageTol L D ε s := rainStageTol_pos hL hD hε hgt s
  rw [rainStageStepSize, inv_pos]
  positivity

private lemma rainStageStepSize_mul_lip_le {L D σ ε : ℝ} (hL : 0 < L) (hD : 0 < D) (hσ : 0 ≤ σ)
    (hε : 0 < ε) (hgt : Real.sqrt ε < L * D) (s : ℕ) :
    rainStageStepSize L D σ ε s * rainStageLip L D ε s ≤ 1 / 3 := by
  have hη := rainStageStepSize_pos hL hD hσ hε hgt s
  have hM : 0 < rainStageLip L D ε s :=
    lt_of_lt_of_le (by positivity [rainStageMu_pos hD hε s])
      (two_mul_rainStageMu_le_rainStageLip hL hD hε s)
  have hμ : 0 < rainStageMu D ε s := rainStageMu_pos hD hε s
  have hτ : 0 < rainStageTol L D ε s := rainStageTol_pos hL hD hε hgt s
  have hden_ge : 3 * rainStageLip L D ε s ≤ (rainStageStepSize L D σ ε s)⁻¹ := by
    rw [rainStageStepSize, inv_inv]
    have hnn : 0 ≤ 15 * σ ^ 2 / (4 * rainStageMu D ε s * rainStageTol L D ε s ^ 2) := by
      positivity
    linarith
  rw [show rainStageStepSize L D σ ε s * rainStageLip L D ε s =
      rainStageLip L D ε s / (rainStageStepSize L D σ ε s)⁻¹ by rw [div_inv_eq_mul, mul_comm]]
  rw [div_le_iff₀ (inv_pos.mpr hη)]
  linarith

private lemma rainStageStepSize_var_le {L D σ ε : ℝ} (hL : 0 < L) (hD : 0 < D) (hσ : 0 ≤ σ)
    (hε : 0 < ε) (hgt : Real.sqrt ε < L * D) (s : ℕ) :
    (15 * rainStageStepSize L D σ ε s * σ ^ 2) / (8 * rainStageMu D ε s) ≤
      rainStageTol L D ε s ^ 2 / 2 := by
  have hη := rainStageStepSize_pos hL hD hσ hε hgt s
  have hμ : 0 < rainStageMu D ε s := rainStageMu_pos hD hε s
  have hτ : 0 < rainStageTol L D ε s := rainStageTol_pos hL hD hε hgt s
  have hden_ge : 15 * σ ^ 2 / (4 * rainStageMu D ε s * rainStageTol L D ε s ^ 2) ≤
      (rainStageStepSize L D σ ε s)⁻¹ := by
    rw [rainStageStepSize, inv_inv]
    have hM : 0 < rainStageLip L D ε s :=
      lt_of_lt_of_le (by positivity) (two_mul_rainStageMu_le_rainStageLip hL hD hε s)
    linarith
  have h1 : 15 * σ ^ 2 / (4 * rainStageMu D ε s * rainStageTol L D ε s ^ 2) *
      rainStageStepSize L D σ ε s ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hden_ge hη.le
    rwa [inv_mul_cancel₀ hη.ne'] at this
  have h2 : 15 * rainStageStepSize L D σ ε s * σ ^ 2 ≤
      4 * rainStageMu D ε s * rainStageTol L D ε s ^ 2 := by
    have hpos : 0 < 4 * rainStageMu D ε s * rainStageTol L D ε s ^ 2 := by positivity
    have := (div_le_iff₀ hpos).mp (by
      calc 15 * rainStageStepSize L D σ ε s * σ ^ 2 /
              (4 * rainStageMu D ε s * rainStageTol L D ε s ^ 2)
          = (15 * σ ^ 2 / (4 * rainStageMu D ε s * rainStageTol L D ε s ^ 2)) *
              rainStageStepSize L D σ ε s := by ring
        _ ≤ 1 := h1)
    linarith
  rw [div_le_div_iff₀ (by positivity) two_pos]
  linarith

private lemma one_sub_contraction_pow_le {η μ α : ℝ} {K : ℕ} (hη : 0 < η) (hμ : 0 < μ)
    (hbd : (4 / 3) * η * μ ≤ 1 / 2) (hα : 1 ≤ α)
    (hK : (3 / (4 * η * μ)) * Real.log α ≤ (K : ℝ)) :
    (1 - (4 / 3) * η * μ) ^ K ≤ 1 / α := by
  have h1 : 0 < 1 - (4 / 3) * η * μ := by linarith
  have hexp_le : 1 - (4 / 3) * η * μ ≤ Real.exp (-((4 / 3) * η * μ)) := by
    linarith [Real.add_one_le_exp (-((4 / 3) * η * μ))]
  have hpow_le : (1 - (4 / 3) * η * μ) ^ K ≤ Real.exp (-((4 / 3) * η * μ) * K) := by
    calc (1 - (4 / 3) * η * μ) ^ K
        ≤ (Real.exp (-((4 / 3) * η * μ))) ^ K := pow_le_pow_left₀ h1.le hexp_le K
      _ = Real.exp ((K : ℝ) * (-((4 / 3) * η * μ))) := (Real.exp_nat_mul _ K).symm
      _ = Real.exp (-((4 / 3) * η * μ) * K) := by ring_nf
  have harg : Real.log α ≤ ((4 / 3) * η * μ) * (K : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ (4 / 3) * η * μ)
    have hcancel : (4 / 3) * η * μ * (3 / (4 * η * μ) * Real.log α) = Real.log α := by
      field_simp [hη.ne', hμ.ne']
    rwa [hcancel] at hmul
  calc (1 - (4 / 3) * η * μ) ^ K
      ≤ Real.exp (-((4 / 3) * η * μ) * K) := hpow_le
    _ ≤ Real.exp (-Real.log α) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / α := by rw [Real.exp_neg, Real.exp_log (by linarith), one_div]

private lemma rainStageRoot_eq_regZero_shift {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {G : H → H} {lam₀ M : ℝ} (hlam₀ : 0 < lam₀)
    (hM : 0 ≤ M) (hG_mono : IsStronglyMonotoneOperator lam₀ G)
    (hG_lip : LipschitzWith M.toNNReal G) (z : ℕ → H) (s : ℕ) :
    rainStageRoot G lam₀ z s =
      regZero (fun x ↦ G x + rainAccum lam₀ s • x - rainLambda lam₀ s • x)
        (MonotoneOperator.ofFun 0) (rainLambda lam₀ s)
        ((rainLambda lam₀ s)⁻¹ • ∑ j ∈ Finset.range s, rainLambda lam₀ j • z (j + 1)) := by
  have hA0 : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun (0 : H → H)) :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by simp) continuous_const
  have hm' : IsMonotoneOperator
      (fun x ↦ G x + rainAccum lam₀ s • x - rainLambda lam₀ s • x) := by
    intro x y
    have hg := hG_mono x y
    have hsub : (G x + rainAccum lam₀ s • x - rainLambda lam₀ s • x) -
        (G y + rainAccum lam₀ s • y - rainLambda lam₀ s • y) =
        (G x - G y) - lam₀ • (x - y) := by
      have hacc : rainAccum lam₀ s - rainLambda lam₀ s = -lam₀ := by
        linarith [add_rainAccum_eq_rainLambda lam₀ s]
      calc (G x + rainAccum lam₀ s • x - rainLambda lam₀ s • x) -
            (G y + rainAccum lam₀ s • y - rainLambda lam₀ s • y)
          = (G x - G y) + (rainAccum lam₀ s - rainLambda lam₀ s) • (x - y) := by
            rw [sub_smul, smul_sub, smul_sub]; abel
        _ = (G x - G y) - lam₀ • (x - y) := by rw [hacc, neg_smul]; abel
    rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  have hl' : LipschitzWith (M + rainAccum lam₀ s + rainLambda lam₀ s).toNNReal
      (fun x ↦ G x + rainAccum lam₀ s • x - rainLambda lam₀ s • x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hacc_nn : 0 ≤ rainAccum lam₀ s := rainAccum_nonneg hlam₀.le s
    have hlam_nn : 0 ≤ rainLambda lam₀ s := rainLambda_nonneg hlam₀.le s
    have hnn : 0 ≤ M + rainAccum lam₀ s + rainLambda lam₀ s := by positivity
    rw [Real.coe_toNNReal _ hnn, dist_eq_norm, dist_eq_norm]
    have hGxy := hG_lip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hM] at hGxy
    have hsub : (G x + rainAccum lam₀ s • x - rainLambda lam₀ s • x) -
        (G y + rainAccum lam₀ s • y - rainLambda lam₀ s • y) =
        (G x - G y) + rainAccum lam₀ s • (x - y) - rainLambda lam₀ s • (x - y) := by
      rw [smul_sub, smul_sub]; abel
    rw [hsub]
    have h1 := norm_sub_le ((G x - G y) + rainAccum lam₀ s • (x - y))
      (rainLambda lam₀ s • (x - y))
    have h2 := norm_add_le (G x - G y) (rainAccum lam₀ s • (x - y))
    rw [norm_smul, Real.norm_of_nonneg hlam_nn] at h1
    rw [norm_smul, Real.norm_of_nonneg hacc_nn] at h2
    linarith
  set r' := regZero (fun x ↦ G x + rainAccum lam₀ s • x - rainLambda lam₀ s • x)
    (MonotoneOperator.ofFun 0) (rainLambda lam₀ s)
    ((rainLambda lam₀ s)⁻¹ • ∑ j ∈ Finset.range s, rainLambda lam₀ j • z (j + 1))
  have hz := mem_zeroSet_inclusionOp_regOp_iff_eq_regZero hm' hl' hA0
    (rainLambda_pos hlam₀ s)
    ((rainLambda lam₀ s)⁻¹ • ∑ j ∈ Finset.range s, rainLambda lam₀ j • z (j + 1)) r'
  rw [mem_zeroSet_inclusionOp_ofFun_zero_iff, regOp_apply] at hz
  have hr' := hz.mpr rfl
  symm
  rw [← rainStageOp_eq_zero_iff_eq_rainStageRoot hlam₀ hM hG_mono hG_lip z s r', rainStageOp_def]
  have hsum_split : ∑ j ∈ Finset.range s, rainLambda lam₀ j • (r' - z (j + 1)) =
      rainAccum lam₀ s • r' - ∑ j ∈ Finset.range s, rainLambda lam₀ j • z (j + 1) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_range_rainLambda]
  rw [hsum_split]
  have hcancel : rainLambda lam₀ s • ((rainLambda lam₀ s)⁻¹ •
      ∑ j ∈ Finset.range s, rainLambda lam₀ j • z (j + 1)) =
      ∑ j ∈ Finset.range s, rainLambda lam₀ j • z (j + 1) :=
    smul_inv_smul₀ (rainLambda_pos hlam₀ s).ne' _
  rw [smul_sub, hcancel] at hr'
  calc G r' + (rainAccum lam₀ s • r' - ∑ j ∈ Finset.range s, rainLambda lam₀ j • z (j + 1))
      = G r' + rainAccum lam₀ s • r' - rainLambda lam₀ s • r' +
          (rainLambda lam₀ s • r' - ∑ j ∈ Finset.range s, rainLambda lam₀ j • z (j + 1)) := by abel
    _ = 0 := hr'

private lemma continuous_rainStageRoot_arg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {G : H → H} {lam₀ M : ℝ} (hlam₀ : 0 < lam₀)
    (hM : 0 ≤ M) (hG_mono : IsStronglyMonotoneOperator lam₀ G)
    (hG_lip : LipschitzWith M.toNNReal G) (s : ℕ) :
    Continuous (fun c : H ↦
      regZero (fun x ↦ G x + rainAccum lam₀ s • x - rainLambda lam₀ s • x)
        (MonotoneOperator.ofFun 0) (rainLambda lam₀ s) c) := by
  have hA0 : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun (0 : H → H)) :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by simp) continuous_const
  have hm' : IsMonotoneOperator
      (fun x ↦ G x + rainAccum lam₀ s • x - rainLambda lam₀ s • x) := by
    intro x y
    have hg := hG_mono x y
    have hsub : (G x + rainAccum lam₀ s • x - rainLambda lam₀ s • x) -
        (G y + rainAccum lam₀ s • y - rainLambda lam₀ s • y) =
        (G x - G y) - lam₀ • (x - y) := by
      have hacc : rainAccum lam₀ s - rainLambda lam₀ s = -lam₀ := by
        linarith [add_rainAccum_eq_rainLambda lam₀ s]
      calc (G x + rainAccum lam₀ s • x - rainLambda lam₀ s • x) -
            (G y + rainAccum lam₀ s • y - rainLambda lam₀ s • y)
          = (G x - G y) + (rainAccum lam₀ s - rainLambda lam₀ s) • (x - y) := by
            rw [sub_smul, smul_sub, smul_sub]; abel
        _ = (G x - G y) - lam₀ • (x - y) := by rw [hacc, neg_smul]; abel
    rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  have hl' : LipschitzWith (M + rainAccum lam₀ s + rainLambda lam₀ s).toNNReal
      (fun x ↦ G x + rainAccum lam₀ s • x - rainLambda lam₀ s • x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hacc_nn : 0 ≤ rainAccum lam₀ s := rainAccum_nonneg hlam₀.le s
    have hlam_nn : 0 ≤ rainLambda lam₀ s := rainLambda_nonneg hlam₀.le s
    have hnn : 0 ≤ M + rainAccum lam₀ s + rainLambda lam₀ s := by positivity
    rw [Real.coe_toNNReal _ hnn, dist_eq_norm, dist_eq_norm]
    have hGxy := hG_lip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hM] at hGxy
    have hsub : (G x + rainAccum lam₀ s • x - rainLambda lam₀ s • x) -
        (G y + rainAccum lam₀ s • y - rainLambda lam₀ s • y) =
        (G x - G y) + rainAccum lam₀ s • (x - y) - rainLambda lam₀ s • (x - y) := by
      rw [smul_sub, smul_sub]; abel
    rw [hsub]
    have h1 := norm_sub_le ((G x - G y) + rainAccum lam₀ s • (x - y))
      (rainLambda lam₀ s • (x - y))
    have h2 := norm_add_le (G x - G y) (rainAccum lam₀ s • (x - y))
    rw [norm_smul, Real.norm_of_nonneg hlam_nn] at h1
    rw [norm_smul, Real.norm_of_nonneg hacc_nn] at h2
    linarith
  exact continuous_regZero hm' hl' hA0 (rainLambda_pos hlam₀ s)

private lemma rainStage_state_invariant {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F (MonotoneOperator.ofFun 0) z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRAINSampleSeq P Pξ ξ ζ) {ε : ℝ} (hε : 0 < ε)
    (hgt : Real.sqrt ε < L * D) :
    let lam₀ := rainOuterLambda D ε
    let G := regOp F lam₀ z₀
    let ℱ := prefixFiltration (rainInterleave ξ ζ) (rainInterleave_measurable hsamp.1 hsamp.2.1)
    let zStage : ℕ → Ω → ℕ → H := fun s ω ↦
      rainStageIterate Fξ z₀ L D σ ε (fun i ↦ ξ i ω) (fun i ↦ ζ i ω) s
    ∀ s ≤ rainNumStages L D ε,
      (∀ k ≤ s, StronglyMeasurable[ℱ (2 * rainStageOffset L D σ ε s)] (fun ω ↦ zStage s ω k)) ∧
      (∀ k < s, MemLp (fun ω ↦ zStage s ω (k + 1) - rainStageRoot G lam₀ (zStage s ω) k) 2 P) ∧
      (∀ k < s,
        ∫ ω, ‖zStage s ω (k + 1) - rainStageRoot G lam₀ (zStage s ω) k‖ ^ 2 ∂P ≤
          rainStageTol L D ε k ^ 2) ∧
      (0 < s →
        MemLp (fun ω ↦ zStage s ω s - rainStageRoot G lam₀ (zStage s ω) s) 2 P ∧
        ∫ ω, ‖zStage s ω s - rainStageRoot G lam₀ (zStage s ω) s‖ ^ 2 ∂P ≤
          rainStageTol L D ε (s - 1) ^ 2) := by
  intro lam₀ G ℱ zStage s hs
  have hL := hprob.1
  have hD := hprob.2.1
  have hF_mono : IsMonotoneOperator F := hprob.2.2.1
  have hF_lip : LipschitzWith L.toNNReal F := hprob.2.2.2.1
  have hF_cont : Continuous F := hprob.continuous_F
  have hlam₀_pos : 0 < lam₀ := rainOuterLambda_pos hD hε
  have hG_mono : IsStronglyMonotoneOperator lam₀ G :=
    isStronglyMonotoneOperator_regOp hF_mono lam₀ z₀
  have hG_lip : LipschitzWith (rainSubM L D ε).toNNReal G :=
    lipschitzWith_regOp hL.le hlam₀_pos.le hF_lip z₀
  have hM_nn : 0 ≤ rainSubM L D ε := (rainSubM_pos hL hD hε).le
  have hS_ge2 : 2 ≤ rainNumStages L D ε := rainNumStages_ge_two hL hD hε hgt
  induction s with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      have : k = 0 := Nat.le_zero.mp hk
      subst this
      simp only [zStage, rainStageIterate]
      exact stronglyMeasurable_const
    · intro k hk; omega
    · intro k hk; omega
    · intro h0; omega
  | succ s ih =>
    have hs_le : s ≤ rainNumStages L D ε := Nat.le_of_succ_le hs
    obtain ⟨ih_sm, ih_lp, ih_bd, ih_end⟩ := ih hs_le
    let off := rainStageOffset L D σ ε s
    let η := rainStageStepSize L D σ ε s
    let K := rainStageSteps L D σ ε s
    let C_s : Ω → H → H := fun ω x ↦
      lam₀ • (x - z₀) + ∑ j ∈ Finset.range s, rainLambda lam₀ j • (x - zStage s ω (j + 1))
    have hB_eq : ∀ ω x, rainStageOp G lam₀ (zStage s ω) s x = F x + C_s ω x := fun ω x ↦ by
      simp only [rainStageOp_def, G, regOp_apply, C_s]; abel
    have hB_strong : ∀ ω, IsStronglyMonotoneOperator (rainStageMu D ε s) (fun x ↦ F x + C_s ω x) :=
      fun ω x y ↦ by
      simpa only [← hB_eq ω, rainStageMu] using
        isStronglyMonotoneOperator_rainStageOp hG_mono (zStage s ω) s x y
    have hB_lip : ∀ ω, LipschitzWith (rainStageLip L D ε s).toNNReal (fun x ↦ F x + C_s ω x) := by
      intro ω
      have h1 := lipschitzWith_rainStageOp hlam₀_pos.le hM_nn hG_lip (zStage s ω) s
      have heq_lip : rainSubM L D ε + rainAccum lam₀ s ≤ rainStageLip L D ε s := by
        rw [rainStageLip, rainStageMu, ← add_rainAccum_eq_rainLambda lam₀ s]
        linarith [hlam₀_pos, rainAccum_nonneg hlam₀_pos.le s]
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have hl := h1.dist_le_mul x y
      have hlip_nn : 0 ≤ rainStageLip L D ε s := by
        linarith [two_mul_rainStageMu_le_rainStageLip hL hD hε s, rainStageMu_pos hD hε s]
      rw [Real.coe_toNNReal _ (add_nonneg hM_nn (rainAccum_nonneg hlam₀_pos.le s)),
        dist_eq_norm, dist_eq_norm] at hl
      rw [Real.coe_toNNReal _ hlip_nn, dist_eq_norm, dist_eq_norm]
      simp_rw [← hB_eq ω]
      exact hl.trans (mul_le_mul_of_nonneg_right heq_lip (norm_nonneg _))
    have hC_sm : ∀ (m : MeasurableSpace Ω) (x : Ω → H),
        ℱ (2 * off) ≤ m → StronglyMeasurable[m] x →
          StronglyMeasurable[m] (fun ω ↦ C_s ω (x ω)) := by
      intro m x hm hx
      have h1 : StronglyMeasurable[m] (fun ω ↦ lam₀ • (x ω - z₀)) :=
        (hx.sub stronglyMeasurable_const).const_smul lam₀
      have hsum : StronglyMeasurable[m]
          (fun ω ↦ ∑ j ∈ Finset.range s, rainLambda lam₀ j • (x ω - zStage s ω (j + 1))) := by
        refine Finset.stronglyMeasurable_fun_sum (Finset.range s) fun j hj ↦ ?_
        have hj_le : j + 1 ≤ s := Finset.mem_range.mp hj
        exact ((hx.sub ((ih_sm (j + 1) hj_le).mono hm)).const_smul (rainLambda lam₀ j))
      exact h1.add hsum
    let rs : Ω → H := fun ω ↦ rainStageRoot G lam₀ (zStage s ω) s
    have hrs_zero : ∀ ω, F (rs ω) + C_s ω (rs ω) = 0 := fun ω ↦ by
      rw [← hB_eq ω]
      exact rainStageOp_rainStageRoot hlam₀_pos hM_nn hG_mono hG_lip (zStage s ω) s
    have hrs_sm : StronglyMeasurable[ℱ (2 * off)] rs := by
      have heq : rs = fun ω ↦
          regZero (fun x ↦ G x + rainAccum lam₀ s • x - rainLambda lam₀ s • x)
            (MonotoneOperator.ofFun 0) (rainLambda lam₀ s)
            ((rainLambda lam₀ s)⁻¹ •
              ∑ j ∈ Finset.range s, rainLambda lam₀ j • zStage s ω (j + 1)) :=
        funext fun ω ↦ rainStageRoot_eq_regZero_shift hlam₀_pos hM_nn hG_mono hG_lip (zStage s ω) s
      rw [heq]
      have hcont_rz := continuous_rainStageRoot_arg hlam₀_pos hM_nn hG_mono hG_lip s
      have harg_sm : StronglyMeasurable[ℱ (2 * off)] (fun ω ↦ (rainLambda lam₀ s)⁻¹ •
          ∑ j ∈ Finset.range s, rainLambda lam₀ j • zStage s ω (j + 1)) := by
        refine StronglyMeasurable.const_smul ?_ _
        refine Finset.stronglyMeasurable_fun_sum (Finset.range s) fun j hj ↦ ?_
        exact (ih_sm (j + 1) (Finset.mem_range.mp hj)).const_smul _
      exact hcont_rz.comp_stronglyMeasurable harg_sm
    have hz_s_sm : StronglyMeasurable[ℱ (2 * off)] (fun ω ↦ zStage s ω s) := ih_sm s le_rfl
    have hz0r_lp_and_bd : MemLp (fun ω ↦ zStage s ω s - rs ω) 2 P ∧
        ∫ ω, ‖zStage s ω s - rs ω‖ ^ 2 ∂P ≤
          (if s = 0 then D ^ 2 else rainStageTol L D ε (s - 1) ^ 2) := by
      rcases eq_or_ne s 0 with rfl | hs_ne
      · have hz0_eq : ∀ ω, zStage 0 ω 0 = z₀ := fun ω ↦ by
          simp [zStage, rainStageIterate]
        set r₀ : H := rainStageRoot G lam₀ (fun _ ↦ z₀) 0
        have hr₀ : ∀ ω, rs ω = r₀ := fun ω ↦ by
          have h0 : zStage 0 ω = fun _ ↦ z₀ := by ext j; simp [zStage, rainStageIterate]
          dsimp only [rs, r₀]
          rw [h0]
        have hG0 : G r₀ = 0 := by
          simpa [rainStageOp_zero] using
            rainStageOp_rainStageRoot hlam₀_pos hM_nn hG_mono hG_lip (fun _ ↦ z₀) 0
        have hr₀_dist : ‖z₀ - r₀‖ ≤ D := by
          have hzStar : F zStar = 0 := by
            simpa [mem_zeroSet_inclusionOp_ofFun_zero_iff] using hprob.2.2.2.2.2.1
          have hmono := hF_mono r₀ zStar
          rw [hzStar, sub_zero] at hmono
          have hGr₀_eq : F r₀ + lam₀ • (r₀ - z₀) = 0 := by simpa [G, regOp_apply] using hG0
          have hFr₀ : F r₀ = lam₀ • (z₀ - r₀) := by
            have := eq_neg_of_add_eq_zero_left hGr₀_eq
            rw [this, ← smul_neg, neg_sub]
          rw [hFr₀, real_inner_smul_left] at hmono
          have hinner_nn : 0 ≤ ⟪z₀ - r₀, r₀ - zStar⟫_ℝ := by
            by_contra hlt; push Not at hlt
            have : lam₀ * ⟪z₀ - r₀, r₀ - zStar⟫_ℝ < 0 := mul_neg_of_pos_of_neg hlam₀_pos hlt
            linarith
          have hsplit : ‖z₀ - zStar‖ ^ 2 =
              ‖z₀ - r₀‖ ^ 2 + 2 * ⟪z₀ - r₀, r₀ - zStar⟫_ℝ + ‖r₀ - zStar‖ ^ 2 := by
            rw [show z₀ - zStar = (z₀ - r₀) + (r₀ - zStar) by abel, norm_add_sq_real]
          have hsq : ‖z₀ - r₀‖ ^ 2 ≤ ‖z₀ - zStar‖ ^ 2 := by
            nlinarith [sq_nonneg ‖r₀ - zStar‖]
          exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans hprob.2.2.2.2.2.2
        refine ⟨?_, ?_⟩
        · simp_rw [hz0_eq, hr₀]
          exact memLp_const _
        · simp only [↓reduceIte]
          simp_rw [hz0_eq, hr₀]
          rw [integral_const, probReal_univ, one_smul]
          exact pow_le_pow_left₀ (norm_nonneg _) hr₀_dist 2
      · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs_ne
        simp only [hs_ne, ↓reduceIte]
        exact ih_end hs_pos
    obtain ⟨hz0r_lp, hz0r_bd⟩ := hz0r_lp_and_bd
    have hη_pos : 0 < η := rainStageStepSize_pos hL hD hor.1 hε hgt s
    have hμ_pos : 0 < rainStageMu D ε s := rainStageMu_pos hD hε s
    have h2μM : 2 * rainStageMu D ε s ≤ rainStageLip L D ε s :=
      two_mul_rainStageMu_le_rainStageLip hL hD hε s
    have hηM : η * rainStageLip L D ε s ≤ 1 / 3 :=
      rainStageStepSize_mul_lip_le hL hD hor.1 hε hgt s
    have hseg := integral_segIter_sub_root_sq_le hF_cont hor hμ_pos h2μM hη_pos hηM
      hB_strong hB_lip hsamp off hC_sm hz_s_sm hrs_sm hrs_zero hz0r_lp K
    have hz_succ_eq : ∀ ω,
        zStage (s + 1) ω (s + 1) =
          segIter (fun a x ↦ Fξ a x + C_s ω x) η (zStage s ω s)
            (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) K := fun ω ↦ by
      dsimp only [zStage]
      rw [rainStageIterate_succ_self]
      have hGξ_eq : (fun a x ↦ Fξ a x + lam₀ • (x - z₀) +
            ∑ j ∈ Finset.range s, rainLambda lam₀ j • (x - zStage s ω (j + 1))) =
          (fun a x ↦ Fξ a x + C_s ω x) := by
        ext a x; dsimp only [C_s]; abel
      dsimp only [zStage, off, η, K, lam₀] at hGξ_eq ⊢
      rw [hGξ_eq]
    have h_contr : (4 / 3 : ℝ) * η * rainStageMu D ε s ≤ 1 / 2 := by
      have : rainStageMu D ε s ≤ (1 / 2 : ℝ) * rainStageLip L D ε s := by linarith
      nlinarith
    have hS_ge2_r : (2 : ℝ) ≤ (rainNumStages L D ε : ℝ) := by exact_mod_cast hS_ge2
    have h_err_bd : ∫ ω, ‖zStage (s + 1) ω (s + 1) - rs ω‖ ^ 2 ∂P ≤
        rainStageTol L D ε s ^ 2 := by
      have h1 := hseg.2
      simp_rw [← hz_succ_eq] at h1
      have hvar : (15 * η * σ ^ 2) / (8 * rainStageMu D ε s) ≤ rainStageTol L D ε s ^ 2 / 2 :=
        rainStageStepSize_var_le hL hD hor.1 hε hgt s
      have hinit : (1 - (4 / 3) * η * rainStageMu D ε s) ^ K * ∫ ω, ‖zStage s ω s - rs ω‖ ^ 2 ∂P ≤
          rainStageTol L D ε s ^ 2 / 2 := by
        rcases eq_or_ne s 0 with rfl | hs_ne
        · simp only [↓reduceIte] at hz0r_bd
          have hα : (1 : ℝ) ≤ 8 * (rainNumStages L D ε : ℝ) ^ 2 := by nlinarith
          have hK_ge : (3 / (4 * η * rainStageMu D ε 0)) *
              Real.log (8 * (rainNumStages L D ε : ℝ) ^ 2) ≤ (K : ℝ) := by
            dsimp only [K]; simp only [rainStageSteps, ↓reduceIte]
            exact Nat.le_ceil _
          have hpow := one_sub_contraction_pow_le hη_pos hμ_pos h_contr hα hK_ge
          have hpow_mul : (1 - (4 / 3) * η * rainStageMu D ε 0) ^ K * D ^ 2 ≤
              D ^ 2 / (8 * (rainNumStages L D ε : ℝ) ^ 2) := by
            have := mul_le_mul_of_nonneg_right hpow (sq_nonneg D)
            simpa [one_div, mul_comm, div_eq_mul_inv] using this
          have htol0 : rainStageTol L D ε 0 ^ 2 / 2 =
              D ^ 2 / (2 * (rainNumStages L D ε : ℝ) ^ 2) := by
            rw [rainStageTol, rainStageMu, rainLambda_zero, rainInnerDelta, rainOuterLambda]
            field_simp [hD.ne', (Real.sqrt_pos.mpr hε).ne',
              show (rainNumStages L D ε : ℝ) ≠ 0 by linarith]
          have h8_le_2 : D ^ 2 / (8 * (rainNumStages L D ε : ℝ) ^ 2) ≤
              D ^ 2 / (2 * (rainNumStages L D ε : ℝ) ^ 2) := by
            gcongr; norm_num
          have hq_nn : 0 ≤ (1 - (4 / 3) * η * rainStageMu D ε 0) ^ K := by
            have : 0 ≤ 1 - (4 / 3) * η * rainStageMu D ε 0 := by linarith
            exact pow_nonneg this K
          calc (1 - (4 / 3) * η * rainStageMu D ε 0) ^ K * ∫ ω, ‖zStage 0 ω 0 - rs ω‖ ^ 2 ∂P
              ≤ (1 - (4 / 3) * η * rainStageMu D ε 0) ^ K * D ^ 2 :=
                mul_le_mul_of_nonneg_left hz0r_bd hq_nn
            _ ≤ D ^ 2 / (8 * (rainNumStages L D ε : ℝ) ^ 2) := hpow_mul
            _ ≤ D ^ 2 / (2 * (rainNumStages L D ε : ℝ) ^ 2) := h8_le_2
            _ = rainStageTol L D ε 0 ^ 2 / 2 := htol0.symm
        · simp only [hs_ne, ↓reduceIte] at hz0r_bd
          have hα : (1 : ℝ) ≤ 8 := by norm_num
          have hK_ge : (3 / (4 * η * rainStageMu D ε s)) * Real.log 8 ≤ (K : ℝ) := by
            dsimp only [K]; simp only [rainStageSteps, hs_ne, ↓reduceIte]
            exact Nat.le_ceil _
          have hpow := one_sub_contraction_pow_le hη_pos hμ_pos h_contr hα hK_ge
          have htol_ratio : rainStageTol L D ε (s - 1) ^ 2 = 4 * rainStageTol L D ε s ^ 2 := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hs_ne)
            simp only [Nat.add_sub_cancel, rainStageTol, rainStageMu, rainLambda_succ]
            have hμm : rainLambda lam₀ m ≠ 0 := (rainLambda_pos hlam₀_pos m).ne'
            have hSr : (rainNumStages L D ε : ℝ) ≠ 0 := by linarith
            field_simp [hμm, hSr]
            ring
          have hq_nn : 0 ≤ (1 - (4 / 3) * η * rainStageMu D ε s) ^ K := by
            have : 0 ≤ 1 - (4 / 3) * η * rainStageMu D ε s := by linarith
            exact pow_nonneg this K
          calc (1 - (4 / 3) * η * rainStageMu D ε s) ^ K * ∫ ω, ‖zStage s ω s - rs ω‖ ^ 2 ∂P
              ≤ (1 / 8 : ℝ) * rainStageTol L D ε (s - 1) ^ 2 :=
                mul_le_mul (hpow.trans_eq (by norm_num)) hz0r_bd
                  (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)
            _ = rainStageTol L D ε s ^ 2 / 2 := by rw [htol_ratio]; ring
      linarith
    have hsm_succ_self : StronglyMeasurable[ℱ (2 * rainStageOffset L D σ ε (s + 1))]
        (fun ω ↦ zStage (s + 1) ω (s + 1)) := by
      simp_rw [hz_succ_eq]
      rw [rainStageOffset]
      exact stronglyMeasurable_segIter hor.2.1 hsamp.1 hsamp.2.1 off η hC_sm hz_s_sm K
    have hoff_le : ℱ (2 * off) ≤ ℱ (2 * rainStageOffset L D σ ε (s + 1)) := by
      refine ℱ.mono ?_
      rw [rainStageOffset]
      omega
    have hsm_all : ∀ k ≤ s + 1,
        StronglyMeasurable[ℱ (2 * rainStageOffset L D σ ε (s + 1))]
          (fun ω ↦ zStage (s + 1) ω k) := by
      intro k hk
      rcases lt_or_eq_of_le hk with hk_lt | rfl
      · have hk_le : k ≤ s := Nat.lt_succ_iff.mp hk_lt
        have heq : (fun ω ↦ zStage (s + 1) ω k) = fun ω ↦ zStage s ω k := funext fun ω ↦
          rainStageIterate_eq_of_le Fξ z₀ L D σ ε _ _ hk_le (Nat.le_succ s)
        rw [heq]
        exact (ih_sm k hk_le).mono hoff_le
      · exact hsm_succ_self
    have h_prefix_eq : ∀ ω j, j ≤ s → zStage (s + 1) ω j = zStage s ω j := fun ω j hj ↦
      rainStageIterate_eq_of_le Fξ z₀ L D σ ε _ _ hj (Nat.le_succ s)
    have h_root_eq : ∀ ω k, k ≤ s →
        rainStageRoot G lam₀ (zStage (s + 1) ω) k = rainStageRoot G lam₀ (zStage s ω) k :=
      fun ω k hk ↦ by
      symm
      rw [← rainStageOp_eq_zero_iff_eq_rainStageRoot hlam₀_pos hM_nn hG_mono hG_lip]
      rw [rainStageOp_def]
      have hsum : ∑ j ∈ Finset.range k, rainLambda lam₀ j •
            (rainStageRoot G lam₀ (zStage s ω) k - zStage (s + 1) ω (j + 1)) =
          ∑ j ∈ Finset.range k, rainLambda lam₀ j •
            (rainStageRoot G lam₀ (zStage s ω) k - zStage s ω (j + 1)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : j + 1 ≤ s := (Finset.mem_range.mp hj).trans_le hk
        rw [h_prefix_eq ω (j + 1) hj1]
      rw [hsum, ← rainStageOp_def]
      exact rainStageOp_rainStageRoot hlam₀_pos hM_nn hG_mono hG_lip (zStage s ω) k
    have h_lp_all : ∀ k < s + 1,
        MemLp (fun ω ↦ zStage (s + 1) ω (k + 1) -
          rainStageRoot G lam₀ (zStage (s + 1) ω) k) 2 P := by
      intro k hk
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk_lt | hks
      · have heq : (fun ω ↦ zStage (s + 1) ω (k + 1) - rainStageRoot G lam₀ (zStage (s + 1) ω) k) =
            fun ω ↦ zStage s ω (k + 1) - rainStageRoot G lam₀ (zStage s ω) k := by
          ext ω
          rw [h_prefix_eq ω (k + 1) hk_lt, h_root_eq ω k hk_lt.le]
        rw [heq]
        exact ih_lp k hk_lt
      · rw [hks]
        have heq : (fun ω ↦ zStage (s + 1) ω (s + 1) - rainStageRoot G lam₀ (zStage (s + 1) ω) s) =
            fun ω ↦ zStage (s + 1) ω (s + 1) - rs ω := by
          ext ω
          rw [h_root_eq ω s le_rfl]
        rw [heq]
        simpa only [← hz_succ_eq] using hseg.1
    have h_bd_all : ∀ k < s + 1,
        ∫ ω, ‖zStage (s + 1) ω (k + 1) - rainStageRoot G lam₀ (zStage (s + 1) ω) k‖ ^ 2 ∂P ≤
          rainStageTol L D ε k ^ 2 := by
      intro k hk
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk_lt | hks
      · have heq : (fun ω ↦ ‖zStage (s + 1) ω (k + 1) -
              rainStageRoot G lam₀ (zStage (s + 1) ω) k‖ ^ 2) =
            fun ω ↦ ‖zStage s ω (k + 1) - rainStageRoot G lam₀ (zStage s ω) k‖ ^ 2 := by
          ext ω
          rw [h_prefix_eq ω (k + 1) hk_lt, h_root_eq ω k hk_lt.le]
        rw [heq]
        exact ih_bd k hk_lt
      · rw [hks]
        have heq : (fun ω ↦ ‖zStage (s + 1) ω (s + 1) -
              rainStageRoot G lam₀ (zStage (s + 1) ω) s‖ ^ 2) =
            fun ω ↦ ‖zStage (s + 1) ω (s + 1) - rs ω‖ ^ 2 := by
          ext ω
          rw [h_root_eq ω s le_rfl]
        rw [heq]
        exact h_err_bd
    have h_end_succ :
        MemLp (fun ω ↦ zStage (s + 1) ω (s + 1) -
          rainStageRoot G lam₀ (zStage (s + 1) ω) (s + 1)) 2 P ∧
        ∫ ω, ‖zStage (s + 1) ω (s + 1) -
          rainStageRoot G lam₀ (zStage (s + 1) ω) (s + 1)‖ ^ 2 ∂P ≤
          rainStageTol L D ε s ^ 2 := by
      have hr1_sm : StronglyMeasurable[ℱ (2 * rainStageOffset L D σ ε (s + 1))]
          (fun ω ↦ rainStageRoot G lam₀ (zStage (s + 1) ω) (s + 1)) := by
        have heq : (fun ω ↦ rainStageRoot G lam₀ (zStage (s + 1) ω) (s + 1)) = fun ω ↦
            regZero (fun x ↦ G x + rainAccum lam₀ (s + 1) • x - rainLambda lam₀ (s + 1) • x)
              (MonotoneOperator.ofFun 0) (rainLambda lam₀ (s + 1))
              ((rainLambda lam₀ (s + 1))⁻¹ •
                ∑ j ∈ Finset.range (s + 1), rainLambda lam₀ j • zStage (s + 1) ω (j + 1)) :=
          funext fun ω ↦ rainStageRoot_eq_regZero_shift hlam₀_pos hM_nn hG_mono hG_lip
            (zStage (s + 1) ω) (s + 1)
        rw [heq]
        have hcont_rz := continuous_rainStageRoot_arg hlam₀_pos hM_nn hG_mono hG_lip (s + 1)
        have harg_sm : StronglyMeasurable[ℱ (2 * rainStageOffset L D σ ε (s + 1))]
            (fun ω ↦ (rainLambda lam₀ (s + 1))⁻¹ •
              ∑ j ∈ Finset.range (s + 1), rainLambda lam₀ j • zStage (s + 1) ω (j + 1)) := by
          refine StronglyMeasurable.const_smul ?_ _
          refine Finset.stronglyMeasurable_fun_sum (Finset.range (s + 1)) fun j hj ↦ ?_
          exact (hsm_all (j + 1) (Finset.mem_range.mp hj)).const_smul _
        exact hcont_rz.comp_stronglyMeasurable harg_sm
      have hdiff_sm : StronglyMeasurable
          (fun ω ↦ zStage (s + 1) ω (s + 1) - rainStageRoot G lam₀ (zStage (s + 1) ω) (s + 1)) :=
        (hsm_succ_self.sub hr1_sm).mono (ℱ.le _)
      have h_prev_lp := h_lp_all s (Nat.lt_succ_self s)
      have h_prev_bd := h_bd_all s (Nat.lt_succ_self s)
      have h_end_lp : MemLp (fun ω ↦ zStage (s + 1) ω (s + 1) -
          rainStageRoot G lam₀ (zStage (s + 1) ω) (s + 1)) 2 P :=
        MemLp.mono' h_prev_lp.norm hdiff_sm.aestronglyMeasurable (ae_of_all P fun ω ↦
          norm_rainStageRoot_succ_sub_le hlam₀_pos hM_nn hG_mono hG_lip (zStage (s + 1) ω) s)
      have h_prev_int : Integrable (fun ω ↦ ‖zStage (s + 1) ω (s + 1) -
          rainStageRoot G lam₀ (zStage (s + 1) ω) s‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm h_prev_lp.aestronglyMeasurable).mp h_prev_lp
      have h_mono : ∫ ω, ‖zStage (s + 1) ω (s + 1) -
            rainStageRoot G lam₀ (zStage (s + 1) ω) (s + 1)‖ ^ 2 ∂P ≤
          ∫ ω, ‖zStage (s + 1) ω (s + 1) - rainStageRoot G lam₀ (zStage (s + 1) ω) s‖ ^ 2 ∂P :=
        integral_mono_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) h_prev_int
          (ae_of_all P fun ω ↦ pow_le_pow_left₀ (norm_nonneg _)
            (norm_rainStageRoot_succ_sub_le hlam₀_pos hM_nn hG_mono hG_lip (zStage (s + 1) ω) s) 2)
      exact ⟨h_end_lp, h_mono.trans h_prev_bd⟩
    exact ⟨hsm_all, h_lp_all, h_bd_all, fun _ ↦ h_end_succ⟩

/-- **RAIN accuracy theorem** (Proposition A.1, convergence part):
for a monotone $L$-Lipschitz equation with $\|z_0 - z_\star\| \le D$, constructive RAIN satisfies
$\mathbb{E}\|F(z_S)\|^2 \le \varepsilon$. -/
theorem rain_squared_residual_accuracy {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F (MonotoneOperator.ofFun 0) z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRAINSampleSeq P Pξ ξ ζ) {ε : ℝ} (hε : 0 < ε) :
    ∫ ω, ‖F (rainOutput Fξ z₀ L D σ ε (fun j ↦ ξ j ω) (fun j ↦ ζ j ω))‖ ^ 2 ∂P ≤ ε := by
  have hL := hprob.1
  have hD := hprob.2.1
  have hF_mono : IsMonotoneOperator F := hprob.2.2.1
  have hF_lip : LipschitzWith L.toNNReal F := hprob.2.2.2.1
  have hzStar : F zStar = 0 := by
    simpa [mem_zeroSet_inclusionOp_ofFun_zero_iff] using hprob.2.2.2.2.2.1
  by_cases hsmall : L * D ≤ Real.sqrt ε
  · have hS0 : rainNumStages L D ε = 0 := by simp [rainNumStages, hsmall]
    have hout : ∀ ω, rainOutput Fξ z₀ L D σ ε (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) = z₀ := fun ω ↦ by
      rw [rainOutput, hS0]; rfl
    simp_rw [hout]
    rw [integral_const, probReal_univ, one_smul]
    have hFz₀ : ‖F z₀‖ ≤ L * D := by
      have h1 := hprob.norm_sub_le z₀ zStar
      rw [hzStar, sub_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hprob.2.2.2.2.2.2 hL.le)
    have hFz₀_sq : ‖F z₀‖ ^ 2 ≤ ε := by
      have h2 := hFz₀.trans hsmall
      calc ‖F z₀‖ ^ 2 ≤ (Real.sqrt ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = ε := Real.sq_sqrt hε.le
    exact hFz₀_sq
  · have hgt : Real.sqrt ε < L * D := lt_of_not_ge hsmall
    set lam₀ := rainOuterLambda D ε
    set G := regOp F lam₀ z₀
    set S := rainNumStages L D ε
    have hlam₀_pos : 0 < lam₀ := rainOuterLambda_pos hD hε
    have hG_mono : IsStronglyMonotoneOperator lam₀ G :=
      isStronglyMonotoneOperator_regOp hF_mono lam₀ z₀
    have hG_lip : LipschitzWith (rainSubM L D ε).toNNReal G :=
      lipschitzWith_regOp hL.le hlam₀_pos.le hF_lip z₀
    have hM_nn : 0 ≤ rainSubM L D ε := (rainSubM_pos hL hD hε).le
    have hS_ge2 : 2 ≤ S := rainNumStages_ge_two hL hD hε hgt
    have hS_pos : 1 ≤ S := by omega
    have hMS : rainSubM L D ε ≤ rainLambda lam₀ (S - 1) :=
      rainSubM_le_rainStageMu_pred hD hε hgt
    have hinv := rainStage_state_invariant hprob hor hsamp hε hgt S le_rfl
    obtain ⟨hsm, hlp, hbd, _⟩ := hinv
    let ℱ := prefixFiltration (rainInterleave ξ ζ) (rainInterleave_measurable hsamp.1 hsamp.2.1)
    let z_S : Ω → H := fun ω ↦ rainOutput Fξ z₀ L D σ ε (fun j ↦ ξ j ω) (fun j ↦ ζ j ω)
    have hz_S_sm : StronglyMeasurable z_S := (hsm S le_rfl).mono (ℱ.le _)
    have hG_sm : StronglyMeasurable (fun ω ↦ G (z_S ω)) :=
      (hG_lip.continuous).comp_stronglyMeasurable hz_S_sm
    let e : ℕ → Ω → ℝ := fun s ω ↦
      ‖rainStageIterate Fξ z₀ L D σ ε (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) S (s + 1) -
        rainStageRoot G lam₀ (rainStageIterate Fξ z₀ L D σ ε (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) S)
          s‖
    have he_lp : ∀ s < S, MemLp (e s) 2 P := fun s hs ↦ (hlp s hs).norm
    have hG_bound : ∀ ω, ‖G (z_S ω)‖ ≤ ∑ s ∈ Finset.range S, rainLambda lam₀ s * e s ω :=
      fun ω ↦ norm_G_rainStage_le hlam₀_pos hM_nn hG_mono hG_lip
        (rainStageIterate Fξ z₀ L D σ ε (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) S) hS_pos hMS
    have hδ_nn : 0 ≤ rainInnerDelta ε := by rw [rainInnerDelta]; positivity
    have hstage : ∀ s < S,
        rainLambda lam₀ s ^ 2 * (S : ℝ) ^ 2 * ∫ ω, e s ω ^ 2 ∂P ≤ rainInnerDelta ε ^ 2 := by
      intro s hs
      have h1 := hbd s hs
      have hlam_pos : 0 < rainLambda lam₀ s := rainLambda_pos hlam₀_pos s
      have hS_pos_r : 0 < (S : ℝ) := by exact_mod_cast hS_pos
      have htol_sq : rainLambda lam₀ s ^ 2 * (S : ℝ) ^ 2 * rainStageTol L D ε s ^ 2 =
          rainInnerDelta ε ^ 2 := by
        rw [rainStageTol, rainStageMu]
        change rainLambda lam₀ s ^ 2 * (S : ℝ) ^ 2 *
          (rainInnerDelta ε / (rainLambda lam₀ s * (S : ℝ))) ^ 2 = rainInnerDelta ε ^ 2
        field_simp [hlam_pos.ne', hS_pos_r.ne']
      have hcoef_nn : 0 ≤ rainLambda lam₀ s ^ 2 * (S : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left h1 hcoef_nn
      exact hmul.trans_eq htol_sq
    have hG_mse : ∫ ω, ‖G (z_S ω)‖ ^ 2 ∂P ≤ rainInnerDelta ε ^ 2 :=
      integral_norm_G_sq_le_of_stage_errors (z := fun _ ↦ z_S) hδ_nn hG_sm he_lp hG_bound hstage
    have hG_lp : MemLp (fun ω ↦ G (z_S ω)) 2 P := by
      have hsum_lp : MemLp (fun ω ↦ ∑ s ∈ Finset.range S, rainLambda lam₀ s * e s ω) 2 P := by
        have haux : ∀ t : Finset ℕ, (∀ s ∈ t, MemLp (fun ω ↦ rainLambda lam₀ s * e s ω) 2 P) →
            MemLp (fun ω ↦ ∑ s ∈ t, rainLambda lam₀ s * e s ω) 2 P := by
          intro t ht
          induction t using Finset.induction with
          | empty => simp
          | @insert a t ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (ht a (Finset.mem_insert_self a t)).add
              (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
        exact haux (Finset.range S) fun s hs ↦
          (he_lp s (Finset.mem_range.mp hs)).const_mul (rainLambda lam₀ s)
      exact MemLp.mono' hsum_lp hG_sm.aestronglyMeasurable (ae_of_all P fun ω ↦ hG_bound ω)
    have hG_norm_lp : MemLp (fun ω ↦ ‖G (z_S ω)‖) 2 P := hG_lp.norm
    have hrhs_lp : MemLp (fun ω ↦ ‖G (z_S ω)‖ + lam₀ * D) 2 P :=
      hG_norm_lp.add (memLp_const (lam₀ * D))
    have hrhs_int : Integrable (fun ω ↦ (‖G (z_S ω)‖ + lam₀ * D) ^ 2) P := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hrhs_lp.aestronglyMeasurable).mp hrhs_lp
    have hmono : ∫ ω, ‖F (z_S ω)‖ ^ 2 ∂P ≤ ∫ ω, (‖G (z_S ω)‖ + lam₀ * D) ^ 2 ∂P :=
      integral_mono_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) hrhs_int (ae_of_all P fun ω ↦
        pow_le_pow_left₀ (norm_nonneg _)
          (rain_regularization_norm_le hF_mono hzStar hprob.2.2.2.2.2.2 hlam₀_pos.le (z_S ω)) 2)
    have hmink : Real.sqrt (∫ ω, (‖G (z_S ω)‖ + lam₀ * D) ^ 2 ∂P) ≤
        Real.sqrt (∫ ω, ‖G (z_S ω)‖ ^ 2 ∂P) + Real.sqrt (∫ _ : Ω, (lam₀ * D) ^ 2 ∂P) :=
      sqrt_integral_sq_add_le hG_norm_lp (memLp_const (lam₀ * D))
    have hconst_sq : Real.sqrt (∫ _ : Ω, (lam₀ * D) ^ 2 ∂P) = lam₀ * D := by
      rw [integral_const, probReal_univ, one_smul, Real.sqrt_sq (mul_nonneg hlam₀_pos.le hD.le)]
    have hlamD : lam₀ * D = Real.sqrt ε / 2 := by
      dsimp only [lam₀, rainOuterLambda]
      field_simp [hD.ne']
    have hG_rms : Real.sqrt (∫ ω, ‖G (z_S ω)‖ ^ 2 ∂P) ≤ Real.sqrt ε / 2 := by
      calc Real.sqrt (∫ ω, ‖G (z_S ω)‖ ^ 2 ∂P)
          ≤ Real.sqrt (rainInnerDelta ε ^ 2) := Real.sqrt_le_sqrt hG_mse
        _ = rainInnerDelta ε := Real.sqrt_sq hδ_nn
        _ = Real.sqrt ε / 2 := rfl
    have hsum_rms : Real.sqrt (∫ ω, ‖F (z_S ω)‖ ^ 2 ∂P) ≤ Real.sqrt ε := by
      calc Real.sqrt (∫ ω, ‖F (z_S ω)‖ ^ 2 ∂P)
          ≤ Real.sqrt (∫ ω, (‖G (z_S ω)‖ + lam₀ * D) ^ 2 ∂P) := Real.sqrt_le_sqrt hmono
        _ ≤ Real.sqrt (∫ ω, ‖G (z_S ω)‖ ^ 2 ∂P) + lam₀ * D := by linarith
        _ ≤ Real.sqrt ε / 2 + Real.sqrt ε / 2 := by linarith
        _ = Real.sqrt ε := by ring
    have hnn : 0 ≤ ∫ ω, ‖F (z_S ω)‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum_rms 2
    rwa [Real.sq_sqrt hnn, Real.sq_sqrt hε.le] at hsq

private lemma two_pow_clog_le_of_one_lt {x : ℝ} (hx : 1 < x) :
    (2 : ℝ) ^ Nat.clog 2 (Nat.ceil x) ≤ 4 * x := by
  set n := Nat.ceil x
  have hn1 : 1 < n := Nat.one_lt_cast.mp (hx.trans_le (Nat.le_ceil x))
  have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
    have h := Nat.pow_pred_clog_lt_self 2 hn1
    simpa [Nat.pred_eq_sub_one] using h
  have hle : 2 ^ Nat.clog 2 n < 2 * n := by
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) hn1
    calc 2 ^ Nat.clog 2 n = 2 ^ ((Nat.clog 2 n - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (Nat.clog 2 n - 1) := by rw [pow_succ']
      _ < 2 * n := by omega
  have hnr : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have h1 : ((2 ^ Nat.clog 2 n : ℕ) : ℝ) ≤ (2 * (n : ℝ)) := by
    exact_mod_cast hle.le
  push_cast at h1
  linarith

private lemma nat_clog_le_log_add {x : ℝ} (hx : 1 < x) :
    (Nat.clog 2 (Nat.ceil x) : ℝ) ≤ Real.log x / Real.log 2 + 2 := by
  have h2lt : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpow := two_pow_clog_le_of_one_lt hx
  have hlog : Real.log ((2 : ℝ) ^ Nat.clog 2 (Nat.ceil x)) ≤ Real.log (4 * x) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at hlog
  have h4 : Real.log 4 = 2 * Real.log 2 := Real.log_four_eq
  rw [h4] at hlog
  rw [← le_div_iff₀ h2lt] at hlog
  refine hlog.trans_eq ?_
  field_simp [h2lt.ne']
  ring

private lemma geom_sum_inv_two_pow_le (S : ℕ) :
    ∑ s ∈ Finset.range S, ((2 : ℝ)⁻¹) ^ s ≤ 2 := by
  have h := geom_sum_mul_neg ((2 : ℝ)⁻¹) S
  have h1 : (1 - (2 : ℝ)⁻¹) = 1 / 2 := by norm_num
  rw [h1] at h
  have hnn : 0 ≤ ((2 : ℝ)⁻¹) ^ S := pow_nonneg (by positivity) S
  linarith

private lemma rain_num_stages_log_bounds {L D ε : ℝ} (hL : 0 < L) (hD : 0 < D) (hε : 0 < ε)
    (hgt : Real.sqrt ε < L * D) :
    let R : ℝ := L * D / Real.sqrt ε
    let S : ℕ := rainNumStages L D ε
    (0.69 : ℝ) < Real.log (1 + R) ∧
    (0.91 : ℝ) < Real.log (2 + Real.log (1 + R)) ∧
    (S : ℝ) ≤ 9 * Real.log (1 + R) ∧
    Real.log (8 * (S : ℝ) ^ 2) ≤ 10 * Real.log (2 + Real.log (1 + R)) := by
  intro R S
  have hR1 : 1 < R := by dsimp [R]; exact (one_lt_div (Real.sqrt_pos.mpr hε)).mpr hgt
  have hS_ge2 : 2 ≤ S := rainNumStages_ge_two hL hD hε hgt
  have hS_r_ge2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_ge2
  set lam₀ := rainOuterLambda D ε
  have hlam₀_pos : 0 < lam₀ := rainOuterLambda_pos hD hε
  have hM_ratio : rainSubM L D ε / lam₀ = 2 * R + 1 := by
    dsimp only [rainSubM, lam₀, rainOuterLambda, R]
    field_simp [hD.ne', (Real.sqrt_pos.mpr hε).ne']
  have hM_ratio_gt1 : 1 < rainSubM L D ε / lam₀ := by linarith
  have hsmall : ¬ (L * D ≤ Real.sqrt ε) := not_le.mpr hgt
  have hS_eq : S = Nat.clog 2 (Nat.ceil (rainSubM L D ε / lam₀)) + 1 := by
    dsimp only [S]
    rw [rainNumStages, ite_eq_right_iff.mpr (fun h ↦ False.elim (hsmall h))]
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog1R_gt : (0.69 : ℝ) < Real.log (1 + R) :=
    lt_of_lt_of_le hlog2_gt (Real.log_le_log (by norm_num) (by linarith))
  have hlog2log_gt : (0.91 : ℝ) < Real.log (2 + Real.log (1 + R)) := by
    have h25 : (0.91 : ℝ) < Real.log (5 / 2 : ℝ) := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      linarith [Real.log_five_gt_d9, Real.log_two_lt_d9]
    have hle25 : (5 / 2 : ℝ) ≤ 2 + Real.log (1 + R) := by linarith
    exact lt_of_lt_of_le h25 (Real.log_le_log (by norm_num) hle25)
  have hS_le_log : (S : ℝ) ≤ 9 * Real.log (1 + R) := by
    have hclog := nat_clog_le_log_add hM_ratio_gt1
    rw [hM_ratio] at hclog
    have hlog_2R1 : Real.log (2 * R + 1) ≤ Real.log (3 * (1 + R)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at hlog_2R1
    have hlog3 : Real.log 3 < 1.1 := lt_trans Real.log_three_lt_d9 (by norm_num)
    have hdiv : Real.log (2 * R + 1) / Real.log 2 ≤ (1.1 + Real.log (1 + R)) / 0.69 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have h1 : Real.log (2 * R + 1) ≤ 1.1 + Real.log (1 + R) := by linarith
      nlinarith [Real.log_pos (by linarith : (1 : ℝ) < 2 * R + 1)]
    have hdiv_ring : (1.1 + Real.log (1 + R)) / 0.69 =
        (110 / 69 : ℝ) + (100 / 69 : ℝ) * Real.log (1 + R) := by ring
    rw [hS_eq, hM_ratio]; push_cast
    linarith
  have hlog8S2_le : Real.log (8 * (S : ℝ) ^ 2) ≤ 10 * Real.log (2 + Real.log (1 + R)) := by
    have hS_le2 : (S : ℝ) ≤ 9 * (2 + Real.log (1 + R)) := by linarith
    have h8S2_le : 8 * (S : ℝ) ^ 2 ≤ 648 * (2 + Real.log (1 + R)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (S : ℝ)) hS_le2 2
      nlinarith
    have hlog648 : Real.log (648 : ℝ) ≤ 6.5 := by
      rw [show (648 : ℝ) = (2 : ℝ) ^ 3 * (3 : ℝ) ^ 4 by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
    calc Real.log (8 * (S : ℝ) ^ 2)
        ≤ Real.log (648 * (2 + Real.log (1 + R)) ^ 2) :=
          Real.log_le_log (by positivity) h8S2_le
      _ = Real.log 648 + 2 * Real.log (2 + Real.log (1 + R)) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ 10 * Real.log (2 + Real.log (1 + R)) := by linarith
  exact ⟨hlog1R_gt, hlog2log_gt, hS_le_log, hlog8S2_le⟩

private lemma rain_stage_steps_le {L D σ ε : ℝ} (hL : 0 < L) (hD : 0 < D) (hσ : 0 ≤ σ)
    (hε : 0 < ε) (hgt : Real.sqrt ε < L * D) (s : ℕ) :
    let R : ℝ := L * D / Real.sqrt ε
    let S : ℕ := rainNumStages L D ε
    let w : ℝ := if s = 0 then Real.log (8 * (S : ℝ) ^ 2) else Real.log 8
    (rainStageSteps L D σ ε s : ℝ) ≤
      (9 / 4 : ℝ) * ((2 * R + 1) * ((2 : ℝ)⁻¹) ^ s + 2) * w +
      (45 / 16 : ℝ) * (4 * (S : ℝ) ^ 2 * (σ ^ 2 / ε)) * w + 1 := by
  intro R S w
  have hS_ge2 : 2 ≤ S := rainNumStages_ge_two hL hD hε hgt
  have hS_r_ge2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_ge2
  have hη := rainStageStepSize_pos hL hD hσ hε hgt s
  have hμ := rainStageMu_pos hD hε s
  have hτ := rainStageTol_pos hL hD hε hgt s
  have hM_ratio : rainSubM L D ε / rainOuterLambda D ε = 2 * R + 1 := by
    dsimp only [rainSubM, rainOuterLambda, R]
    field_simp [hD.ne', (Real.sqrt_pos.mpr hε).ne']
  have hlip_ratio : rainStageLip L D ε s / rainStageMu D ε s =
      (2 * R + 1) * ((2 : ℝ)⁻¹) ^ s + 2 := by
    rw [rainStageLip, add_div, mul_div_cancel_right₀ _ hμ.ne']
    congr 1
    rw [rainStageMu, rainLambda_def, mul_comm ((2 : ℝ) ^ s) (rainOuterLambda D ε), ← div_div,
      hM_ratio, div_eq_mul_inv, inv_pow]
  have hvar_ratio : σ ^ 2 / (rainStageMu D ε s ^ 2 * rainStageTol L D ε s ^ 2) =
      4 * (S : ℝ) ^ 2 * (σ ^ 2 / ε) := by
    have hS_ne : (S : ℝ) ≠ 0 := by linarith
    have hden : rainStageMu D ε s ^ 2 * rainStageTol L D ε s ^ 2 = ε / (4 * (S : ℝ) ^ 2) := by
      rw [rainStageTol, rainInnerDelta]
      change rainStageMu D ε s ^ 2 * (Real.sqrt ε / 2 / (rainStageMu D ε s * (S : ℝ))) ^ 2 =
        ε / (4 * (S : ℝ) ^ 2)
      have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
      field_simp [hμ.ne', hS_ne]
      ring_nf
      rw [hsq]
    rw [hden]
    field_simp [hε.ne', hS_ne]
  have hη_inv : (rainStageStepSize L D σ ε s)⁻¹ =
      3 * rainStageLip L D ε s +
        15 * σ ^ 2 / (4 * rainStageMu D ε s * rainStageTol L D ε s ^ 2) := by
    rw [rainStageStepSize, inv_inv]
  have hcoef : 3 / (4 * rainStageStepSize L D σ ε s * rainStageMu D ε s) =
      (9 / 4 : ℝ) * ((2 * R + 1) * ((2 : ℝ)⁻¹) ^ s + 2) +
        (45 / 16 : ℝ) * (4 * (S : ℝ) ^ 2 * (σ ^ 2 / ε)) := by
    rw [← hlip_ratio, ← hvar_ratio]
    have hstep : 3 / (4 * rainStageStepSize L D σ ε s * rainStageMu D ε s) =
        (3 / (4 * rainStageMu D ε s)) * (rainStageStepSize L D σ ε s)⁻¹ := by
      field_simp [hη.ne', hμ.ne']
    rw [hstep, hη_inv]
    field_simp [hμ.ne', hτ.ne']
    ring
  by_cases hs0 : s = 0
  · subst hs0
    have hw0 : w = Real.log (8 * (S : ℝ) ^ 2) := by simp [w]
    rw [hw0]
    simp only [rainStageSteps, ↓reduceIte]
    have harg_nn : 0 ≤ (3 / (4 * rainStageStepSize L D σ ε 0 * rainStageMu D ε 0)) *
        Real.log (8 * (S : ℝ) ^ 2) := by
      have hlog_nn : 0 ≤ Real.log (8 * (S : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
      positivity
    have hceil : (Nat.ceil ((3 / (4 * rainStageStepSize L D σ ε 0 * rainStageMu D ε 0)) *
        Real.log (8 * (S : ℝ) ^ 2)) : ℝ) <
        (3 / (4 * rainStageStepSize L D σ ε 0 * rainStageMu D ε 0)) *
          Real.log (8 * (S : ℝ) ^ 2) + 1 := Nat.ceil_lt_add_one harg_nn
    have hmul_eq : (3 / (4 * rainStageStepSize L D σ ε 0 * rainStageMu D ε 0)) *
        Real.log (8 * (S : ℝ) ^ 2) =
        (9 / 4 : ℝ) * ((2 * R + 1) * ((2 : ℝ)⁻¹) ^ 0 + 2) * Real.log (8 * (S : ℝ) ^ 2) +
        (45 / 16 : ℝ) * (4 * (S : ℝ) ^ 2 * (σ ^ 2 / ε)) * Real.log (8 * (S : ℝ) ^ 2) := by
      rw [hcoef]; ring
    change (Nat.ceil ((3 / (4 * rainStageStepSize L D σ ε 0 * rainStageMu D ε 0)) *
      Real.log (8 * (S : ℝ) ^ 2)) : ℝ) ≤ _
    linarith
  · have hws : w = Real.log 8 := by simp [w, hs0]
    rw [hws]
    simp only [rainStageSteps, hs0, ↓reduceIte]
    have harg_nn : 0 ≤ (3 / (4 * rainStageStepSize L D σ ε s * rainStageMu D ε s)) *
        Real.log 8 := by
      have hlog_nn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      positivity
    have hceil := Nat.ceil_lt_add_one harg_nn
    have hmul_eq : (3 / (4 * rainStageStepSize L D σ ε s * rainStageMu D ε s)) * Real.log 8 =
        (9 / 4 : ℝ) * ((2 * R + 1) * ((2 : ℝ)⁻¹) ^ s + 2) * Real.log 8 +
        (45 / 16 : ℝ) * (4 * (S : ℝ) ^ 2 * (σ ^ 2 / ε)) * Real.log 8 := by
      rw [hcoef]; ring
    linarith

/-- **RAIN explicit non-asymptotic oracle complexity bound** (Proposition A.1):
there exist explicit positive constants $C_1, C_2$ (`C₁ = 1200`, `C₂ = 100000`) such that
$\mathrm{rainTotalQueries}(L, D, \sigma, \varepsilon) \le
C_1 \frac{L D}{\sqrt{\varepsilon}} \log(2 + \log(1 + \frac{L D}{\sqrt{\varepsilon}})) +
C_2 \frac{\sigma^2}{\varepsilon} \log^3(1 + \frac{L D}{\sqrt{\varepsilon}})$. -/
theorem rain_oracle_complexity_bound :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {L D σ ε : ℝ}, 0 < L → 0 < D → 0 ≤ σ → 0 < ε →
        (rainTotalQueries L D σ ε : ℝ) ≤
          C₁ * (L * D / Real.sqrt ε) * Real.log (2 + Real.log (1 + L * D / Real.sqrt ε)) +
          C₂ * (σ ^ 2 / ε) * (Real.log (1 + L * D / Real.sqrt ε)) ^ 3 := by
  refine ⟨1200, 100000, by norm_num, by norm_num, fun {L D σ ε} hL hD hσ hε ↦ ?_⟩
  set R : ℝ := L * D / Real.sqrt ε
  have hR_pos : 0 < R := div_pos (mul_pos hL hD) (Real.sqrt_pos.mpr hε)
  have hlog1R_nn : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have hlog2_pos : 0 < Real.log (2 + Real.log (1 + R)) := Real.log_pos (by linarith)
  by_cases hsmall : L * D ≤ Real.sqrt ε
  · have hS0 : rainNumStages L D ε = 0 := by simp [rainNumStages, hsmall]
    have hQ0 : rainTotalQueries L D σ ε = 0 := by simp [rainTotalQueries, hS0]
    rw [hQ0, Nat.cast_zero]
    positivity
  · have hgt : Real.sqrt ε < L * D := lt_of_not_ge hsmall
    have hR1 : 1 < R := by dsimp [R]; exact (one_lt_div (Real.sqrt_pos.mpr hε)).mpr hgt
    set S := rainNumStages L D ε
    have hS_ge2 : 2 ≤ S := rainNumStages_ge_two hL hD hε hgt
    have hS_r_ge2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_ge2
    obtain ⟨hlog1R_gt, hlog2log_gt, hS_le_log, hlog8S2_le⟩ :=
      rain_num_stages_log_bounds hL hD hε hgt
    have hlog1R_le_R : Real.log (1 + R) ≤ R := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + R)]
    have hS_le_9R : (S : ℝ) ≤ 9 * R := by linarith
    have hlog8 : Real.log 8 ≤ 2.1 := by
      have h1 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    let w : ℕ → ℝ := fun s ↦ if s = 0 then Real.log (8 * (S : ℝ) ^ 2) else Real.log 8
    have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ by
      dsimp only [w]
      split_ifs
      · exact Real.log_nonneg (by nlinarith)
      · exact Real.log_nonneg (by norm_num)
    have hw_le : ∀ s, w s ≤ 10 * Real.log (2 + Real.log (1 + R)) := fun s ↦ by
      dsimp only [w]
      split_ifs
      · exact hlog8S2_le
      · linarith
    have hw_sum : ∑ s ∈ Finset.range S, w s ≤ 50 * Real.log (1 + R) := by
      have hS_pos : 1 ≤ S := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hS_pos
      rw [hm, Finset.sum_range_succ']
      have htail : ∑ k ∈ Finset.range m, w (k + 1) = (m : ℝ) * Real.log 8 := by
        have heq : ∀ k ∈ Finset.range m, w (k + 1) = Real.log 8 := fun k _ ↦ by simp [w]
        rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hw0 : w 0 = Real.log (8 * (S : ℝ) ^ 2) := by simp [w]
      rw [htail, hw0]
      have hm_le : (m : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : m ≤ S)
      have hlog2_le : Real.log (2 + Real.log (1 + R)) ≤ 1 + Real.log (1 + R) := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 + Real.log (1 + R))]
      have hlog8_nn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      have hm_log8 : (m : ℝ) * Real.log 8 ≤ (S : ℝ) * 2.1 :=
        mul_le_mul hm_le hlog8 hlog8_nn (by positivity)
      linarith
    have hsum_K : ∑ s ∈ Finset.range S, (rainStageSteps L D σ ε s : ℝ) ≤
        (∑ s ∈ Finset.range S, (9 / 4 : ℝ) * ((2 * R + 1) * ((2 : ℝ)⁻¹) ^ s + 2) * w s) +
        (∑ s ∈ Finset.range S, (45 / 16 : ℝ) * (4 * (S : ℝ) ^ 2 * (σ ^ 2 / ε)) * w s) +
        (S : ℝ) := by
      have hsum_step : ∑ s ∈ Finset.range S, (rainStageSteps L D σ ε s : ℝ) ≤
          ∑ s ∈ Finset.range S,
            ((9 / 4 : ℝ) * ((2 * R + 1) * ((2 : ℝ)⁻¹) ^ s + 2) * w s +
             (45 / 16 : ℝ) * (4 * (S : ℝ) ^ 2 * (σ ^ 2 / ε)) * w s + 1) :=
        Finset.sum_le_sum fun s _ ↦ rain_stage_steps_le hL hD hσ hε hgt s
      refine hsum_step.trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
    have hsum1 : ∑ s ∈ Finset.range S,
        (9 / 4 : ℝ) * ((2 * R + 1) * ((2 : ℝ)⁻¹) ^ s + 2) * w s ≤
        540 * R * Real.log (2 + Real.log (1 + R)) := by
      have hstep : ∑ s ∈ Finset.range S,
          (9 / 4 : ℝ) * ((2 * R + 1) * ((2 : ℝ)⁻¹) ^ s + 2) * w s ≤
          ∑ s ∈ Finset.range S,
            (9 / 4 : ℝ) * ((2 * R + 1) * ((2 : ℝ)⁻¹) ^ s + 2) *
              (10 * Real.log (2 + Real.log (1 + R))) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hw_le s) (by positivity)
      refine hstep.trans ?_
      have hfactor : ∑ s ∈ Finset.range S,
          (9 / 4 : ℝ) * ((2 * R + 1) * ((2 : ℝ)⁻¹) ^ s + 2) *
            (10 * Real.log (2 + Real.log (1 + R))) =
          (45 / 2 : ℝ) * Real.log (2 + Real.log (1 + R)) *
            ((2 * R + 1) * (∑ s ∈ Finset.range S, ((2 : ℝ)⁻¹) ^ s) + 2 * (S : ℝ)) := by
        calc ∑ s ∈ Finset.range S,
                (9 / 4 : ℝ) * ((2 * R + 1) * ((2 : ℝ)⁻¹) ^ s + 2) *
                  (10 * Real.log (2 + Real.log (1 + R)))
            = ∑ s ∈ Finset.range S,
                ((45 / 2 : ℝ) * Real.log (2 + Real.log (1 + R)) *
                  ((2 * R + 1) * ((2 : ℝ)⁻¹) ^ s + 2)) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (45 / 2 : ℝ) * Real.log (2 + Real.log (1 + R)) *
                ∑ s ∈ Finset.range S, ((2 * R + 1) * ((2 : ℝ)⁻¹) ^ s + 2) := by
              rw [← Finset.mul_sum]
          _ = (45 / 2 : ℝ) * Real.log (2 + Real.log (1 + R)) *
                ((2 * R + 1) * (∑ s ∈ Finset.range S, ((2 : ℝ)⁻¹) ^ s) + 2 * (S : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
                nsmul_eq_mul, mul_comm (S : ℝ) 2]
      rw [hfactor]
      have hgeom : (2 * R + 1) * (∑ s ∈ Finset.range S, ((2 : ℝ)⁻¹) ^ s) + 2 * (S : ℝ) ≤
          24 * R := by
        have hg := geom_sum_inv_two_pow_le S
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hgeom
        (by positivity : 0 ≤ (45 / 2 : ℝ) * Real.log (2 + Real.log (1 + R)))
      linarith
    have hsum2 : ∑ s ∈ Finset.range S,
        (45 / 16 : ℝ) * (4 * (S : ℝ) ^ 2 * (σ ^ 2 / ε)) * w s ≤
        46000 * (σ ^ 2 / ε) * (Real.log (1 + R)) ^ 3 := by
      have hfac : ∑ s ∈ Finset.range S,
          (45 / 16 : ℝ) * (4 * (S : ℝ) ^ 2 * (σ ^ 2 / ε)) * w s =
          (45 / 4 : ℝ) * (σ ^ 2 / ε) * (S : ℝ) ^ 2 * (∑ s ∈ Finset.range S, w s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfac]
      have hS2 : (S : ℝ) ^ 2 ≤ 81 * (Real.log (1 + R)) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (S : ℝ)) hS_le_log 2
        nlinarith
      have hprod : (S : ℝ) ^ 2 * (∑ s ∈ Finset.range S, w s) ≤
          (81 * (Real.log (1 + R)) ^ 2) * (50 * Real.log (1 + R)) :=
        mul_le_mul hS2 hw_sum (Finset.sum_nonneg fun s _ ↦ hw_nn s) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod
        (by positivity : 0 ≤ (45 / 4 : ℝ) * (σ ^ 2 / ε))
      have hrhs : (45 / 4 : ℝ) * (σ ^ 2 / ε) *
          ((81 * (Real.log (1 + R)) ^ 2) * (50 * Real.log (1 + R))) =
          45562.5 * (σ ^ 2 / ε) * (Real.log (1 + R)) ^ 3 := by ring
      have hsto_nn0 : 0 ≤ (σ ^ 2 / ε) * (Real.log (1 + R)) ^ 3 := by positivity
      linarith
    have hS_le_det : (S : ℝ) ≤ 10 * R * Real.log (2 + Real.log (1 + R)) := by nlinarith
    have hsum_total : ∑ s ∈ Finset.range S, (rainStageSteps L D σ ε s : ℝ) ≤
        550 * R * Real.log (2 + Real.log (1 + R)) +
        46000 * (σ ^ 2 / ε) * (Real.log (1 + R)) ^ 3 := by
      have h123 := add_le_add (add_le_add hsum1 hsum2) hS_le_det
      exact (hsum_K.trans h123).trans_eq (by ring)
    have hdet_nn : 0 ≤ R * Real.log (2 + Real.log (1 + R)) := by positivity
    have hsto_nn : 0 ≤ (σ ^ 2 / ε) * (Real.log (1 + R)) ^ 3 := by positivity
    have hQ_le : (rainTotalQueries L D σ ε : ℝ) ≤
        2 * (550 * R * Real.log (2 + Real.log (1 + R)) +
          46000 * (σ ^ 2 / ε) * (Real.log (1 + R)) ^ 3) := by
      rw [rainTotalQueries, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
      exact mul_le_mul_of_nonneg_left hsum_total (by norm_num)
    change (rainTotalQueries L D σ ε : ℝ) ≤
      1200 * R * Real.log (2 + Real.log (1 + R)) +
      100000 * (σ ^ 2 / ε) * (Real.log (1 + R)) ^ 3
    linarith only [hQ_le, hdet_nn, hsto_nn]

/-- **Proposition A.1** (`\label{prop:rain-squared-residual}`):
for a monotone $L$-Lipschitz equation with $\|z_0 - z_\star\| \le D$, constructive RAIN attains
$\mathbb{E}\|F(z_S)\|^2 \le \varepsilon$ with explicit oracle query complexity
$\widetilde{O}(L D / \sqrt{\varepsilon} + \sigma^2 / \varepsilon)$ whose stochastic term is
$O\bigl(\frac{\sigma^2}{\varepsilon} \log^3(1 + \frac{L D}{\sqrt{\varepsilon}})\bigr)$. -/
theorem rain_squared_residual_proposition :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
        {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
        [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        {F : H → H} {z₀ zStar : H} {L D : ℝ}
        (_hprob : IsMonotoneLipschitzInclusion F (MonotoneOperator.ofFun 0) z₀ zStar L D)
        {Fξ : Ξ → H → H} {σ : ℝ} (_hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
        {ξ ζ : ℕ → Ω → Ξ} (_hsamp : IsRAINSampleSeq P Pξ ξ ζ) {ε : ℝ} (_hε : 0 < ε),
        ∫ ω, ‖F (rainOutput Fξ z₀ L D σ ε (fun j ↦ ξ j ω) (fun j ↦ ζ j ω))‖ ^ 2 ∂P ≤ ε ∧
          (rainTotalQueries L D σ ε : ℝ) ≤
            C₁ * (L * D / Real.sqrt ε) * Real.log (2 + Real.log (1 + L * D / Real.sqrt ε)) +
            C₂ * (σ ^ 2 / ε) * (Real.log (1 + L * D / Real.sqrt ε)) ^ 3 := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbd⟩ := rain_oracle_complexity_bound
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro Ω Ξ H _ _ P _ Pξ _ _ _ _ F z₀ zStar L D hprob Fξ σ hor ξ ζ hsamp ε hε
  exact ⟨rain_squared_residual_accuracy hprob hor hsamp hε, hbd hprob.1 hprob.2.1 hor.1 hε⟩

end AccuracyAndComplexity

end ConstructiveRAIN

end Papers.arxiv_2609_35631
