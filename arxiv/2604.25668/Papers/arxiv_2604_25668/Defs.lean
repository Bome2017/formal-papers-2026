module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Brutsche, Lukas Riepl, "Sharp
   adaptive nonparametric testing for constant volatility", arXiv:2604.25668,
   https://arxiv.org/abs/2604.25668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Core Definitions for Multiscale Constant-Volatility Testing

Defines the discrete observation model `obsMeasure`, local chi-squared multiscale statistics
`localStat` and `multiscaleStat`, the calibration threshold `critValue` and test `multiscaleTest`,
Hölder classes `HolderClass` and `HolderClassOn`, deviation measure `devDist`, optimal recovery
kernel `optKernel`, minimax rate `rateSeq`, optimal constant `optConst`, and lower-bound hypotheses
`lowerHypSigma` for the constant-volatility testing problem in Brutsche and Riepl.

## Main declarations

* `Papers.«arxiv-2604.25668».discreteIncrement`, `Papers.«arxiv-2604.25668».intervalVar`,
  `Papers.«arxiv-2604.25668».gridPartialSumEquiv`, `Papers.«arxiv-2604.25668».obsMeasure`,
  `Papers.«arxiv-2604.25668».IsValidVolatility`: Gaussian white noise discrete grid law.
* `Papers.«arxiv-2604.25668».lambdaCoeff`, `Papers.«arxiv-2604.25668».bigLambda`,
  `Papers.«arxiv-2604.25668».localStat`, `Papers.«arxiv-2604.25668».estConstVarSq`,
  `Papers.«arxiv-2604.25668».multiscaleStat`, `Papers.«arxiv-2604.25668».critValue`,
  `Papers.«arxiv-2604.25668».multiscaleTest`, `Papers.«arxiv-2604.25668».detectionRegion`:
  multiscale test statistic, calibration, and detection regions.
* `Papers.«arxiv-2604.25668».IsAdmissibleKernel`, `Papers.«arxiv-2604.25668».devDist`,
  `Papers.«arxiv-2604.25668».strictFloor`, `Papers.«arxiv-2604.25668».HolderClass`,
  `Papers.«arxiv-2604.25668».HolderClassOn`, `Papers.«arxiv-2604.25668».optKernel`,
  `Papers.«arxiv-2604.25668».rateSeq`, `Papers.«arxiv-2604.25668».optConst`,
  `Papers.«arxiv-2604.25668».lowerHypSigma`: smoothness classes and minimax objects.

## Source correspondence

* `arXiv:2604.25668` (`Volatility_testing.tex`): Equations `(1.1)`
  (`\label{eq:Gaussian_white_noise}`), `(2.2)` (`\label{eq:sigma_n}`), `(2.4)`
  (`\label{eq:local_statistic_c}`), `(2.5)` (`\label{eq:c_hat}`), `(2.6)` (`\label{eq:test}`),
  `(3.1)` (`\label{eq:optimal_constant}`), `(3.2)` (`\label{eq:optimal_recovery_kernel}`), `(3.3)`
  (`\label{eq:h_nb}`), `(3.4)` (`\label{eq:sigma_j}`), Theorem 2.1, Remark 2.2, and Sections 2–4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_2604_25668

/-! ### Discrete-grid observation model -/

/-- The `k`-th grid point `k / n` on `[0, 1]`. -/
def gridPoint (n k : ℕ) : ℝ :=
  (k : ℝ) / (n : ℝ)

lemma gridPoint_def (n k : ℕ) : gridPoint n k = (k : ℝ) / (n : ℝ) := (rfl)

/-- The `k`-th discrete increment `z_{(k+1)/n} - z_{k/n}` of an observation vector. -/
def discreteIncrement {n : ℕ} (z : Fin (n + 1) → ℝ) (k : Fin n) : ℝ :=
  z k.succ - z k.castSucc

lemma discreteIncrement_def {n : ℕ} (z : Fin (n + 1) → ℝ) (k : Fin n) :
    discreteIncrement z k = z k.succ - z k.castSucc := (rfl)

/-- The integrated squared volatility `∫_{k/n}^{(k+1)/n} σ(s)^2 ds` as a `ℝ≥0` variance. -/
def intervalVar (σ : ℝ → ℝ) (n : ℕ) (k : Fin n) : ℝ≥0 :=
  Real.toNNReal (∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), (σ s) ^ 2)

lemma intervalVar_def (σ : ℝ → ℝ) (n : ℕ) (k : Fin n) :
    intervalVar σ n k =
      Real.toNNReal (∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), (σ s) ^ 2) := (rfl)

private lemma sum_ite_lt_succ_sub {n : ℕ} (d : Fin n → ℝ) {m : ℕ} (hm : m < n) :
    (∑ k : Fin n, if (k : ℕ) < m + 1 then d k else 0) -
      (∑ k : Fin n, if (k : ℕ) < m then d k else 0) = d ⟨m, hm⟩ := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_eq_single ⟨m, hm⟩ (fun k _ hkm ↦ ?_)
    (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp)
  have hne : (k : ℕ) ≠ m := fun h ↦ hkm (Fin.ext h)
  by_cases hlt : (k : ℕ) < m
  · simp [hlt, Nat.lt_succ_of_lt hlt]
  · have hnlt1 : ¬((k : ℕ) < m + 1) :=
      fun h ↦ hlt (lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne)
    simp [hlt, hnlt1]

private def partialSumHomeo (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃ₜ (Fin (n + 1) → ℝ) where
  toFun p j := p.1 + ∑ k : Fin n, if (k : ℕ) < (j : ℕ) then p.2 k else 0
  invFun z := (z 0, discreteIncrement z)
  left_inv p := by
    ext
    · simp
    · rename_i k
      change (p.1 + ∑ m : Fin n, if (m : ℕ) < (k : ℕ) + 1 then p.2 m else 0) -
          (p.1 + ∑ m : Fin n, if (m : ℕ) < (k : ℕ) then p.2 m else 0) = p.2 k
      rw [add_sub_add_left_eq_sub]
      simpa [Fin.eta] using sum_ite_lt_succ_sub p.2 k.isLt
  right_inv z := by
    ext j
    rcases j with ⟨j, hj⟩
    induction j with
    | zero => simp
    | succ m ih =>
      have hm : m < n + 1 := Nat.lt_of_succ_lt hj
      have hmn : m < n := Nat.lt_of_succ_lt_succ hj
      have hsplit :
          (∑ k : Fin n, if (k : ℕ) < m + 1 then discreteIncrement z k else 0) =
            (∑ k : Fin n, if (k : ℕ) < m then discreteIncrement z k else 0) +
              discreteIncrement z ⟨m, hmn⟩ := by
        linarith [sum_ite_lt_succ_sub (discreteIncrement z) hmn]
      have hrec := ih hm
      dsimp only at hrec ⊢
      rw [hsplit, ← add_assoc, hrec]
      have hsucc :
          z ⟨m + 1, hj⟩ = z ⟨m, hm⟩ + discreteIncrement z ⟨m, hmn⟩ := by
        simp [discreteIncrement_def]
      linarith
  continuous_toFun := by
    refine continuous_pi fun j ↦ continuous_fst.add ?_
    rw [show (fun a : ℝ × (Fin n → ℝ) ↦ ∑ k : Fin n,
        if (k : ℕ) < (j : ℕ) then a.2 k else 0) =
      ∑ k : Fin n, fun a : ℝ × (Fin n → ℝ) ↦
        if (k : ℕ) < (j : ℕ) then a.2 k else 0 by ext a; simp]
    refine Finset.sum_induction (s := (Finset.univ : Finset (Fin n)))
      (fun k (p : ℝ × (Fin n → ℝ)) ↦ if (k : ℕ) < (j : ℕ) then p.2 k else 0)
      (fun g ↦ Continuous g) (fun _ _ ha hb ↦ ha.add hb) continuous_const fun k _ ↦ ?_
    split_ifs
    · exact (continuous_apply k).comp continuous_snd
    · exact continuous_const
  continuous_invFun :=
    (continuous_apply 0).prodMk <| continuous_pi fun k ↦
      (continuous_apply k.succ).sub (continuous_apply k.castSucc)

/-- Equivalence between `(Z₀, (ΔZ_0, ..., ΔZ_{n-1}))` and the discrete path
`(Z_0, Z_{1/n}, ..., Z_1)` on `Fin (n + 1) → ℝ`. -/
def gridPartialSumEquiv (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
  (partialSumHomeo n).toMeasurableEquiv

@[simp]
theorem gridPartialSumEquiv_apply (n : ℕ) (z₀ : ℝ) (d : Fin n → ℝ) (j : Fin (n + 1)) :
    gridPartialSumEquiv n (z₀, d) j =
      z₀ + ∑ k : Fin n, if (k : ℕ) < (j : ℕ) then d k else 0 := (rfl)

theorem gridPartialSumEquiv_zero (n : ℕ) (z₀ : ℝ) (d : Fin n → ℝ) :
    gridPartialSumEquiv n (z₀, d) 0 = z₀ := by
  simp

@[simp]
theorem discreteIncrement_gridPartialSumEquiv (n : ℕ) (z₀ : ℝ) (d : Fin n → ℝ) (k : Fin n) :
    discreteIncrement (gridPartialSumEquiv n (z₀, d)) k = d k :=
  congrFun (congrArg Prod.snd ((partialSumHomeo n).left_inv (z₀, d))) k

@[simp]
theorem gridPartialSumEquiv_symm_apply (n : ℕ) (z : Fin (n + 1) → ℝ) :
    (gridPartialSumEquiv n).symm z = (z 0, discreteIncrement z) := (rfl)

/-- Distribution `ℙ_σ` of the discrete observations `(Z_0, Z_{1/n}, ..., Z_1)` under
`dZ_t = σ(t) dW_t`, `Z_0 = z₀`. -/
def obsMeasure (z₀ : ℝ) (σ : ℝ → ℝ) (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  ((Measure.dirac z₀).prod (Measure.pi fun k : Fin n ↦ gaussianReal 0 (intervalVar σ n k))).map
    (gridPartialSumEquiv n)

lemma obsMeasure_def (z₀ : ℝ) (σ : ℝ → ℝ) (n : ℕ) :
    obsMeasure z₀ σ n =
      ((Measure.dirac z₀).prod (Measure.pi fun k : Fin n ↦ gaussianReal 0 (intervalVar σ n k))).map
        (gridPartialSumEquiv n) := (rfl)

/-- Standing admissibility conditions on the volatility function `σ` on `[0, 1]`:
measurable, strictly positive on `[0, 1]`, and square-integrable on `(0, 1]`. -/
def IsValidVolatility (σ : ℝ → ℝ) : Prop :=
  Measurable σ ∧ (∀ s ∈ Icc (0 : ℝ) 1, 0 < σ s) ∧
    IntegrableOn (fun s ↦ (σ s) ^ 2) (Ioc (0 : ℝ) 1) volume

lemma isValidVolatility_def (σ : ℝ → ℝ) :
    IsValidVolatility σ =
      (Measurable σ ∧ (∀ s ∈ Icc (0 : ℝ) 1, 0 < σ s) ∧
        IntegrableOn (fun s ↦ (σ s) ^ 2) (Ioc (0 : ℝ) 1) volume) := (rfl)

@[simp]
lemma isValidVolatility_iff {σ : ℝ → ℝ} :
    IsValidVolatility σ ↔
      Measurable σ ∧ (∀ s ∈ Icc (0 : ℝ) 1, 0 < σ s) ∧
        IntegrableOn (fun s ↦ (σ s) ^ 2) (Ioc (0 : ℝ) 1) volume := (Iff.rfl)

/-! ### $L^2$ norms and multiscale test statistic -/

/-- Squared `L^2([0, 1])` norm `∫_0^1 f(s)^2 ds`. -/
def unitL2Sq (f : ℝ → ℝ) : ℝ :=
  ∫ s in Ioc (0 : ℝ) 1, (f s) ^ 2

lemma unitL2Sq_def (f : ℝ → ℝ) : unitL2Sq f = ∫ s in Ioc (0 : ℝ) 1, (f s) ^ 2 := (rfl)

/-- Squared `L^2(ℝ)` norm `∫_ℝ f(s)^2 ds`. -/
def realL2Sq (f : ℝ → ℝ) : ℝ :=
  ∫ s : ℝ, (f s) ^ 2

lemma realL2Sq_def (f : ℝ → ℝ) : realL2Sq f = ∫ s : ℝ, (f s) ^ 2 := (rfl)

/-- Rescaled and translated kernel `ψ_{t,h}(s) = ψ((s - t) / h)`. -/
def psiScale (ψ : ℝ → ℝ) (t h s : ℝ) : ℝ :=
  ψ ((s - t) / h)

lemma psiScale_def (ψ : ℝ → ℝ) (t h s : ℝ) : psiScale ψ t h s = ψ ((s - t) / h) := (rfl)

/-- Local kernel coefficient `λ_k(t, h) = √n ∫_{k/n}^{(k+1)/n} ψ_{t,h}(s) ds`. -/
def lambdaCoeff (ψ : ℝ → ℝ) (n : ℕ) (t h : ℝ) (k : Fin n) : ℝ :=
  √(n : ℝ) * ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), psiScale ψ t h s

lemma lambdaCoeff_def (ψ : ℝ → ℝ) (n : ℕ) (t h : ℝ) (k : Fin n) :
    lambdaCoeff ψ n t h k =
      √(n : ℝ) * ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), psiScale ψ t h s := (rfl)

/-- Squared normalization factor `Λ_n(t, h)^2 = ∑_{k=0}^{n-1} λ_k(t, h)^2`. -/
def bigLambdaSq (ψ : ℝ → ℝ) (n : ℕ) (t h : ℝ) : ℝ :=
  ∑ k : Fin n, (lambdaCoeff ψ n t h k) ^ 2

lemma bigLambdaSq_def (ψ : ℝ → ℝ) (n : ℕ) (t h : ℝ) :
    bigLambdaSq ψ n t h = ∑ k : Fin n, (lambdaCoeff ψ n t h k) ^ 2 := (rfl)

/-- Normalization factor `Λ_n(t, h) = √(∑_{k=0}^{n-1} λ_k(t, h)^2)`. -/
def bigLambda (ψ : ℝ → ℝ) (n : ℕ) (t h : ℝ) : ℝ :=
  √(bigLambdaSq ψ n t h)

lemma bigLambda_def (ψ : ℝ → ℝ) (n : ℕ) (t h : ℝ) :
    bigLambda ψ n t h = √(bigLambdaSq ψ n t h) := (rfl)

/-- Squared semimetric `d_n((t, h), (t', h'))^2 = ∑_k (λ_k(t, h) - λ_k(t', h'))^2`. -/
def semimetricSq (ψ : ℝ → ℝ) (n : ℕ) (p q : ℝ × ℝ) : ℝ :=
  ∑ k : Fin n, (lambdaCoeff ψ n p.1 p.2 k - lambdaCoeff ψ n q.1 q.2 k) ^ 2

lemma semimetricSq_def (ψ : ℝ → ℝ) (n : ℕ) (p q : ℝ × ℝ) :
    semimetricSq ψ n p q =
      ∑ k : Fin n, (lambdaCoeff ψ n p.1 p.2 k - lambdaCoeff ψ n q.1 q.2 k) ^ 2 := (rfl)

/-- Semimetric `d_n((t, h), (t', h'))` on bandwidth-location pairs. -/
def semimetric (ψ : ℝ → ℝ) (n : ℕ) (p q : ℝ × ℝ) : ℝ :=
  √(semimetricSq ψ n p q)

lemma semimetric_def (ψ : ℝ → ℝ) (n : ℕ) (p q : ℝ × ℝ) :
    semimetric ψ n p q = √(semimetricSq ψ n p q) := (rfl)

/-- Realized quadratic variation estimator `\hat{c}_n^2 = ∑_{k=0}^{n-1} (ΔZ_k)^2`. -/
def estConstVarSq (n : ℕ) (z : Fin (n + 1) → ℝ) : ℝ :=
  ∑ k : Fin n, (discreteIncrement z k) ^ 2

lemma estConstVarSq_def (n : ℕ) (z : Fin (n + 1) → ℝ) :
    estConstVarSq n z = ∑ k : Fin n, (discreteIncrement z k) ^ 2 := (rfl)

/-- Local test statistic `\hat{Ψ}_{n,t,h}^c(Z_n)` parameterized by variance level `cSq = c^2`. -/
def localStat (ψ : ℝ → ℝ) (n : ℕ) (t h cSq : ℝ) (z : Fin (n + 1) → ℝ) : ℝ :=
  ((1 / √2) * ∑ k : Fin n, lambdaCoeff ψ n t h k * ((n : ℝ) * (discreteIncrement z k) ^ 2 - cSq)) /
    (cSq * bigLambda ψ n t h)

lemma localStat_def (ψ : ℝ → ℝ) (n : ℕ) (t h cSq : ℝ) (z : Fin (n + 1) → ℝ) :
    localStat ψ n t h cSq z =
      ((1 / √2) *
          ∑ k : Fin n, lambdaCoeff ψ n t h k * ((n : ℝ) * (discreteIncrement z k) ^ 2 - cSq)) /
        (cSq * bigLambda ψ n t h) := (rfl)

/-- Scale-location index set `𝒯_n(K) = {(t, h) : h ∈ [K/n, 1/2), t ∈ [h, 1 - h]}` for `n ≥ 1`. -/
def indexSet (n : ℕ) (K : ℝ) : Set (ℝ × ℝ) :=
  {p | 1 ≤ n ∧ p.2 ∈ Ico (K / (n : ℝ)) (1 / 2) ∧ p.1 ∈ Icc p.2 (1 - p.2)}

lemma indexSet_def (n : ℕ) (K : ℝ) :
    indexSet n K =
      {p | 1 ≤ n ∧ p.2 ∈ Ico (K / (n : ℝ)) (1 / 2) ∧ p.1 ∈ Icc p.2 (1 - p.2)} := (rfl)

@[simp]
lemma mem_indexSet_iff {n : ℕ} {K : ℝ} {p : ℝ × ℝ} :
    p ∈ indexSet n K ↔
      1 ≤ n ∧ p.2 ∈ Ico (K / (n : ℝ)) (1 / 2) ∧ p.1 ∈ Icc p.2 (1 - p.2) := (Iff.rfl)

/-- Additive multiscale bias correction `G_n(η, δ) = √(2η) + 2η / max 1 (√n δ)`. -/
def corrTerm (n : ℕ) (η δ : ℝ) : ℝ :=
  √(2 * η) + (2 * η) / max 1 (√(n : ℝ) * δ)

lemma corrTerm_def (n : ℕ) (η δ : ℝ) :
    corrTerm n η δ = √(2 * η) + (2 * η) / max 1 (√(n : ℝ) * δ) := (rfl)

/-- Variant correction `G'_n(η, δ) = √(2η) + √2 η / max 1 (√n δ)` used in Bernstein chaining. -/
def corrTermAlt (n : ℕ) (η δ : ℝ) : ℝ :=
  √(2 * η) + (√2 * η) / max 1 (√(n : ℝ) * δ)

lemma corrTermAlt_def (n : ℕ) (η δ : ℝ) :
    corrTermAlt n η δ = √(2 * η) + (√2 * η) / max 1 (√(n : ℝ) * δ) := (rfl)

/-- Corrected local statistic `|localStat| - G_n(2 log(1/Λ_n), Λ_n)`. -/
def localCorrectedStat (ψ : ℝ → ℝ) (n : ℕ) (t h cSq : ℝ) (z : Fin (n + 1) → ℝ) : ℝ :=
  |localStat ψ n t h cSq z| -
    corrTerm n (2 * Real.log (1 / bigLambda ψ n t h)) (bigLambda ψ n t h)

lemma localCorrectedStat_def (ψ : ℝ → ℝ) (n : ℕ) (t h cSq : ℝ) (z : Fin (n + 1) → ℝ) :
    localCorrectedStat ψ n t h cSq z =
      |localStat ψ n t h cSq z| -
        corrTerm n (2 * Real.log (1 / bigLambda ψ n t h)) (bigLambda ψ n t h) := (rfl)

/-- Multiscale test statistic `sup_{(t,h) ∈ 𝒯_n(K)} (|\hat{Ψ}_{n,t,h}^{\hat{c}_n}| - G_n(...))`. -/
def multiscaleStat (ψ : ℝ → ℝ) (K : ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ localCorrectedStat ψ n p.1 p.2 (estConstVarSq n z) z) '' indexSet n K)

lemma multiscaleStat_def (ψ : ℝ → ℝ) (K : ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ) :
    multiscaleStat ψ K n z =
      sSup ((fun p : ℝ × ℝ ↦ localCorrectedStat ψ n p.1 p.2 (estConstVarSq n z) z) ''
        indexSet n K) := (rfl)

/-- Multiscale statistic `Ψ_n^2` with known variance parameter `cSq = c^2`. -/
def multiscaleStatKnown (ψ : ℝ → ℝ) (K : ℝ) (n : ℕ) (cSq : ℝ) (z : Fin (n + 1) → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ localCorrectedStat ψ n p.1 p.2 cSq z) '' indexSet n K)

lemma multiscaleStatKnown_def (ψ : ℝ → ℝ) (K : ℝ) (n : ℕ) (cSq : ℝ) (z : Fin (n + 1) → ℝ) :
    multiscaleStatKnown ψ K n cSq z =
      sSup ((fun p : ℝ × ℝ ↦ localCorrectedStat ψ n p.1 p.2 cSq z) '' indexSet n K) := (rfl)

/-- Discrepancy `Ψ_n^1 = sup_{(t,h) ∈ 𝒯_n(K)} |\hat{Ψ}^c - \hat{Ψ}^{\hat{c}_n}|`. -/
def multiscaleDriftDiff (ψ : ℝ → ℝ) (K : ℝ) (n : ℕ) (cSq : ℝ) (z : Fin (n + 1) → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦
    |localStat ψ n p.1 p.2 cSq z - localStat ψ n p.1 p.2 (estConstVarSq n z) z|) '' indexSet n K)

lemma multiscaleDriftDiff_def (ψ : ℝ → ℝ) (K : ℝ) (n : ℕ) (cSq : ℝ) (z : Fin (n + 1) → ℝ) :
    multiscaleDriftDiff ψ K n cSq z =
      sSup ((fun p : ℝ × ℝ ↦
        |localStat ψ n p.1 p.2 cSq z - localStat ψ n p.1 p.2 (estConstVarSq n z) z|) ''
          indexSet n K) := (rfl)

/-- Critical value `κ_n^α`, the `(1 - α)` quantile of `multiscaleStat` under `ℙ_1`. -/
def critValue (ψ : ℝ → ℝ) (K α : ℝ) (n : ℕ) : ℝ :=
  ((obsMeasure 0 (fun _ ↦ 1) n).map (multiscaleStat ψ K n)).quantile (1 - α)

lemma critValue_def (ψ : ℝ → ℝ) (K α : ℝ) (n : ℕ) :
    critValue ψ K α n =
      ((obsMeasure 0 (fun _ ↦ 1) n).map (multiscaleStat ψ K n)).quantile (1 - α) := (rfl)

/-- Multiscale constancy test `T_n(Z_n) = 1_{multiscaleStat > κ_n^α}`. -/
def multiscaleTest (ψ : ℝ → ℝ) (K α : ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ) : ℝ :=
  if critValue ψ K α n < multiscaleStat ψ K n z then 1 else 0

lemma multiscaleTest_def (ψ : ℝ → ℝ) (K α : ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ) :
    multiscaleTest ψ K α n z =
      if critValue ψ K α n < multiscaleStat ψ K n z then 1 else 0 := (rfl)

/-- Simultaneous detection family `𝒟_n^α` of scale-location pairs exceeding `κ_n^α + G_n`. -/
def detectionRegion (ψ : ℝ → ℝ) (K α : ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ) : Set (ℝ × ℝ) :=
  {p ∈ indexSet n K |
    critValue ψ K α n + corrTerm n (2 * Real.log (1 / bigLambda ψ n p.1 p.2))
      (bigLambda ψ n p.1 p.2) < |localStat ψ n p.1 p.2 (estConstVarSq n z) z|}

lemma detectionRegion_def (ψ : ℝ → ℝ) (K α : ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ) :
    detectionRegion ψ K α n z =
      {p ∈ indexSet n K |
        critValue ψ K α n + corrTerm n (2 * Real.log (1 / bigLambda ψ n p.1 p.2))
          (bigLambda ψ n p.1 p.2) < |localStat ψ n p.1 p.2 (estConstVarSq n z) z|} := (rfl)

@[simp]
lemma mem_detectionRegion_iff {ψ : ℝ → ℝ} {K α : ℝ} {n : ℕ} {z : Fin (n + 1) → ℝ}
    {p : ℝ × ℝ} :
    p ∈ detectionRegion ψ K α n z ↔
      p ∈ indexSet n K ∧
        critValue ψ K α n + corrTerm n (2 * Real.log (1 / bigLambda ψ n p.1 p.2))
          (bigLambda ψ n p.1 p.2) < |localStat ψ n p.1 p.2 (estConstVarSq n z) z| := (Iff.rfl)

/-! ### Kernel admissibility, Hölder classes, and minimax quantities -/

/-- Admissibility assumptions on the kernel `ψ` from Theorem 2.1:
nonnegative, `ψ 0 = 1`, `ψ ≤ 1`, supported in `[-1, 1]`, of bounded variation on `ℝ`, and
Hölder continuous of some exponent `β ∈ (0, 1]` with Hölder constant `1`. -/
def IsAdmissibleKernel (ψ : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ ψ x) ∧ ψ 0 = 1 ∧ (∀ x, ψ x ≤ 1) ∧ Function.support ψ ⊆ Icc (-1 : ℝ) 1 ∧
    BoundedVariationOn ψ univ ∧ ∃ β : ℝ≥0, 0 < β ∧ β ≤ 1 ∧ HolderWith 1 β ψ

lemma isAdmissibleKernel_def (ψ : ℝ → ℝ) :
    IsAdmissibleKernel ψ =
      ((∀ x, 0 ≤ ψ x) ∧ ψ 0 = 1 ∧ (∀ x, ψ x ≤ 1) ∧ Function.support ψ ⊆ Icc (-1 : ℝ) 1 ∧
        BoundedVariationOn ψ univ ∧ ∃ β : ℝ≥0, 0 < β ∧ β ≤ 1 ∧ HolderWith 1 β ψ) := (rfl)

@[simp]
lemma isAdmissibleKernel_iff {ψ : ℝ → ℝ} :
    IsAdmissibleKernel ψ ↔
      (∀ x, 0 ≤ ψ x) ∧ ψ 0 = 1 ∧ (∀ x, ψ x ≤ 1) ∧ Function.support ψ ⊆ Icc (-1 : ℝ) 1 ∧
        BoundedVariationOn ψ univ ∧ ∃ β : ℝ≥0, 0 < β ∧ β ≤ 1 ∧ HolderWith 1 β ψ := (Iff.rfl)

/-- Deviation measure `d_J(σ, H_0) = sup_{t ∈ J} |σ(t)^2 / ‖σ‖_{L^2([0,1])}^2 - 1|`. -/
def devDist (J : Set ℝ) (σ : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |(σ t) ^ 2 / unitL2Sq σ - 1|) '' J)

lemma devDist_def (J : Set ℝ) (σ : ℝ → ℝ) :
    devDist J σ = sSup ((fun t ↦ |(σ t) ^ 2 / unitL2Sq σ - 1|) '' J) := (rfl)

/-- Maximal integer strictly smaller than `β` (for `β > 0`). -/
def strictFloor (β : ℝ) : ℕ :=
  Nat.ceil β - 1

lemma strictFloor_def (β : ℝ) : strictFloor β = Nat.ceil β - 1 := (rfl)

/-- Hölder class `ℋ(β, L)` on `ℝ`: `C^{strictFloor β}` functions whose `strictFloor β`-th
derivative is `(β - strictFloor β)`-Hölder continuous with constant `L`. -/
def HolderClass (β L : ℝ) : Set (ℝ → ℝ) :=
  {f | ContDiff ℝ (strictFloor β) f ∧
    HolderWith L.toNNReal (β - strictFloor β).toNNReal (iteratedDeriv (strictFloor β) f)}

lemma holderClass_def (β L : ℝ) :
    HolderClass β L =
      {f | ContDiff ℝ (strictFloor β) f ∧
        HolderWith L.toNNReal (β - strictFloor β).toNNReal (iteratedDeriv (strictFloor β) f)} :=
  (rfl)

@[simp]
lemma mem_holderClass_iff {β L : ℝ} {f : ℝ → ℝ} :
    f ∈ HolderClass β L ↔
      ContDiff ℝ (strictFloor β) f ∧
        HolderWith L.toNNReal (β - strictFloor β).toNNReal (iteratedDeriv (strictFloor β) f) :=
  (Iff.rfl)

/-- Restricted Hölder class `ℋ(β, L)` on a subset `s ⊆ ℝ`. -/
def HolderClassOn (β L : ℝ) (s : Set ℝ) : Set (ℝ → ℝ) :=
  {f | ContDiffOn ℝ (strictFloor β) f s ∧
    HolderOnWith L.toNNReal (β - strictFloor β).toNNReal
      (iteratedDerivWithin (strictFloor β) f s) s}

lemma holderClassOn_def (β L : ℝ) (s : Set ℝ) :
    HolderClassOn β L s =
      {f | ContDiffOn ℝ (strictFloor β) f s ∧
        HolderOnWith L.toNNReal (β - strictFloor β).toNNReal
          (iteratedDerivWithin (strictFloor β) f s) s} := (rfl)

@[simp]
lemma mem_holderClassOn_iff {β L : ℝ} {s : Set ℝ} {f : ℝ → ℝ} :
    f ∈ HolderClassOn β L s ↔
      ContDiffOn ℝ (strictFloor β) f s ∧
        HolderOnWith L.toNNReal (β - strictFloor β).toNNReal
          (iteratedDerivWithin (strictFloor β) f s) s := (Iff.rfl)

/-- Optimal recovery kernel `ψ_β(x) = 1_{|x| ≤ 1} (1 - |x|^β)` for `0 < β ≤ 1`. -/
def optKernel (β x : ℝ) : ℝ :=
  if |x| ≤ 1 then 1 - |x| ^ β else 0

lemma optKernel_def (β x : ℝ) :
    optKernel β x = if |x| ≤ 1 then 1 - |x| ^ β else 0 := (rfl)

/-- Minimax detection rate `ρ_n(β) = (log n / n)^{β / (2β + 1)}`. -/
def rateSeq (β : ℝ) (n : ℕ) : ℝ :=
  (Real.log (n : ℝ) / (n : ℝ)) ^ (β / (2 * β + 1))

lemma rateSeq_def (β : ℝ) (n : ℕ) :
    rateSeq β n = (Real.log (n : ℝ) / (n : ℝ)) ^ (β / (2 * β + 1)) := (rfl)

/-- Sharp minimax constant `c_*(β, L) = (4 L^{1/β} / ((2β + 1) ‖ψ_β‖_{L^2}^2))^{β / (2β + 1)}`. -/
def optConst (β L : ℝ) : ℝ :=
  ((4 * L ^ (1 / β)) / ((2 * β + 1) * realL2Sq (optKernel β))) ^ (β / (2 * β + 1))

lemma optConst_def (β L : ℝ) :
    optConst β L =
      ((4 * L ^ (1 / β)) / ((2 * β + 1) * realL2Sq (optKernel β))) ^ (β / (2 * β + 1)) := (rfl)

/-- Lower-bound bandwidth `h_n^b = (c_*(β, L) / L)^{1/β} (log n / (b n))^{1 / (2β + 1)}`. -/
def lowerBandwidth (β L b : ℝ) (n : ℕ) : ℝ :=
  (optConst β L / L) ^ (1 / β) * (Real.log (n : ℝ) / (b * (n : ℝ))) ^ (1 / (2 * β + 1))

lemma lowerBandwidth_def (β L b : ℝ) (n : ℕ) :
    lowerBandwidth β L b n =
      (optConst β L / L) ^ (1 / β) * (Real.log (n : ℝ) / (b * (n : ℝ))) ^ (1 / (2 * β + 1)) :=
  (rfl)

/-- Number of disjoint alternatives packed into `[J₁, J₂]` with spacing `2 (h + 1 / n)`. -/
def lowerCount (J₁ J₂ h : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((J₂ - J₁) / (2 * (h + 1 / (n : ℝ))))

lemma lowerCount_def (J₁ J₂ h : ℝ) (n : ℕ) :
    lowerCount J₁ J₂ h n = Nat.floor ((J₂ - J₁) / (2 * (h + 1 / (n : ℝ)))) := (rfl)

/-- `j`-th alternative center `J₁ + (2 j + 1) (h + 1 / n)` for `0`-indexed `j`. -/
def lowerCenter (J₁ h : ℝ) (n j : ℕ) : ℝ :=
  J₁ + (2 * (j : ℝ) + 1) * (h + 1 / (n : ℝ))

lemma lowerCenter_def (J₁ h : ℝ) (n j : ℕ) :
    lowerCenter J₁ h n j = J₁ + (2 * (j : ℝ) + 1) * (h + 1 / (n : ℝ)) := (rfl)

/-- Localized lower-bound alternative `σ_{n,j}^b(s) = 1 + (L/2)(1 - ε) h^β ψ_β((s - t)/h)`. -/
def lowerHypSigma (β L ε h t s : ℝ) : ℝ :=
  1 + (L / 2) * (1 - ε) * h ^ β * optKernel β ((s - t) / h)

lemma lowerHypSigma_def (β L ε h t s : ℝ) :
    lowerHypSigma β L ε h t s =
      1 + (L / 2) * (1 - ε) * h ^ β * optKernel β ((s - t) / h) := (rfl)

end Papers.arxiv_2604_25668

end
end
