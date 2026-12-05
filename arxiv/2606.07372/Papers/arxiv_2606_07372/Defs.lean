module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Argasinski, Manjyot Singh Bedi,
   Mark Broom, "Nullclines, Subnullclines and the Asymptotic and Transient Attractors in
   Eco-Evolutionary Dynamics", arXiv:2606.07372 (v1), https://arxiv.org/abs/2606.07372v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Shared Definitions for Demographic Replicator Dynamics and Subnullclines

Canonical definitions and basic equational API for the two-strategy demographic replicator system,
geometric stability quantities, relative isoclines (subnullclines), the demographic Hawk-Dove
model, and seasonally perturbed mortality from `arXiv:2606.07372v1`.

## Main declarations

* **Demographic replicator model**: `survivalMatrix`, `tradeoffMatrix`, `strategyVec`,
  `malthusRHSRate`, `malthusRHS`, `freqReplicatorRHS`, `densReplicatorRHS`.
* **Planar Jacobian, slopes, and relative isoclines**: `jacobianMat`, `gradSlope`,
  `nullclineSlopeFirst`, `nullclineSlopeSecond`, `planarCurl`, `planarDiscriminant`,
  `IsRelativeIsocline`.
* **Demographic Hawk-Dove game**: `hawkDoveFertility`, `hawkDoveMortality`,
  `hawkDovePayoffDiff`, `hdFreqRHS`, `hdDensRHS`, `hdVecField`, `hdFreqNullcline`,
  `hdDensNullcline`, `hdDiscriminant`, `hdRestFreqPlus`, `hdRestDensPlus`, `hdRestFreqMinus`,
  `hdRestDensMinus`.
* **Subnullclines and seasonal forcing**: `hdFreqSubA`, `hdFreqSubB`, `hdFreqSubC`,
  `hdFreqSubnullclinePaper`, `hdFreqSubnullclinePos`, `hdDensSubA`, `hdDensSubB`, `hdDensSubC`,
  `hdDensSubnullcline`, `hdSubInterFreq`, `hdSeasonalMortality`, `hdSeasonalDensRHS`,
  `hdSeasonalDensNullcline`.

## Source correspondence

- `Subnullclines.tex` (`arXiv:2606.07372v1`):
  - Section 1.1 (`\label{StateOfTheArt}`, `\eqref{Eq:Malthus}`, `\eqref{Eq:FrequencyRep}`,
    `\eqref{Eq:PopulationRep}`, Table `\ref{tab:ImportantSymbols}`).
  - Section 2 & 2.1 (`\eqref{eq:Jacobian}`, `\eqref{Eq:CharacteristicPolynomial}`,
    `\eqref{Eq:SlopeBasedDeterminant}`, `\eqref{eq:Trace}`, `\eqref{eq:2dcondition}`).
  - Section 2.2 (`\begin{definition}` `\label{rel-iso}`).
  - Section 3 (`\eqref{repq}`-`\eqref{nnullcline}`, `\eqref{SubInter}`, subnullcline quadratics).
  - Section 4.2 (`\eqref{freqprey}`, `\eqref{prey}`).

## Formalization Notes

- Two sign discrepancies in `Subnullclines.tex` are tracked explicitly in
  `README.md#formalization-notes` and
  `HawkDoveEquilibria.lean` / `SubnullclinesAndPerturbation.lean`:
  `hdFreqSubnullclinePaper` retains the literal `+ sqrt` branch from Eq. (19) / Appendix 3 while
  `hdFreqSubnullclinePos` provides the repaired `- sqrt` physical phase-space branch;
  `hdRestFreqPlus` (`\check{q}_d`) and `hdRestFreqMinus` (`\hat{q}_d`) preserve the paper's symbol
  definitions so that the swapped stability claim can be both refuted and repaired cleanly.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2606_07372

/-! ### 1. Demographic Payoffs, Malthusian Growth, and Replicator Equations -/

/-- Survival matrix `S` with entries `s_{i,j} = 1 - d_{i,j}` for mortality matrix `D`. -/
def survivalMatrix (D : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ 1 - D i j

theorem survivalMatrix_def (D : Matrix (Fin 2) (Fin 2) ℝ) :
    survivalMatrix D = Matrix.of fun i j ↦ 1 - D i j := rfl

@[simp] theorem survivalMatrix_apply (D : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    survivalMatrix D i j = 1 - D i j := rfl

/-- Survival-fertility trade-off matrix `V = S ⊙ W` given by the Hadamard product of survival `S`
and fertility `W`. -/
def tradeoffMatrix (S W : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  S ⊙ W

theorem tradeoffMatrix_def (S W : Matrix (Fin 2) (Fin 2) ℝ) :
    tradeoffMatrix S W = S ⊙ W := rfl

@[simp] theorem tradeoffMatrix_apply (S W : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    tradeoffMatrix S W i j = S i j * W i j := rfl

/-- Two-strategy frequency vector `q = (q₁, 1 - q₁) : Fin 2 → ℝ`. -/
def strategyVec (q₁ : ℝ) : Fin 2 → ℝ :=
  ![q₁, 1 - q₁]

theorem strategyVec_def (q₁ : ℝ) : strategyVec q₁ = ![q₁, 1 - q₁] := rfl

@[simp] theorem strategyVec_zero (q₁ : ℝ) : strategyVec q₁ 0 = q₁ := rfl

@[simp] theorem strategyVec_one (q₁ : ℝ) : strategyVec q₁ 1 = 1 - q₁ := rfl

/-- Malthusian growth right-hand side with explicit interaction rate `τ` for strategy `i` in a
two-strategy population `(n₁, n₂)`. -/
def malthusRHSRate (τ : ℝ) (V D : Matrix (Fin 2) (Fin 2) ℝ) (Φ Ψ K : ℝ)
    (n₁ n₂ : ℝ) (i : Fin 2) : ℝ :=
  let n := n₁ + n₂
  let q := strategyVec (n₁ / n)
  let nᵢ := if i = 0 then n₁ else n₂
  nᵢ * τ * (((V.mulVec q i + Φ) * (1 - n / K)) - D.mulVec q i - Ψ)

theorem malthusRHSRate_def (τ : ℝ) (V D : Matrix (Fin 2) (Fin 2) ℝ) (Φ Ψ K n₁ n₂ : ℝ)
    (i : Fin 2) :
    malthusRHSRate τ V D Φ Ψ K n₁ n₂ i =
      (if i = 0 then n₁ else n₂) * τ *
        (((V.mulVec (strategyVec (n₁ / (n₁ + n₂))) i + Φ) * (1 - (n₁ + n₂) / K)) -
          D.mulVec (strategyVec (n₁ / (n₁ + n₂))) i - Ψ) := rfl

@[simp] theorem malthusRHSRate_apply (τ : ℝ) (V D : Matrix (Fin 2) (Fin 2) ℝ)
    (Φ Ψ K n₁ n₂ : ℝ) (i : Fin 2) :
    malthusRHSRate τ V D Φ Ψ K n₁ n₂ i =
      (if i = 0 then n₁ else n₂) * τ *
        (((V.mulVec (strategyVec (n₁ / (n₁ + n₂))) i + Φ) * (1 - (n₁ + n₂) / K)) -
          D.mulVec (strategyVec (n₁ / (n₁ + n₂))) i - Ψ) := rfl

/-- Normalized Malthusian growth right-hand side (`τ = 1`) for strategy `i`. -/
def malthusRHS (V D : Matrix (Fin 2) (Fin 2) ℝ) (Φ Ψ K n₁ n₂ : ℝ) (i : Fin 2) : ℝ :=
  malthusRHSRate 1 V D Φ Ψ K n₁ n₂ i

theorem malthusRHS_def (V D : Matrix (Fin 2) (Fin 2) ℝ) (Φ Ψ K n₁ n₂ : ℝ) (i : Fin 2) :
    malthusRHS V D Φ Ψ K n₁ n₂ i = malthusRHSRate 1 V D Φ Ψ K n₁ n₂ i := rfl

@[simp] theorem malthusRHS_apply (V D : Matrix (Fin 2) (Fin 2) ℝ) (Φ Ψ K n₁ n₂ : ℝ)
    (i : Fin 2) :
    malthusRHS V D Φ Ψ K n₁ n₂ i =
      (if i = 0 then n₁ else n₂) *
        (((V.mulVec (strategyVec (n₁ / (n₁ + n₂))) i + Φ) * (1 - (n₁ + n₂) / K)) -
          D.mulVec (strategyVec (n₁ / (n₁ + n₂))) i - Ψ) := by
  simp [malthusRHS, malthusRHSRate]

/-- Frequency replicator vector field component `g(q, n)` for strategy 1 frequency `q₁`. -/
def freqReplicatorRHS (V D : Matrix (Fin 2) (Fin 2) ℝ) (K q₁ n : ℝ) : ℝ :=
  let q := strategyVec q₁
  q₁ * ((V.mulVec q 0 - dotProduct q (V.mulVec q)) * (1 - n / K) -
    (D.mulVec q 0 - dotProduct q (D.mulVec q)))

theorem freqReplicatorRHS_def (V D : Matrix (Fin 2) (Fin 2) ℝ) (K q₁ n : ℝ) :
    freqReplicatorRHS V D K q₁ n =
      q₁ * ((V.mulVec (strategyVec q₁) 0 - dotProduct (strategyVec q₁)
          (V.mulVec (strategyVec q₁))) * (1 - n / K) -
        (D.mulVec (strategyVec q₁) 0 - dotProduct (strategyVec q₁)
          (D.mulVec (strategyVec q₁)))) := rfl

@[simp] theorem freqReplicatorRHS_apply (V D : Matrix (Fin 2) (Fin 2) ℝ) (K q₁ n : ℝ) :
    freqReplicatorRHS V D K q₁ n =
      q₁ * ((V.mulVec (strategyVec q₁) 0 - dotProduct (strategyVec q₁)
          (V.mulVec (strategyVec q₁))) * (1 - n / K) -
        (D.mulVec (strategyVec q₁) 0 - dotProduct (strategyVec q₁)
          (D.mulVec (strategyVec q₁)))) := rfl

/-- Total population density vector field component `f(q, n)`. -/
def densReplicatorRHS (V D : Matrix (Fin 2) (Fin 2) ℝ) (Φ Ψ K q₁ n : ℝ) : ℝ :=
  let q := strategyVec q₁
  n * (dotProduct q (V.mulVec q) * (1 - n / K) - dotProduct q (D.mulVec q) +
    Φ * (1 - n / K) - Ψ)

theorem densReplicatorRHS_def (V D : Matrix (Fin 2) (Fin 2) ℝ) (Φ Ψ K q₁ n : ℝ) :
    densReplicatorRHS V D Φ Ψ K q₁ n =
      n * (dotProduct (strategyVec q₁) (V.mulVec (strategyVec q₁)) * (1 - n / K) -
        dotProduct (strategyVec q₁) (D.mulVec (strategyVec q₁)) + Φ * (1 - n / K) - Ψ) := rfl

@[simp] theorem densReplicatorRHS_apply (V D : Matrix (Fin 2) (Fin 2) ℝ) (Φ Ψ K q₁ n : ℝ) :
    densReplicatorRHS V D Φ Ψ K q₁ n =
      n * (dotProduct (strategyVec q₁) (V.mulVec (strategyVec q₁)) * (1 - n / K) -
        dotProduct (strategyVec q₁) (D.mulVec (strategyVec q₁)) + Φ * (1 - n / K) - Ψ) := rfl

/-! ### 2. Planar Jacobian, Nullcline Slopes, Curl, and Relative Isoclines -/

/-- Explicit `2 × 2` Jacobian matrix `[[gq, gn], [fq, fn]]`. -/
def jacobianMat (gq gn fq fn : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![gq, gn], ![fq, fn]]

theorem jacobianMat_def (gq gn fq fn : ℝ) :
    jacobianMat gq gn fq fn = Matrix.of ![![gq, gn], ![fq, fn]] := rfl

@[simp] theorem jacobianMat_apply_zero_zero (gq gn fq fn : ℝ) :
    jacobianMat gq gn fq fn 0 0 = gq := rfl

@[simp] theorem jacobianMat_apply_zero_one (gq gn fq fn : ℝ) :
    jacobianMat gq gn fq fn 0 1 = gn := rfl

@[simp] theorem jacobianMat_apply_one_zero (gq gn fq fn : ℝ) :
    jacobianMat gq gn fq fn 1 0 = fq := rfl

@[simp] theorem jacobianMat_apply_one_one (gq gn fq fn : ℝ) :
    jacobianMat gq gn fq fn 1 1 = fn := rfl

/-- Gradient slope `S_g(∇A) = A_B / A_A` measured relative to the `A`-axis. -/
def gradSlope (AA AB : ℝ) : ℝ := AB / AA

theorem gradSlope_def (AA AB : ℝ) : gradSlope AA AB = AB / AA := rfl

@[simp] theorem gradSlope_apply (AA AB : ℝ) : gradSlope AA AB = AB / AA := rfl

/-- Nullcline slope `S_A^A = -A_A / A_B` measured relative to the `A`-axis. -/
def nullclineSlopeFirst (AA AB : ℝ) : ℝ := -(AA / AB)

theorem nullclineSlopeFirst_def (AA AB : ℝ) :
    nullclineSlopeFirst AA AB = -(AA / AB) := rfl

@[simp] theorem nullclineSlopeFirst_apply (AA AB : ℝ) :
    nullclineSlopeFirst AA AB = -(AA / AB) := rfl

/-- Nullcline slope `S_B^A = -A_B / A_A` measured relative to the `B`-axis. -/
def nullclineSlopeSecond (AA AB : ℝ) : ℝ := -(AB / AA)

theorem nullclineSlopeSecond_def (AA AB : ℝ) :
    nullclineSlopeSecond AA AB = -(AB / AA) := rfl

@[simp] theorem nullclineSlopeSecond_apply (AA AB : ℝ) :
    nullclineSlopeSecond AA AB = -(AB / AA) := rfl

/-- Planar vector field curl `Curl(F) = g_n - f_q` for `(f(n, q), g(n, q))`. -/
def planarCurl (gn fq : ℝ) : ℝ := gn - fq

theorem planarCurl_def (gn fq : ℝ) : planarCurl gn fq = gn - fq := rfl

@[simp] theorem planarCurl_apply (gn fq : ℝ) : planarCurl gn fq = gn - fq := rfl

/-- Characteristic quadratic discriminant `Δ = (g_q + f_n)^2 - 4(g_q f_n - g_n f_q)`. -/
def planarDiscriminant (gq gn fq fn : ℝ) : ℝ :=
  (gq + fn) ^ 2 - 4 * (gq * fn - gn * fq)

theorem planarDiscriminant_def (gq gn fq fn : ℝ) :
    planarDiscriminant gq gn fq fn = (gq + fn) ^ 2 - 4 * (gq * fn - gn * fq) := rfl

@[simp] theorem planarDiscriminant_apply (gq gn fq fn : ℝ) :
    planarDiscriminant gq gn fq fn = (gq + fn) ^ 2 - 4 * (gq * fn - gn * fq) := rfl

/-- Relative isocline condition (Definition 1, `rel-iso`): `m` is differentiable at `p.1`,
`f p ≠ 0`, and the flow slope `g p / f p` equals `deriv m p.1` for the curve `y = m(x)`. -/
def IsRelativeIsocline (f g : ℝ × ℝ → ℝ) (m : ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ m p.1 ∧ f p ≠ 0 ∧ g p / f p = deriv m p.1

theorem isRelativeIsocline_def (f g : ℝ × ℝ → ℝ) (m : ℝ → ℝ) (p : ℝ × ℝ) :
    IsRelativeIsocline f g m p =
      (DifferentiableAt ℝ m p.1 ∧ f p ≠ 0 ∧ g p / f p = deriv m p.1) := rfl

@[simp] theorem isRelativeIsocline_iff {f g : ℝ × ℝ → ℝ} {m : ℝ → ℝ} {p : ℝ × ℝ} :
    IsRelativeIsocline f g m p ↔
      DifferentiableAt ℝ m p.1 ∧ f p ≠ 0 ∧ g p / f p = deriv m p.1 := Iff.rfl

/-! ### 3. Demographic Hawk-Dove Game, Nullclines, and Rest Points -/

/-- Hawk-Dove fertility matrix `V` with entries `[[0.5 F, F], [0, 0.5 F]]`. -/
def hawkDoveFertility (F : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ) * F, F], ![0, (1 / 2 : ℝ) * F]]

theorem hawkDoveFertility_def (F : ℝ) :
    hawkDoveFertility F = Matrix.of ![![(1 / 2 : ℝ) * F, F], ![0, (1 / 2 : ℝ) * F]] := rfl

@[simp] theorem hawkDoveFertility_zero_zero (F : ℝ) :
    hawkDoveFertility F 0 0 = (1 / 2 : ℝ) * F := rfl

@[simp] theorem hawkDoveFertility_zero_one (F : ℝ) : hawkDoveFertility F 0 1 = F := rfl

@[simp] theorem hawkDoveFertility_one_zero (F : ℝ) : hawkDoveFertility F 1 0 = 0 := rfl

@[simp] theorem hawkDoveFertility_one_one (F : ℝ) :
    hawkDoveFertility F 1 1 = (1 / 2 : ℝ) * F := rfl

/-- Hawk-Dove mortality matrix `D` with entries `[[0.5 d, 0], [0, 0]]`. -/
def hawkDoveMortality (d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ) * d, 0], ![0, 0]]

theorem hawkDoveMortality_def (d : ℝ) :
    hawkDoveMortality d = Matrix.of ![![(1 / 2 : ℝ) * d, 0], ![0, 0]] := rfl

@[simp] theorem hawkDoveMortality_zero_zero (d : ℝ) :
    hawkDoveMortality d 0 0 = (1 / 2 : ℝ) * d := rfl

@[simp] theorem hawkDoveMortality_zero_one (d : ℝ) : hawkDoveMortality d 0 1 = 0 := rfl

@[simp] theorem hawkDoveMortality_one_zero (d : ℝ) : hawkDoveMortality d 1 0 = 0 := rfl

@[simp] theorem hawkDoveMortality_one_one (d : ℝ) : hawkDoveMortality d 1 1 = 0 := rfl

/-- Classical Hawk-Dove net payoff matrix `V - D`. -/
def hawkDovePayoffDiff (F d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  hawkDoveFertility F - hawkDoveMortality d

theorem hawkDovePayoffDiff_def (F d : ℝ) :
    hawkDovePayoffDiff F d = hawkDoveFertility F - hawkDoveMortality d := rfl

@[simp] theorem hawkDovePayoffDiff_apply (F d : ℝ) (i j : Fin 2) :
    hawkDovePayoffDiff F d i j = hawkDoveFertility F i j - hawkDoveMortality d i j := rfl

/-- Hawk-Dove Dove-frequency ODE right-hand side `g(q_d, n)` (`\eqref{repq}`). -/
def hdFreqRHS (F d K qd n : ℝ) : ℝ :=
  (1 / 2 : ℝ) * qd * (1 - qd) * ((1 - qd) * d - (1 - n / K) * F)

theorem hdFreqRHS_def (F d K qd n : ℝ) :
    hdFreqRHS F d K qd n =
      (1 / 2 : ℝ) * qd * (1 - qd) * ((1 - qd) * d - (1 - n / K) * F) := rfl

@[simp] theorem hdFreqRHS_apply (F d K qd n : ℝ) :
    hdFreqRHS F d K qd n =
      (1 / 2 : ℝ) * qd * (1 - qd) * ((1 - qd) * d - (1 - n / K) * F) := rfl

/-- Hawk-Dove population-density ODE right-hand side `f(q_d, n)` (`\eqref{repn}`). -/
def hdDensRHS (F d Φ Ψ K qd n : ℝ) : ℝ :=
  n * (((1 / 2 : ℝ) * F + Φ) * (1 - n / K) - ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ))

theorem hdDensRHS_def (F d Φ Ψ K qd n : ℝ) :
    hdDensRHS F d Φ Ψ K qd n =
      n * (((1 / 2 : ℝ) * F + Φ) * (1 - n / K) -
        ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ)) := rfl

@[simp] theorem hdDensRHS_apply (F d Φ Ψ K qd n : ℝ) :
    hdDensRHS F d Φ Ψ K qd n =
      n * (((1 / 2 : ℝ) * F + Φ) * (1 - n / K) -
        ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ)) := rfl

/-- Coupled Hawk-Dove eco-evolutionary vector field on `(q_d, n) ∈ ℝ × ℝ`. -/
def hdVecField (F d Φ Ψ K : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (hdFreqRHS F d K p.1 p.2, hdDensRHS F d Φ Ψ K p.1 p.2)

theorem hdVecField_def (F d Φ Ψ K : ℝ) :
    hdVecField F d Φ Ψ K = fun p ↦ (hdFreqRHS F d K p.1 p.2, hdDensRHS F d Φ Ψ K p.1 p.2) :=
  rfl

@[simp] theorem hdVecField_apply (F d Φ Ψ K : ℝ) (p : ℝ × ℝ) :
    hdVecField F d Φ Ψ K p = (hdFreqRHS F d K p.1 p.2, hdDensRHS F d Φ Ψ K p.1 p.2) := rfl

/-- Interior Dove-frequency nullcline `\tilde{q}_d(n) = 1 - (1 - n/K) F / d`. -/
def hdFreqNullcline (F d K n : ℝ) : ℝ :=
  1 - (1 - n / K) * (F / d)

theorem hdFreqNullcline_def (F d K n : ℝ) :
    hdFreqNullcline F d K n = 1 - (1 - n / K) * (F / d) := rfl

@[simp] theorem hdFreqNullcline_apply (F d K n : ℝ) :
    hdFreqNullcline F d K n = 1 - (1 - n / K) * (F / d) := rfl

/-- Positive population-density nullcline `\tilde{n}(q_d)`. -/
def hdDensNullcline (F d Φ Ψ K qd : ℝ) : ℝ :=
  (1 - ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) / ((1 / 2 : ℝ) * F + Φ)) * K

theorem hdDensNullcline_def (F d Φ Ψ K qd : ℝ) :
    hdDensNullcline F d Φ Ψ K qd =
      (1 - ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) / ((1 / 2 : ℝ) * F + Φ)) * K := rfl

@[simp] theorem hdDensNullcline_apply (F d Φ Ψ K qd : ℝ) :
    hdDensNullcline F d Φ Ψ K qd =
      (1 - ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) / ((1 / 2 : ℝ) * F + Φ)) * K := rfl

/-- Discriminant `Δ = (Φ - 0.5 F)^2 - 2 F (F Ψ / d - Φ)` of the Hawk-Dove rest-point quadratic. -/
def hdDiscriminant (F d Φ Ψ : ℝ) : ℝ :=
  (Φ - (1 / 2 : ℝ) * F) ^ 2 - 2 * F * (F * Ψ / d - Φ)

theorem hdDiscriminant_def (F d Φ Ψ : ℝ) :
    hdDiscriminant F d Φ Ψ = (Φ - (1 / 2 : ℝ) * F) ^ 2 - 2 * F * (F * Ψ / d - Φ) := rfl

@[simp] theorem hdDiscriminant_apply (F d Φ Ψ : ℝ) :
    hdDiscriminant F d Φ Ψ = (Φ - (1 / 2 : ℝ) * F) ^ 2 - 2 * F * (F * Ψ / d - Φ) := rfl

/-- Rest-point Dove frequency `\check{q}_d = 0.5 - (Φ - √Δ) / F` (larger root when `F > 0`). -/
def hdRestFreqPlus (F d Φ Ψ : ℝ) : ℝ :=
  (1 / 2 : ℝ) - (Φ - Real.sqrt (hdDiscriminant F d Φ Ψ)) / F

theorem hdRestFreqPlus_def (F d Φ Ψ : ℝ) :
    hdRestFreqPlus F d Φ Ψ =
      (1 / 2 : ℝ) - (Φ - Real.sqrt (hdDiscriminant F d Φ Ψ)) / F := rfl

@[simp] theorem hdRestFreqPlus_apply (F d Φ Ψ : ℝ) :
    hdRestFreqPlus F d Φ Ψ =
      (1 / 2 : ℝ) - (Φ - Real.sqrt (hdDiscriminant F d Φ Ψ)) / F := rfl

/-- Rest-point density `\check{n} = \tilde{n}(\check{q}_d)` paired with `\check{q}_d`. -/
def hdRestDensPlus (F d Φ Ψ K : ℝ) : ℝ :=
  hdDensNullcline F d Φ Ψ K (hdRestFreqPlus F d Φ Ψ)

theorem hdRestDensPlus_def (F d Φ Ψ K : ℝ) :
    hdRestDensPlus F d Φ Ψ K = hdDensNullcline F d Φ Ψ K (hdRestFreqPlus F d Φ Ψ) := rfl

@[simp] theorem hdRestDensPlus_apply (F d Φ Ψ K : ℝ) :
    hdRestDensPlus F d Φ Ψ K = hdDensNullcline F d Φ Ψ K (hdRestFreqPlus F d Φ Ψ) := rfl

/-- Rest-point Dove frequency `\hat{q}_d = 0.5 - (Φ + √Δ) / F` (smaller root when `F > 0`). -/
def hdRestFreqMinus (F d Φ Ψ : ℝ) : ℝ :=
  (1 / 2 : ℝ) - (Φ + Real.sqrt (hdDiscriminant F d Φ Ψ)) / F

theorem hdRestFreqMinus_def (F d Φ Ψ : ℝ) :
    hdRestFreqMinus F d Φ Ψ =
      (1 / 2 : ℝ) - (Φ + Real.sqrt (hdDiscriminant F d Φ Ψ)) / F := rfl

@[simp] theorem hdRestFreqMinus_apply (F d Φ Ψ : ℝ) :
    hdRestFreqMinus F d Φ Ψ =
      (1 / 2 : ℝ) - (Φ + Real.sqrt (hdDiscriminant F d Φ Ψ)) / F := rfl

/-- Rest-point density `\hat{n} = \tilde{n}(\hat{q}_d)` paired with `\hat{q}_d`. -/
def hdRestDensMinus (F d Φ Ψ K : ℝ) : ℝ :=
  hdDensNullcline F d Φ Ψ K (hdRestFreqMinus F d Φ Ψ)

theorem hdRestDensMinus_def (F d Φ Ψ K : ℝ) :
    hdRestDensMinus F d Φ Ψ K = hdDensNullcline F d Φ Ψ K (hdRestFreqMinus F d Φ Ψ) := rfl

@[simp] theorem hdRestDensMinus_apply (F d Φ Ψ K : ℝ) :
    hdRestDensMinus F d Φ Ψ K = hdDensNullcline F d Φ Ψ K (hdRestFreqMinus F d Φ Ψ) := rfl

/-! ### 4. Subnullclines and Seasonally Forced Mortality -/

/-- Quadratic `n^2`-coefficient `A_q = -(0.5 F + Φ) F / (d K^2)` for the frequency subnullcline. -/
def hdFreqSubA (F d Φ K : ℝ) : ℝ :=
  -((1 / 2 : ℝ) * F + Φ) * F / (d * K ^ 2)

theorem hdFreqSubA_def (F d Φ K : ℝ) :
    hdFreqSubA F d Φ K = -((1 / 2 : ℝ) * F + Φ) * F / (d * K ^ 2) := rfl

@[simp] theorem hdFreqSubA_apply (F d Φ K : ℝ) :
    hdFreqSubA F d Φ K = -((1 / 2 : ℝ) * F + Φ) * F / (d * K ^ 2) := rfl

/-- Quadratic `n`-coefficient `B_q` for the frequency subnullcline. -/
def hdFreqSubB (F d Φ Ψ K qd : ℝ) : ℝ :=
  (((1 / 2 : ℝ) * F + Φ - (1 - 2 * qd + qd ^ 2) * ((1 / 2 : ℝ) * d) - Ψ) / d -
    (qd - qd ^ 2) * (1 / 2 : ℝ)) * (F / K)

theorem hdFreqSubB_def (F d Φ Ψ K qd : ℝ) :
    hdFreqSubB F d Φ Ψ K qd =
      (((1 / 2 : ℝ) * F + Φ - (1 - 2 * qd + qd ^ 2) * ((1 / 2 : ℝ) * d) - Ψ) / d -
        (qd - qd ^ 2) * (1 / 2 : ℝ)) * (F / K) := rfl

@[simp] theorem hdFreqSubB_apply (F d Φ Ψ K qd : ℝ) :
    hdFreqSubB F d Φ Ψ K qd =
      (((1 / 2 : ℝ) * F + Φ - (1 - 2 * qd + qd ^ 2) * ((1 / 2 : ℝ) * d) - Ψ) / d -
        (qd - qd ^ 2) * (1 / 2 : ℝ)) * (F / K) := rfl

/-- Quadratic constant term `C_q` for the frequency subnullcline. -/
def hdFreqSubC (F d qd : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((qd - qd ^ 2) * F - (qd - 2 * qd ^ 2 + qd ^ 3) * d)

theorem hdFreqSubC_def (F d qd : ℝ) :
    hdFreqSubC F d qd =
      (1 / 2 : ℝ) * ((qd - qd ^ 2) * F - (qd - 2 * qd ^ 2 + qd ^ 3) * d) := rfl

@[simp] theorem hdFreqSubC_apply (F d qd : ℝ) :
    hdFreqSubC F d qd =
      (1 / 2 : ℝ) * ((qd - qd ^ 2) * F - (qd - 2 * qd ^ 2 + qd ^ 3) * d) := rfl

/-- Paper's literal `+ √` branch `(-B_q + √(B_q^2 - 4 A_q C_q)) / (2 A_q)` for the frequency
subnullcline. Since `A_q < 0`, this selects the negative root rather than the positive branch. -/
def hdFreqSubnullclinePaper (F d Φ Ψ K qd : ℝ) : ℝ :=
  let aq := hdFreqSubA F d Φ K
  let bq := hdFreqSubB F d Φ Ψ K qd
  let cq := hdFreqSubC F d qd
  (-bq + Real.sqrt (bq ^ 2 - 4 * aq * cq)) / (2 * aq)

theorem hdFreqSubnullclinePaper_def (F d Φ Ψ K qd : ℝ) :
    hdFreqSubnullclinePaper F d Φ Ψ K qd =
      (-hdFreqSubB F d Φ Ψ K qd +
          Real.sqrt (hdFreqSubB F d Φ Ψ K qd ^ 2 -
            4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd)) /
        (2 * hdFreqSubA F d Φ K) := rfl

@[simp] theorem hdFreqSubnullclinePaper_apply (F d Φ Ψ K qd : ℝ) :
    hdFreqSubnullclinePaper F d Φ Ψ K qd =
      (-hdFreqSubB F d Φ Ψ K qd +
          Real.sqrt (hdFreqSubB F d Φ Ψ K qd ^ 2 -
            4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd)) /
        (2 * hdFreqSubA F d Φ K) := rfl

/-- Repaired positive-phase-space branch `(-B_q - √(B_q^2 - 4 A_q C_q)) / (2 A_q)` of the
frequency subnullcline. -/
def hdFreqSubnullclinePos (F d Φ Ψ K qd : ℝ) : ℝ :=
  let aq := hdFreqSubA F d Φ K
  let bq := hdFreqSubB F d Φ Ψ K qd
  let cq := hdFreqSubC F d qd
  (-bq - Real.sqrt (bq ^ 2 - 4 * aq * cq)) / (2 * aq)

theorem hdFreqSubnullclinePos_def (F d Φ Ψ K qd : ℝ) :
    hdFreqSubnullclinePos F d Φ Ψ K qd =
      (-hdFreqSubB F d Φ Ψ K qd -
          Real.sqrt (hdFreqSubB F d Φ Ψ K qd ^ 2 -
            4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd)) /
        (2 * hdFreqSubA F d Φ K) := rfl

@[simp] theorem hdFreqSubnullclinePos_apply (F d Φ Ψ K qd : ℝ) :
    hdFreqSubnullclinePos F d Φ Ψ K qd =
      (-hdFreqSubB F d Φ Ψ K qd -
          Real.sqrt (hdFreqSubB F d Φ Ψ K qd ^ 2 -
            4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd)) /
        (2 * hdFreqSubA F d Φ K) := rfl

/-- Quadratic `n^2`-coefficient `A_n = (0.5 F + Φ)^2 / K` for the density subnullcline. -/
def hdDensSubA (F Φ K : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * F + Φ) ^ 2 / K

theorem hdDensSubA_def (F Φ K : ℝ) :
    hdDensSubA F Φ K = ((1 / 2 : ℝ) * F + Φ) ^ 2 / K := rfl

@[simp] theorem hdDensSubA_apply (F Φ K : ℝ) :
    hdDensSubA F Φ K = ((1 / 2 : ℝ) * F + Φ) ^ 2 / K := rfl

/-- Quadratic `n`-coefficient `B_n` for the density subnullcline. -/
def hdDensSubB (F d Φ Ψ qd : ℝ) : ℝ :=
  -(((1 / 2 : ℝ) * F + Φ) ^ 2 -
    ((1 / 2 : ℝ) * F + Φ) * ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) -
    (1 / 2 : ℝ) * qd * (1 - qd) ^ 2 * F * d)

theorem hdDensSubB_def (F d Φ Ψ qd : ℝ) :
    hdDensSubB F d Φ Ψ qd =
      -(((1 / 2 : ℝ) * F + Φ) ^ 2 -
        ((1 / 2 : ℝ) * F + Φ) * ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) -
        (1 / 2 : ℝ) * qd * (1 - qd) ^ 2 * F * d) := rfl

@[simp] theorem hdDensSubB_apply (F d Φ Ψ qd : ℝ) :
    hdDensSubB F d Φ Ψ qd =
      -(((1 / 2 : ℝ) * F + Φ) ^ 2 -
        ((1 / 2 : ℝ) * F + Φ) * ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) -
        (1 / 2 : ℝ) * qd * (1 - qd) ^ 2 * F * d) := rfl

/-- Quadratic constant term `C_n` for the density subnullcline. -/
def hdDensSubC (F d K qd : ℝ) : ℝ :=
  (1 / 2 : ℝ) * qd * (1 - qd) ^ 2 * d * K * ((1 - qd) * d - F)

theorem hdDensSubC_def (F d K qd : ℝ) :
    hdDensSubC F d K qd =
      (1 / 2 : ℝ) * qd * (1 - qd) ^ 2 * d * K * ((1 - qd) * d - F) := rfl

@[simp] theorem hdDensSubC_apply (F d K qd : ℝ) :
    hdDensSubC F d K qd =
      (1 / 2 : ℝ) * qd * (1 - qd) ^ 2 * d * K * ((1 - qd) * d - F) := rfl

/-- Density subnullcline branch `(-B_n + √(B_n^2 - 4 A_n C_n)) / (2 A_n)`. -/
def hdDensSubnullcline (F d Φ Ψ K qd : ℝ) : ℝ :=
  let an := hdDensSubA F Φ K
  let bn := hdDensSubB F d Φ Ψ qd
  let cn := hdDensSubC F d K qd
  (-bn + Real.sqrt (bn ^ 2 - 4 * an * cn)) / (2 * an)

theorem hdDensSubnullcline_def (F d Φ Ψ K qd : ℝ) :
    hdDensSubnullcline F d Φ Ψ K qd =
      (-hdDensSubB F d Φ Ψ qd +
          Real.sqrt (hdDensSubB F d Φ Ψ qd ^ 2 -
            4 * hdDensSubA F Φ K * hdDensSubC F d K qd)) /
        (2 * hdDensSubA F Φ K) := rfl

@[simp] theorem hdDensSubnullcline_apply (F d Φ Ψ K qd : ℝ) :
    hdDensSubnullcline F d Φ Ψ K qd =
      (-hdDensSubB F d Φ Ψ qd +
          Real.sqrt (hdDensSubB F d Φ Ψ qd ^ 2 -
            4 * hdDensSubA F Φ K * hdDensSubC F d K qd)) /
        (2 * hdDensSubA F Φ K) := rfl

/-- Dove frequency `\breve{q}_d = 0.5 - Φ / F` where the two nullclines have equal slopes. -/
def hdSubInterFreq (F Φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) - Φ / F

theorem hdSubInterFreq_def (F Φ : ℝ) :
    hdSubInterFreq F Φ = (1 / 2 : ℝ) - Φ / F := rfl

@[simp] theorem hdSubInterFreq_apply (F Φ : ℝ) :
    hdSubInterFreq F Φ = (1 / 2 : ℝ) - Φ / F := rfl

/-- Seasonal periodic mortality term `α (1 + sin(2π t / θ))`. -/
def hdSeasonalMortality (α θ t : ℝ) : ℝ :=
  α * (1 + Real.sin (2 * Real.pi / θ * t))

theorem hdSeasonalMortality_def (α θ t : ℝ) :
    hdSeasonalMortality α θ t = α * (1 + Real.sin (2 * Real.pi / θ * t)) := rfl

@[simp] theorem hdSeasonalMortality_apply (α θ t : ℝ) :
    hdSeasonalMortality α θ t = α * (1 + Real.sin (2 * Real.pi / θ * t)) := rfl

/-- Seasonally forced Hawk-Dove density right-hand side (`\eqref{prey}`). -/
def hdSeasonalDensRHS (F d Φ Ψ K α θ t qd n : ℝ) : ℝ :=
  n * (((1 / 2 : ℝ) * F + Φ) * (1 - n / K) -
    ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ + hdSeasonalMortality α θ t))

theorem hdSeasonalDensRHS_def (F d Φ Ψ K α θ t qd n : ℝ) :
    hdSeasonalDensRHS F d Φ Ψ K α θ t qd n =
      n * (((1 / 2 : ℝ) * F + Φ) * (1 - n / K) -
        ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ + hdSeasonalMortality α θ t)) := rfl

@[simp] theorem hdSeasonalDensRHS_apply (F d Φ Ψ K α θ t qd n : ℝ) :
    hdSeasonalDensRHS F d Φ Ψ K α θ t qd n =
      n * (((1 / 2 : ℝ) * F + Φ) * (1 - n / K) -
        ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ + hdSeasonalMortality α θ t)) := rfl

/-- Instantaneous positive density nullcline under seasonal periodic mortality at time `t`. -/
def hdSeasonalDensNullcline (F d Φ Ψ K α θ t qd : ℝ) : ℝ :=
  hdDensNullcline F d Φ (Ψ + hdSeasonalMortality α θ t) K qd

theorem hdSeasonalDensNullcline_def (F d Φ Ψ K α θ t qd : ℝ) :
    hdSeasonalDensNullcline F d Φ Ψ K α θ t qd =
      hdDensNullcline F d Φ (Ψ + hdSeasonalMortality α θ t) K qd := rfl

@[simp] theorem hdSeasonalDensNullcline_apply (F d Φ Ψ K α θ t qd : ℝ) :
    hdSeasonalDensNullcline F d Φ Ψ K α θ t qd =
      (1 - ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) +
        (Ψ + hdSeasonalMortality α θ t)) / ((1 / 2 : ℝ) * F + Φ)) * K := rfl

end Papers.arxiv_2606_07372
