module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Jha, Ali Jaffri, Frank Fabozzi,
   "Credit Capacity and the Propagation of Funding Shocks: Evidence from U.S. and Brazilian
   Financial Intermediaries", arXiv:2606.11566 (v1), https://arxiv.org/abs/2606.11566v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Static Credit Market Equilibrium, KKT Optimality, and Capacity Recovery

This module formalizes the static intermediation equilibrium, KKT complementarity conditions,
strict quadratic profit optimality, static envelope derivative, and Stage-1 capacity recovery
from Section 3.2 and Appendix A.1–A.3 of Jha, Jaffri, and Fabozzi (`arXiv:2606.11566v1`).

## Main declarations

- `loanDemand`, `inverseLoanDemand`: local loan demand schedule and its inverse (`eq:demand`).
- `wholesaleRate`, `marginalFundingCost`: wholesale borrowing rate and marginal funding cost
  (`eq:omega`).
- `periodProfit`, `unconstrainedLending`, `capacityBound`, `equilibriumLending`,
  `shadowMultiplier`: quadratic profit, unconstrained benchmark `L^U`, balance-sheet capacity
  ceiling `D + λ BL`, constrained equilibrium lending `L*`, and shadow multiplier `μ*`
  (`eq:constraint`–`eq:mu`, Appendix A.2–A.3).
- `staticCreditProgram`: instantiation of `Optimization.NonlinearProgram` for the intermediary's
  static profit-maximization problem (`eq:bellman_app`, Appendix A.3).
- `isKKTPoint_staticCreditProgram`, `equilibriumLending_unique_global_max`: KKT optimality and
  unique global optimality of `L* = min {L^U, D + λ BL}` (Appendix A.3).
- `hasDerivAt_maximizedStaticProfit_slack`, `hasDerivAt_maximizedStaticProfit_binding`: static
  envelope derivatives `∂Π*/∂λ = μ* BL` across the slack and binding regimes (Appendix A.5).
- `capacity_recovery_of_shadowMultiplier_pos`: Stage-1 identification formula
  `λ = (L* - D) / BL` on binding intermediaries (`eq:lam_rec`).

## Source correspondence

- `eq:demand`, `eq:omega`, `eq:supply`, `eq:constraint`, `eq:Lstar`, `eq:mu` (Section 3.2)
- `eq:lam_rec` (Section 3.8)
- `eq:profit_app`–`eq:lstar_app` (Appendix A.2–A.3)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11566

/-! ### 1. Loan Demand, Funding Costs, and Period Profit -/

/-- Local loan demand `L^D = A - χ r^L + ζ Z` (`eq:demand`). -/
def loanDemand (A χ ζ Z rL : ℝ) : ℝ :=
  A - χ * rL + ζ * Z

/-- Inverse local loan demand `r^L(L) = (A + ζ Z - L) / χ` (`eq:demand`, Appendix A.2). -/
noncomputable def inverseLoanDemand (A χ ζ Z L : ℝ) : ℝ :=
  (A + ζ * Z - L) / χ

/-- Wholesale borrowing rate `r^{BL} = i + γ₀ + γ₁ Risk - γ₂ Ξ + ε` (Section 3.2). -/
def wholesaleRate (i γ₀ γ₁ γ₂ Risk Ξ ε : ℝ) : ℝ :=
  i + γ₀ + γ₁ * Risk - γ₂ * Ξ + ε

/-- Marginal funding cost `ω = θ₁ r^D + θ₂ r^{BL} + θ₃ κ + η` (`eq:omega`). -/
def marginalFundingCost (θ₁ θ₂ θ₃ rD rBL κ η : ℝ) : ℝ :=
  θ₁ * rD + θ₂ * rBL + θ₃ * κ + η

/-- Linear revenue coefficient `a = (A + ζ Z) / χ - ω` in period profit (`eq:profit`). -/
noncomputable def profitLinearCoeff (A ζ Z χ ω : ℝ) : ℝ :=
  (A + ζ * Z) / χ - ω

/-- Quadratic cost curvature `b = (1 + χ φ) / χ` in period profit (`eq:profit`). -/
noncomputable def profitQuadCoeff (χ φ : ℝ) : ℝ :=
  (1 + χ * φ) / χ

/-- Per-period quadratic profit `Π(L) = a L - (b / 2) L^2` (`eq:profit`, `eq:profit_app`). -/
noncomputable def periodProfit (a b L : ℝ) : ℝ :=
  a * L - (b / 2) * L ^ 2

/-- Unconstrained optimal lending `L^U = (A - χ ω + ζ Z) / (1 + χ φ)` (Section 3.2). -/
noncomputable def unconstrainedLending (A χ φ ζ Z ω : ℝ) : ℝ :=
  (A - χ * ω + ζ * Z) / (1 + χ * φ)

/-- Balance-sheet lending capacity ceiling `D + λ BL` (`eq:constraint`). -/
def capacityBound (D lam BL : ℝ) : ℝ :=
  D + lam * BL

/-- Constrained equilibrium lending `L* = min {L^U, D + λ BL}` (`eq:Lstar`, `eq:lstar_app`). -/
noncomputable def equilibriumLending (A χ φ ζ Z ω D lam BL : ℝ) : ℝ :=
  min (unconstrainedLending A χ φ ζ Z ω) (capacityBound D lam BL)

/-- Shadow value multiplier `μ* = max {0, ((1 + χ φ) / χ) (L^U - D - λ BL)}` (`eq:mu`). -/
noncomputable def shadowMultiplier (A χ φ ζ Z ω D lam BL : ℝ) : ℝ :=
  max 0 ((1 + χ * φ) / χ * (unconstrainedLending A χ φ ζ Z ω - capacityBound D lam BL))

/-- Equilibrium loan interest rate `r^{L*} = ω + φ L* + μ*` (`eq:supply`). -/
noncomputable def equilibriumLoanRate (A χ φ ζ Z ω D lam BL : ℝ) : ℝ :=
  ω + φ * equilibriumLending A χ φ ζ Z ω D lam BL +
    shadowMultiplier A χ φ ζ Z ω D lam BL

theorem loanDemand_def (A χ ζ Z rL : ℝ) :
    loanDemand A χ ζ Z rL = A - χ * rL + ζ * Z := rfl

theorem unconstrainedLending_def (A χ φ ζ Z ω : ℝ) :
    unconstrainedLending A χ φ ζ Z ω = (A - χ * ω + ζ * Z) / (1 + χ * φ) := rfl

theorem capacityBound_def (D lam BL : ℝ) :
    capacityBound D lam BL = D + lam * BL := rfl

theorem equilibriumLending_def (A χ φ ζ Z ω D lam BL : ℝ) :
    equilibriumLending A χ φ ζ Z ω D lam BL =
      min (unconstrainedLending A χ φ ζ Z ω) (capacityBound D lam BL) := rfl

theorem shadowMultiplier_def (A χ φ ζ Z ω D lam BL : ℝ) :
    shadowMultiplier A χ φ ζ Z ω D lam BL =
      max 0 ((1 + χ * φ) / χ *
        (unconstrainedLending A χ φ ζ Z ω - capacityBound D lam BL)) := rfl

theorem periodProfit_def (a b L : ℝ) :
    periodProfit a b L = a * L - (b / 2) * L ^ 2 := rfl

/-! ### 2. Basic Structural Identities and Comparative Statics -/

/-- Inverse loan demand is a two-sided inverse to `loanDemand` whenever `χ ≠ 0`. -/
theorem loanDemand_inverseLoanDemand {A χ ζ Z L : ℝ} (hχ : χ ≠ 0) :
    loanDemand A χ ζ Z (inverseLoanDemand A χ ζ Z L) = L := by
  unfold loanDemand inverseLoanDemand
  field_simp [hχ]
  ring

/-- `inverseLoanDemand` recovers `rL` from `loanDemand` whenever `χ ≠ 0`. -/
theorem inverseLoanDemand_loanDemand {A χ ζ Z rL : ℝ} (hχ : χ ≠ 0) :
    inverseLoanDemand A χ ζ Z (loanDemand A χ ζ Z rL) = rL := by
  unfold loanDemand inverseLoanDemand
  field_simp [hχ]
  ring

/-- Higher liquidity support `Ξ` reduces the wholesale borrowing rate `r^{BL}` when `γ₂ ≥ 0`. -/
theorem wholesaleRate_antitone_policy {i γ₀ γ₁ γ₂ Risk Ξ₁ Ξ₂ ε : ℝ}
    (hγ₂ : 0 ≤ γ₂) (hΞ : Ξ₁ ≤ Ξ₂) :
    wholesaleRate i γ₀ γ₁ γ₂ Risk Ξ₂ ε ≤ wholesaleRate i γ₀ γ₁ γ₂ Risk Ξ₁ ε := by
  unfold wholesaleRate
  nlinarith

/-- The profit curvature `b = (1 + χ φ) / χ` is strictly positive when `χ > 0` and `φ > 0`. -/
theorem profitQuadCoeff_pos {χ φ : ℝ} (hχ : 0 < χ) (hφ : 0 < φ) :
    0 < profitQuadCoeff χ φ := by
  unfold profitQuadCoeff
  positivity

/-- Unconstrained lending equals the ratio `a / b` of profit coefficients (`eq:lstar_app`). -/
theorem unconstrainedLending_eq_ratio {A χ φ ζ Z ω : ℝ} (hχ : χ ≠ 0) :
    unconstrainedLending A χ φ ζ Z ω =
      profitLinearCoeff A ζ Z χ ω / profitQuadCoeff χ φ := by
  unfold unconstrainedLending profitLinearCoeff profitQuadCoeff
  field_simp [hχ]
  ring

/-- Equilibrium lending respects the balance-sheet capacity constraint `L* ≤ D + λ BL`. -/
theorem equilibriumLending_le_capacityBound (A χ φ ζ Z ω D lam BL : ℝ) :
    equilibriumLending A χ φ ζ Z ω D lam BL ≤ capacityBound D lam BL :=
  min_le_right _ _

/-- Equilibrium lending never exceeds unconstrained lending `L* ≤ L^U`. -/
theorem equilibriumLending_le_unconstrainedLending (A χ φ ζ Z ω D lam BL : ℝ) :
    equilibriumLending A χ φ ζ Z ω D lam BL ≤ unconstrainedLending A χ φ ζ Z ω :=
  min_le_left _ _

/-- The shadow multiplier `μ*` is always nonnegative (`eq:supply`). -/
theorem shadowMultiplier_nonneg (A χ φ ζ Z ω D lam BL : ℝ) :
    0 ≤ shadowMultiplier A χ φ ζ Z ω D lam BL :=
  le_max_left _ _

/-- In the slack regime `L^U ≤ D + λ BL`, equilibrium lending is `L^U` and `μ* = 0`. -/
theorem equilibriumLending_eq_of_slack {A χ φ ζ Z ω D lam BL : ℝ}
    (hχ : 0 < χ) (hφ : 0 < φ)
    (hsl : unconstrainedLending A χ φ ζ Z ω ≤ capacityBound D lam BL) :
    equilibriumLending A χ φ ζ Z ω D lam BL = unconstrainedLending A χ φ ζ Z ω ∧
      shadowMultiplier A χ φ ζ Z ω D lam BL = 0 := by
  refine ⟨min_eq_left hsl, ?_⟩
  unfold shadowMultiplier
  have hb : 0 < (1 + χ * φ) / χ := by positivity
  have hnonpos : (1 + χ * φ) / χ *
      (unconstrainedLending A χ φ ζ Z ω - capacityBound D lam BL) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr hsl)
  exact max_eq_left hnonpos

/-- In the binding regime `D + λ BL ≤ L^U`, equilibrium lending is `D + λ BL` and
`μ* = ((1 + χ φ) / χ) (L^U - D - λ BL)`. -/
theorem equilibriumLending_eq_of_binding {A χ φ ζ Z ω D lam BL : ℝ}
    (hχ : 0 < χ) (hφ : 0 < φ)
    (hbd : capacityBound D lam BL ≤ unconstrainedLending A χ φ ζ Z ω) :
    equilibriumLending A χ φ ζ Z ω D lam BL = capacityBound D lam BL ∧
      shadowMultiplier A χ φ ζ Z ω D lam BL =
        (1 + χ * φ) / χ * (unconstrainedLending A χ φ ζ Z ω - capacityBound D lam BL) := by
  refine ⟨min_eq_right hbd, ?_⟩
  unfold shadowMultiplier
  have hb : 0 < (1 + χ * φ) / χ := by positivity
  have hnonneg : 0 ≤ (1 + χ * φ) / χ *
      (unconstrainedLending A χ φ ζ Z ω - capacityBound D lam BL) :=
    mul_nonneg hb.le (sub_nonneg.mpr hbd)
  exact max_eq_right hnonneg

/-- Complementary slackness `μ* (L* - D - λ BL) = 0` (`eq:constraint`). -/
theorem shadowMultiplier_compl_slackness {A χ φ ζ Z ω D lam BL : ℝ}
    (hχ : 0 < χ) (hφ : 0 < φ) :
    shadowMultiplier A χ φ ζ Z ω D lam BL *
      (equilibriumLending A χ φ ζ Z ω D lam BL - capacityBound D lam BL) = 0 := by
  rcases le_total (unconstrainedLending A χ φ ζ Z ω) (capacityBound D lam BL) with hsl | hbd
  · rcases equilibriumLending_eq_of_slack hχ hφ hsl with ⟨_, hμ⟩
    rw [hμ, zero_mul]
  · rcases equilibriumLending_eq_of_binding hχ hφ hbd with ⟨hL, _⟩
    rw [hL, sub_self, mul_zero]

/-- Market-clearing first-order condition `a - b L* - μ* = 0` (Appendix A.3). -/
theorem static_foc_eq_zero {A χ φ ζ Z ω D lam BL : ℝ}
    (hχ : 0 < χ) (hφ : 0 < φ) :
    profitLinearCoeff A ζ Z χ ω -
      profitQuadCoeff χ φ * equilibriumLending A χ φ ζ Z ω D lam BL -
      shadowMultiplier A χ φ ζ Z ω D lam BL = 0 := by
  have hχne : χ ≠ 0 := hχ.ne'
  have h1χφ : 1 + χ * φ ≠ 0 := by positivity
  rcases le_total (unconstrainedLending A χ φ ζ Z ω) (capacityBound D lam BL) with hsl | hbd
  · rcases equilibriumLending_eq_of_slack hχ hφ hsl with ⟨hL, hμ⟩
    rw [hL, hμ]
    unfold profitLinearCoeff profitQuadCoeff unconstrainedLending
    field_simp [hχne, h1χφ]
    ring
  · rcases equilibriumLending_eq_of_binding hχ hφ hbd with ⟨hL, hμ⟩
    rw [hL, hμ]
    unfold profitLinearCoeff profitQuadCoeff unconstrainedLending
    field_simp [hχne, h1χφ]
    ring

/-- Equilibrium loan demand equals equilibrium loan supply (`eq:demand`–`eq:mu`). -/
theorem equilibriumLending_market_clearing {A χ φ ζ Z ω D lam BL : ℝ}
    (hχ : 0 < χ) (hφ : 0 < φ) :
    loanDemand A χ ζ Z (equilibriumLoanRate A χ φ ζ Z ω D lam BL) =
      equilibriumLending A χ φ ζ Z ω D lam BL := by
  have hχne : χ ≠ 0 := hχ.ne'
  have hfoc := static_foc_eq_zero (A := A) (χ := χ) (φ := φ) (ζ := ζ) (Z := Z)
    (ω := ω) (D := D) (lam := lam) (BL := BL) hχ hφ
  unfold loanDemand equilibriumLoanRate
  unfold profitLinearCoeff profitQuadCoeff at hfoc
  have hmul : χ * ((A + ζ * Z) / χ - ω -
      (1 + χ * φ) / χ * equilibriumLending A χ φ ζ Z ω D lam BL -
      shadowMultiplier A χ φ ζ Z ω D lam BL) = 0 := by
    rw [hfoc, mul_zero]
  field_simp [hχne] at hmul
  linarith

/-! ### 3. NonlinearProgram KKT Optimality and Unique Global Concavity -/

/-- Canonical `Optimization.NonlinearProgram` formulation of the intermediary's static
constrained profit-maximization problem `max_{0 ≤ L ≤ D + λ BL} Π(L)` (`eq:bellman_app`,
Appendix A.3), written as minimization of `-Π(L)` subject to `0 ≤ L` and `0 ≤ D + λ BL - L`. -/
noncomputable def staticCreditProgram (A χ φ ζ Z ω D lam BL : ℝ) :
    Optimization.NonlinearProgram ℝ Empty (Fin 2) where
  obj L := -periodProfit (profitLinearCoeff A ζ Z χ ω) (profitQuadCoeff χ φ) L
  eqCon := Empty.elim
  ineqCon j L := match j with
    | 0 => L
    | 1 => capacityBound D lam BL - L

/-- The equilibrium lending choice `L*` and shadow multiplier `μ*` satisfy the KKT optimality
conditions `Optimization.NonlinearProgram.IsKKTPoint` of `staticCreditProgram` whenever
unconstrained demand and balance-sheet capacity are nonnegative (Appendix A.3). -/
theorem isKKTPoint_staticCreditProgram {A χ φ ζ Z ω D lam BL : ℝ}
    (hχ : 0 < χ) (hφ : 0 < φ)
    (hLU : 0 ≤ unconstrainedLending A χ φ ζ Z ω)
    (hCap : 0 ≤ capacityBound D lam BL) :
    (staticCreditProgram A χ φ ζ Z ω D lam BL).IsKKTPoint
      (equilibriumLending A χ φ ζ Z ω D lam BL) Empty.elim
      (fun j ↦ match j with
        | 0 => 0
        | 1 => shadowMultiplier A χ φ ζ Z ω D lam BL) := by
  let Lstar := equilibriumLending A χ φ ζ Z ω D lam BL
  let mustar := shadowMultiplier A χ φ ζ Z ω D lam BL
  let a := profitLinearCoeff A ζ Z χ ω
  let b := profitQuadCoeff χ φ
  have hfeas : (staticCreditProgram A χ φ ζ Z ω D lam BL).IsFeasible Lstar := by
    refine ⟨fun i ↦ Empty.elim i, fun j ↦ ?_⟩
    fin_cases j
    · exact le_min hLU hCap
    · exact sub_nonneg.mpr (min_le_right _ _)
  have hdual : ∀ j : Fin 2, 0 ≤ (match j with | 0 => (0 : ℝ) | 1 => mustar) := by
    intro j
    fin_cases j
    · exact le_rfl
    · exact shadowMultiplier_nonneg A χ φ ζ Z ω D lam BL
  have hcompl : ∀ j : Fin 2,
      (match j with | 0 => (0 : ℝ) | 1 => mustar) *
        (staticCreditProgram A χ φ ζ Z ω D lam BL).ineqCon j Lstar = 0 := by
    intro j
    fin_cases j
    · simp [staticCreditProgram]
    · have hc := shadowMultiplier_compl_slackness (A := A) (χ := χ) (φ := φ)
        (ζ := ζ) (Z := Z) (ω := ω) (D := D) (lam := lam) (BL := BL) hχ hφ
      dsimp [staticCreditProgram, Lstar, mustar]
      linear_combination -hc
  have hobj_deriv : HasDerivAt (staticCreditProgram A χ φ ζ Z ω D lam BL).obj
      (-(a - b * Lstar)) Lstar := by
    have h1 : HasDerivAt (fun L ↦ a * L) (a * 1) Lstar :=
      HasDerivAt.const_mul a (hasDerivAt_id Lstar)
    have h2 : HasDerivAt (fun L ↦ (b / 2) * L ^ 2) ((b / 2) * (2 * Lstar ^ 1)) Lstar :=
      HasDerivAt.const_mul (b / 2) (hasDerivAt_pow 2 Lstar)
    have hd : HasDerivAt (fun L ↦ -(a * L - (b / 2) * L ^ 2))
        (-(a * 1 - (b / 2) * (2 * Lstar ^ 1))) Lstar :=
      (h1.fun_sub h2).fun_neg
    have hfn : (staticCreditProgram A χ φ ζ Z ω D lam BL).obj =
        fun L ↦ -(a * L - (b / 2) * L ^ 2) := rfl
    rw [hfn]
    convert hd using 1
    ring
  have hineq0_deriv : HasDerivAt ((staticCreditProgram A χ φ ζ Z ω D lam BL).ineqCon 0) 1 Lstar :=
    hasDerivAt_id Lstar
  have hineq1_deriv : HasDerivAt ((staticCreditProgram A χ φ ζ Z ω D lam BL).ineqCon 1)
      (-1) Lstar := by
    have hd : HasDerivAt (fun L ↦ capacityBound D lam BL - L) (0 - 1) Lstar :=
      (hasDerivAt_const Lstar (capacityBound D lam BL)).fun_sub (hasDerivAt_id Lstar)
    have hfn : (staticCreditProgram A χ φ ζ Z ω D lam BL).ineqCon 1 =
        fun L ↦ capacityBound D lam BL - L := rfl
    rw [hfn]
    convert hd using 1
    ring
  have hstat : fderiv ℝ (staticCreditProgram A χ φ ζ Z ω D lam BL).obj Lstar -
      (∑ i : Empty, (Empty.elim i : ℝ) •
        fderiv ℝ ((staticCreditProgram A χ φ ζ Z ω D lam BL).eqCon i) Lstar) -
      (∑ j : Fin 2, (match j with | 0 => (0 : ℝ) | 1 => mustar) •
        fderiv ℝ ((staticCreditProgram A χ φ ζ Z ω D lam BL).ineqCon j) Lstar) = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [Fin.sum_univ_two, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
      FunLike.coe_sub, zero_apply, Pi.sub_apply, hobj_deriv.hasFDerivAt.fderiv,
      hineq0_deriv.hasFDerivAt.fderiv, hineq1_deriv.hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    have hfoc := static_foc_eq_zero (A := A) (χ := χ) (φ := φ) (ζ := ζ) (Z := Z)
      (ω := ω) (D := D) (lam := lam) (BL := BL) hχ hφ
    change a - b * Lstar - mustar = 0 at hfoc
    calc
      v * -(a - b * Lstar) - (0 * (v * 1) + mustar * (v * -1))
        = v * -(a - b * Lstar - mustar) := by ring
      _ = 0 := by rw [hfoc, neg_zero, mul_zero]
  exact ⟨hfeas, hdual, hcompl, hstat⟩

/-- Exact quadratic profit gap: for every feasible `L ≤ D + λ BL`, `Π(L*) - Π(L)` equals
`μ* (D + λ BL - L) + (b / 2) (L* - L)^2`, establishing unique global optimality of `L*`. -/
theorem periodProfit_gap_eq {A χ φ ζ Z ω D lam BL L : ℝ}
    (hχ : 0 < χ) (hφ : 0 < φ) :
    periodProfit (profitLinearCoeff A ζ Z χ ω) (profitQuadCoeff χ φ)
        (equilibriumLending A χ φ ζ Z ω D lam BL) -
      periodProfit (profitLinearCoeff A ζ Z χ ω) (profitQuadCoeff χ φ) L =
      shadowMultiplier A χ φ ζ Z ω D lam BL * (capacityBound D lam BL - L) +
        (profitQuadCoeff χ φ / 2) * (equilibriumLending A χ φ ζ Z ω D lam BL - L) ^ 2 := by
  let Lstar := equilibriumLending A χ φ ζ Z ω D lam BL
  let mustar := shadowMultiplier A χ φ ζ Z ω D lam BL
  let a := profitLinearCoeff A ζ Z χ ω
  let b := profitQuadCoeff χ φ
  have hfoc : a = b * Lstar + mustar := by
    have h := static_foc_eq_zero (A := A) (χ := χ) (φ := φ) (ζ := ζ) (Z := Z)
      (ω := ω) (D := D) (lam := lam) (BL := BL) hχ hφ
    change a - b * Lstar - mustar = 0 at h
    linarith
  have hcompl : mustar * (Lstar - capacityBound D lam BL) = 0 :=
    shadowMultiplier_compl_slackness hχ hφ
  unfold periodProfit
  change a * Lstar - (b / 2) * Lstar ^ 2 - (a * L - (b / 2) * L ^ 2) =
    mustar * (capacityBound D lam BL - L) + (b / 2) * (Lstar - L) ^ 2
  rw [hfoc]
  linear_combination hcompl

/-- Unique global optimality of `L*`: for every `L ≤ D + λ BL`,
`Π(L*) - Π(L) ≥ (b / 2) (L* - L)^2 ≥ 0`, with equality iff `L = L*`. -/
theorem equilibriumLending_unique_global_max {A χ φ ζ Z ω D lam BL L : ℝ}
    (hχ : 0 < χ) (hφ : 0 < φ) (hL : L ≤ capacityBound D lam BL) :
    (profitQuadCoeff χ φ / 2) * (equilibriumLending A χ φ ζ Z ω D lam BL - L) ^ 2 ≤
      periodProfit (profitLinearCoeff A ζ Z χ ω) (profitQuadCoeff χ φ)
        (equilibriumLending A χ φ ζ Z ω D lam BL) -
      periodProfit (profitLinearCoeff A ζ Z χ ω) (profitQuadCoeff χ φ) L := by
  rw [periodProfit_gap_eq hχ hφ]
  have hμ : 0 ≤ shadowMultiplier A χ φ ζ Z ω D lam BL :=
    shadowMultiplier_nonneg A χ φ ζ Z ω D lam BL
  have hcap : 0 ≤ capacityBound D lam BL - L := sub_nonneg.mpr hL
  linarith [mul_nonneg hμ hcap]

/-! ### 4. Static Envelope Theorem and Stage-1 Capacity Recovery -/

/-- Maximized static period profit `Π*(λ) = Π(L*(λ))` as a function of lending capacity `λ`. -/
noncomputable def maximizedStaticProfit (A χ φ ζ Z ω D BL lam : ℝ) : ℝ :=
  periodProfit (profitLinearCoeff A ζ Z χ ω) (profitQuadCoeff χ φ)
    (equilibriumLending A χ φ ζ Z ω D lam BL)

theorem maximizedStaticProfit_def (A χ φ ζ Z ω D BL lam : ℝ) :
    maximizedStaticProfit A χ φ ζ Z ω D BL lam =
      periodProfit (profitLinearCoeff A ζ Z χ ω) (profitQuadCoeff χ φ)
        (equilibriumLending A χ φ ζ Z ω D lam BL) := rfl

/-- Static envelope theorem in the slack regime (`L^U < D + λ BL`): `Π*(λ)` is locally constant
with derivative `0 = μ*(λ) · BL` (Appendix A.5). -/
theorem hasDerivAt_maximizedStaticProfit_slack {A χ φ ζ Z ω D BL lam : ℝ}
    (hχ : 0 < χ) (hφ : 0 < φ)
    (hsl : unconstrainedLending A χ φ ζ Z ω < capacityBound D lam BL) :
    HasDerivAt (maximizedStaticProfit A χ φ ζ Z ω D BL)
      (shadowMultiplier A χ φ ζ Z ω D lam BL * BL) lam := by
  rcases equilibriumLending_eq_of_slack hχ hφ hsl.le with ⟨_, hμ⟩
  rw [hμ, zero_mul]
  have hev : ∀ᶠ lam' in nhds lam,
      maximizedStaticProfit A χ φ ζ Z ω D BL lam' =
        periodProfit (profitLinearCoeff A ζ Z χ ω) (profitQuadCoeff χ φ)
          (unconstrainedLending A χ φ ζ Z ω) := by
    have hcont : Continuous fun lam' ↦ capacityBound D lam' BL := by
      unfold capacityBound
      fun_prop
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hsl)] with lam' hlt
    unfold maximizedStaticProfit equilibriumLending
    rw [min_eq_left hlt.le]
  exact (hasDerivAt_const lam _).congr_of_eventuallyEq hev

/-- Static envelope theorem in the binding regime (`D + λ BL < L^U`): `Π*(λ)` is differentiable
with derivative `μ*(λ) · BL` (Appendix A.5). -/
theorem hasDerivAt_maximizedStaticProfit_binding {A χ φ ζ Z ω D BL lam : ℝ}
    (hχ : 0 < χ) (hφ : 0 < φ)
    (hbd : capacityBound D lam BL < unconstrainedLending A χ φ ζ Z ω) :
    HasDerivAt (maximizedStaticProfit A χ φ ζ Z ω D BL)
      (shadowMultiplier A χ φ ζ Z ω D lam BL * BL) lam := by
  let a := profitLinearCoeff A ζ Z χ ω
  let b := profitQuadCoeff χ φ
  have hχne : χ ≠ 0 := hχ.ne'
  have h1χφ : 1 + χ * φ ≠ 0 := by positivity
  have hev : ∀ᶠ lam' in nhds lam,
      maximizedStaticProfit A χ φ ζ Z ω D BL lam' =
        periodProfit a b (D + lam' * BL) := by
    have hcont : Continuous fun lam' ↦ capacityBound D lam' BL := by
      unfold capacityBound
      fun_prop
    filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hbd)] with lam' hgt
    dsimp [maximizedStaticProfit, equilibriumLending, capacityBound]
    rw [min_eq_right (show D + lam' * BL ≤ unconstrainedLending A χ φ ζ Z ω from hgt.le)]
  have hcap : HasDerivAt (fun lam' ↦ D + lam' * BL) (0 + 1 * BL) lam :=
    (hasDerivAt_const lam D).fun_add (HasDerivAt.mul_const (hasDerivAt_id lam) BL)
  have hprof : HasDerivAt (fun x ↦ periodProfit a b x) (a - b * (D + lam * BL)) (D + lam * BL) := by
    have h1 : HasDerivAt (fun x ↦ a * x) (a * 1) (D + lam * BL) :=
      HasDerivAt.const_mul a (hasDerivAt_id (D + lam * BL))
    have h2 : HasDerivAt (fun x ↦ (b / 2) * x ^ 2) ((b / 2) * (2 * (D + lam * BL) ^ 1))
        (D + lam * BL) :=
      HasDerivAt.const_mul (b / 2) (hasDerivAt_pow 2 (D + lam * BL))
    have hd : HasDerivAt (fun x ↦ a * x - (b / 2) * x ^ 2)
        (a * 1 - (b / 2) * (2 * (D + lam * BL) ^ 1)) (D + lam * BL) :=
      h1.fun_sub h2
    have hfn : (fun x ↦ periodProfit a b x) = fun x ↦ a * x - (b / 2) * x ^ 2 := rfl
    rw [hfn]
    convert hd using 1
    ring
  have hcomp := HasDerivAt.scomp (hg := hprof) lam hcap
  rcases equilibriumLending_eq_of_binding hχ hφ hbd.le with ⟨_, hμ⟩
  have hderiv_eq : (0 + 1 * BL) • (a - b * (D + lam * BL)) =
      shadowMultiplier A χ φ ζ Z ω D lam BL * BL := by
    rw [hμ, smul_eq_mul]
    dsimp [a, b, profitLinearCoeff, profitQuadCoeff, unconstrainedLending, capacityBound]
    field_simp [hχne, h1χφ]
    ring
  exact (hcomp.congr_deriv hderiv_eq).congr_of_eventuallyEq hev

/-- Stage-1 structural identification (`eq:lam_rec`): whenever an intermediary operates at a
strictly positive shadow value (`μ* > 0`) with nonzero credit lines (`BL ≠ 0`), its latent
lending-capacity parameter is uniquely recovered as `λ = (L* - D) / BL`. -/
theorem capacity_recovery_of_shadowMultiplier_pos {A χ φ ζ Z ω D lam BL : ℝ}
    (hχ : 0 < χ) (hφ : 0 < φ)
    (hμ : 0 < shadowMultiplier A χ φ ζ Z ω D lam BL) (hBL : BL ≠ 0) :
    (equilibriumLending A χ φ ζ Z ω D lam BL - D) / BL = lam := by
  have hcompl := shadowMultiplier_compl_slackness (A := A) (χ := χ) (φ := φ)
    (ζ := ζ) (Z := Z) (ω := ω) (D := D) (lam := lam) (BL := BL) hχ hφ
  have hdiff : equilibriumLending A χ φ ζ Z ω D lam BL - capacityBound D lam BL = 0 :=
    (mul_eq_zero.mp hcompl).resolve_left hμ.ne'
  unfold capacityBound at hdiff
  have hL : equilibriumLending A χ φ ζ Z ω D lam BL = D + lam * BL := sub_eq_zero.mp hdiff
  rw [hL]
  field_simp [hBL]
  ring

/-- Equilibrium lending `L*` is monotone nondecreasing in lending capacity `λ` when `BL ≥ 0`. -/
theorem equilibriumLending_monotone_lam {A χ φ ζ Z ω D lam₁ lam₂ BL : ℝ}
    (hBL : 0 ≤ BL) (hlam : lam₁ ≤ lam₂) :
    equilibriumLending A χ φ ζ Z ω D lam₁ BL ≤
      equilibriumLending A χ φ ζ Z ω D lam₂ BL := by
  unfold equilibriumLending capacityBound
  exact min_le_min_left _ (by nlinarith)

/-- In the binding regime (`D + λ₂ BL ≤ L^U`), equilibrium lending `L*` is strictly increasing in
lending capacity `λ` whenever `BL > 0`. -/
theorem equilibriumLending_strictMono_lam_of_binding {A χ φ ζ Z ω D lam₁ lam₂ BL : ℝ}
    (hBL : 0 < BL) (hlam : lam₁ < lam₂)
    (hbd : capacityBound D lam₂ BL ≤ unconstrainedLending A χ φ ζ Z ω) :
    equilibriumLending A χ φ ζ Z ω D lam₁ BL <
      equilibriumLending A χ φ ζ Z ω D lam₂ BL := by
  have h1 : capacityBound D lam₁ BL < capacityBound D lam₂ BL := by
    unfold capacityBound
    nlinarith
  unfold equilibriumLending
  rw [min_eq_right (h1.le.trans hbd), min_eq_right hbd]
  exact h1

/-- Derivative of log capacity ceiling `log(D + λ BL)` with respect to `λ` (Appendix A.9). -/
theorem hasDerivAt_log_capacityBound_lam {D lam BL : ℝ} (hpos : 0 < capacityBound D lam BL) :
    HasDerivAt (fun x ↦ Real.log (capacityBound D x BL))
      (BL / capacityBound D lam BL) lam := by
  have hcap : HasDerivAt (fun x ↦ capacityBound D x BL) (0 + 1 * BL) lam :=
    (hasDerivAt_const lam D).fun_add (HasDerivAt.mul_const (hasDerivAt_id lam) BL)
  have hlog := (Real.hasDerivAt_log hpos.ne').scomp lam hcap
  exact hlog.congr_deriv (by simp [smul_eq_mul, div_eq_mul_inv, mul_comm])

/-- Derivative of log unconstrained lending `log L^U(ω)` with respect to marginal funding cost `ω`
(Appendix A.8). -/
theorem hasDerivAt_log_unconstrainedLending_ω {A χ φ ζ Z ω : ℝ}
    (h1χφ : 1 + χ * φ ≠ 0) (hpos : 0 < unconstrainedLending A χ φ ζ Z ω) :
    HasDerivAt (fun w ↦ Real.log (unconstrainedLending A χ φ ζ Z w))
      (-χ / (A - χ * ω + ζ * Z)) ω := by
  have hnum : HasDerivAt (fun w ↦ A - χ * w + ζ * Z) (0 - χ * 1 + 0) ω :=
    ((hasDerivAt_const ω A).fun_sub (HasDerivAt.const_mul χ (hasDerivAt_id ω))).fun_add
      (hasDerivAt_const ω (ζ * Z))
  have hLU : HasDerivAt (fun w ↦ unconstrainedLending A χ φ ζ Z w)
      ((0 - χ * 1 + 0) / (1 + χ * φ)) ω :=
    hnum.div_const (1 + χ * φ)
  have hlog := (Real.hasDerivAt_log hpos.ne').scomp ω hLU
  refine hlog.congr_deriv ?_
  unfold unconstrainedLending
  rw [smul_eq_mul]
  field_simp [h1χφ, hpos.ne']
  ring

end Papers.arxiv_2606_11566
