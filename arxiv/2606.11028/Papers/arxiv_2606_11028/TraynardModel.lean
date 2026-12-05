module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "Logistic Gene Regulatory
   Networks: A Modelling Framework Beyond Hill Functions", arXiv:2606.11028,
   https://arxiv.org/abs/2606.11028. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11028.LogisticDefs
public import Papers.arxiv_2606_11028.DeMorganAndWellPosedness
public import Papers.arxiv_2606_11028.BooleanRecovery

/-!
# Application: The Traynard Mammalian Cell-Cycle Network

This module formalizes Section 5 ("Application: The Traynard Mammalian Cell-Cycle Network") of
Ismail Belgacem, *Logistic Gene Regulatory Networks: A Modelling Framework Beyond Hill Functions*
(`arXiv:2606.11028`). All proofs use standard Lean axioms only.

## Main Contents

* **11-gene indexing and Boolean rules (`traynardRules`)**: Verbatim transcription of the eleven
  propositional regulatory rules for `Cdc20`, `Cdh1`, `CycA`, `CycB`, `CycE`, `E2F`, `p27`, `Rb`,
  `Skp2`, `UbcH10`, and `CycD`.
* **Exact De Morgan ODE translation**: Closed-form algebraic identities equating
  `deMorganPhiVec θ lam (traynardRules i) x` to the eleven product-of-logistics regulatory
  functions, together with the steepness-matched specialization `lam j = 4 / θ j` (`n = 4`).
* **Table 2 kinetic parameters and well-posedness**: Positivity, threshold separation
  `0 < θ_i < κ_i / γ_i`, initial-condition ceiling analysis (identifying `CycA` and `UbcH10`
  as the two components launched above `κ_i / γ_i`), global existence and uniqueness, forward
  invariance of `∏ [0, κ_i / γ_i]`, monotonic decay above the ceiling, explicit exponential
  upper bound toward `κ_i / γ_i`, finite-time entry into the box, and strictly positive basal
  production `1 / (1 + e^4) > 0` versus zero Hill basal production.
* **Complete Boolean fixed-point analysis and recovery**: Proof that the proliferative regime
  (`b idxCycD = true`) has no Boolean fixed point, complete classification of all Boolean fixed
  points of `traynardRules` in the quiescent regime (`b idxCycD = false`), and application of
  `theorem_boolean_recovery` yielding locally exponentially stable continuous equilibria near
  each quiescent Boolean vertex for sufficiently large steepness `λ ≥ λ₀`.
-/

public section

namespace Papers.arxiv_2606_11028

open Real Filter Set PropositionalLogic
open scoped Topology

/-! ### Section 1: 11-Gene Indexing (`Fin 11`) -/

/-- Index of gene `Cdc20` in the 11-gene Traynard cell-cycle network. -/
abbrev idxCdc20 : Fin 11 := 0

/-- Index of gene `Cdh1` in the 11-gene Traynard cell-cycle network. -/
abbrev idxCdh1 : Fin 11 := 1

/-- Index of gene `CycA` in the 11-gene Traynard cell-cycle network. -/
abbrev idxCycA : Fin 11 := 2

/-- Index of gene `CycB` in the 11-gene Traynard cell-cycle network. -/
abbrev idxCycB : Fin 11 := 3

/-- Index of gene `CycE` in the 11-gene Traynard cell-cycle network. -/
abbrev idxCycE : Fin 11 := 4

/-- Index of gene `E2F` in the 11-gene Traynard cell-cycle network. -/
abbrev idxE2F : Fin 11 := 5

/-- Index of gene `p27` in the 11-gene Traynard cell-cycle network. -/
abbrev idxP27 : Fin 11 := 6

/-- Index of gene `Rb` in the 11-gene Traynard cell-cycle network. -/
abbrev idxRb : Fin 11 := 7

/-- Index of gene `Skp2` in the 11-gene Traynard cell-cycle network. -/
abbrev idxSkp2 : Fin 11 := 8

/-- Index of gene `UbcH10` in the 11-gene Traynard cell-cycle network. -/
abbrev idxUbcH10 : Fin 11 := 9

/-- Index of gene `CycD` in the 11-gene Traynard cell-cycle network. -/
abbrev idxCycD : Fin 11 := 10

/-! ### Section 2: Boolean Regulatory Rules of the Traynard Network -/

/-- The eleven propositional Boolean regulatory rules of the Traynard mammalian cell-cycle
network. -/
def traynardRules : Fin 11 → PropositionalLogic.PropFormula (Fin 11) :=
  ![.var idxCycB,
    .or (.and (.neg (.var idxCycA)) (.neg (.var idxCycB))) (.var idxP27),
    .or (.or (.or
        (.and (.and (.neg (.var idxCdc20)) (.neg (.var idxCdh1))) (.var idxCycA))
        (.and (.and (.and (.neg (.var idxCdc20)) (.neg (.var idxCdh1))) (.var idxE2F))
          (.neg (.var idxRb))))
      (.and (.var idxCycA) (.neg (.var idxUbcH10))))
      (.and (.and (.var idxE2F) (.neg (.var idxRb))) (.neg (.var idxUbcH10))),
    .or (.and (.neg (.var idxCdc20)) (.neg (.var idxCdh1)))
      (.and (.neg (.var idxCdh1)) (.neg (.var idxUbcH10))),
    .and (.var idxE2F) (.neg (.var idxRb)),
    .or (.or (.or
        (.and (.and (.neg (.var idxCdc20)) (.neg (.var idxCycA))) (.neg (.var idxRb)))
        (.and (.and (.neg (.var idxCdc20)) (.var idxP27)) (.neg (.var idxRb))))
      (.and (.and (.neg (.var idxCycA)) (.neg (.var idxCycB))) (.neg (.var idxRb))))
      (.and (.and (.neg (.var idxCycB)) (.var idxP27)) (.neg (.var idxRb))),
    .or (.or (.or
        (.and (.and (.and (.neg (.var idxCycA)) (.neg (.var idxCycB)))
          (.neg (.var idxCycD))) (.neg (.var idxCycE)))
        (.and (.and (.and (.neg (.var idxCycA)) (.neg (.var idxCycB)))
          (.neg (.var idxCycD))) (.var idxP27)))
      (.and (.and (.and (.neg (.var idxCycB)) (.neg (.var idxCycD)))
        (.neg (.var idxCycE))) (.var idxP27)))
      (.and (.neg (.var idxCycD)) (.neg (.var idxSkp2))),
    .or (.or (.or
        (.and (.and (.and (.neg (.var idxCycA)) (.neg (.var idxCycB)))
          (.neg (.var idxCycD))) (.neg (.var idxCycE)))
        (.and (.and (.neg (.var idxCycA)) (.neg (.var idxCycD))) (.var idxP27)))
      (.and (.and (.neg (.var idxCycB)) (.neg (.var idxCycD))) (.var idxP27)))
      (.and (.and (.neg (.var idxCycD)) (.neg (.var idxCycE))) (.var idxP27)),
    .or (.neg (.var idxCdh1)) (.neg (.var idxRb)),
    .or (.or (.or
        (.and (.var idxCdc20) (.var idxUbcH10))
        (.neg (.var idxCdh1)))
      (.and (.var idxCycA) (.var idxUbcH10)))
      (.and (.var idxCycB) (.var idxUbcH10)),
    .var idxCycD]

theorem traynardRules_def :
    traynardRules =
      ![.var idxCycB,
        .or (.and (.neg (.var idxCycA)) (.neg (.var idxCycB))) (.var idxP27),
        .or (.or (.or
            (.and (.and (.neg (.var idxCdc20)) (.neg (.var idxCdh1))) (.var idxCycA))
            (.and (.and (.and (.neg (.var idxCdc20)) (.neg (.var idxCdh1))) (.var idxE2F))
              (.neg (.var idxRb))))
          (.and (.var idxCycA) (.neg (.var idxUbcH10))))
          (.and (.and (.var idxE2F) (.neg (.var idxRb))) (.neg (.var idxUbcH10))),
        .or (.and (.neg (.var idxCdc20)) (.neg (.var idxCdh1)))
          (.and (.neg (.var idxCdh1)) (.neg (.var idxUbcH10))),
        .and (.var idxE2F) (.neg (.var idxRb)),
        .or (.or (.or
            (.and (.and (.neg (.var idxCdc20)) (.neg (.var idxCycA))) (.neg (.var idxRb)))
            (.and (.and (.neg (.var idxCdc20)) (.var idxP27)) (.neg (.var idxRb))))
          (.and (.and (.neg (.var idxCycA)) (.neg (.var idxCycB))) (.neg (.var idxRb))))
          (.and (.and (.neg (.var idxCycB)) (.var idxP27)) (.neg (.var idxRb))),
        .or (.or (.or
            (.and (.and (.and (.neg (.var idxCycA)) (.neg (.var idxCycB)))
              (.neg (.var idxCycD))) (.neg (.var idxCycE)))
            (.and (.and (.and (.neg (.var idxCycA)) (.neg (.var idxCycB)))
              (.neg (.var idxCycD))) (.var idxP27)))
          (.and (.and (.and (.neg (.var idxCycB)) (.neg (.var idxCycD)))
            (.neg (.var idxCycE))) (.var idxP27)))
          (.and (.neg (.var idxCycD)) (.neg (.var idxSkp2))),
        .or (.or (.or
            (.and (.and (.and (.neg (.var idxCycA)) (.neg (.var idxCycB)))
              (.neg (.var idxCycD))) (.neg (.var idxCycE)))
            (.and (.and (.neg (.var idxCycA)) (.neg (.var idxCycD))) (.var idxP27)))
          (.and (.and (.neg (.var idxCycB)) (.neg (.var idxCycD))) (.var idxP27)))
          (.and (.and (.neg (.var idxCycD)) (.neg (.var idxCycE))) (.var idxP27)),
        .or (.neg (.var idxCdh1)) (.neg (.var idxRb)),
        .or (.or (.or
            (.and (.var idxCdc20) (.var idxUbcH10))
            (.neg (.var idxCdh1)))
          (.and (.var idxCycA) (.var idxUbcH10)))
          (.and (.var idxCycB) (.var idxUbcH10)),
        .var idxCycD] := by rfl

@[simp] theorem traynardRules_cdc20 : traynardRules idxCdc20 = .var idxCycB := by rfl

@[simp] theorem traynardRules_cdh1 :
    traynardRules idxCdh1 =
      .or (.and (.neg (.var idxCycA)) (.neg (.var idxCycB))) (.var idxP27) := by rfl

@[simp] theorem traynardRules_cycA :
    traynardRules idxCycA =
      .or (.or (.or
          (.and (.and (.neg (.var idxCdc20)) (.neg (.var idxCdh1))) (.var idxCycA))
          (.and (.and (.and (.neg (.var idxCdc20)) (.neg (.var idxCdh1))) (.var idxE2F))
            (.neg (.var idxRb))))
        (.and (.var idxCycA) (.neg (.var idxUbcH10))))
        (.and (.and (.var idxE2F) (.neg (.var idxRb))) (.neg (.var idxUbcH10))) := by rfl

@[simp] theorem traynardRules_cycB :
    traynardRules idxCycB =
      .or (.and (.neg (.var idxCdc20)) (.neg (.var idxCdh1)))
        (.and (.neg (.var idxCdh1)) (.neg (.var idxUbcH10))) := by rfl

@[simp] theorem traynardRules_cycE :
    traynardRules idxCycE = .and (.var idxE2F) (.neg (.var idxRb)) := by rfl

@[simp] theorem traynardRules_e2f :
    traynardRules idxE2F =
      .or (.or (.or
          (.and (.and (.neg (.var idxCdc20)) (.neg (.var idxCycA))) (.neg (.var idxRb)))
          (.and (.and (.neg (.var idxCdc20)) (.var idxP27)) (.neg (.var idxRb))))
        (.and (.and (.neg (.var idxCycA)) (.neg (.var idxCycB))) (.neg (.var idxRb))))
        (.and (.and (.neg (.var idxCycB)) (.var idxP27)) (.neg (.var idxRb))) := by rfl

@[simp] theorem traynardRules_p27 :
    traynardRules idxP27 =
      .or (.or (.or
          (.and (.and (.and (.neg (.var idxCycA)) (.neg (.var idxCycB)))
            (.neg (.var idxCycD))) (.neg (.var idxCycE)))
          (.and (.and (.and (.neg (.var idxCycA)) (.neg (.var idxCycB)))
            (.neg (.var idxCycD))) (.var idxP27)))
        (.and (.and (.and (.neg (.var idxCycB)) (.neg (.var idxCycD)))
          (.neg (.var idxCycE))) (.var idxP27)))
        (.and (.neg (.var idxCycD)) (.neg (.var idxSkp2))) := by rfl

@[simp] theorem traynardRules_rb :
    traynardRules idxRb =
      .or (.or (.or
          (.and (.and (.and (.neg (.var idxCycA)) (.neg (.var idxCycB)))
            (.neg (.var idxCycD))) (.neg (.var idxCycE)))
          (.and (.and (.neg (.var idxCycA)) (.neg (.var idxCycD))) (.var idxP27)))
        (.and (.and (.neg (.var idxCycB)) (.neg (.var idxCycD))) (.var idxP27)))
        (.and (.and (.neg (.var idxCycD)) (.neg (.var idxCycE))) (.var idxP27)) := by rfl

@[simp] theorem traynardRules_skp2 :
    traynardRules idxSkp2 = .or (.neg (.var idxCdh1)) (.neg (.var idxRb)) := by rfl

@[simp] theorem traynardRules_ubcH10 :
    traynardRules idxUbcH10 =
      .or (.or (.or
          (.and (.var idxCdc20) (.var idxUbcH10))
          (.neg (.var idxCdh1)))
        (.and (.var idxCycA) (.var idxUbcH10)))
        (.and (.var idxCycB) (.var idxUbcH10)) := by rfl

@[simp] theorem traynardRules_cycD : traynardRules idxCycD = .var idxCycD := by rfl

/-! ### Section 3: Exact De Morgan Translation to the Continuous Logistic ODE System -/

/-- Exact De Morgan regulatory function for `Cdc20`. -/
theorem traynardPhi_cdc20 (θ lam x : Fin 11 → ℝ) :
    deMorganPhiVec θ lam (traynardRules idxCdc20) x =
      logisticPos (x idxCycB) (θ idxCycB) (lam idxCycB) := by
  simp

/-- Exact De Morgan regulatory function for `Cdh1`. -/
theorem traynardPhi_cdh1 (θ lam x : Fin 11 → ℝ) :
    deMorganPhiVec θ lam (traynardRules idxCdh1) x =
      1 - (1 - logisticNeg (x idxCycA) (θ idxCycA) (lam idxCycA) *
            logisticNeg (x idxCycB) (θ idxCycB) (lam idxCycB)) *
          logisticNeg (x idxP27) (θ idxP27) (lam idxP27) := by
  simp only [traynardRules_cdh1, deMorganPhiVec_or, deMorganPhiVec_and, deMorganPhiVec_neg,
    deMorganPhiVec_var, logisticNeg_eq_one_sub_logisticPos]

/-- Exact De Morgan regulatory function for `CycA`. -/
theorem traynardPhi_cycA (θ lam x : Fin 11 → ℝ) :
    deMorganPhiVec θ lam (traynardRules idxCycA) x =
      1 - (1 - logisticNeg (x idxCdc20) (θ idxCdc20) (lam idxCdc20) *
            logisticNeg (x idxCdh1) (θ idxCdh1) (lam idxCdh1) *
            logisticPos (x idxCycA) (θ idxCycA) (lam idxCycA)) *
          (1 - logisticNeg (x idxCdc20) (θ idxCdc20) (lam idxCdc20) *
            logisticNeg (x idxCdh1) (θ idxCdh1) (lam idxCdh1) *
            logisticPos (x idxE2F) (θ idxE2F) (lam idxE2F) *
            logisticNeg (x idxRb) (θ idxRb) (lam idxRb)) *
          (1 - logisticPos (x idxCycA) (θ idxCycA) (lam idxCycA) *
            logisticNeg (x idxUbcH10) (θ idxUbcH10) (lam idxUbcH10)) *
          (1 - logisticPos (x idxE2F) (θ idxE2F) (lam idxE2F) *
            logisticNeg (x idxRb) (θ idxRb) (lam idxRb) *
            logisticNeg (x idxUbcH10) (θ idxUbcH10) (lam idxUbcH10)) := by
  simp only [traynardRules_cycA, deMorganPhiVec_or, deMorganPhiVec_and, deMorganPhiVec_neg,
    deMorganPhiVec_var, logisticNeg_eq_one_sub_logisticPos]
  ring

/-- Exact De Morgan regulatory function for `CycB`. -/
theorem traynardPhi_cycB (θ lam x : Fin 11 → ℝ) :
    deMorganPhiVec θ lam (traynardRules idxCycB) x =
      1 - (1 - logisticNeg (x idxCdc20) (θ idxCdc20) (lam idxCdc20) *
            logisticNeg (x idxCdh1) (θ idxCdh1) (lam idxCdh1)) *
          (1 - logisticNeg (x idxCdh1) (θ idxCdh1) (lam idxCdh1) *
            logisticNeg (x idxUbcH10) (θ idxUbcH10) (lam idxUbcH10)) := by
  simp only [traynardRules_cycB, deMorganPhiVec_or, deMorganPhiVec_and, deMorganPhiVec_neg,
    deMorganPhiVec_var, logisticNeg_eq_one_sub_logisticPos]

/-- Exact De Morgan regulatory function for `CycE`. -/
theorem traynardPhi_cycE (θ lam x : Fin 11 → ℝ) :
    deMorganPhiVec θ lam (traynardRules idxCycE) x =
      logisticNeg (x idxRb) (θ idxRb) (lam idxRb) *
        logisticPos (x idxE2F) (θ idxE2F) (lam idxE2F) := by
  simp only [traynardRules_cycE, deMorganPhiVec_and, deMorganPhiVec_neg, deMorganPhiVec_var,
    logisticNeg_eq_one_sub_logisticPos]
  ring

/-- Exact De Morgan regulatory function for `E2F`. -/
theorem traynardPhi_e2f (θ lam x : Fin 11 → ℝ) :
    deMorganPhiVec θ lam (traynardRules idxE2F) x =
      1 - (1 - logisticNeg (x idxCdc20) (θ idxCdc20) (lam idxCdc20) *
            logisticNeg (x idxCycA) (θ idxCycA) (lam idxCycA) *
            logisticNeg (x idxRb) (θ idxRb) (lam idxRb)) *
          (1 - logisticNeg (x idxCdc20) (θ idxCdc20) (lam idxCdc20) *
            logisticPos (x idxP27) (θ idxP27) (lam idxP27) *
            logisticNeg (x idxRb) (θ idxRb) (lam idxRb)) *
          (1 - logisticNeg (x idxCycA) (θ idxCycA) (lam idxCycA) *
            logisticNeg (x idxCycB) (θ idxCycB) (lam idxCycB) *
            logisticNeg (x idxRb) (θ idxRb) (lam idxRb)) *
          (1 - logisticNeg (x idxCycB) (θ idxCycB) (lam idxCycB) *
            logisticPos (x idxP27) (θ idxP27) (lam idxP27) *
            logisticNeg (x idxRb) (θ idxRb) (lam idxRb)) := by
  simp only [traynardRules_e2f, deMorganPhiVec_or, deMorganPhiVec_and, deMorganPhiVec_neg,
    deMorganPhiVec_var, logisticNeg_eq_one_sub_logisticPos]
  ring

/-- Exact De Morgan regulatory function for `p27`. -/
theorem traynardPhi_p27 (θ lam x : Fin 11 → ℝ) :
    deMorganPhiVec θ lam (traynardRules idxP27) x =
      1 - (1 - logisticNeg (x idxCycA) (θ idxCycA) (lam idxCycA) *
            logisticNeg (x idxCycB) (θ idxCycB) (lam idxCycB) *
            logisticNeg (x idxCycD) (θ idxCycD) (lam idxCycD) *
            logisticNeg (x idxCycE) (θ idxCycE) (lam idxCycE)) *
          (1 - logisticNeg (x idxCycA) (θ idxCycA) (lam idxCycA) *
            logisticNeg (x idxCycB) (θ idxCycB) (lam idxCycB) *
            logisticNeg (x idxCycD) (θ idxCycD) (lam idxCycD) *
            logisticPos (x idxP27) (θ idxP27) (lam idxP27)) *
          (1 - logisticNeg (x idxCycB) (θ idxCycB) (lam idxCycB) *
            logisticNeg (x idxCycD) (θ idxCycD) (lam idxCycD) *
            logisticNeg (x idxCycE) (θ idxCycE) (lam idxCycE) *
            logisticPos (x idxP27) (θ idxP27) (lam idxP27)) *
          (1 - logisticNeg (x idxCycD) (θ idxCycD) (lam idxCycD) *
            logisticNeg (x idxSkp2) (θ idxSkp2) (lam idxSkp2)) := by
  simp only [traynardRules_p27, deMorganPhiVec_or, deMorganPhiVec_and, deMorganPhiVec_neg,
    deMorganPhiVec_var, logisticNeg_eq_one_sub_logisticPos]
  ring

/-- Exact De Morgan regulatory function for `Rb`. -/
theorem traynardPhi_rb (θ lam x : Fin 11 → ℝ) :
    deMorganPhiVec θ lam (traynardRules idxRb) x =
      1 - (1 - logisticNeg (x idxCycA) (θ idxCycA) (lam idxCycA) *
            logisticNeg (x idxCycB) (θ idxCycB) (lam idxCycB) *
            logisticNeg (x idxCycD) (θ idxCycD) (lam idxCycD) *
            logisticNeg (x idxCycE) (θ idxCycE) (lam idxCycE)) *
          (1 - logisticNeg (x idxCycA) (θ idxCycA) (lam idxCycA) *
            logisticNeg (x idxCycD) (θ idxCycD) (lam idxCycD) *
            logisticPos (x idxP27) (θ idxP27) (lam idxP27)) *
          (1 - logisticNeg (x idxCycB) (θ idxCycB) (lam idxCycB) *
            logisticNeg (x idxCycD) (θ idxCycD) (lam idxCycD) *
            logisticPos (x idxP27) (θ idxP27) (lam idxP27)) *
          (1 - logisticNeg (x idxCycD) (θ idxCycD) (lam idxCycD) *
            logisticNeg (x idxCycE) (θ idxCycE) (lam idxCycE) *
            logisticPos (x idxP27) (θ idxP27) (lam idxP27)) := by
  simp only [traynardRules_rb, deMorganPhiVec_or, deMorganPhiVec_and, deMorganPhiVec_neg,
    deMorganPhiVec_var, logisticNeg_eq_one_sub_logisticPos]
  ring

/-- Exact De Morgan regulatory function for `Skp2`. -/
theorem traynardPhi_skp2 (θ lam x : Fin 11 → ℝ) :
    deMorganPhiVec θ lam (traynardRules idxSkp2) x =
      1 - logisticPos (x idxCdh1) (θ idxCdh1) (lam idxCdh1) *
        logisticPos (x idxRb) (θ idxRb) (lam idxRb) := by
  simp only [traynardRules_skp2, deMorganPhiVec_or, deMorganPhiVec_neg, deMorganPhiVec_var]
  ring

/-- Exact De Morgan regulatory function for `UbcH10`. -/
theorem traynardPhi_ubcH10 (θ lam x : Fin 11 → ℝ) :
    deMorganPhiVec θ lam (traynardRules idxUbcH10) x =
      1 - logisticPos (x idxCdh1) (θ idxCdh1) (lam idxCdh1) *
          (1 - logisticPos (x idxCdc20) (θ idxCdc20) (lam idxCdc20) *
            logisticPos (x idxUbcH10) (θ idxUbcH10) (lam idxUbcH10)) *
          (1 - logisticPos (x idxCycA) (θ idxCycA) (lam idxCycA) *
            logisticPos (x idxUbcH10) (θ idxUbcH10) (lam idxUbcH10)) *
          (1 - logisticPos (x idxCycB) (θ idxCycB) (lam idxCycB) *
            logisticPos (x idxUbcH10) (θ idxUbcH10) (lam idxUbcH10)) := by
  simp only [traynardRules_ubcH10, deMorganPhiVec_or, deMorganPhiVec_and, deMorganPhiVec_neg,
    deMorganPhiVec_var]
  ring

/-- Exact De Morgan regulatory function for `CycD`. -/
theorem traynardPhi_cycD (θ lam x : Fin 11 → ℝ) :
    deMorganPhiVec θ lam (traynardRules idxCycD) x =
      logisticPos (x idxCycD) (θ idxCycD) (lam idxCycD) := by
  simp

/-- Bundled exact De Morgan translation of all eleven Traynard regulatory rules under the
steepness-matching parameterization `lam j = 4 / θ j` (`n = 4`). -/
theorem traynardPhi_steepnessMatched (θ x : Fin 11 → ℝ) :
    let lam : Fin 11 → ℝ := fun j ↦ 4 / θ j
    let fP : Fin 11 → ℝ := fun j ↦ logisticPos (x j) (θ j) (lam j)
    let fN : Fin 11 → ℝ := fun j ↦ logisticNeg (x j) (θ j) (lam j)
    deMorganPhiVec θ lam (traynardRules idxCdc20) x = fP idxCycB ∧
    deMorganPhiVec θ lam (traynardRules idxCdh1) x =
      1 - (1 - fN idxCycA * fN idxCycB) * fN idxP27 ∧
    deMorganPhiVec θ lam (traynardRules idxCycA) x =
      1 - (1 - fN idxCdc20 * fN idxCdh1 * fP idxCycA) *
          (1 - fN idxCdc20 * fN idxCdh1 * fP idxE2F * fN idxRb) *
          (1 - fP idxCycA * fN idxUbcH10) *
          (1 - fP idxE2F * fN idxRb * fN idxUbcH10) ∧
    deMorganPhiVec θ lam (traynardRules idxCycB) x =
      1 - (1 - fN idxCdc20 * fN idxCdh1) * (1 - fN idxCdh1 * fN idxUbcH10) ∧
    deMorganPhiVec θ lam (traynardRules idxCycE) x = fN idxRb * fP idxE2F ∧
    deMorganPhiVec θ lam (traynardRules idxE2F) x =
      1 - (1 - fN idxCdc20 * fN idxCycA * fN idxRb) *
          (1 - fN idxCdc20 * fP idxP27 * fN idxRb) *
          (1 - fN idxCycA * fN idxCycB * fN idxRb) *
          (1 - fN idxCycB * fP idxP27 * fN idxRb) ∧
    deMorganPhiVec θ lam (traynardRules idxP27) x =
      1 - (1 - fN idxCycA * fN idxCycB * fN idxCycD * fN idxCycE) *
          (1 - fN idxCycA * fN idxCycB * fN idxCycD * fP idxP27) *
          (1 - fN idxCycB * fN idxCycD * fN idxCycE * fP idxP27) *
          (1 - fN idxCycD * fN idxSkp2) ∧
    deMorganPhiVec θ lam (traynardRules idxRb) x =
      1 - (1 - fN idxCycA * fN idxCycB * fN idxCycD * fN idxCycE) *
          (1 - fN idxCycA * fN idxCycD * fP idxP27) *
          (1 - fN idxCycB * fN idxCycD * fP idxP27) *
          (1 - fN idxCycD * fN idxCycE * fP idxP27) ∧
    deMorganPhiVec θ lam (traynardRules idxSkp2) x = 1 - fP idxCdh1 * fP idxRb ∧
    deMorganPhiVec θ lam (traynardRules idxUbcH10) x =
      1 - fP idxCdh1 * (1 - fP idxCdc20 * fP idxUbcH10) *
          (1 - fP idxCycA * fP idxUbcH10) * (1 - fP idxCycB * fP idxUbcH10) ∧
    deMorganPhiVec θ lam (traynardRules idxCycD) x = fP idxCycD :=
  ⟨traynardPhi_cdc20 θ _ x, traynardPhi_cdh1 θ _ x, traynardPhi_cycA θ _ x,
    traynardPhi_cycB θ _ x, traynardPhi_cycE θ _ x, traynardPhi_e2f θ _ x,
    traynardPhi_p27 θ _ x, traynardPhi_rb θ _ x, traynardPhi_skp2 θ _ x,
    traynardPhi_ubcH10 θ _ x, traynardPhi_cycD θ _ x⟩

/-! ### Section 4: Table 2 Kinetic Parameters, Ceiling Bounds, and Well-Posedness -/

/-- Production rates $\kappa_i$ for the 11-gene Traynard network. -/
noncomputable def traynardKappa : Fin 11 → ℝ :=
  ![74.33, 61.00, 79.17, 76.70, 91.06, 56.50, 68.79, 53.20, 66.65, 73.51, 64.75]

/-- Degradation rates $\gamma_i$ for the 11-gene Traynard network. -/
noncomputable def traynardGamma : Fin 11 → ℝ :=
  ![0.70, 1.45, 1.74, 0.94, 0.58, 0.58, 0.68, 1.24, 0.43, 1.95, 0.76]

/-- Activation thresholds $\theta_i$ for the 11-gene Traynard network. -/
noncomputable def traynardTheta : Fin 11 → ℝ :=
  ![19.18, 11.84, 19.29, 18.84, 18.90, 17.30, 14.69, 11.73, 12.95, 12.05, 19.89]

/-- Sampled initial concentrations $x_i(0)$ for the 11-gene Traynard network. -/
noncomputable def traynardInit : Fin 11 → ℝ :=
  ![0.54, 38.68, 96.61, 64.56, 40.97, 69.56, 5.55, 32.23, 63.64, 45.80, 58.36]

/-- Steepness-matched logistic slopes $\lambda_i = 4 / \theta_i$ (`n = 4`). -/
noncomputable def traynardLam : Fin 11 → ℝ :=
  fun i ↦ 4 / traynardTheta i

theorem traynardKappa_def :
    traynardKappa =
      ![74.33, 61.00, 79.17, 76.70, 91.06, 56.50, 68.79, 53.20, 66.65, 73.51, 64.75] := by rfl

theorem traynardGamma_def :
    traynardGamma =
      ![0.70, 1.45, 1.74, 0.94, 0.58, 0.58, 0.68, 1.24, 0.43, 1.95, 0.76] := by rfl

theorem traynardTheta_def :
    traynardTheta =
      ![19.18, 11.84, 19.29, 18.84, 18.90, 17.30, 14.69, 11.73, 12.95, 12.05, 19.89] := by rfl

theorem traynardInit_def :
    traynardInit =
      ![0.54, 38.68, 96.61, 64.56, 40.97, 69.56, 5.55, 32.23, 63.64, 45.80, 58.36] := by rfl

theorem traynardLam_def : traynardLam = fun i ↦ 4 / traynardTheta i := by rfl

@[simp] theorem traynardLam_apply (i : Fin 11) :
    traynardLam i = 4 / traynardTheta i := by rfl

/-- Vector field of the continuous 11-gene Traynard logistic ODE system. -/
noncomputable def traynardField (x : Fin 11 → ℝ) (i : Fin 11) : ℝ :=
  booleanSystemField traynardKappa traynardGamma traynardTheta traynardLam traynardRules x i

theorem traynardField_def :
    traynardField =
      booleanSystemField traynardKappa traynardGamma traynardTheta traynardLam traynardRules := by
  rfl

@[simp] theorem traynardField_apply (x : Fin 11 → ℝ) (i : Fin 11) :
    traynardField x i =
      traynardKappa i * deMorganPhiVec traynardTheta traynardLam (traynardRules i) x -
        traynardGamma i * x i := by
  rw [traynardField_def, booleanSystemField_apply]

/-- Every production rate $\kappa_i$ is strictly positive. -/
theorem traynardKappa_pos (i : Fin 11) : 0 < traynardKappa i := by
  rw [traynardKappa_def]
  fin_cases i <;> norm_num

/-- Every degradation rate $\gamma_i$ is strictly positive. -/
theorem traynardGamma_pos (i : Fin 11) : 0 < traynardGamma i := by
  rw [traynardGamma_def]
  fin_cases i <;> norm_num

/-- Every threshold $\theta_i$ is strictly positive. -/
theorem traynardTheta_pos (i : Fin 11) : 0 < traynardTheta i := by
  rw [traynardTheta_def]
  fin_cases i <;> norm_num

/-- Every matched steepness $\lambda_i = 4 / \theta_i$ is strictly positive. -/
theorem traynardLam_pos (i : Fin 11) : 0 < traynardLam i := by
  rw [traynardLam_apply]
  exact div_pos (by norm_num) (traynardTheta_pos i)

/-- Every threshold lies strictly inside the invariant interval `(0, κ_i / γ_i)`. -/
theorem traynardTheta_lt_ceiling (i : Fin 11) :
    0 < traynardTheta i ∧ traynardTheta i < traynardKappa i / traynardGamma i := by
  rw [traynardTheta_def, traynardKappa_def, traynardGamma_def]
  fin_cases i <;> norm_num

/-- Every sampled initial value is non-negative. -/
theorem traynardInit_nonneg (i : Fin 11) : 0 ≤ traynardInit i := by
  rw [traynardInit_def]
  fin_cases i <;> norm_num

/-- `CycA` is launched strictly above its box ceiling (`96.61 > 79.17 / 1.74 = 45.50`). -/
theorem traynardInit_cycA_gt_ceiling :
    traynardKappa idxCycA / traynardGamma idxCycA < traynardInit idxCycA := by
  rw [traynardKappa_def, traynardGamma_def, traynardInit_def]
  simp [idxCycA]
  norm_num

/-- `UbcH10` is launched strictly above its box ceiling (`45.80 > 73.51 / 1.95`). -/
theorem traynardInit_ubcH10_gt_ceiling :
    traynardKappa idxUbcH10 / traynardGamma idxUbcH10 < traynardInit idxUbcH10 := by
  rw [traynardKappa_def, traynardGamma_def, traynardInit_def]
  simp [idxUbcH10]
  norm_num

/-- Every gene other than `CycA` and `UbcH10` starts inside `[0, κ_i / γ_i]`. -/
theorem traynardInit_mem_Icc_of_ne (i : Fin 11) (hA : i ≠ idxCycA) (hH : i ≠ idxUbcH10) :
    traynardInit i ∈ Icc (0 : ℝ) (traynardKappa i / traynardGamma i) := by
  rw [traynardInit_def, traynardKappa_def, traynardGamma_def]
  fin_cases i
  all_goals first
    | exact absurd rfl hA
    | exact absurd rfl hH
    | (constructor <;> norm_num)

/-- The sampled initial condition lies in the proliferative regime (`x_CycD(0) > θ_CycD`). -/
theorem traynardInit_cycD_gt_theta :
    traynardTheta idxCycD < traynardInit idxCycD := by
  rw [traynardTheta_def, traynardInit_def]
  simp [idxCycD]
  norm_num

/-- Smoothness ($C^\infty$) of the Traynard logistic ODE vector field. -/
theorem contDiff_traynardField : ContDiff ℝ (⊤ : ℕ∞) traynardField := by
  rw [traynardField_def]
  exact contDiff_booleanSystemField traynardKappa traynardGamma traynardTheta traynardLam
    traynardRules

/-- Global existence and uniqueness on `[0, ∞)` for the 11-gene Traynard logistic ODE system. -/
theorem traynard_existsUnique_global_solution (x₀ : Fin 11 → ℝ) :
    ∃ x : ℝ → (Fin 11 → ℝ),
      ODE.IsGlobalODESolutionIci (fun _ ↦ traynardField) x₀ x ∧
      ∀ y : ℝ → (Fin 11 → ℝ),
        ODE.IsGlobalODESolutionIci (fun _ ↦ traynardField) x₀ y →
        EqOn y x (Ici 0) := by
  rw [traynardField_def]
  exact booleanSystem_existsUnique_global_solution traynardKappa traynardGamma traynardTheta
    traynardLam traynardRules (fun i ↦ le_of_lt (traynardKappa_pos i))
    (fun i ↦ le_of_lt (traynardGamma_pos i)) (fun i ↦ le_of_lt (traynardLam_pos i)) x₀

/-- Forward invariance of the closed box $\prod_i [0, \kappa_i / \gamma_i]$ for the Traynard
logistic ODE system. -/
theorem traynard_box_forward_invariant {x₀ : Fin 11 → ℝ} {x : ℝ → (Fin 11 → ℝ)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ traynardField) x₀ x)
    (hx₀ : ∀ i, x₀ i ∈ Icc (0 : ℝ) (traynardKappa i / traynardGamma i)) :
    ∀ t ≥ 0, ∀ i, x t i ∈ Icc (0 : ℝ) (traynardKappa i / traynardGamma i) := by
  rw [traynardField_def] at hx
  exact booleanSystem_box_forward_invariant traynardKappa traynardGamma traynardTheta
    traynardLam traynardRules traynardKappa_pos traynardGamma_pos hx hx₀

/-- Any component lying strictly above its ceiling `κ_i / γ_i` has strictly negative time
derivative, forcing monotonic decay toward the ceiling. -/
theorem traynardField_neg_of_gt_ceiling {x : Fin 11 → ℝ} {i : Fin 11}
    (hx : traynardKappa i / traynardGamma i < x i) :
    traynardField x i < 0 := by
  rw [traynardField_apply]
  have hκ := traynardKappa_pos i
  have hγ := traynardGamma_pos i
  have hphi := (deMorganPhiVec_mem_Icc traynardTheta traynardLam (traynardRules i) x).2
  have hgx : traynardKappa i < traynardGamma i * x i := by
    have h1 := mul_lt_mul_of_pos_left hx hγ
    rwa [mul_div_cancel₀ _ (ne_of_gt hγ)] at h1
  have hkp : traynardKappa i * deMorganPhiVec traynardTheta traynardLam (traynardRules i) x ≤
      traynardKappa i := by
    nlinarith
  linarith

private theorem hasDerivWithinAt_traynard_coord {x₀ : Fin 11 → ℝ} {x : ℝ → (Fin 11 → ℝ)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ traynardField) x₀ x) (i : Fin 11)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun u ↦ x u i)
      (traynardKappa i * deMorganPhiVec traynardTheta traynardLam (traynardRules i) (x t) -
        traynardGamma i * x t i) (Ici 0) t := by
  rw [← traynardField_apply (x t) i]
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ)
    i).hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)

/-- Global coordinate bounds and explicit exponential relaxation bound toward the ceiling
`κ_i / γ_i` for every solution of the Traynard logistic ODE system. -/
theorem traynard_global_bounds_and_exp_ceiling {x₀ : Fin 11 → ℝ} {x : ℝ → (Fin 11 → ℝ)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ traynardField) x₀ x)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin 11) :
    min (x₀ i) 0 ≤ x t i ∧
    x t i ≤ max (x₀ i) (traynardKappa i / traynardGamma i) ∧
    x t i ≤ traynardKappa i / traynardGamma i +
      (x₀ i - traynardKappa i / traynardGamma i) * Real.exp (-(traynardGamma i * t)) := by
  have hcont : ContinuousOn
      (fun u ↦ deMorganPhiVec traynardTheta traynardLam (traynardRules i) (x u)) (Ici 0) :=
    (contDiff_deMorganPhiVec traynardTheta traynardLam
      (traynardRules i)).continuous.comp_continuousOn hx.continuousOn
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ x u i)
        (traynardKappa i * deMorganPhiVec traynardTheta traynardLam (traynardRules i) (x s) -
          traynardGamma i * x s i) (Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_traynard_coord hx i hs
  have hphi : ∀ s ∈ Ici (0 : ℝ),
      deMorganPhiVec traynardTheta traynardLam (traynardRules i) (x s) ∈ Icc (0 : ℝ) 1 :=
    fun s _ ↦ deMorganPhiVec_mem_Icc traynardTheta traynardLam (traynardRules i) (x s)
  have hgb := scalar_ode_global_bounds_and_invariance (traynardKappa_pos i) (traynardGamma_pos i)
    hcont hderiv hphi ht
  have hbd := (scalar_ode_bounds_of_Icc (traynardKappa_pos i) (traynardGamma_pos i)
    hcont hderiv (fun s hs ↦ (hphi s hs).1) (fun s hs ↦ (hphi s hs).2) ht).2
  rw [hx.apply_zero] at hgb hbd
  refine ⟨hgb.1, hgb.2, ?_⟩
  linarith

/-- Non-negative initial conditions stay non-negative for all `t ≥ 0` in the Traynard system. -/
theorem traynard_nonneg_of_nonneg {x₀ : Fin 11 → ℝ} {x : ℝ → (Fin 11 → ℝ)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ traynardField) x₀ x)
    (hx₀ : ∀ i, 0 ≤ x₀ i) (t : ℝ) (ht : 0 ≤ t) (i : Fin 11) :
    0 ≤ x t i := by
  have hlo := (traynard_global_bounds_and_exp_ceiling hx t ht i).1
  rwa [min_eq_right (hx₀ i)] at hlo

/-- Strict positivity of basal logistic production at zero input under steepness matching
`λ_i = 4 / θ_i`, contrasted with the vanishing Hill basal production `h^+(0, θ_i, 4) = 0`. -/
theorem traynard_basal_production_vs_hill (i : Fin 11) :
    logisticPos 0 (traynardTheta i) (traynardLam i) = 1 / (1 + Real.exp 4) ∧
    0 < logisticPos 0 (traynardTheta i) (traynardLam i) ∧
    hillPos 0 (traynardTheta i) 4 = 0 := by
  have hθ : traynardTheta i ≠ 0 := ne_of_gt (traynardTheta_pos i)
  have heq : logisticPos 0 (traynardTheta i) (traynardLam i) = 1 / (1 + Real.exp 4) := by
    rw [traynardLam_apply, logisticPos_zero, div_mul_cancel₀ _ hθ]
  exact ⟨heq, logisticPos_pos _ _ _, hillPos_zero (by norm_num)⟩

/-! ### Section 5: Complete Boolean Fixed-Point Analysis and Theorem 4.3 Recovery -/

/-- Synchronous Boolean update map of the 11-gene Traynard network. -/
def traynardBoolStep (b : Fin 11 → Bool) (i : Fin 11) : Bool :=
  PropositionalLogic.eval b (traynardRules i)

theorem traynardBoolStep_def (b : Fin 11 → Bool) (i : Fin 11) :
    traynardBoolStep b i = PropositionalLogic.eval b (traynardRules i) := by rfl

@[simp] theorem traynardBoolStep_apply (b : Fin 11 → Bool) (i : Fin 11) :
    traynardBoolStep b i = PropositionalLogic.eval b (traynardRules i) := by rfl

/-- Canonical quiescent Boolean fixed point: `Cdh1 = true`, `p27 = true`, `Rb = true`, and all
other genes `false`. -/
def traynardQuiescentState : Fin 11 → Bool :=
  ![false, true, false, false, false, false, true, true, false, false, false]

theorem traynardQuiescentState_def :
    traynardQuiescentState =
      ![false, true, false, false, false, false, true, true, false, false, false] := by rfl

/-- Second quiescent Boolean fixed point permitted by the `CycA ∧ ¬UbcH10` clause of
`traynardRules idxCycA`: `Cdh1 = true`, `CycA = true`, `p27 = true`, `Rb = true`, and all other
genes `false`. -/
def traynardQuiescentCycAState : Fin 11 → Bool :=
  ![false, true, true, false, false, false, true, true, false, false, false]

theorem traynardQuiescentCycAState_def :
    traynardQuiescentCycAState =
      ![false, true, true, false, false, false, true, true, false, false, false] := by rfl

theorem traynardQuiescentState_ne_cycAState :
    traynardQuiescentState ≠ traynardQuiescentCycAState := by
  intro h
  have h2 := congr_fun h idxCycA
  rw [traynardQuiescentState_def, traynardQuiescentCycAState_def] at h2
  exact Bool.noConfusion h2

private theorem traynardBoolStep_eq_self_cdc20_cycB_cdh1 {b : Fin 11 → Bool}
    (hb : traynardBoolStep b = b) :
    b idxCdc20 = false ∧ b idxCycB = false ∧ b idxCdh1 = true := by
  have h0 : b idxCycB = b idxCdc20 := by
    simpa [traynardBoolStep_apply] using congr_fun hb idxCdc20
  have h3 := congr_fun hb idxCycB
  have h9 := congr_fun hb idxUbcH10
  simp only [traynardBoolStep_apply, traynardRules_cycB, traynardRules_ubcH10,
    PropositionalLogic.eval_or, PropositionalLogic.eval_and, PropositionalLogic.eval_neg,
    PropositionalLogic.eval_var] at h3 h9
  have hB : b idxCycB = false := by
    by_contra hBne
    have hBt : b idxCycB = true := Bool.eq_true_of_not_eq_false hBne
    have h20t : b idxCdc20 = true := by rw [← h0, hBt]
    cases hh1 : b idxCdh1
    · rw [hh1] at h9
      have hH10 : b idxUbcH10 = true := by simpa using h9.symm
      rw [h20t, hh1, hH10, hBt] at h3
      exact Bool.noConfusion h3
    · rw [hh1, hBt] at h3
      simp at h3
  have h20 : b idxCdc20 = false := by rw [← h0, hB]
  rw [h20, hB] at h3
  have hh1 : b idxCdh1 = true := by
    cases hh : b idxCdh1
    · rw [hh] at h3; simp at h3
    · rfl
  exact ⟨h20, hB, hh1⟩

/-- In the proliferative regime (`b idxCycD = true`), the 11-gene Traynard Boolean network has no
fixed point. -/
theorem traynard_no_proliferative_fixedPoint (b : Fin 11 → Bool) (hD : b idxCycD = true) :
    traynardBoolStep b ≠ b := by
  intro hb
  obtain ⟨h20, hB, hh1⟩ := traynardBoolStep_eq_self_cdc20_cycB_cdh1 hb
  have h1 := congr_fun hb idxCdh1
  have h2 := congr_fun hb idxCycA
  have h5 := congr_fun hb idxE2F
  have h6 := congr_fun hb idxP27
  have h7 := congr_fun hb idxRb
  have h9 := congr_fun hb idxUbcH10
  simp only [traynardBoolStep_apply, traynardRules_cdh1, traynardRules_cycA, traynardRules_e2f,
    traynardRules_p27, traynardRules_rb, traynardRules_ubcH10, PropositionalLogic.eval_or,
    PropositionalLogic.eval_and, PropositionalLogic.eval_neg, PropositionalLogic.eval_var]
    at h1 h2 h5 h6 h7 h9
  have hp27 : b idxP27 = false := by simpa [hD] using h6.symm
  have hRb : b idxRb = false := by simpa [hD] using h7.symm
  have hA : b idxCycA = false := by
    cases hAv : b idxCycA
    · rfl
    · rw [hAv, hB, hp27, hh1] at h1; exact Bool.noConfusion h1
  have hE2F : b idxE2F = true := by simpa [h20, hA, hRb] using h5.symm
  have hH10 : b idxUbcH10 = false := by simpa [h20, hh1, hA, hB] using h9.symm
  rw [h20, hh1, hA, hE2F, hRb, hH10] at h2
  exact Bool.noConfusion h2

/-- Complete classification of all Boolean fixed points of the 11-gene Traynard network: there
are exactly two fixed points, both lying in the quiescent regime (`b idxCycD = false`). -/
theorem traynardBoolStep_eq_self_iff (b : Fin 11 → Bool) :
    traynardBoolStep b = b ↔ b = traynardQuiescentState ∨ b = traynardQuiescentCycAState := by
  constructor
  · intro hb
    have hD : b idxCycD = false := by
      cases hDv : b idxCycD
      · rfl
      · exact absurd hb (traynard_no_proliferative_fixedPoint b hDv)
    obtain ⟨h20, hB, hh1⟩ := traynardBoolStep_eq_self_cdc20_cycB_cdh1 hb
    have h1 := congr_fun hb idxCdh1
    have h2 := congr_fun hb idxCycA
    have h4 := congr_fun hb idxCycE
    have h5 := congr_fun hb idxE2F
    have h6 := congr_fun hb idxP27
    have h7 := congr_fun hb idxRb
    have h8 := congr_fun hb idxSkp2
    have h9 := congr_fun hb idxUbcH10
    simp only [traynardBoolStep_apply, traynardRules_cdh1, traynardRules_cycA, traynardRules_cycE,
      traynardRules_e2f, traynardRules_p27, traynardRules_rb, traynardRules_skp2,
      traynardRules_ubcH10, PropositionalLogic.eval_or, PropositionalLogic.eval_and,
      PropositionalLogic.eval_neg, PropositionalLogic.eval_var] at h1 h2 h4 h5 h6 h7 h8 h9
    have hRb : b idxRb = true := by
      cases hRbv : b idxRb
      · have hp27 : b idxP27 = false := by
          cases hp : b idxP27
          · rfl
          · rw [hB, hD, hp, hRbv] at h7; simp at h7
        have hA : b idxCycA = false := by
          cases hAv : b idxCycA
          · rfl
          · rw [hAv, hB, hp27, hh1] at h1; exact Bool.noConfusion h1
        have hE2F : b idxE2F = true := by simpa [h20, hA, hRbv] using h5.symm
        have hH10 : b idxUbcH10 = false := by simpa [h20, hh1, hA, hB] using h9.symm
        rw [h20, hh1, hA, hE2F, hRbv, hH10] at h2
        exact Bool.noConfusion h2
      · rfl
    have hSk : b idxSkp2 = false := by simpa [hh1, hRb] using h8.symm
    have hE2F : b idxE2F = false := by simpa [hRb] using h5.symm
    have hE : b idxCycE = false := by simpa [hE2F, hRb] using h4.symm
    have hp27 : b idxP27 = true := by simpa [hD, hSk] using h6.symm
    have hH10 : b idxUbcH10 = false := by
      cases hHv : b idxUbcH10
      · rfl
      · cases hAv : b idxCycA
        · rw [h20, hh1, hAv, hB, hHv] at h9; exact Bool.noConfusion h9
        · rw [h20, hh1, hAv, hE2F, hRb, hHv] at h2; exact Bool.noConfusion h2
    cases hAv : b idxCycA
    · left
      ext i
      rw [traynardQuiescentState_def]
      fin_cases i <;> simp [h20, hh1, hAv, hB, hE, hE2F, hp27, hRb, hSk, hH10, hD]
    · right
      ext i
      rw [traynardQuiescentCycAState_def]
      fin_cases i <;> simp [h20, hh1, hAv, hB, hE, hE2F, hp27, hRb, hSk, hH10, hD]
  · rintro (rfl | rfl) <;> ext i <;> fin_cases i <;> rfl

/-- The canonical quiescent state (`Cdh1`, `p27`, `Rb` active) is a Boolean fixed point of
`traynardRules`. -/
theorem traynardQuiescentState_isFixedPoint :
    ∀ i : Fin 11, PropositionalLogic.eval traynardQuiescentState (traynardRules i) =
      traynardQuiescentState i :=
  fun i ↦ congr_fun ((traynardBoolStep_eq_self_iff traynardQuiescentState).mpr (Or.inl rfl)) i

/-- The second quiescent state (`Cdh1`, `CycA`, `p27`, `Rb` active) is a Boolean fixed point of
`traynardRules`. -/
theorem traynardQuiescentCycAState_isFixedPoint :
    ∀ i : Fin 11, PropositionalLogic.eval traynardQuiescentCycAState (traynardRules i) =
      traynardQuiescentCycAState i :=
  fun i ↦ congr_fun ((traynardBoolStep_eq_self_iff traynardQuiescentCycAState).mpr (Or.inr rfl)) i

/-- Every Traynard regulatory rule is non-constant (satisfiable and not a tautology), so every
coordinate production factor lies strictly in `(0, 1)`. -/
theorem traynardRules_nonconst (i : Fin 11) :
    ¬ PropositionalLogic.IsTautology (traynardRules i) ∧
      PropositionalLogic.IsSatisfiable (traynardRules i) := by
  have hFalse : ∀ j : Fin 11, ∃ b : Fin 11 → Bool,
      PropositionalLogic.eval b (traynardRules j) = false := by
    intro j
    fin_cases j
    · exact ⟨fun _ ↦ false, by
        simp [traynardRules_cdc20, PropositionalLogic.eval_var]⟩
    · exact ⟨fun k ↦ decide (k ≠ idxP27), by rfl⟩
    · exact ⟨fun _ ↦ false, by
        simp [traynardRules_cycA, PropositionalLogic.eval_or, PropositionalLogic.eval_and,
          PropositionalLogic.eval_neg, PropositionalLogic.eval_var]⟩
    · exact ⟨fun _ ↦ true, by
        simp [traynardRules_cycB, PropositionalLogic.eval_or, PropositionalLogic.eval_and,
          PropositionalLogic.eval_neg, PropositionalLogic.eval_var]⟩
    · exact ⟨fun _ ↦ false, by
        simp [traynardRules_cycE, PropositionalLogic.eval_and, PropositionalLogic.eval_neg,
          PropositionalLogic.eval_var]⟩
    · exact ⟨fun _ ↦ true, by
        simp [traynardRules_e2f, PropositionalLogic.eval_or, PropositionalLogic.eval_and,
          PropositionalLogic.eval_neg, PropositionalLogic.eval_var]⟩
    · exact ⟨fun _ ↦ true, by
        simp [traynardRules_p27, PropositionalLogic.eval_or, PropositionalLogic.eval_and,
          PropositionalLogic.eval_neg, PropositionalLogic.eval_var]⟩
    · exact ⟨fun _ ↦ true, by
        simp [traynardRules_rb, PropositionalLogic.eval_or, PropositionalLogic.eval_and,
          PropositionalLogic.eval_neg, PropositionalLogic.eval_var]⟩
    · exact ⟨fun _ ↦ true, by
        simp [traynardRules_skp2, PropositionalLogic.eval_or, PropositionalLogic.eval_neg,
          PropositionalLogic.eval_var]⟩
    · exact ⟨fun k ↦ decide (k = idxCdh1), by rfl⟩
    · exact ⟨fun _ ↦ false, by
        simp [traynardRules_cycD, PropositionalLogic.eval_var]⟩
  have hTrue : ∀ j : Fin 11, ∃ b : Fin 11 → Bool,
      PropositionalLogic.eval b (traynardRules j) = true := by
    intro j
    fin_cases j
    · exact ⟨fun _ ↦ true, by
        simp [traynardRules_cdc20, PropositionalLogic.eval_var]⟩
    · exact ⟨fun _ ↦ true, by
        simp [traynardRules_cdh1, PropositionalLogic.eval_or, PropositionalLogic.eval_and,
          PropositionalLogic.eval_neg, PropositionalLogic.eval_var]⟩
    · exact ⟨fun k ↦ decide (k = idxCycA), by rfl⟩
    · exact ⟨fun _ ↦ false, by
        simp [traynardRules_cycB, PropositionalLogic.eval_or, PropositionalLogic.eval_and,
          PropositionalLogic.eval_neg, PropositionalLogic.eval_var]⟩
    · exact ⟨fun k ↦ decide (k = idxE2F), by rfl⟩
    · exact ⟨fun _ ↦ false, by
        simp [traynardRules_e2f, PropositionalLogic.eval_or, PropositionalLogic.eval_and,
          PropositionalLogic.eval_neg, PropositionalLogic.eval_var]⟩
    · exact ⟨fun _ ↦ false, by
        simp [traynardRules_p27, PropositionalLogic.eval_or, PropositionalLogic.eval_and,
          PropositionalLogic.eval_neg, PropositionalLogic.eval_var]⟩
    · exact ⟨fun _ ↦ false, by
        simp [traynardRules_rb, PropositionalLogic.eval_or, PropositionalLogic.eval_and,
          PropositionalLogic.eval_neg, PropositionalLogic.eval_var]⟩
    · exact ⟨fun _ ↦ false, by
        simp [traynardRules_skp2, PropositionalLogic.eval_or, PropositionalLogic.eval_neg,
          PropositionalLogic.eval_var]⟩
    · exact ⟨fun _ ↦ false, by
        simp [traynardRules_ubcH10, PropositionalLogic.eval_or, PropositionalLogic.eval_and,
          PropositionalLogic.eval_neg, PropositionalLogic.eval_var]⟩
    · exact ⟨fun _ ↦ true, by
        simp [traynardRules_cycD, PropositionalLogic.eval_var]⟩
  refine ⟨fun hTaut ↦ ?_, (PropositionalLogic.isSatisfiable_iff).2 (hTrue i)⟩
  rcases hFalse i with ⟨b, hb⟩
  have ht := (PropositionalLogic.isTautology_iff.1 hTaut) b
  rw [hb] at ht
  exact Bool.noConfusion ht

/-- Finite-time entry into the forward-invariant box `∏ [0, κ_i / γ_i]` for every trajectory of
the 11-gene Traynard logistic ODE system (Section 5, `paper1_corrected.tex:1585-1590`). -/
theorem traynard_finite_time_entry {x₀ : Fin 11 → ℝ} {x : ℝ → (Fin 11 → ℝ)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ traynardField) x₀ x) :
    ∃ T ≥ 0, ∀ t ≥ T, ∀ i : Fin 11,
      x t i ∈ Icc (0 : ℝ) (traynardKappa i / traynardGamma i) := by
  let lo : Fin 11 → ℝ := fun j ↦ min (x₀ j) 0
  let hi : Fin 11 → ℝ := fun j ↦ max (x₀ j) (traynardKappa j / traynardGamma j)
  let K : Set (Fin 11 → ℝ) := Set.univ.pi fun j ↦ Icc (lo j) (hi j)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_mem : ∀ s ∈ Ici (0 : ℝ), x s ∈ K := by
    intro s hs j _
    have hgb := traynard_global_bounds_and_exp_ceiling hx s hs j
    exact ⟨hgb.1, hgb.2.1⟩
  have hK_nonempty : K.Nonempty := ⟨x 0, hK_mem 0 le_rfl⟩
  have hcoord : ∀ i : Fin 11, ∃ Ti ≥ 0, ∀ t ≥ Ti,
      x t i ∈ Icc (0 : ℝ) (traynardKappa i / traynardGamma i) := by
    intro i
    let f : (Fin 11 → ℝ) → ℝ :=
      fun y ↦ deMorganPhiVec traynardTheta traynardLam (traynardRules i) y
    have hf_cont : Continuous f :=
      (contDiff_deMorganPhiVec traynardTheta traynardLam (traynardRules i)).continuous
    obtain ⟨yMin, hyMin, hMin⟩ := hK_compact.exists_isMinOn hK_nonempty hf_cont.continuousOn
    obtain ⟨yMax, hyMax, hMax⟩ := hK_compact.exists_isMaxOn hK_nonempty hf_cont.continuousOn
    have hnc := traynardRules_nonconst i
    have ha : 0 < f yMin :=
      (deMorganPhiVec_mem_Ioo_of_nonconst traynardTheta traynardLam hnc.1 hnc.2 yMin).1
    have hb : f yMax < 1 :=
      (deMorganPhiVec_mem_Ioo_of_nonconst traynardTheta traynardLam hnc.1 hnc.2 yMax).2
    exact scalar_ode_finite_time_entry (traynardKappa_pos i) (traynardGamma_pos i) ha hb
      (hf_cont.comp_continuousOn hx.continuousOn)
      (fun s hs ↦ hasDerivWithinAt_traynard_coord hx i hs)
      (fun s hs ↦ hMin (hK_mem s hs))
      (fun s hs ↦ hMax (hK_mem s hs))
  choose Tvec hTnonneg hTentry using hcoord
  refine ⟨⨆ i : Fin 11, Tvec i, Real.iSup_nonneg hTnonneg, fun t ht i ↦ ?_⟩
  have hle : Tvec i ≤ ⨆ j : Fin 11, Tvec j :=
    le_ciSup (Set.finite_range Tvec).bddAbove i
  exact hTentry i t (le_trans hle ht)

/-- Finite-time entry specialization for the Table 2 initial condition `traynardInit` (in which
`CycA` and `UbcH10` start above their ceilings `κ_i / γ_i`). -/
theorem traynard_init_finite_time_entry {x : ℝ → (Fin 11 → ℝ)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ traynardField) traynardInit x) :
    ∃ T ≥ 0, ∀ t ≥ T, ∀ i : Fin 11,
      x t i ∈ Icc (0 : ℝ) (traynardKappa i / traynardGamma i) :=
  traynard_finite_time_entry hx

/-- Application of Theorem 4.3 (`theorem_boolean_recovery`) to the Traynard cell-cycle network
at the canonical quiescent Boolean fixed point `traynardQuiescentState`: for all sufficiently
large uniform steepnesses `λ ≥ λ₀`, the continuous Traynard logistic ODE admits a unique locally
exponentially stable equilibrium `x*(λ)` inside the vertex ball around
`boolVertex traynardKappa traynardGamma traynardQuiescentState`, converging exponentially to that
quiescent vertex as `λ → ∞`. -/
theorem traynard_quiescent_boolean_recovery :
    ∃ (lam₀ : ℝ) (xStar : ℝ → (Fin 11 → ℝ)),
      0 < lam₀ ∧
      (∀ lam ≥ lam₀,
        let δ := thresholdMargin traynardKappa traynardGamma traynardTheta
        let γmin := Finset.univ.inf' Finset.univ_nonempty traynardGamma
        let M := perturbationConst traynardKappa traynardRules * lam *
          Real.exp (-(lam * (δ / 2)))
        let v := boolVertex traynardKappa traynardGamma traynardQuiescentState
        xStar lam ∈ Metric.closedBall v (δ / 2) ∧
        booleanSystemField traynardKappa traynardGamma traynardTheta (fun _ ↦ lam)
          traynardRules (xStar lam) = 0 ∧
        (∀ y ∈ Metric.closedBall v (δ / 2),
          booleanSystemField traynardKappa traynardGamma traynardTheta (fun _ ↦ lam)
            traynardRules y = 0 → y = xStar lam) ∧
        ‖xStar lam - v‖ ≤
          recoveryConst traynardKappa traynardGamma traynardRules *
            Real.exp (-(lam * (δ / 2))) ∧
        (∀ i : Fin 11,
          ∑ j : Fin 11,
            |booleanSystemPerturbation traynardKappa traynardTheta traynardRules lam
              (xStar lam) i j| ≤ M) ∧
        -γmin + M < 0 ∧
        (∀ μ : ℂ,
          Module.End.HasEigenvalue
            (Matrix.toLin'
              ((booleanSystemJacobian traynardKappa traynardGamma traynardTheta traynardRules
                lam (xStar lam)).map Complex.ofReal))
            μ →
          μ.re ≤ -γmin + M) ∧
        (∀ (x₀ : Fin 11 → ℝ) (x : ℝ → (Fin 11 → ℝ)),
          ODE.IsGlobalODESolutionIci
            (fun _ ↦ booleanSystemField traynardKappa traynardGamma traynardTheta
              (fun _ ↦ lam) traynardRules) x₀ x →
          x₀ ∈ Metric.closedBall (xStar lam) (δ / 4) →
          ∀ t ≥ 0, ‖x t - xStar lam‖ ≤ ‖x₀ - xStar lam‖ * Real.exp (-((γmin - M) * t)))) ∧
      Tendsto xStar atTop (𝓝 (boolVertex traynardKappa traynardGamma traynardQuiescentState)) ∧
      (∀ i : Fin 11,
        Tendsto (fun lam ↦ xStar lam i) atTop
          (𝓝 (boolVertex traynardKappa traynardGamma traynardQuiescentState i))) :=
  theorem_boolean_recovery traynardKappa_pos traynardGamma_pos traynardTheta_pos
    (fun i ↦ (traynardTheta_lt_ceiling i).2) traynardQuiescentState_isFixedPoint

/-- Both quiescent Boolean fixed points of `traynardRules` lift to distinct continuous equilibria
converging to their respective box vertices as `λ → ∞`. -/
theorem traynard_distinct_quiescent_equilibria :
    ∃ (lam₀ : ℝ) (x₁ x₂ : ℝ → (Fin 11 → ℝ)),
      0 < lam₀ ∧
      (∀ lam ≥ lam₀,
        booleanSystemField traynardKappa traynardGamma traynardTheta (fun _ ↦ lam)
          traynardRules (x₁ lam) = 0 ∧
        booleanSystemField traynardKappa traynardGamma traynardTheta (fun _ ↦ lam)
          traynardRules (x₂ lam) = 0 ∧
        x₁ lam ≠ x₂ lam) ∧
      Tendsto x₁ atTop (𝓝 (boolVertex traynardKappa traynardGamma traynardQuiescentState)) ∧
      Tendsto x₂ atTop (𝓝 (boolVertex traynardKappa traynardGamma traynardQuiescentCycAState)) :=
  distinct_equilibria_of_ne_boolFixedPoint traynardKappa_pos traynardGamma_pos traynardTheta_pos
    (fun i ↦ (traynardTheta_lt_ceiling i).2) traynardQuiescentState_isFixedPoint
    traynardQuiescentCycAState_isFixedPoint traynardQuiescentState_ne_cycAState

end Papers.arxiv_2606_11028
