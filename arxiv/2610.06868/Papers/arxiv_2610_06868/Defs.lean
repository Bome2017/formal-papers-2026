/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On equivalent
   reformulations of condition derivation closedness", arXiv:2610.06868,
   https://arxiv.org/abs/2610.06868. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Ultradifferentiable.KomatsuAssoc
public import PaperLib.Analysis.Ultradifferentiable.RoumieuBeurling
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Definitions and Elementary Growth Properties for arXiv:2610.06868

This module formalizes the core definitions, growth predicates, root-limit indices `M_ι` and
`M_σ`, `q`-Gevrey sequences, sequence operations, mixed stability predicates, and Lemma 2.1
(`dctrivial`) from Gerhard Schindl, *On equivalent reformulations of condition derivation
closedness* (`arXiv:2610.06868`).

## Main declarations

* `Papers.arxiv_2610_06868.lowerRootLim`, `Papers.arxiv_2610_06868.upperRootLim`:
  the root-limit indices `M_ι = liminf_{j → ∞} (M_j / M_0)^{1/j}` and
  `M_σ = limsup_{j → ∞} (M_j / M_0)^{1/j}` in `EReal`.
* `Papers.arxiv_2610_06868.InLCClass`: the class `ℒ𝒞` of normalized, log-convex, proper
  weight sequences.
* `Papers.arxiv_2610_06868.IsQuotDiffClosed`, `Papers.arxiv_2610_06868.IsQuotDiffBound`,
  `Papers.arxiv_2610_06868.HasQuotSeriesBound`,
  `Papers.arxiv_2610_06868.IsRootSeqDiffClosed`,
  `Papers.arxiv_2610_06868.IsMandelbrojtDiffClosed`: growth reformulations of `(dc)` in
  Theorem 3.1 (`firstcharprop`).
* `Papers.arxiv_2610_06868.HasAssocIntegralBound`,
  `Papers.arxiv_2610_06868.HasAssocLogAbsorb`, `Papers.arxiv_2610_06868.HasAssocQuadLower`,
  `Papers.arxiv_2610_06868.HasAssocQuadUpper`,
  `Papers.arxiv_2610_06868.HasQuotCountLogLower`,
  `Papers.arxiv_2610_06868.HasQuotCountLogUpper`: associated-function and counting-function
  reformulations in Theorem 3.2 (`secondcharprop`) and Proposition 3.3 (`thirdcharprop`).
* `Papers.arxiv_2610_06868.qGevreySeq`, `Papers.arxiv_2610_06868.FuncDom`,
  `Papers.arxiv_2610_06868.FuncEquiv`, `Papers.arxiv_2610_06868.IsNonQuasianalyticRoot`:
  `q`-Gevrey sequences `M^{(ℓ)}`, asymptotic weight-function relations, and non-quasianalyticity.
* `Papers.arxiv_2610_06868.dctrivial_of_rootLim_bounds`,
  `Papers.arxiv_2610_06868.dctrivial_of_logConvex_not_proper`: Lemma 2.1 (`dctrivial`).

## Source correspondence

* Section 1 & Section 2 (`assofunc`, `counting`, `assointrepr`, `Prop32Komatsu`, Lemma `dctrivial`).
* Section 3, Section 4 (`nqadef`), and Section 5 (`stabilitysection`, `mixedsection`).

## Formalization Notes

* In Section 3.3 (`Characterizationdifferencegrowth.tex`, lines 442 and 451), the paper writes
  `ω_2(t) := max{0, (log t)^2}`, which is not normalized on `[0, 1]` because `(log t)^2 > 0` for
  `0 < t < 1`. Both `omegaTwo` and the intended normalized `omegaTwoNorm` (`(max{0, log t})^2`)
  are defined below; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2610_06868

open Filter MeasureTheory Set Topology Ultradifferentiable
open scoped ContDiff Nat Real

public section

/-! ### Root-limit indices and basic sequence classes -/

/-- Lower root-limit index `M_ι := liminf_{j → ∞} (M_{j+1} / M_0)^{1/(j+1)}` in `EReal`. -/
noncomputable def lowerRootLim (M : ℕ → ℝ) : EReal :=
  Filter.liminf
    (fun j : ℕ ↦ (((M (j + 1) / M 0) ^ (((j + 1 : ℕ) : ℝ)⁻¹) : ℝ) : EReal)) atTop

theorem lowerRootLim_def (M : ℕ → ℝ) :
    lowerRootLim M =
      Filter.liminf
        (fun j : ℕ ↦ (((M (j + 1) / M 0) ^ (((j + 1 : ℕ) : ℝ)⁻¹) : ℝ) : EReal)) atTop := by
  rw [lowerRootLim]

/-- Upper root-limit index `M_σ := limsup_{j → ∞} (M_{j+1} / M_0)^{1/(j+1)}` in `EReal`. -/
noncomputable def upperRootLim (M : ℕ → ℝ) : EReal :=
  Filter.limsup
    (fun j : ℕ ↦ (((M (j + 1) / M 0) ^ (((j + 1 : ℕ) : ℝ)⁻¹) : ℝ) : EReal)) atTop

theorem upperRootLim_def (M : ℕ → ℝ) :
    upperRootLim M =
      Filter.limsup
        (fun j : ℕ ↦ (((M (j + 1) / M 0) ^ (((j + 1 : ℕ) : ℝ)⁻¹) : ℝ) : EReal)) atTop := by
  rw [upperRootLim]

/-- The class `ℒ𝒞` of normalized (`1 = M 0 ≤ M 1`), log-convex, proper weight sequences. -/
def InLCClass (M : ℕ → ℝ) : Prop :=
  IsNormalizedWeight M ∧ IsLogConvexWeight M ∧ IsProperWeight M

theorem inLCClass_def (M : ℕ → ℝ) :
    InLCClass M = (IsNormalizedWeight M ∧ IsLogConvexWeight M ∧ IsProperWeight M) := by
  rw [InLCClass]

@[simp, grind =]
theorem inLCClass_iff (M : ℕ → ℝ) :
    InLCClass M ↔ IsNormalizedWeight M ∧ IsLogConvexWeight M ∧ IsProperWeight M := Iff.rfl

/-- Forward-shifted sequence `M^{+1}_j := M_{j+1}`. -/
def shiftSeq (M : ℕ → ℝ) (j : ℕ) : ℝ :=
  M (j + 1)

@[simp, grind =]
theorem shiftSeq_def (M : ℕ → ℝ) (j : ℕ) : shiftSeq M j = M (j + 1) := by rw [shiftSeq]

/-! ### Growth conditions in Theorem 3.1 (`firstcharprop`) -/

/-- Quotient growth form `(ii)` of `(dc)`: `∃ D ≥ 1, ∀ j : ℕ, μ_{j+1} ≤ D^{j+1}`. -/
def IsQuotDiffClosed (M : ℕ → ℝ) : Prop :=
  ∃ D ≥ (1 : ℝ), ∀ j : ℕ, weightQuot M (j + 1) ≤ D ^ (j + 1)

theorem isQuotDiffClosed_def (M : ℕ → ℝ) :
    IsQuotDiffClosed M = (∃ D ≥ (1 : ℝ), ∀ j : ℕ, weightQuot M (j + 1) ≤ D ^ (j + 1)) := by
  rw [IsQuotDiffClosed]

@[simp, grind =]
theorem isQuotDiffClosed_iff (M : ℕ → ℝ) :
    IsQuotDiffClosed M ↔ ∃ D ≥ (1 : ℝ), ∀ j : ℕ, weightQuot M (j + 1) ≤ D ^ (j + 1) := Iff.rfl

/-- Quotient difference growth form `(iii)` of `(dc)`:
`∃ A ≥ 1, ∀ j ≥ 1, μ_{j+1} - μ_j ≤ A^j`. -/
def IsQuotDiffBound (M : ℕ → ℝ) : Prop :=
  ∃ A ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j → weightQuot M (j + 1) - weightQuot M j ≤ A ^ j

theorem isQuotDiffBound_def (M : ℕ → ℝ) :
    IsQuotDiffBound M =
      (∃ A ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j → weightQuot M (j + 1) - weightQuot M j ≤ A ^ j) := by
  rw [IsQuotDiffBound]

@[simp, grind =]
theorem isQuotDiffBound_iff (M : ℕ → ℝ) :
    IsQuotDiffBound M ↔
      ∃ A ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j → weightQuot M (j + 1) - weightQuot M j ≤ A ^ j := Iff.rfl

/-- Weighted quotient-difference series condition `(iv)` (`newseriescond`):
`∃ 0 < h < h', Summable (fun j ↦ (h / h') ^ (p * (j + 1)) * (μ_{j+2} - μ_{j+1}))`. -/
def HasQuotSeriesBound (M : ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ h h' : ℝ, 0 < h ∧ h < h' ∧
    Summable fun j : ℕ ↦
      (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1))

theorem hasQuotSeriesBound_def (M : ℕ → ℝ) (p : ℝ) :
    HasQuotSeriesBound M p =
      (∃ h h' : ℝ, 0 < h ∧ h < h' ∧
        Summable fun j : ℕ ↦
          (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1))) := by
  rw [HasQuotSeriesBound]

@[simp, grind =]
theorem hasQuotSeriesBound_iff (M : ℕ → ℝ) (p : ℝ) :
    HasQuotSeriesBound M p ↔
      ∃ h h' : ℝ, 0 < h ∧ h < h' ∧
        Summable fun j : ℕ ↦
          (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot M (j + 2) - weightQuot M (j + 1)) :=
  Iff.rfl

/-- Root-sequence derivation-closedness condition `(v)` (`rootaincr`):
`∃ A ≥ 1, ∀ j ≥ 1, M_{j+1}^{1/(j+1)} ≤ A * M_j^{1/j}`. -/
def IsRootSeqDiffClosed (M : ℕ → ℝ) : Prop :=
  ∃ A ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j →
    (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) ≤ A * (M j) ^ ((j : ℝ)⁻¹)

theorem isRootSeqDiffClosed_def (M : ℕ → ℝ) :
    IsRootSeqDiffClosed M =
      (∃ A ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j →
        (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) ≤ A * (M j) ^ ((j : ℝ)⁻¹)) := by
  rw [IsRootSeqDiffClosed]

@[simp, grind =]
theorem isRootSeqDiffClosed_iff (M : ℕ → ℝ) :
    IsRootSeqDiffClosed M ↔
      ∃ A ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j →
        (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) ≤ A * (M j) ^ ((j : ℝ)⁻¹) := Iff.rfl

/-- Mandelbrojt quadratic-exponential growth bound `(vi)` (`dcMandelbrojt`):
`∃ C ≥ 1, ∀ j : ℕ, M_j ≤ C^{j^2 + 1}`. -/
def IsMandelbrojtDiffClosed (M : ℕ → ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∀ j : ℕ, M j ≤ C ^ (j ^ 2 + 1)

theorem isMandelbrojtDiffClosed_def (M : ℕ → ℝ) :
    IsMandelbrojtDiffClosed M = (∃ C ≥ (1 : ℝ), ∀ j : ℕ, M j ≤ C ^ (j ^ 2 + 1)) := by
  rw [IsMandelbrojtDiffClosed]

@[simp, grind =]
theorem isMandelbrojtDiffClosed_iff (M : ℕ → ℝ) :
    IsMandelbrojtDiffClosed M ↔ ∃ C ≥ (1 : ℝ), ∀ j : ℕ, M j ≤ C ^ (j ^ 2 + 1) := Iff.rfl

/-! ### Associated-function and counting-function conditions -/

/-- Weighted `L^p` associated-function integrability condition (`newintcond`):
`∃ 0 < h < h', IntegrableOn (fun t ↦ exp (p * ω_M(h t) - p * ω_M(h' t))) (Ioi 0)`. -/
def HasAssocIntegralBound (M : ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ h h' : ℝ, 0 < h ∧ h < h' ∧
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (p * normAssocWeight M (h * t) - p * normAssocWeight M (h' * t)))
      (Ioi 0)

theorem hasAssocIntegralBound_def (M : ℕ → ℝ) (p : ℝ) :
    HasAssocIntegralBound M p =
      (∃ h h' : ℝ, 0 < h ∧ h < h' ∧
        IntegrableOn
          (fun t : ℝ ↦ Real.exp (p * normAssocWeight M (h * t) - p * normAssocWeight M (h' * t)))
          (Ioi 0)) := by
  rw [HasAssocIntegralBound]

@[simp, grind =]
theorem hasAssocIntegralBound_iff (M : ℕ → ℝ) (p : ℝ) :
    HasAssocIntegralBound M p ↔
      ∃ h h' : ℝ, 0 < h ∧ h < h' ∧
        IntegrableOn
          (fun t : ℝ ↦ Real.exp (p * normAssocWeight M (h * t) - p * normAssocWeight M (h' * t)))
          (Ioi 0) :=
  Iff.rfl

/-- Logarithm-absorption condition (`logabsorb`):
`∃ A ≥ 1, ∃ B > 0, ∀ t > 0, ω_M(t) + log t ≤ ω_M(A t) + B`. -/
def HasAssocLogAbsorb (M : ℕ → ℝ) : Prop :=
  ∃ A ≥ (1 : ℝ), ∃ B > (0 : ℝ), ∀ t > (0 : ℝ),
    normAssocWeight M t + Real.log t ≤ normAssocWeight M (A * t) + B

theorem hasAssocLogAbsorb_def (M : ℕ → ℝ) :
    HasAssocLogAbsorb M =
      (∃ A ≥ (1 : ℝ), ∃ B > (0 : ℝ), ∀ t > (0 : ℝ),
        normAssocWeight M t + Real.log t ≤ normAssocWeight M (A * t) + B) := by
  rw [HasAssocLogAbsorb]

@[simp, grind =]
theorem hasAssocLogAbsorb_iff (M : ℕ → ℝ) :
    HasAssocLogAbsorb M ↔
      ∃ A ≥ (1 : ℝ), ∃ B > (0 : ℝ), ∀ t > (0 : ℝ),
        normAssocWeight M t + Real.log t ≤ normAssocWeight M (A * t) + B :=
  Iff.rfl

/-- Quadratic-logarithmic lower growth (`thirdcharpropequ`):
`liminf_{t → ∞} ω_M(t) / (log t)^2 > 0`. -/
noncomputable def HasAssocQuadLower (M : ℕ → ℝ) : Prop :=
  (0 : EReal) <
    Filter.liminf (fun t : ℝ ↦ ((normAssocWeight M t / (Real.log t) ^ 2 : ℝ) : EReal)) atTop

theorem hasAssocQuadLower_def (M : ℕ → ℝ) :
    HasAssocQuadLower M =
      ((0 : EReal) < Filter.liminf
        (fun t : ℝ ↦ ((normAssocWeight M t / (Real.log t) ^ 2 : ℝ) : EReal)) atTop) := by
  rw [HasAssocQuadLower]

@[simp, grind =]
theorem hasAssocQuadLower_iff (M : ℕ → ℝ) :
    HasAssocQuadLower M ↔
      (0 : EReal) <
        Filter.liminf (fun t : ℝ ↦ ((normAssocWeight M t / (Real.log t) ^ 2 : ℝ) : EReal)) atTop :=
  Iff.rfl

/-- Quadratic-logarithmic upper growth (`thirdcharpropequconv`):
`limsup_{t → ∞} ω_M(t) / (log t)^2 < +∞`. -/
noncomputable def HasAssocQuadUpper (M : ℕ → ℝ) : Prop :=
  Filter.limsup (fun t : ℝ ↦ ((normAssocWeight M t / (Real.log t) ^ 2 : ℝ) : EReal)) atTop < ⊤

theorem hasAssocQuadUpper_def (M : ℕ → ℝ) :
    HasAssocQuadUpper M =
      (Filter.limsup (fun t : ℝ ↦ ((normAssocWeight M t / (Real.log t) ^ 2 : ℝ) : EReal)) atTop <
        ⊤) := by
  rw [HasAssocQuadUpper]

@[simp, grind =]
theorem hasAssocQuadUpper_iff (M : ℕ → ℝ) :
    HasAssocQuadUpper M ↔
      Filter.limsup (fun t : ℝ ↦ ((normAssocWeight M t / (Real.log t) ^ 2 : ℝ) : EReal)) atTop <
        ⊤ :=
  Iff.rfl

/-- Logarithmic lower growth of the quotient counting function (`thirdcharprop` `(iii)`):
`liminf_{t → ∞} Σ_M(t) / log t > 0`. -/
noncomputable def HasQuotCountLogLower (M : ℕ → ℝ) : Prop :=
  (0 : EReal) <
    Filter.liminf (fun t : ℝ ↦ (((quotCount M t : ℝ) / Real.log t : ℝ) : EReal)) atTop

theorem hasQuotCountLogLower_def (M : ℕ → ℝ) :
    HasQuotCountLogLower M =
      ((0 : EReal) <
        Filter.liminf (fun t : ℝ ↦ (((quotCount M t : ℝ) / Real.log t : ℝ) : EReal)) atTop) := by
  rw [HasQuotCountLogLower]

@[simp, grind =]
theorem hasQuotCountLogLower_iff (M : ℕ → ℝ) :
    HasQuotCountLogLower M ↔
      (0 : EReal) <
        Filter.liminf (fun t : ℝ ↦ (((quotCount M t : ℝ) / Real.log t : ℝ) : EReal)) atTop :=
  Iff.rfl

/-- Logarithmic upper growth of the quotient counting function (`thirdcharprop` `(iv)`):
`limsup_{t → ∞} Σ_M(t) / log t < +∞`. -/
noncomputable def HasQuotCountLogUpper (M : ℕ → ℝ) : Prop :=
  Filter.limsup (fun t : ℝ ↦ (((quotCount M t : ℝ) / Real.log t : ℝ) : EReal)) atTop < ⊤

theorem hasQuotCountLogUpper_def (M : ℕ → ℝ) :
    HasQuotCountLogUpper M =
      (Filter.limsup (fun t : ℝ ↦ (((quotCount M t : ℝ) / Real.log t : ℝ) : EReal)) atTop < ⊤) := by
  rw [HasQuotCountLogUpper]

@[simp, grind =]
theorem hasQuotCountLogUpper_iff (M : ℕ → ℝ) :
    HasQuotCountLogUpper M ↔
      Filter.limsup (fun t : ℝ ↦ (((quotCount M t : ℝ) / Real.log t : ℝ) : EReal)) atTop < ⊤ :=
  Iff.rfl

/-! ### `q`-Gevrey sequences, asymptotic function relations, and non-quasianalyticity -/

/-- The `q`-Gevrey sequence `M^{(ℓ)}_j := ℓ^{j^2}` (`\eqref{qGevrey}`). -/
noncomputable def qGevreySeq (l : ℝ) (j : ℕ) : ℝ :=
  l ^ (j ^ 2)

@[simp, grind =]
theorem qGevreySeq_def (l : ℝ) (j : ℕ) : qGevreySeq l j = l ^ (j ^ 2) := by rw [qGevreySeq]

/-- Asymptotic dominance `σ ⪯ τ` (`τ(t) = O(σ(t))` as `t → +∞`, `\eqref{bigOrelation}`). -/
def FuncDom (sigma tau : ℝ → ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, tau t ≤ C * sigma t

theorem funcDom_def (sigma tau : ℝ → ℝ) :
    FuncDom sigma tau = (∃ C ≥ (1 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, tau t ≤ C * sigma t) := by
  rw [FuncDom]

@[simp, grind =]
theorem funcDom_iff (sigma tau : ℝ → ℝ) :
    FuncDom sigma tau ↔ ∃ C ≥ (1 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, tau t ≤ C * sigma t := Iff.rfl

/-- Asymptotic equivalence `σ ∼ τ` (`σ ⪯ τ` and `τ ⪯ σ`). -/
def FuncEquiv (sigma tau : ℝ → ℝ) : Prop :=
  FuncDom sigma tau ∧ FuncDom tau sigma

theorem funcEquiv_def (sigma tau : ℝ → ℝ) :
    FuncEquiv sigma tau = (FuncDom sigma tau ∧ FuncDom tau sigma) := by
  rw [FuncEquiv]

@[simp, grind =]
theorem funcEquiv_iff (sigma tau : ℝ → ℝ) :
    FuncEquiv sigma tau ↔ FuncDom sigma tau ∧ FuncDom tau sigma := Iff.rfl

/-- The formula `t ↦ max 0 ((log t)^2)` printed in Section 3.3 of the source paper. -/
noncomputable def omegaTwo (t : ℝ) : ℝ :=
  max 0 ((Real.log t) ^ 2)

@[simp, grind =]
theorem omegaTwo_def (t : ℝ) : omegaTwo t = max 0 ((Real.log t) ^ 2) := by rw [omegaTwo]

/-- The normalized logarithmic-square BMT weight `t ↦ (max 0 (log t))^2` (`bmtLogPowerWeight 2`). -/
noncomputable def omegaTwoNorm (t : ℝ) : ℝ :=
  bmtLogPowerWeight 2 t

@[simp, grind =]
theorem omegaTwoNorm_def (t : ℝ) : omegaTwoNorm t = bmtLogPowerWeight 2 t := by rw [omegaTwoNorm]

/-- Non-quasianalyticity (`nqadef`, `\eqref{nqadefequ}`): `∑_{j=1}^∞ 1 / M_j^{1/j} < +∞`. -/
noncomputable def IsNonQuasianalyticRoot (M : ℕ → ℝ) : Prop :=
  Summable fun j : ℕ ↦ ((M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹))⁻¹

theorem isNonQuasianalyticRoot_def (M : ℕ → ℝ) :
    IsNonQuasianalyticRoot M = Summable fun j : ℕ ↦ ((M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹))⁻¹ := by
  rw [IsNonQuasianalyticRoot]

@[simp, grind =]
theorem isNonQuasianalyticRoot_iff (M : ℕ → ℝ) :
    IsNonQuasianalyticRoot M ↔ Summable fun j : ℕ ↦ ((M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹))⁻¹ :=
  Iff.rfl

/-- Quasianalyticity in the sense of Definition 4.1 (`nqadef`): divergence of the root series. -/
noncomputable def IsQuasianalyticRoot (M : ℕ → ℝ) : Prop :=
  ¬ IsNonQuasianalyticRoot M

theorem isQuasianalyticRoot_def (M : ℕ → ℝ) :
    IsQuasianalyticRoot M = ¬ IsNonQuasianalyticRoot M := by
  rw [IsQuasianalyticRoot]

@[simp, grind =]
theorem isQuasianalyticRoot_iff (M : ℕ → ℝ) :
    IsQuasianalyticRoot M ↔ ¬ IsNonQuasianalyticRoot M := Iff.rfl

/-! ### Algebraic sequence operations and mixed stability predicates (Section 5) -/

/-- Pointwise sum `(M + N)_j := M_j + N_j` (Section 5.1 `(a)`). -/
def pointwiseAddSeq (M N : ℕ → ℝ) (j : ℕ) : ℝ :=
  M j + N j

@[simp, grind =]
theorem pointwiseAddSeq_def (M N : ℕ → ℝ) (j : ℕ) : pointwiseAddSeq M N j = M j + N j := by
  rw [pointwiseAddSeq]

/-- Pointwise product `(M · N)_j := M_j * N_j` (Section 5.1 `(b)`). -/
def pointwiseMulSeq (M N : ℕ → ℝ) (j : ℕ) : ℝ :=
  M j * N j

@[simp, grind =]
theorem pointwiseMulSeq_def (M N : ℕ → ℝ) (j : ℕ) : pointwiseMulSeq M N j = M j * N j := by
  rw [pointwiseMulSeq]

/-- Pointwise quotient `(M / N)_j := M_j / N_j` (Section 5.1 `(c)`). -/
noncomputable def pointwiseDivSeq (M N : ℕ → ℝ) (j : ℕ) : ℝ :=
  M j / N j

@[simp, grind =]
theorem pointwiseDivSeq_def (M N : ℕ → ℝ) (j : ℕ) : pointwiseDivSeq M N j = M j / N j := by
  rw [pointwiseDivSeq]

/-- Convolved sequence `(M ⋆ N)_j := min_{0 ≤ k ≤ j} M_k N_{j - k}` (Section 5.1 `(d)`). -/
noncomputable def convolveSeq (M N : ℕ → ℝ) (j : ℕ) : ℝ :=
  (Finset.range (j + 1)).inf' Finset.nonempty_range_add_one fun k ↦ M k * N (j - k)

@[simp, grind =]
theorem convolveSeq_def (M N : ℕ → ℝ) (j : ℕ) :
    convolveSeq M N j =
      (Finset.range (j + 1)).inf' Finset.nonempty_range_add_one fun k ↦ M k * N (j - k) := by
  rw [convolveSeq]

/-- Mixed quotient-difference condition (`\eqref{mudiffmix}`):
`∃ A ≥ 1, ∀ j ≥ 1, ν_{j+1} - μ_j ≤ A^j`. -/
def IsMixedQuotDiffBound (M N : ℕ → ℝ) : Prop :=
  ∃ A ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j → weightQuot N (j + 1) - weightQuot M j ≤ A ^ j

theorem isMixedQuotDiffBound_def (M N : ℕ → ℝ) :
    IsMixedQuotDiffBound M N =
      (∃ A ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j → weightQuot N (j + 1) - weightQuot M j ≤ A ^ j) := by
  rw [IsMixedQuotDiffBound]

@[simp, grind =]
theorem isMixedQuotDiffBound_iff (M N : ℕ → ℝ) :
    IsMixedQuotDiffBound M N ↔
      ∃ A ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j → weightQuot N (j + 1) - weightQuot M j ≤ A ^ j := Iff.rfl

/-- Mixed weighted quotient-difference series condition (`\eqref{newseriescondmix}`):
`∃ 0 < h < h', Summable (fun j ↦ (h / h') ^ (p * (j + 1)) * (ν_{j+2} - μ_{j+1}))`. -/
def HasMixedQuotSeriesBound (M N : ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ h h' : ℝ, 0 < h ∧ h < h' ∧
    Summable fun j : ℕ ↦
      (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot N (j + 2) - weightQuot M (j + 1))

theorem hasMixedQuotSeriesBound_def (M N : ℕ → ℝ) (p : ℝ) :
    HasMixedQuotSeriesBound M N p =
      (∃ h h' : ℝ, 0 < h ∧ h < h' ∧
        Summable fun j : ℕ ↦
          (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot N (j + 2) - weightQuot M (j + 1))) := by
  rw [HasMixedQuotSeriesBound]

@[simp, grind =]
theorem hasMixedQuotSeriesBound_iff (M N : ℕ → ℝ) (p : ℝ) :
    HasMixedQuotSeriesBound M N p ↔
      ∃ h h' : ℝ, 0 < h ∧ h < h' ∧
        Summable fun j : ℕ ↦
          (h / h') ^ (p * ((j + 1 : ℕ) : ℝ)) * (weightQuot N (j + 2) - weightQuot M (j + 1)) :=
  Iff.rfl

/-- Mixed root-sequence condition (Section 5.2 `(D)`):
`∃ A ≥ 1, ∀ j ≥ 1, M_{j+1}^{1/(j+1)} ≤ A * N_j^{1/j}`. -/
def IsMixedRootSeqDiffClosed (M N : ℕ → ℝ) : Prop :=
  ∃ A ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j →
    (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) ≤ A * (N j) ^ ((j : ℝ)⁻¹)

theorem isMixedRootSeqDiffClosed_def (M N : ℕ → ℝ) :
    IsMixedRootSeqDiffClosed M N =
      (∃ A ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j →
        (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) ≤ A * (N j) ^ ((j : ℝ)⁻¹)) := by
  rw [IsMixedRootSeqDiffClosed]

@[simp, grind =]
theorem isMixedRootSeqDiffClosed_iff (M N : ℕ → ℝ) :
    IsMixedRootSeqDiffClosed M N ↔
      ∃ A ≥ (1 : ℝ), ∀ j : ℕ, 1 ≤ j →
        (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) ≤ A * (N j) ^ ((j : ℝ)⁻¹) := Iff.rfl

/-- Mixed logarithm-absorption condition (Section 5.2 `(B)`):
`∃ A ≥ 1, ∃ B > 0, ∀ t > 0, ω_M(t) + log t ≤ ω_N(A t) + B`. -/
def HasMixedAssocLogAbsorb (M N : ℕ → ℝ) : Prop :=
  ∃ A ≥ (1 : ℝ), ∃ B > (0 : ℝ), ∀ t > (0 : ℝ),
    normAssocWeight M t + Real.log t ≤ normAssocWeight N (A * t) + B

theorem hasMixedAssocLogAbsorb_def (M N : ℕ → ℝ) :
    HasMixedAssocLogAbsorb M N =
      (∃ A ≥ (1 : ℝ), ∃ B > (0 : ℝ), ∀ t > (0 : ℝ),
        normAssocWeight M t + Real.log t ≤ normAssocWeight N (A * t) + B) := by
  rw [HasMixedAssocLogAbsorb]

@[simp, grind =]
theorem hasMixedAssocLogAbsorb_iff (M N : ℕ → ℝ) :
    HasMixedAssocLogAbsorb M N ↔
      ∃ A ≥ (1 : ℝ), ∃ B > (0 : ℝ), ∀ t > (0 : ℝ),
        normAssocWeight M t + Real.log t ≤ normAssocWeight N (A * t) + B :=
  Iff.rfl

/-- Mixed weighted `L^p` associated-function integrability condition (Section 5.2 `(G)`):
`∃ 0 < h < h', IntegrableOn (fun t ↦ exp (p * ω_N(h t) - p * ω_M(h' t))) (Ioi 0)`. -/
def HasMixedAssocIntegralBound (M N : ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ h h' : ℝ, 0 < h ∧ h < h' ∧
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (p * normAssocWeight N (h * t) - p * normAssocWeight M (h' * t)))
      (Ioi 0)

theorem hasMixedAssocIntegralBound_def (M N : ℕ → ℝ) (p : ℝ) :
    HasMixedAssocIntegralBound M N p =
      (∃ h h' : ℝ, 0 < h ∧ h < h' ∧
        IntegrableOn
          (fun t : ℝ ↦ Real.exp (p * normAssocWeight N (h * t) - p * normAssocWeight M (h' * t)))
          (Ioi 0)) := by
  rw [HasMixedAssocIntegralBound]

@[simp, grind =]
theorem hasMixedAssocIntegralBound_iff (M N : ℕ → ℝ) (p : ℝ) :
    HasMixedAssocIntegralBound M N p ↔
      ∃ h h' : ℝ, 0 < h ∧ h < h' ∧
        IntegrableOn
          (fun t : ℝ ↦ Real.exp (p * normAssocWeight N (h * t) - p * normAssocWeight M (h' * t)))
          (Ioi 0) :=
  Iff.rfl

/-! ### Elementary root-limit lemmas and Lemma 2.1 (`dctrivial`) -/

/-- `M_ι > 0` is equivalent to `∃ ε > 0, ∀ j ≥ 1, ε ≤ M_j^{1/j}` for positive `M`. -/
theorem lowerRootLim_pos_iff {M : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j) :
    (0 : EReal) < lowerRootLim M ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ j : ℕ, 1 ≤ j → ε ≤ (M j) ^ ((j : ℝ)⁻¹) := by
  have hdiv_iff :
      (∃ ε : ℝ, 0 < ε ∧ ∀ j : ℕ, 1 ≤ j → ε ≤ (M j / M 0) ^ ((j : ℝ)⁻¹)) ↔
        (∃ ε : ℝ, 0 < ε ∧ ∀ j : ℕ, 1 ≤ j → ε ≤ (M j) ^ ((j : ℝ)⁻¹)) := by
    have h0 : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv1 : Tendsto (fun j : ℕ ↦ (M 0) ^ ((j : ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.rpow_zero] using
        (Real.continuousAt_const_rpow (hM 0).ne').tendsto.comp h0
    have hinv2 : Tendsto (fun j : ℕ ↦ (M 0)⁻¹ ^ ((j : ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.rpow_zero] using
        (Real.continuousAt_const_rpow (inv_pos.mpr (hM 0)).ne').tendsto.comp h0
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (hinv1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hinv2.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    constructor
    · rintro ⟨ε, hε, hle⟩
      have hS1 : (Finset.Icc 1 (max N₁ 1)).Nonempty :=
        Finset.nonempty_Icc.mpr (le_max_right N₁ 1)
      let δ1 := min (1 / 2 : ℝ) (Finset.inf' (Finset.Icc 1 (max N₁ 1)) hS1
        fun j ↦ (M 0) ^ ((j : ℝ)⁻¹))
      have hδ1 : 0 < δ1 := by
        refine lt_min (by norm_num) ?_
        rw [Finset.lt_inf'_iff]
        intro j _; exact Real.rpow_pos_of_pos (hM 0) _
      refine ⟨ε * δ1, mul_pos hε hδ1, fun j hj ↦ ?_⟩
      have hsplit : (M j) ^ ((j : ℝ)⁻¹) = (M j / M 0) ^ ((j : ℝ)⁻¹) * (M 0) ^ ((j : ℝ)⁻¹) := by
        rw [← Real.mul_rpow (div_nonneg (hM j).le (hM 0).le) (hM 0).le,
          div_mul_cancel₀ _ (hM 0).ne']
      have hM0_ge : δ1 ≤ (M 0) ^ ((j : ℝ)⁻¹) := by
        by_cases hjN : N₁ ≤ j
        · exact (min_le_left _ _).trans (hN₁ j hjN).le
        · refine (min_le_right _ _).trans (Finset.inf'_le _ ?_)
          exact Finset.mem_Icc.mpr ⟨hj, le_trans (Nat.le_of_not_ge hjN) (le_max_left _ _)⟩
      rw [hsplit]
      exact mul_le_mul (hle j hj) hM0_ge hδ1.le
        (Real.rpow_nonneg (div_nonneg (hM j).le (hM 0).le) _)
    · rintro ⟨ε, hε, hle⟩
      have hS2 : (Finset.Icc 1 (max N₂ 1)).Nonempty :=
        Finset.nonempty_Icc.mpr (le_max_right N₂ 1)
      let δ2 := min (1 / 2 : ℝ) (Finset.inf' (Finset.Icc 1 (max N₂ 1)) hS2
        fun j ↦ (M 0)⁻¹ ^ ((j : ℝ)⁻¹))
      have hδ2 : 0 < δ2 := by
        refine lt_min (by norm_num) ?_
        rw [Finset.lt_inf'_iff]
        intro j _; exact Real.rpow_pos_of_pos (inv_pos.mpr (hM 0)) _
      refine ⟨ε * δ2, mul_pos hε hδ2, fun j hj ↦ ?_⟩
      have hsplit : (M j / M 0) ^ ((j : ℝ)⁻¹) =
          (M j) ^ ((j : ℝ)⁻¹) * (M 0)⁻¹ ^ ((j : ℝ)⁻¹) := by
        rw [div_eq_mul_inv, Real.mul_rpow (hM j).le (inv_pos.mpr (hM 0)).le]
      have hM0_ge : δ2 ≤ (M 0)⁻¹ ^ ((j : ℝ)⁻¹) := by
        by_cases hjN : N₂ ≤ j
        · exact (min_le_left _ _).trans (hN₂ j hjN).le
        · refine (min_le_right _ _).trans (Finset.inf'_le _ ?_)
          exact Finset.mem_Icc.mpr ⟨hj, le_trans (Nat.le_of_not_ge hjN) (le_max_left _ _)⟩
      rw [hsplit]
      exact mul_le_mul (hle j hj) hM0_ge hδ2.le (Real.rpow_nonneg (hM j).le _)
  rw [← hdiv_iff, lowerRootLim_def]
  constructor
  · intro h0
    obtain ⟨y, hy0, hylt⟩ := EReal.exists_between_coe_real h0
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hylt)
    let S := Finset.Icc 1 (N + 1)
    have hS : S.Nonempty := Finset.nonempty_Icc.mpr (by omega)
    let δ := min y (S.inf' hS fun j ↦ (M j / M 0) ^ ((j : ℝ)⁻¹))
    have hδ : 0 < δ := by
      refine lt_min (EReal.coe_pos.mp hy0) ?_
      rw [Finset.lt_inf'_iff]
      intro j _; exact Real.rpow_pos_of_pos (div_pos (hM j) (hM 0)) _
    refine ⟨δ, hδ, fun j hj ↦ ?_⟩
    by_cases hjN : N + 1 ≤ j
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 :=
        ⟨j - 1, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
      have hk : y < (M (k + 1) / M 0) ^ (((k + 1 : ℕ) : ℝ)⁻¹) :=
        EReal.coe_lt_coe_iff.mp (hN k (by omega))
      exact (min_le_left _ _).trans hk.le
    · refine (min_le_right _ _).trans (Finset.inf'_le _ ?_)
      exact Finset.mem_Icc.mpr ⟨hj, by omega⟩
  · rintro ⟨ε, hε, hle⟩
    have hev : ∀ᶠ j : ℕ in atTop,
        ((ε : ℝ) : EReal) ≤ (((M (j + 1) / M 0) ^ (((j + 1 : ℕ) : ℝ)⁻¹) : ℝ) : EReal) :=
      Eventually.of_forall fun j ↦ EReal.coe_le_coe_iff.mpr (hle (j + 1) (Nat.succ_pos j))
    exact lt_of_lt_of_le (EReal.coe_pos.mpr hε) (Filter.le_liminf_of_le (by isBoundedDefault) hev)

/-- `M_ι = +∞` is equivalent to `IsProperWeight M` for positive `M`. -/
theorem lowerRootLim_eq_top_iff {M : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j) :
    lowerRootLim M = ⊤ ↔ IsProperWeight M := by
  rw [← isProperWeight_div_zero_iff hM, isProperWeight_iff, lowerRootLim_def,
    Filter.tendsto_atTop_atTop]
  constructor
  · intro h b
    have hlt : ((max b 1 : ℝ) : EReal) <
        Filter.liminf (fun j : ℕ ↦ (((M (j + 1) / M 0) ^ (((j + 1 : ℕ) : ℝ)⁻¹) : ℝ) : EReal))
          atTop := h ▸ EReal.coe_lt_top _
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hlt)
    refine ⟨N + 1, fun j hj ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have hk := EReal.coe_lt_coe_iff.mp (hN k (by omega))
    exact (le_max_left b 1).trans hk.le
  · intro h
    refine eq_top_iff.mpr (le_of_forall_lt fun y hy ↦ ?_)
    induction y using EReal.rec with
    | bot =>
      exact lt_of_lt_of_le (EReal.bot_lt_coe 0)
        (Filter.le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun j ↦
          EReal.coe_nonneg.mpr (Real.rpow_nonneg (div_nonneg (hM (j + 1)).le (hM 0).le) _)))
    | coe r =>
      obtain ⟨N, hN⟩ := h (max r 1 + 1)
      have h1 : ((max r 1 + 1 : ℝ) : EReal) ≤
          Filter.liminf (fun j : ℕ ↦ (((M (j + 1) / M 0) ^ (((j + 1 : ℕ) : ℝ)⁻¹) : ℝ) : EReal))
            atTop := by
        refine Filter.le_liminf_of_le (by isBoundedDefault)
          (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
        exact EReal.coe_le_coe_iff.mpr (hN (k + 1) (by omega))
      exact lt_of_lt_of_le
        (EReal.coe_lt_coe_iff.mpr (lt_of_le_of_lt (le_max_left r 1) (lt_add_one _))) h1
    | top => exact False.elim (lt_irrefl _ hy)

/-- `M_σ < +∞` is equivalent to `∃ C ≥ 1, ∀ j, M_j ≤ C^{j+1}` for positive `M`. -/
theorem upperRootLim_lt_top_iff {M : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j) :
    upperRootLim M < ⊤ ↔ ∃ C ≥ (1 : ℝ), ∀ j : ℕ, M j ≤ C ^ (j + 1) := by
  rw [upperRootLim_def]
  constructor
  · intro htop
    obtain ⟨B, hB_lt, _⟩ := EReal.exists_between_coe_real htop
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hB_lt)
    let S := Finset.Icc 1 (N + 1)
    have hS : S.Nonempty := Finset.nonempty_Icc.mpr (by omega)
    let C₀ := max 1 (max B (S.sup' hS fun j ↦ (M j / M 0) ^ ((j : ℝ)⁻¹)))
    have hC₀1 : 1 ≤ C₀ := le_max_left _ _
    have hC₀0 : 0 ≤ C₀ := by positivity
    let C := max C₀ (M 0)
    have hC1 : 1 ≤ C := hC₀1.trans (le_max_left _ _)
    refine ⟨C, hC1, fun j ↦ ?_⟩
    by_cases hj0 : j = 0
    · subst hj0; simpa only [zero_add, pow_one] using le_max_right C₀ (M 0)
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hroot : (M j / M 0) ^ ((j : ℝ)⁻¹) ≤ C₀ := by
        by_cases hjN : N + 1 ≤ j
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 :=
            ⟨j - 1, (Nat.succ_pred_eq_of_pos hj1).symm⟩
          have hk := EReal.coe_lt_coe_iff.mp (hN k (by omega))
          exact hk.le.trans ((le_max_left _ _).trans (le_max_right _ _))
        · refine (Finset.le_sup' (fun i ↦ (M i / M 0) ^ ((i : ℝ)⁻¹)) ?_).trans
            ((le_max_right _ _).trans (le_max_right _ _))
          exact Finset.mem_Icc.mpr ⟨hj1, by omega⟩
      have hpow_div : M j / M 0 ≤ C₀ ^ j := by
        calc M j / M 0 = ((M j / M 0) ^ ((j : ℝ)⁻¹)) ^ (j : ℝ) := by
              rw [← Real.rpow_mul (div_nonneg (hM j).le (hM 0).le),
                inv_mul_cancel₀ (Nat.cast_pos.mpr hj1).ne', Real.rpow_one]
          _ ≤ C₀ ^ (j : ℝ) := Real.rpow_le_rpow
              (Real.rpow_nonneg (div_nonneg (hM j).le (hM 0).le) _) hroot (Nat.cast_nonneg j)
          _ = C₀ ^ j := Real.rpow_natCast C₀ j
      have hMj : M j ≤ M 0 * C₀ ^ j :=
        ((div_le_iff₀ (hM 0)).mp hpow_div).trans_eq (mul_comm _ _)
      calc M j ≤ M 0 * C₀ ^ j := hMj
        _ ≤ C * C ^ j := mul_le_mul (le_max_right _ _)
            (pow_le_pow_left₀ hC₀0 (le_max_left _ _) j) (pow_nonneg hC₀0 j) (by positivity)
        _ = C ^ (j + 1) := by rw [pow_succ']
  · rintro ⟨C, hC1, hC⟩
    have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
    let B := max (C ^ 2 / M 0) (C ^ 2)
    have hle : Filter.limsup
        (fun j : ℕ ↦ (((M (j + 1) / M 0) ^ (((j + 1 : ℕ) : ℝ)⁻¹) : ℝ) : EReal)) atTop ≤
        (B : EReal) := by
      refine Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun j ↦ ?_)
      refine EReal.coe_le_coe_iff.mpr ?_
      have hCj : M (j + 1) ≤ (C ^ 2) ^ (j + 1) := by
        refine (hC (j + 1)).trans ?_
        rw [← pow_mul]
        exact pow_le_pow_right₀ hC1 (by omega)
      have hdiv : M (j + 1) / M 0 ≤ (C ^ 2) ^ (j + 1) / M 0 :=
        div_le_div_of_nonneg_right hCj (hM 0).le
      have hsub : (C ^ 2) ^ (j + 1) / M 0 ≤ B ^ (j + 1) := by
        have h1 : (C ^ 2) ^ (j + 1) / M 0 = (C ^ 2 / M 0) * (C ^ 2) ^ j := by
          rw [pow_succ', mul_div_assoc]; ring
        have hCsq_nn : 0 ≤ C ^ 2 := sq_nonneg C
        rw [h1, pow_succ' B j]
        exact mul_le_mul (le_max_left _ _)
          (pow_le_pow_left₀ hCsq_nn (le_max_right _ _) j) (pow_nonneg hCsq_nn j) (by positivity)
      calc (M (j + 1) / M 0) ^ (((j + 1 : ℕ) : ℝ)⁻¹)
          ≤ (B ^ (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) :=
            Real.rpow_le_rpow (div_nonneg (hM (j + 1)).le (hM 0).le) (hdiv.trans hsub)
              (by positivity)
        _ = B := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_inv_cancel₀ (Nat.cast_pos.mpr (Nat.succ_pos j)).ne', Real.rpow_one]
    exact lt_of_le_of_lt hle (EReal.coe_lt_top B)

/-- For any positive log-convex sequence `M`, `M_ι > 0`. -/
theorem lowerRootLim_pos_of_isLogConvexWeight {M : ℕ → ℝ} (hM : IsLogConvexWeight M) :
    (0 : EReal) < lowerRootLim M :=
  (lowerRootLim_pos_iff hM.pos).mpr hM.exists_rpow_pos_lower

/-- For any positive log-convex sequence `M`, `M_ι = M_σ` (Section 2, p. 4). -/
theorem lowerRootLim_eq_upperRootLim_of_isLogConvexWeight {M : ℕ → ℝ} (hM : IsLogConvexWeight M) :
    lowerRootLim M = upperRootLim M := by
  let M' : ℕ → ℝ := fun j ↦ M j / M 0
  have hM' : IsLogConvexWeight M' := hM.div_zero_isLogConvexWeight
  have hM'0 : M' 0 = 1 := div_self (hM.ne_zero 0)
  have hmono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      (M a / M 0) ^ ((a : ℝ)⁻¹) ≤ (M b / M 0) ^ ((b : ℝ)⁻¹) := by
    intro a b ha hab
    have hpow_le : (M' a) ^ b ≤ (M' b) ^ a := by
      have ha_prod := hM'.prod_weightQuot a
      have hb_prod := hM'.prod_weightQuot b
      rw [hM'0, one_mul] at ha_prod hb_prod
      rw [← ha_prod, ← hb_prod]
      have hsplit : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
        ext i; simp; omega
      have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) :=
        Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega
      have hpow_b : (∏ i ∈ Finset.Icc 1 a, weightQuot M' i) ^ b =
          (∏ i ∈ Finset.Icc 1 a, weightQuot M' i) ^ a *
            (∏ i ∈ Finset.Icc 1 a, weightQuot M' i) ^ (b - a) := by
        rw [← pow_add, Nat.add_sub_of_le hab]
      rw [hsplit, Finset.prod_union hdisj, mul_pow, hpow_b]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Finset.prod_nonneg fun i _ ↦
        (hM'.weightQuot_pos i).le) a)
      have hub : ∏ i ∈ Finset.Icc 1 a, weightQuot M' i ≤ (weightQuot M' a) ^ a := by
        calc ∏ i ∈ Finset.Icc 1 a, weightQuot M' i
            ≤ ∏ _i ∈ Finset.Icc 1 a, weightQuot M' a :=
              Finset.prod_le_prod₀ (fun i _ ↦ (hM'.weightQuot_pos i).le)
                fun i hi ↦ hM'.weightQuot_mono (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
          _ = (weightQuot M' a) ^ a := by rw [Finset.prod_const, Nat.card_Icc]; simp
      have hlb : (weightQuot M' a) ^ (b - a) ≤ ∏ i ∈ Finset.Icc (a + 1) b, weightQuot M' i := by
        calc (weightQuot M' a) ^ (b - a)
            = ∏ _i ∈ Finset.Icc (a + 1) b, weightQuot M' a := by
              rw [Finset.prod_const, Nat.card_Icc, show b + 1 - (a + 1) = b - a by omega]
          _ ≤ ∏ i ∈ Finset.Icc (a + 1) b, weightQuot M' i :=
              Finset.prod_le_prod₀ (fun _ _ ↦ (hM'.weightQuot_pos a).le)
                fun i hi ↦ hM'.weightQuot_mono ha (by have := (Finset.mem_Icc.mp hi).1; omega)
      calc (∏ i ∈ Finset.Icc 1 a, weightQuot M' i) ^ (b - a)
          ≤ ((weightQuot M' a) ^ a) ^ (b - a) :=
            pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ (hM'.weightQuot_pos i).le) hub _
        _ = ((weightQuot M' a) ^ (b - a)) ^ a := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (∏ i ∈ Finset.Icc (a + 1) b, weightQuot M' i) ^ a :=
            pow_le_pow_left₀ (pow_nonneg (hM'.weightQuot_pos a).le _) hlb _
    have hab_pos : (0 : ℝ) < (a : ℝ) * (b : ℝ) :=
      mul_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr (ha.trans hab))
    have h1 := Real.rpow_le_rpow (pow_nonneg (hM'.pos a).le b) hpow_le (inv_nonneg.mpr hab_pos.le)
    have hlhs : ((M' a) ^ b) ^ (((a : ℝ) * (b : ℝ))⁻¹) = (M' a) ^ ((a : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hM'.pos a).le, mul_inv_rev, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_pos.mpr (ha.trans hab)).ne', one_mul]
    have hrhs : ((M' b) ^ a) ^ (((a : ℝ) * (b : ℝ))⁻¹) = (M' b) ^ ((b : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hM'.pos b).le, mul_inv_rev,
        mul_comm ((b : ℝ)⁻¹), ← mul_assoc, mul_inv_cancel₀ (Nat.cast_pos.mpr ha).ne', one_mul]
    rw [hlhs, hrhs] at h1
    exact h1
  let u : ℕ → EReal :=
    fun j ↦ (((M (j + 1) / M 0) ^ (((j + 1 : ℕ) : ℝ)⁻¹) : ℝ) : EReal)
  have hu_mono : Monotone u :=
    fun a b hab ↦ EReal.coe_le_coe_iff.mpr (hmono (Nat.succ_pos a) (Nat.succ_le_succ hab))
  rw [lowerRootLim_def, upperRootLim_def]
  refine le_antisymm (Filter.liminf_le_limsup (by isBoundedDefault)) ?_
  refine Filter.limsup_le_iSup.trans (iSup_le fun n ↦ ?_)
  exact Filter.le_liminf_of_le (by isBoundedDefault)
    (eventually_atTop.mpr ⟨n, fun k hk ↦ hu_mono hk⟩)

/-- Lemma 2.1 `(i)` (`dctrivial`): if `0 < M_ι ≤ M_σ < +∞`, then `M` is equivalent to the
constant sequence `1` and satisfies `(dc)`, `dcMandelbrojt`, and `rootaincr`. -/
theorem dctrivial_of_rootLim_bounds {M : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j)
    (hlo : (0 : EReal) < lowerRootLim M) (hhi : upperRootLim M < ⊤) :
    WeightEquiv M (fun _ ↦ 1) ∧
      IsDiffStable M ∧ IsMandelbrojtDiffClosed M ∧ IsRootSeqDiffClosed M := by
  obtain ⟨ε, hε, hε_le⟩ := (lowerRootLim_pos_iff hM).mp hlo
  obtain ⟨C, hC1, hC_le⟩ := (upperRootLim_lt_top_iff hM).mp hhi
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  let B : ℝ := max (max (ε⁻¹) (M 0)⁻¹) 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hB_bound : ∀ j : ℕ, 1 ≤ B ^ (j + 1) * M j := fun j ↦ by
    by_cases hj0 : j = 0
    · subst hj0
      have hM0_inv : (M 0)⁻¹ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
      have h1 : 1 ≤ B * M 0 := by
        rw [← inv_le_iff_one_le_mul₀ (hM 0)]
        exact hM0_inv
      simpa only [zero_add, pow_one] using h1
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hε_inv : ε⁻¹ ≤ B := (le_max_left _ _).trans (le_max_left _ _)
      have hpow : ε ^ j ≤ M j := by
        calc ε ^ j = ε ^ (j : ℝ) := (Real.rpow_natCast ε j).symm
          _ ≤ ((M j) ^ ((j : ℝ)⁻¹)) ^ (j : ℝ) :=
              Real.rpow_le_rpow hε.le (hε_le j hj1) (Nat.cast_nonneg j)
          _ = M j := by
              rw [← Real.rpow_mul (hM j).le, inv_mul_cancel₀ (Nat.cast_pos.mpr hj1).ne',
                Real.rpow_one]
      have h1 : 1 ≤ (ε⁻¹) ^ j * M j := by
        rw [inv_pow, inv_mul_eq_div, one_le_div (pow_pos hε j)]
        exact hpow
      calc (1 : ℝ) ≤ (ε⁻¹) ^ j * M j := h1
        _ ≤ B ^ j * M j := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (inv_pos.mpr hε).le hε_inv j) (hM j).le
        _ ≤ B ^ (j + 1) * M j := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hB1 (Nat.le_succ j)) (hM j).le
  have hdom1 : WeightDom M (fun _ ↦ 1) :=
    (weightDom_iff M (fun _ ↦ 1)).mpr ⟨C, hC1, fun j ↦ by simpa only [mul_one] using hC_le j⟩
  have hdom2 : WeightDom (fun _ ↦ 1) M :=
    (weightDom_iff (fun _ ↦ 1) M).mpr ⟨B, hB1, hB_bound⟩
  have heq : WeightEquiv M (fun _ ↦ 1) :=
    (weightEquiv_iff M (fun _ ↦ 1)).mpr ⟨hdom1, hdom2⟩
  let D : ℝ := C ^ 2 * B
  have hD1 : 1 ≤ D := by
    have hCsq1 : 1 ≤ C ^ 2 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le hCsq1 hB1
  have hdc : IsDiffStable M := by
    refine (isDiffStable_iff M).mpr ⟨D, hD1, fun j ↦ ?_⟩
    have h1 : M (j + 1) ≤ C ^ (j + 2) := hC_le (j + 1)
    have h2 : 1 ≤ B ^ (j + 1) * M j := hB_bound j
    calc M (j + 1) ≤ C ^ (j + 2) * 1 := by simpa only [mul_one] using h1
      _ ≤ C ^ (j + 2) * (B ^ (j + 1) * M j) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hC_pos.le _)
      _ ≤ (C ^ 2) ^ (j + 1) * (B ^ (j + 1) * M j) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hB_pos.le _) (hM j).le)
          rw [← pow_mul]
          exact pow_le_pow_right₀ hC1 (by omega)
      _ = (C ^ 2 * B) ^ (j + 1) * M j := by rw [mul_pow, ← mul_assoc]
  have hmand : IsMandelbrojtDiffClosed M := by
    refine ⟨C, hC1, fun j ↦ (hC_le j).trans ?_⟩
    exact pow_le_pow_right₀ hC1 (by nlinarith)
  have hroot : IsRootSeqDiffClosed M := by
    refine ⟨C ^ 2 * B, hD1, fun j hj ↦ ?_⟩
    have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
    have hM_j1 : (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) ≤ C ^ 2 := by
      have hstep : C ^ (j + 2) ≤ (C ^ 2) ^ (j + 1) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hC1 (by omega)
      calc (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹)
          ≤ ((C ^ 2) ^ (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) :=
            Real.rpow_le_rpow (hM (j + 1)).le ((hC_le (j + 1)).trans hstep) (by positivity)
        _ = C ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (pow_nonneg hC_pos.le 2),
              mul_inv_cancel₀ (Nat.cast_pos.mpr hj1).ne', Real.rpow_one]
    have h1_le : 1 ≤ B * (M j) ^ ((j : ℝ)⁻¹) := by
      calc (1 : ℝ) = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
        _ ≤ B * (M j) ^ ((j : ℝ)⁻¹) :=
            mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) (hε_le j hj) hε.le hB_pos.le
    calc (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹)
        ≤ C ^ 2 * 1 := by simpa only [mul_one] using hM_j1
      _ ≤ C ^ 2 * (B * (M j) ^ ((j : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = (C ^ 2 * B) * (M j) ^ ((j : ℝ)⁻¹) := by ring
  exact ⟨heq, hdc, hmand, hroot⟩

/-- Lemma 2.1 `(ii)` (`dctrivial`): if `M` is log-convex and not proper (`¬ IsProperWeight M`),
then `0 < M_ι = M_σ < +∞` and `(dc)`, `dcMandelbrojt`, and `rootaincr` hold. -/
theorem dctrivial_of_logConvex_not_proper {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hnot : ¬ IsProperWeight M) :
    (0 : EReal) < lowerRootLim M ∧ lowerRootLim M = upperRootLim M ∧ upperRootLim M < ⊤ ∧
      IsDiffStable M ∧ IsMandelbrojtDiffClosed M ∧ IsRootSeqDiffClosed M := by
  have hlo : (0 : EReal) < lowerRootLim M := lowerRootLim_pos_of_isLogConvexWeight hM
  have heq_lim : lowerRootLim M = upperRootLim M :=
    lowerRootLim_eq_upperRootLim_of_isLogConvexWeight hM
  have hlt_top : lowerRootLim M < ⊤ := lt_of_le_of_ne le_top fun htop ↦
    hnot ((lowerRootLim_eq_top_iff hM.pos).mp htop)
  have hhi : upperRootLim M < ⊤ := heq_lim ▸ hlt_top
  obtain ⟨_, hdc, hmand, hroot⟩ := dctrivial_of_rootLim_bounds hM.pos hlo hhi
  exact ⟨hlo, heq_lim, hhi, hdc, hmand, hroot⟩

end

end Papers.arxiv_2610_06868
