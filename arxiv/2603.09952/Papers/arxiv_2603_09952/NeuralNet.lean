module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihan Xu, Jiajin Li, Yiping Lu, "On the
   Width Scaling of Neural Optimizers Under Matrix Operator Norms I: Row/Column Normalization
   and Hyperparameter Transfer", arXiv:2603.09952 (v1), https://arxiv.org/abs/2603.09952.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2603_09952.OperatorNorms

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Feedforward Neural Network Architecture and Fréchet Calculus (`arXiv:2603.09952v1`)

Formalization of the `K`-layer (`K = h + 2`) feedforward neural network, the
block-normed parameter space `NetWeights p q h d w` carrying the exact block norm
`\label{eq:block_norm}`, the bounded parameter ball `weightBall p q h d w C` (`Ω_C`), `C^2`
regularity under standard Lean axioms, exact first- and second-order directional Fréchet
derivative recursions, and width-independent forward and first-order bounds.

## Main declarations

- `HasBoundedActivationDeriv`, `HasBoundedLossDeriv`: standing derivative-bound predicates.
- `NetWeights`, `weightBall`, `convex_weightBall`, `norm_netWeights_le_iff`: block-normed
  parameter space and bounded parameter set `Ω_C`.
- `NetWeights.w₁`, `NetWeights.wMid`, `NetWeights.wLast`, `NetWeights.b₁`, `NetWeights.bMid`,
  `NetWeights.bLast`: layer-weight and bias projections.
- `preActHidden`, `actHidden`, `preActLast`, `evalNet`, `netLoss`: forward pass of a
  `K = h + 2`-layer neural network.
- `contDiff_actHidden`, `contDiff_evalNet`, `contDiff_netLoss`: `C^2` regularity.
- `dPreActHidden_zero_eq`, `dPreActHidden_succ_eq`, `dActHidden_eq`, `fderiv_preActLast_apply`,
  `fderiv_evalNet_apply`, `fderiv_netLoss_apply`: exact first-order Fréchet derivative recursion.
- `d2PreActHidden_zero_eq`, `d2PreActHidden_succ_eq`, `d2ActHidden_eq`,
  `fderiv2_preActLast_apply`, `fderiv2_evalNet_apply`, `fderiv2_netLoss_apply`: exact
  second-order Fréchet derivative recursion.
- `forwardBound`, `norm_actHidden_le`, `dActBound`, `norm_dActHidden_le`,
  `evalDerivBound`, `abs_fderiv_evalNet_le`: width-independent forward and first-order bounds.

## Source correspondence

- `\label{def:nn}`: `NetWeights`, `preActHidden`, `actHidden`, `preActLast`, `evalNet`, `netLoss`
- `\label{assump:boundedderivativeactivation}`: `HasBoundedActivationDeriv`
- `\label{assump:boundedderivativeloss}`: `HasBoundedLossDeriv`
- `\label{eq:block_norm}`: `NetWeights`, `norm_netWeights_le_iff`, `weightBall`
- `\label{eq:yi-rec}`: `forwardBound`, `norm_actHidden_le`
- `\label{eq:first_deri}`: `dPreActHidden_zero_eq`, `dPreActHidden_succ_eq`, `dActHidden_eq`,
  `fderiv_preActLast_apply`, `fderiv_evalNet_apply`, `fderiv_netLoss_apply`, `norm_dActHidden_le`,
  `abs_fderiv_evalNet_le`

## Formalization Notes

None in this module (forward and first-order bounds record explicit dependence on `|σ(0)|` and
`‖x‖_1`; see `README.md#formalization-notes` for Theorems `\label{thm:width-lip}` and
`\label{theorem:Lsmooth}`).
-/

public section

open Filter Finset Matrix
open scoped ENNReal

namespace Papers.arxiv_2603_09952

section Assumptions

/-- Standing `C^2` regularity and first/second derivative bounds for an activation function `σ`. -/
def HasBoundedActivationDeriv (σ : ℝ → ℝ) (Lσ Mσ : ℝ) : Prop :=
  ContDiff ℝ 2 σ ∧ 0 < Lσ ∧ 0 < Mσ ∧
    (∀ z : ℝ, |deriv σ z| ≤ Lσ) ∧ (∀ z : ℝ, |deriv (deriv σ) z| ≤ Mσ)

/-- Unfolding equation for `HasBoundedActivationDeriv`. -/
theorem hasBoundedActivationDeriv_def (σ : ℝ → ℝ) (Lσ Mσ : ℝ) :
    HasBoundedActivationDeriv σ Lσ Mσ =
      (ContDiff ℝ 2 σ ∧ 0 < Lσ ∧ 0 < Mσ ∧
        (∀ z : ℝ, |deriv σ z| ≤ Lσ) ∧ (∀ z : ℝ, |deriv (deriv σ) z| ≤ Mσ)) := by rfl

@[simp, grind =]
theorem hasBoundedActivationDeriv_iff {σ : ℝ → ℝ} {Lσ Mσ : ℝ} :
    HasBoundedActivationDeriv σ Lσ Mσ ↔
      ContDiff ℝ 2 σ ∧ 0 < Lσ ∧ 0 < Mσ ∧
        (∀ z : ℝ, |deriv σ z| ≤ Lσ) ∧ (∀ z : ℝ, |deriv (deriv σ) z| ≤ Mσ) := by rfl

/-- Standing `C^2` regularity and first/second derivative bounds for a scalar loss function
`loss`. -/
def HasBoundedLossDeriv (loss : ℝ → ℝ) (LJ MJ : ℝ) : Prop :=
  ContDiff ℝ 2 loss ∧ 0 < LJ ∧ 0 < MJ ∧
    (∀ z : ℝ, |deriv loss z| ≤ LJ) ∧ (∀ z : ℝ, |deriv (deriv loss) z| ≤ MJ)

/-- Unfolding equation for `HasBoundedLossDeriv`. -/
theorem hasBoundedLossDeriv_def (loss : ℝ → ℝ) (LJ MJ : ℝ) :
    HasBoundedLossDeriv loss LJ MJ =
      (ContDiff ℝ 2 loss ∧ 0 < LJ ∧ 0 < MJ ∧
        (∀ z : ℝ, |deriv loss z| ≤ LJ) ∧ (∀ z : ℝ, |deriv (deriv loss) z| ≤ MJ)) := by rfl

@[simp, grind =]
theorem hasBoundedLossDeriv_iff {loss : ℝ → ℝ} {LJ MJ : ℝ} :
    HasBoundedLossDeriv loss LJ MJ ↔
      ContDiff ℝ 2 loss ∧ 0 < LJ ∧ 0 < MJ ∧
        (∀ z : ℝ, |deriv loss z| ≤ LJ) ∧ (∀ z : ℝ, |deriv (deriv loss) z| ≤ MJ) := by rfl

end Assumptions

section ParameterSpace

/-- Parameter space `Θ = (W₁, W₂, ..., W_{K-1}, W_K, b₁, ..., b_{K-1}, b_K)` of a
`K = h + 2`-layer feedforward neural network endowed with the exact block norm
`\label{eq:block_norm}`:
`max { ‖W₁‖_{1 → (q, mean)}, max_i ‖W_i‖_{(p, mean) → (q, mean)},`
`‖W_K‖_{(p, mean) → ∞}, max_i ‖b_i‖_∞ }`. -/
abbrev NetWeights (p q : ℝ≥0∞) (h d w : ℕ) : Type :=
  (LpToMeanMatrix 1 q w d × (Fin h → MeanMatrix p q w w) × MeanMatrix p ⊤ 1 w) ×
    ((Fin w → ℝ) × (Fin h → (Fin w → ℝ)) × ℝ)

namespace NetWeights

/-- First-layer weight matrix `W₁ ∈ ℝ^{w × d}`. -/
def w₁ {p q : ℝ≥0∞} {h d w : ℕ} (Θ : NetWeights p q h d w) : Matrix (Fin w) (Fin d) ℝ :=
  Θ.1.1.toMatrix

/-- Intermediate hidden-layer weight matrices `W_{i+2} ∈ ℝ^{w × w}` for `i : Fin h`. -/
def wMid {p q : ℝ≥0∞} {h d w : ℕ} (Θ : NetWeights p q h d w) (i : Fin h) :
    Matrix (Fin w) (Fin w) ℝ :=
  (Θ.1.2.1 i).toMatrix

/-- Output-layer weight matrix `W_K ∈ ℝ^{1 × w}`. -/
def wLast {p q : ℝ≥0∞} {h d w : ℕ} (Θ : NetWeights p q h d w) : Matrix (Fin 1) (Fin w) ℝ :=
  Θ.1.2.2.toMatrix

/-- First-layer bias vector `b₁ ∈ ℝ^w`. -/
def b₁ {p q : ℝ≥0∞} {h d w : ℕ} (Θ : NetWeights p q h d w) : Fin w → ℝ :=
  Θ.2.1

/-- Intermediate hidden-layer bias vectors `b_{i+2} ∈ ℝ^w` for `i : Fin h`. -/
def bMid {p q : ℝ≥0∞} {h d w : ℕ} (Θ : NetWeights p q h d w) (i : Fin h) : Fin w → ℝ :=
  Θ.2.2.1 i

/-- Output-layer scalar bias `b_K ∈ ℝ`. -/
def bLast {p q : ℝ≥0∞} {h d w : ℕ} (Θ : NetWeights p q h d w) : ℝ :=
  Θ.2.2.2

/-- Construct a `NetWeights` tuple from weight matrices and bias vectors. -/
def mkRaw {p q : ℝ≥0∞} {h d w : ℕ}
    (W₁ : Matrix (Fin w) (Fin d) ℝ)
    (WMid : Fin h → Matrix (Fin w) (Fin w) ℝ)
    (WLast : Matrix (Fin 1) (Fin w) ℝ)
    (B₁ : Fin w → ℝ)
    (BMid : Fin h → Fin w → ℝ)
    (BLast : ℝ) : NetWeights p q h d w :=
  ((⟨W₁⟩, fun i ↦ ⟨WMid i⟩, ⟨WLast⟩), (B₁, BMid, BLast))

@[simp] theorem w₁_mkRaw {p q : ℝ≥0∞} {h d w : ℕ}
    (W₁ : Matrix (Fin w) (Fin d) ℝ) (WMid : Fin h → Matrix (Fin w) (Fin w) ℝ)
    (WLast : Matrix (Fin 1) (Fin w) ℝ) (B₁ : Fin w → ℝ) (BMid : Fin h → Fin w → ℝ)
    (BLast : ℝ) : (mkRaw (p := p) (q := q) W₁ WMid WLast B₁ BMid BLast).w₁ = W₁ := by rfl

@[simp] theorem wMid_mkRaw {p q : ℝ≥0∞} {h d w : ℕ}
    (W₁ : Matrix (Fin w) (Fin d) ℝ) (WMid : Fin h → Matrix (Fin w) (Fin w) ℝ)
    (WLast : Matrix (Fin 1) (Fin w) ℝ) (B₁ : Fin w → ℝ) (BMid : Fin h → Fin w → ℝ)
    (BLast : ℝ) (i : Fin h) :
    (mkRaw (p := p) (q := q) W₁ WMid WLast B₁ BMid BLast).wMid i = WMid i := by rfl

@[simp] theorem wLast_mkRaw {p q : ℝ≥0∞} {h d w : ℕ}
    (W₁ : Matrix (Fin w) (Fin d) ℝ) (WMid : Fin h → Matrix (Fin w) (Fin w) ℝ)
    (WLast : Matrix (Fin 1) (Fin w) ℝ) (B₁ : Fin w → ℝ) (BMid : Fin h → Fin w → ℝ)
    (BLast : ℝ) : (mkRaw (p := p) (q := q) W₁ WMid WLast B₁ BMid BLast).wLast = WLast := by rfl

@[simp] theorem b₁_mkRaw {p q : ℝ≥0∞} {h d w : ℕ}
    (W₁ : Matrix (Fin w) (Fin d) ℝ) (WMid : Fin h → Matrix (Fin w) (Fin w) ℝ)
    (WLast : Matrix (Fin 1) (Fin w) ℝ) (B₁ : Fin w → ℝ) (BMid : Fin h → Fin w → ℝ)
    (BLast : ℝ) : (mkRaw (p := p) (q := q) W₁ WMid WLast B₁ BMid BLast).b₁ = B₁ := by rfl

@[simp] theorem bMid_mkRaw {p q : ℝ≥0∞} {h d w : ℕ}
    (W₁ : Matrix (Fin w) (Fin d) ℝ) (WMid : Fin h → Matrix (Fin w) (Fin w) ℝ)
    (WLast : Matrix (Fin 1) (Fin w) ℝ) (B₁ : Fin w → ℝ) (BMid : Fin h → Fin w → ℝ)
    (BLast : ℝ) (i : Fin h) :
    (mkRaw (p := p) (q := q) W₁ WMid WLast B₁ BMid BLast).bMid i = BMid i := by rfl

@[simp] theorem bLast_mkRaw {p q : ℝ≥0∞} {h d w : ℕ}
    (W₁ : Matrix (Fin w) (Fin d) ℝ) (WMid : Fin h → Matrix (Fin w) (Fin w) ℝ)
    (WLast : Matrix (Fin 1) (Fin w) ℝ) (B₁ : Fin w → ℝ) (BMid : Fin h → Fin w → ℝ)
    (BLast : ℝ) : (mkRaw (p := p) (q := q) W₁ WMid WLast B₁ BMid BLast).bLast = BLast := by rfl

@[simp] theorem mkRaw_eta {p q : ℝ≥0∞} {h d w : ℕ} (Θ : NetWeights p q h d w) :
    mkRaw (p := p) (q := q) Θ.w₁ Θ.wMid Θ.wLast Θ.b₁ Θ.bMid Θ.bLast = Θ := by rfl

@[simp] theorem w₁_zero {p q : ℝ≥0∞} {h d w : ℕ} : (0 : NetWeights p q h d w).w₁ = 0 := by rfl
@[simp] theorem wMid_zero {p q : ℝ≥0∞} {h d w : ℕ} (i : Fin h) :
    (0 : NetWeights p q h d w).wMid i = 0 := by rfl
@[simp] theorem wLast_zero {p q : ℝ≥0∞} {h d w : ℕ} : (0 : NetWeights p q h d w).wLast = 0 := by
  rfl
@[simp] theorem b₁_zero {p q : ℝ≥0∞} {h d w : ℕ} : (0 : NetWeights p q h d w).b₁ = 0 := by rfl
@[simp] theorem bMid_zero {p q : ℝ≥0∞} {h d w : ℕ} (i : Fin h) :
    (0 : NetWeights p q h d w).bMid i = 0 := by rfl
@[simp] theorem bLast_zero {p q : ℝ≥0∞} {h d w : ℕ} : (0 : NetWeights p q h d w).bLast = 0 := by
  rfl

@[simp] theorem w₁_add {p q : ℝ≥0∞} {h d w : ℕ} (Θ₁ Θ₂ : NetWeights p q h d w) :
    (Θ₁ + Θ₂).w₁ = Θ₁.w₁ + Θ₂.w₁ := by rfl
@[simp] theorem wMid_add {p q : ℝ≥0∞} {h d w : ℕ} (Θ₁ Θ₂ : NetWeights p q h d w) (i : Fin h) :
    (Θ₁ + Θ₂).wMid i = Θ₁.wMid i + Θ₂.wMid i := by rfl
@[simp] theorem wLast_add {p q : ℝ≥0∞} {h d w : ℕ} (Θ₁ Θ₂ : NetWeights p q h d w) :
    (Θ₁ + Θ₂).wLast = Θ₁.wLast + Θ₂.wLast := by rfl
@[simp] theorem b₁_add {p q : ℝ≥0∞} {h d w : ℕ} (Θ₁ Θ₂ : NetWeights p q h d w) :
    (Θ₁ + Θ₂).b₁ = Θ₁.b₁ + Θ₂.b₁ := by rfl
@[simp] theorem bMid_add {p q : ℝ≥0∞} {h d w : ℕ} (Θ₁ Θ₂ : NetWeights p q h d w) (i : Fin h) :
    (Θ₁ + Θ₂).bMid i = Θ₁.bMid i + Θ₂.bMid i := by rfl
@[simp] theorem bLast_add {p q : ℝ≥0∞} {h d w : ℕ} (Θ₁ Θ₂ : NetWeights p q h d w) :
    (Θ₁ + Θ₂).bLast = Θ₁.bLast + Θ₂.bLast := by rfl

@[simp] theorem w₁_sub {p q : ℝ≥0∞} {h d w : ℕ} (Θ₁ Θ₂ : NetWeights p q h d w) :
    (Θ₁ - Θ₂).w₁ = Θ₁.w₁ - Θ₂.w₁ := by rfl
@[simp] theorem wMid_sub {p q : ℝ≥0∞} {h d w : ℕ} (Θ₁ Θ₂ : NetWeights p q h d w) (i : Fin h) :
    (Θ₁ - Θ₂).wMid i = Θ₁.wMid i - Θ₂.wMid i := by rfl
@[simp] theorem wLast_sub {p q : ℝ≥0∞} {h d w : ℕ} (Θ₁ Θ₂ : NetWeights p q h d w) :
    (Θ₁ - Θ₂).wLast = Θ₁.wLast - Θ₂.wLast := by rfl
@[simp] theorem b₁_sub {p q : ℝ≥0∞} {h d w : ℕ} (Θ₁ Θ₂ : NetWeights p q h d w) :
    (Θ₁ - Θ₂).b₁ = Θ₁.b₁ - Θ₂.b₁ := by rfl
@[simp] theorem bMid_sub {p q : ℝ≥0∞} {h d w : ℕ} (Θ₁ Θ₂ : NetWeights p q h d w) (i : Fin h) :
    (Θ₁ - Θ₂).bMid i = Θ₁.bMid i - Θ₂.bMid i := by rfl
@[simp] theorem bLast_sub {p q : ℝ≥0∞} {h d w : ℕ} (Θ₁ Θ₂ : NetWeights p q h d w) :
    (Θ₁ - Θ₂).bLast = Θ₁.bLast - Θ₂.bLast := by rfl

@[simp] theorem w₁_smul {p q : ℝ≥0∞} {h d w : ℕ} (c : ℝ) (Θ : NetWeights p q h d w) :
    (c • Θ).w₁ = c • Θ.w₁ := by rfl
@[simp] theorem wMid_smul {p q : ℝ≥0∞} {h d w : ℕ} (c : ℝ) (Θ : NetWeights p q h d w)
    (i : Fin h) : (c • Θ).wMid i = c • Θ.wMid i := by rfl
@[simp] theorem wLast_smul {p q : ℝ≥0∞} {h d w : ℕ} (c : ℝ) (Θ : NetWeights p q h d w) :
    (c • Θ).wLast = c • Θ.wLast := by rfl
@[simp] theorem b₁_smul {p q : ℝ≥0∞} {h d w : ℕ} (c : ℝ) (Θ : NetWeights p q h d w) :
    (c • Θ).b₁ = c • Θ.b₁ := by rfl
@[simp] theorem bMid_smul {p q : ℝ≥0∞} {h d w : ℕ} (c : ℝ) (Θ : NetWeights p q h d w)
    (i : Fin h) : (c • Θ).bMid i = c • Θ.bMid i := by rfl
@[simp] theorem bLast_smul {p q : ℝ≥0∞} {h d w : ℕ} (c : ℝ) (Θ : NetWeights p q h d w) :
    (c • Θ).bLast = c • Θ.bLast := by rfl

end NetWeights

/-- Bounded parameter ball `Ω_C := { Θ : ‖Θ‖_{block} ≤ C }`. -/
noncomputable def weightBall (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d w : ℕ) (C : ℝ) :
    Set (NetWeights p q h d w) :=
  Metric.closedBall 0 C

/-- Unfolding equation for `weightBall`. -/
theorem weightBall_def (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d w : ℕ) (C : ℝ) :
    weightBall p q h d w C = Metric.closedBall 0 C := by rfl

@[simp, grind =]
theorem mem_weightBall_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ} {C : ℝ}
    {Θ : NetWeights p q h d w} :
    Θ ∈ weightBall p q h d w C ↔ ‖Θ‖ ≤ C := by
  simp [weightBall, Metric.mem_closedBall, dist_zero_right]

/-- The bounded parameter set `Ω_C` is convex. -/
theorem convex_weightBall (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d w : ℕ) (C : ℝ) :
    Convex ℝ (weightBall p q h d w C) :=
  convex_closedBall 0 C

private theorem pi_norm_eq_piLp_top {n : ℕ} (v : Fin n → ℝ) :
    ‖v‖ = ‖WithLp.toLp ⊤ v‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h1 : v = 0 := Subsingleton.elim _ _
    subst h1
    have h2 : (WithLp.toLp (p := ⊤) (0 : Fin 0 → ℝ) : PiLp ⊤ (fun _ : Fin 0 ↦ ℝ)) = 0 :=
      Subsingleton.elim _ _
    rw [h2, norm_zero, norm_zero]
  · have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    rw [PiLp.norm_eq_ciSup]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun i ↦ norm_nonneg _)]
      intro i
      exact le_ciSup (Finite.bddAbove_range (fun j ↦ ‖(WithLp.toLp (p := ⊤) v).ofLp j‖)) i
    · exact ciSup_le fun i ↦ norm_le_pi_norm v i

/-- Exact block-norm characterization: for `0 ≤ C`, `‖Θ‖ ≤ C` iff every
weight block has operator norm `≤ C` and every bias block has `ℓ_∞` norm `≤ C`. -/
theorem norm_netWeights_le_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {C : ℝ} (hC : 0 ≤ C) (Θ : NetWeights p q h d w) :
    ‖Θ‖ ≤ C ↔
      lpToMeanOpNorm 1 q Θ.w₁ ≤ C ∧
      (∀ i : Fin h, meanOpNorm p q (Θ.wMid i) ≤ C) ∧
      meanOpNorm p ⊤ Θ.wLast ≤ C ∧
      ‖WithLp.toLp ⊤ Θ.b₁‖ ≤ C ∧
      (∀ i : Fin h, ‖WithLp.toLp ⊤ (Θ.bMid i)‖ ≤ C) ∧
      |Θ.bLast| ≤ C := by
  simp only [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hC, Real.norm_eq_abs,
    ← pi_norm_eq_piLp_top, LpToMeanMatrix.norm_def, MeanMatrix.norm_def,
    NetWeights.w₁, NetWeights.wMid, NetWeights.wLast, NetWeights.b₁, NetWeights.bMid,
    NetWeights.bLast]
  tauto

theorem lpToMeanOpNorm_w₁_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (Θ : NetWeights p q h d w) : lpToMeanOpNorm 1 q Θ.w₁ ≤ ‖Θ‖ :=
  ((norm_netWeights_le_iff (norm_nonneg Θ) Θ).mp le_rfl).1

theorem meanOpNorm_wMid_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (Θ : NetWeights p q h d w) (i : Fin h) : meanOpNorm p q (Θ.wMid i) ≤ ‖Θ‖ :=
  ((norm_netWeights_le_iff (norm_nonneg Θ) Θ).mp le_rfl).2.1 i

theorem meanOpNorm_wLast_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (Θ : NetWeights p q h d w) : meanOpNorm p ⊤ Θ.wLast ≤ ‖Θ‖ :=
  ((norm_netWeights_le_iff (norm_nonneg Θ) Θ).mp le_rfl).2.2.1

theorem norm_b₁_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (Θ : NetWeights p q h d w) : ‖WithLp.toLp ⊤ Θ.b₁‖ ≤ ‖Θ‖ :=
  ((norm_netWeights_le_iff (norm_nonneg Θ) Θ).mp le_rfl).2.2.2.1

theorem norm_bMid_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (Θ : NetWeights p q h d w) (i : Fin h) : ‖WithLp.toLp ⊤ (Θ.bMid i)‖ ≤ ‖Θ‖ :=
  ((norm_netWeights_le_iff (norm_nonneg Θ) Θ).mp le_rfl).2.2.2.2.1 i

theorem abs_bLast_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (Θ : NetWeights p q h d w) : |Θ.bLast| ≤ ‖Θ‖ :=
  ((norm_netWeights_le_iff (norm_nonneg Θ) Θ).mp le_rfl).2.2.2.2.2

end ParameterSpace

section ForwardPass

/-- Hidden-layer post-activation vector `y_{k+1}(Θ; x) ∈ ℝ^w` for `k ≤ h`.
Index `k = 0` is layer `1` (`y₁ = σ(W₁ x + b₁)`), and `k + 1` applies `(W_{k+2}, b_{k+2})`. -/
def actHidden {p q : ℝ≥0∞} {h d w : ℕ} (σ : ℝ → ℝ) (x : Fin d → ℝ) (Θ : NetWeights p q h d w) :
    (k : ℕ) → k ≤ h → Fin w → ℝ
  | 0, _ => fun r ↦ σ ((Θ.w₁ *ᵥ x + Θ.b₁) r)
  | k + 1, hk =>
      fun r ↦ σ (((Θ.wMid ⟨k, hk⟩) *ᵥ actHidden σ x Θ k (Nat.le_of_succ_le hk) +
        Θ.bMid ⟨k, hk⟩) r)

/-- Hidden-layer pre-activation vector `z_{k+1}(Θ; x) ∈ ℝ^w` for `k ≤ h`. -/
def preActHidden {p q : ℝ≥0∞} {h d w : ℕ} (σ : ℝ → ℝ) (x : Fin d → ℝ) (Θ : NetWeights p q h d w) :
    (k : ℕ) → k ≤ h → Fin w → ℝ
  | 0, _ => Θ.w₁ *ᵥ x + Θ.b₁
  | k + 1, hk => (Θ.wMid ⟨k, hk⟩) *ᵥ actHidden σ x Θ k (Nat.le_of_succ_le hk) + Θ.bMid ⟨k, hk⟩

@[simp]
theorem actHidden_eq_comp_preAct {p q : ℝ≥0∞} {h d w : ℕ} (σ : ℝ → ℝ) (x : Fin d → ℝ)
    (Θ : NetWeights p q h d w) (k : ℕ) (hk : k ≤ h) (r : Fin w) :
    actHidden σ x Θ k hk r = σ (preActHidden σ x Θ k hk r) := by
  cases k <;> rfl

@[simp]
theorem preActHidden_zero {p q : ℝ≥0∞} {h d w : ℕ} (σ : ℝ → ℝ) (x : Fin d → ℝ)
    (Θ : NetWeights p q h d w) (hk : 0 ≤ h) :
    preActHidden σ x Θ 0 hk = Θ.w₁ *ᵥ x + Θ.b₁ := by rfl

@[simp]
theorem preActHidden_succ {p q : ℝ≥0∞} {h d w : ℕ} (σ : ℝ → ℝ) (x : Fin d → ℝ)
    (Θ : NetWeights p q h d w) (k : ℕ) (hk : k + 1 ≤ h) :
    preActHidden σ x Θ (k + 1) hk =
      (Θ.wMid ⟨k, hk⟩) *ᵥ actHidden σ x Θ k (Nat.le_of_succ_le hk) + Θ.bMid ⟨k, hk⟩ := by rfl

/-- Output-layer scalar pre-activation `z_K(Θ; x) = (W_K y_{K-1})_0 + b_K`. -/
def preActLast {p q : ℝ≥0∞} {h d w : ℕ} (σ : ℝ → ℝ) (x : Fin d → ℝ)
    (Θ : NetWeights p q h d w) : ℝ :=
  (Θ.wLast *ᵥ actHidden σ x Θ h le_rfl) 0 + Θ.bLast

/-- Scalar network output `y_K(Θ; x) = σ(z_K(Θ; x))`. -/
def evalNet {p q : ℝ≥0∞} {h d w : ℕ} (σ : ℝ → ℝ) (x : Fin d → ℝ)
    (Θ : NetWeights p q h d w) : ℝ :=
  σ (preActLast σ x Θ)

/-- Neural-network objective `f(Θ) = L(y_K(Θ; x))`. -/
def netLoss {p q : ℝ≥0∞} {h d w : ℕ} (σ loss : ℝ → ℝ) (x : Fin d → ℝ)
    (Θ : NetWeights p q h d w) : ℝ :=
  loss (evalNet σ x Θ)

theorem preActLast_def {p q : ℝ≥0∞} {h d w : ℕ} (σ : ℝ → ℝ) (x : Fin d → ℝ) :
    preActLast (p := p) (q := q) (h := h) (d := d) (w := w) σ x =
      fun Θ ↦ (Θ.wLast *ᵥ actHidden σ x Θ h le_rfl) 0 + Θ.bLast := by rfl

@[simp]
theorem preActLast_apply {p q : ℝ≥0∞} {h d w : ℕ} (σ : ℝ → ℝ) (x : Fin d → ℝ)
    (Θ : NetWeights p q h d w) :
    preActLast σ x Θ = (Θ.wLast *ᵥ actHidden σ x Θ h le_rfl) 0 + Θ.bLast := by rfl

theorem evalNet_def {p q : ℝ≥0∞} {h d w : ℕ} (σ : ℝ → ℝ) (x : Fin d → ℝ) :
    evalNet (p := p) (q := q) (h := h) (d := d) (w := w) σ x =
      fun Θ ↦ σ (preActLast σ x Θ) := by rfl

@[simp]
theorem evalNet_apply {p q : ℝ≥0∞} {h d w : ℕ} (σ : ℝ → ℝ) (x : Fin d → ℝ)
    (Θ : NetWeights p q h d w) :
    evalNet σ x Θ = σ (preActLast σ x Θ) := by rfl

theorem netLoss_def {p q : ℝ≥0∞} {h d w : ℕ} (σ loss : ℝ → ℝ) (x : Fin d → ℝ) :
    netLoss (p := p) (q := q) (h := h) (d := d) (w := w) σ loss x =
      fun Θ ↦ loss (evalNet σ x Θ) := by rfl

@[simp]
theorem netLoss_apply {p q : ℝ≥0∞} {h d w : ℕ} (σ loss : ℝ → ℝ) (x : Fin d → ℝ)
    (Θ : NetWeights p q h d w) :
    netLoss σ loss x Θ = loss (evalNet σ x Θ) := by rfl

end ForwardPass

section ForwardBounds

/-- Width-independent recursive upper bound `Y_k` on `‖y_{k+1}‖_{(q, mean)}`, parameterized by
an input `ℓ_1`-norm bound `B_x`, parameter-ball radius
`C`, activation Lipschitz constant `Lσ`, and `|σ(0)|` bound `A₀`. -/
def forwardBound (B_x C Lσ A₀ : ℝ) : ℕ → ℝ
  | 0 => A₀ + Lσ * (C * B_x + C)
  | k + 1 => A₀ + Lσ * (C * forwardBound B_x C Lσ A₀ k + C)

@[simp]
theorem forwardBound_zero (B_x C Lσ A₀ : ℝ) :
    forwardBound B_x C Lσ A₀ 0 = A₀ + Lσ * (C * B_x + C) := by rfl

@[simp]
theorem forwardBound_succ (B_x C Lσ A₀ : ℝ) (k : ℕ) :
    forwardBound B_x C Lσ A₀ (k + 1) = A₀ + Lσ * (C * forwardBound B_x C Lσ A₀ k + C) := by rfl

theorem forwardBound_nonneg {B_x C Lσ A₀ : ℝ} (hBx : 0 ≤ B_x) (hC : 0 ≤ C) (hL : 0 ≤ Lσ)
    (hA : 0 ≤ A₀) (k : ℕ) : 0 ≤ forwardBound B_x C Lσ A₀ k := by
  induction k with
  | zero =>
    rw [forwardBound_zero]
    positivity
  | succ k ih =>
    rw [forwardBound_succ]
    positivity

private theorem abs_sub_le_of_abs_deriv_le {φ : ℝ → ℝ} {L : ℝ} (hφ : Differentiable ℝ φ)
    (hL : ∀ z, |deriv φ z| ≤ L) (z : ℝ) : |φ z| ≤ |φ 0| + L * |z| := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hlip : LipschitzWith (Real.toNNReal L) φ :=
    lipschitzWith_of_nnNorm_deriv_le hφ fun t ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL0, Real.norm_eq_abs]
      exact hL t
  have hdist := hlip.dist_le_mul z 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero, Real.coe_toNNReal L hL0] at hdist
  have htri : |φ z| - |φ 0| ≤ |φ z - φ 0| := abs_sub_abs_le_abs_sub _ _
  linarith

/-- Pointwise activation norm bound under `(q, mean)` for `1 ≤ q ≤ ∞` (`\label{eq:sigma-lip}`
generalized to arbitrary `σ(0)`). -/
theorem norm_toMeanLp_comp_le {q : ℝ≥0∞} (hq : 1 ≤ q) {n : ℕ} {σ : ℝ → ℝ} {Lσ A₀ : ℝ}
    (hσ : Differentiable ℝ σ) (hL : ∀ z, |deriv σ z| ≤ Lσ) (hA : |σ 0| ≤ A₀) (z : Fin n → ℝ) :
    ‖toMeanLp q (fun r ↦ σ (z r))‖ ≤ A₀ + Lσ * ‖toMeanLp q z‖ := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hL0 : 0 ≤ Lσ := (abs_nonneg _).trans (hL 0)
  have hA0 : 0 ≤ A₀ := (abs_nonneg _).trans hA
  have hpt : ∀ r : Fin n, |σ (z r)| ≤ |(A₀ + Lσ * |z r|)| := fun r ↦ by
    have h1 := abs_sub_le_of_abs_deriv_le hσ hL (z r)
    have hnonneg : 0 ≤ A₀ + Lσ * |z r| := add_nonneg hA0 (mul_nonneg hL0 (abs_nonneg _))
    rw [abs_of_nonneg hnonneg]
    linarith
  have hmono : ‖toMeanLp q (fun r ↦ σ (z r))‖ ≤ ‖toMeanLp q (fun r ↦ A₀ + Lσ * |z r|)‖ :=
    norm_toMeanLp_le_of_abs_le hq hpt
  have hsplit : toMeanLp q (fun r ↦ A₀ + Lσ * |z r|) =
      A₀ • toMeanLp q (fun _ : Fin n ↦ (1 : ℝ)) + Lσ • toMeanLp q (fun r ↦ |z r|) := by
    ext r
    simp [smul_eq_mul]
  have hones : ‖toMeanLp q (fun _ : Fin n ↦ (1 : ℝ))‖ ≤ 1 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have : NeZero n := ⟨hn⟩
      rw [norm_ones_toMeanLp hq]
  have habs : ‖toMeanLp q (fun r ↦ |z r|)‖ = ‖toMeanLp q z‖ := by
    apply le_antisymm
    · exact norm_toMeanLp_le_of_abs_le hq fun r ↦ by simp
    · exact norm_toMeanLp_le_of_abs_le hq fun r ↦ by simp
  calc ‖toMeanLp q (fun r ↦ σ (z r))‖
      ≤ ‖toMeanLp q (fun r ↦ A₀ + Lσ * |z r|)‖ := hmono
    _ = ‖A₀ • toMeanLp q (fun _ : Fin n ↦ (1 : ℝ)) + Lσ • toMeanLp q (fun r ↦ |z r|)‖ := by
        rw [hsplit]
    _ ≤ ‖A₀ • toMeanLp q (fun _ : Fin n ↦ (1 : ℝ))‖ + ‖Lσ • toMeanLp q (fun r ↦ |z r|)‖ :=
        norm_add_le _ _
    _ = A₀ * ‖toMeanLp q (fun _ : Fin n ↦ (1 : ℝ))‖ + Lσ * ‖toMeanLp q z‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hA0, Real.norm_of_nonneg hL0, habs]
    _ ≤ A₀ * 1 + Lσ * ‖toMeanLp q z‖ := by
        gcongr
    _ = A₀ + Lσ * ‖toMeanLp q z‖ := by rw [mul_one]

/-- Width-independent forward bound on hidden activations `‖y_{k+1}‖_{(q, mean)}` for every
`Θ ∈ Ω_C` and `1 ≤ p ≤ q ≤ ∞`. -/
theorem norm_actHidden_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) {h d w : ℕ}
    {σ : ℝ → ℝ} {Lσ A₀ B_x C : ℝ} (hσ : Differentiable ℝ σ) (hL : ∀ z, |deriv σ z| ≤ Lσ)
    (hA : |σ 0| ≤ A₀) (hC : 0 ≤ C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ B_x)
    {Θ : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C) (k : ℕ) (hk : k ≤ h) :
    ‖toMeanLp q (actHidden σ x Θ k hk)‖ ≤ forwardBound B_x C Lσ A₀ k := by
  have hp : 1 ≤ p := Fact.out
  have hL0 : 0 ≤ Lσ := (abs_nonneg _).trans (hL 0)
  have hΘ_norm : ‖Θ‖ ≤ C := mem_weightBall_iff.mp hΘ
  induction k with
  | zero =>
    have hact : actHidden σ x Θ 0 hk = fun r ↦ σ (preActHidden σ x Θ 0 hk r) := by
      ext r; exact actHidden_eq_comp_preAct σ x Θ 0 hk r
    have h1 := norm_toMeanLp_comp_le (hp.trans hpq) hσ hL hA (preActHidden σ x Θ 0 hk)
    have hpre : ‖toMeanLp q (preActHidden σ x Θ 0 hk)‖ ≤ C * B_x + C := by
      rw [preActHidden_zero, map_add]
      calc ‖toMeanLp q (Θ.w₁ *ᵥ x) + toMeanLp q Θ.b₁‖
          ≤ ‖toMeanLp q (Θ.w₁ *ᵥ x)‖ + ‖toMeanLp q Θ.b₁‖ := norm_add_le _ _
        _ ≤ lpToMeanOpNorm 1 q Θ.w₁ * ‖WithLp.toLp 1 x‖ + ‖WithLp.toLp ⊤ Θ.b₁‖ :=
            add_le_add (lpToMeanOpNorm_mul_vec_le 1 q Θ.w₁ x)
              (norm_toMeanLp_le_top (hp.trans hpq) Θ.b₁)
        _ ≤ C * B_x + C := by
            refine add_le_add ?_ ((norm_b₁_le Θ).trans hΘ_norm)
            exact mul_le_mul ((lpToMeanOpNorm_w₁_le Θ).trans hΘ_norm) hx (norm_nonneg _) hC
    rw [hact]
    calc ‖toMeanLp q (fun r ↦ σ (preActHidden σ x Θ 0 hk r))‖
        ≤ A₀ + Lσ * ‖toMeanLp q (preActHidden σ x Θ 0 hk)‖ := h1
      _ ≤ A₀ + Lσ * (C * B_x + C) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hpre hL0)
      _ = forwardBound B_x C Lσ A₀ 0 := by rw [forwardBound_zero]
  | succ k ih =>
    have hk' : k ≤ h := Nat.le_of_succ_le hk
    have hact : actHidden σ x Θ (k + 1) hk = fun r ↦ σ (preActHidden σ x Θ (k + 1) hk r) := by
      ext r; exact actHidden_eq_comp_preAct σ x Θ (k + 1) hk r
    have h1 := norm_toMeanLp_comp_le (hp.trans hpq) hσ hL hA (preActHidden σ x Θ (k + 1) hk)
    have hpre : ‖toMeanLp q (preActHidden σ x Θ (k + 1) hk)‖ ≤
        C * forwardBound B_x C Lσ A₀ k + C := by
      rw [preActHidden_succ, map_add]
      calc ‖toMeanLp q ((Θ.wMid ⟨k, hk⟩) *ᵥ actHidden σ x Θ k hk') +
              toMeanLp q (Θ.bMid ⟨k, hk⟩)‖
          ≤ ‖toMeanLp q ((Θ.wMid ⟨k, hk⟩) *ᵥ actHidden σ x Θ k hk')‖ +
              ‖toMeanLp q (Θ.bMid ⟨k, hk⟩)‖ := norm_add_le _ _
        _ ≤ meanOpNorm p q (Θ.wMid ⟨k, hk⟩) * ‖toMeanLp p (actHidden σ x Θ k hk')‖ +
              ‖WithLp.toLp ⊤ (Θ.bMid ⟨k, hk⟩)‖ :=
            add_le_add (meanOpNorm_mul_vec_le p q _ _) (norm_toMeanLp_le_top (hp.trans hpq) _)
        _ ≤ C * ‖toMeanLp q (actHidden σ x Θ k hk')‖ + C := by
            refine add_le_add ?_ ((norm_bMid_le Θ ⟨k, hk⟩).trans hΘ_norm)
            exact mul_le_mul ((meanOpNorm_wMid_le Θ ⟨k, hk⟩).trans hΘ_norm)
              (norm_toMeanLp_mono hp hpq _) (norm_nonneg _) hC
        _ ≤ C * forwardBound B_x C Lσ A₀ k + C := by
            gcongr
            exact ih hk'
    rw [hact]
    calc ‖toMeanLp q (fun r ↦ σ (preActHidden σ x Θ (k + 1) hk r))‖
        ≤ A₀ + Lσ * ‖toMeanLp q (preActHidden σ x Θ (k + 1) hk)‖ := h1
      _ ≤ A₀ + Lσ * (C * forwardBound B_x C Lσ A₀ k + C) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hpre hL0)
      _ = forwardBound B_x C Lσ A₀ (k + 1) := by rw [forwardBound_succ]

end ForwardBounds

section FrechetCalculus

private theorem contDiff_comp_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {g : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (fun u ↦ φ (g u)) :=
  hφ.comp hg

private theorem fderiv_comp_scalar_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {g : E → ℝ} (hφ : Differentiable ℝ φ) (hg : Differentiable ℝ g) (u v : E) :
    fderiv ℝ (fun t ↦ φ (g t)) u v = deriv φ (g u) * fderiv ℝ g u v := by
  have hd : HasFDerivAt (fun t ↦ φ (g t)) (deriv φ (g u) • fderiv ℝ g u) u :=
    (hφ (g u)).hasDerivAt.comp_hasFDerivAt u (hg u).hasFDerivAt
  rw [hd.fderiv]
  simp [smul_eq_mul]

private theorem fderiv2_comp_scalar_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {g : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hg : ContDiff ℝ 2 g) (u v₁ v₂ : E) :
    fderiv ℝ (fderiv ℝ (fun t ↦ φ (g t))) u v₂ v₁ =
      deriv (deriv φ) (g u) * fderiv ℝ g u v₂ * fderiv ℝ g u v₁ +
        deriv φ (g u) * fderiv ℝ (fderiv ℝ g) u v₂ v₁ := by
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hφ' : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hg' : Differentiable ℝ (fderiv ℝ g) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hg).2.2.differentiable one_ne_zero
  have heq : fderiv ℝ (fun t ↦ φ (g t)) = fun t ↦ deriv φ (g t) • fderiv ℝ g t := by
    ext t v
    exact fderiv_comp_scalar_apply hφ1 hg1 t v
  have hd_left : HasFDerivAt (fun t ↦ deriv φ (g t))
      (deriv (deriv φ) (g u) • fderiv ℝ g u) u :=
    (hφ' (g u)).hasDerivAt.comp_hasFDerivAt u (hg1 u).hasFDerivAt
  have hd_right : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) u) u :=
    (hg' u).hasFDerivAt
  have hd_smul : HasFDerivAt (fun t ↦ deriv φ (g t) • fderiv ℝ g t)
      (deriv φ (g u) • fderiv ℝ (fderiv ℝ g) u +
        (deriv (deriv φ) (g u) • fderiv ℝ g u).smulRight (fderiv ℝ g u)) u :=
    HasFDerivAt.smul hd_left hd_right
  rw [heq, hd_smul.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  ring

private theorem contDiff_sum_clm_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (L : Fin n → (E →L[ℝ] ℝ)) (y : Fin n → (E → ℝ)) (b : E →L[ℝ] ℝ)
    (hy : ∀ j, ContDiff ℝ 2 (y j)) :
    ContDiff ℝ 2 (fun u ↦ (∑ j : Fin n, L j u * y j u) + b u) := by
  refine (ContDiff.sum fun j _ ↦ (L j).contDiff.mul (hy j)).add b.contDiff

private theorem fderiv_sum_clm_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (L : Fin n → (E →L[ℝ] ℝ)) (y : Fin n → (E → ℝ)) (b : E →L[ℝ] ℝ)
    (hy : ∀ j, Differentiable ℝ (y j)) (u v : E) :
    fderiv ℝ (fun t ↦ (∑ j : Fin n, L j t * y j t) + b t) u v =
      (∑ j : Fin n, (L j v * y j u + L j u * fderiv ℝ (y j) u v)) + b v := by
  have hd_term : ∀ j : Fin n,
      HasFDerivAt (fun t ↦ L j t * y j t)
        (L j u • fderiv ℝ (y j) u + y j u • L j) u := fun j ↦
    HasFDerivAt.mul (L j).hasFDerivAt (hy j u).hasFDerivAt
  have hd_sum : HasFDerivAt (fun t ↦ ∑ j : Fin n, L j t * y j t)
      (∑ j : Fin n, (L j u • fderiv ℝ (y j) u + y j u • L j)) u :=
    HasFDerivAt.fun_sum fun j _ ↦ hd_term j
  have hd_all : HasFDerivAt (fun t ↦ (∑ j : Fin n, L j t * y j t) + b t)
      ((∑ j : Fin n, (L j u • fderiv ℝ (y j) u + y j u • L j)) + b) u :=
    HasFDerivAt.add hd_sum b.hasFDerivAt
  rw [hd_all.fderiv]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem fderiv2_sum_clm_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (L : Fin n → (E →L[ℝ] ℝ)) (y : Fin n → (E → ℝ)) (b : E →L[ℝ] ℝ)
    (hy : ∀ j, ContDiff ℝ 2 (y j)) (u v₁ v₂ : E) :
    fderiv ℝ (fderiv ℝ (fun t ↦ (∑ j : Fin n, L j t * y j t) + b t)) u v₂ v₁ =
      ∑ j : Fin n, (L j v₁ * fderiv ℝ (y j) u v₂ + L j v₂ * fderiv ℝ (y j) u v₁ +
        L j u * fderiv ℝ (fderiv ℝ (y j)) u v₂ v₁) := by
  have hy1 : ∀ j, Differentiable ℝ (y j) := fun j ↦ (hy j).differentiable (by norm_num)
  have hy' : ∀ j, Differentiable ℝ (fderiv ℝ (y j)) := fun j ↦
    ((contDiff_succ_iff_fderiv (n := 1)).mp (hy j)).2.2.differentiable one_ne_zero
  have heq : fderiv ℝ (fun t ↦ (∑ j : Fin n, L j t * y j t) + b t) =
      fun t ↦ (∑ j : Fin n, (L j t • fderiv ℝ (y j) t + y j t • L j)) + b := by
    ext t v
    rw [fderiv_sum_clm_mul_apply L y b hy1 t v]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hd_term : ∀ j : Fin n,
      HasFDerivAt (fun t ↦ L j t • fderiv ℝ (y j) t + y j t • L j)
        ((L j).smulRight (fderiv ℝ (y j) u) + L j u • fderiv ℝ (fderiv ℝ (y j)) u +
          (fderiv ℝ (y j) u).smulRight (L j)) u := fun j ↦ by
    have h1 : HasFDerivAt (fun t ↦ L j t • fderiv ℝ (y j) t)
        (L j u • fderiv ℝ (fderiv ℝ (y j)) u + (L j).smulRight (fderiv ℝ (y j) u)) u :=
      HasFDerivAt.smul (L j).hasFDerivAt (hy' j u).hasFDerivAt
    have h2 : HasFDerivAt (fun t ↦ y j t • L j)
        ((fderiv ℝ (y j) u).smulRight (L j)) u :=
      (hy1 j u).hasFDerivAt.smul_const (L j)
    convert HasFDerivAt.add h1 h2 using 1
    abel
  have hd_sum : HasFDerivAt
      (fun t ↦ ∑ j : Fin n, (L j t • fderiv ℝ (y j) t + y j t • L j))
      (∑ j : Fin n, ((L j).smulRight (fderiv ℝ (y j) u) +
        L j u • fderiv ℝ (fderiv ℝ (y j)) u + (fderiv ℝ (y j) u).smulRight (L j))) u :=
    HasFDerivAt.fun_sum fun j _ ↦ hd_term j
  have hd_all : HasFDerivAt
      (fun t ↦ (∑ j : Fin n, (L j t • fderiv ℝ (y j) t + y j t • L j)) + b)
      ((∑ j : Fin n, ((L j).smulRight (fderiv ℝ (y j) u) +
        L j u • fderiv ℝ (fderiv ℝ (y j)) u + (fderiv ℝ (y j) u).smulRight (L j))) + 0) u :=
    HasFDerivAt.add hd_sum (hasFDerivAt_const b u)
  rw [heq, hd_all.fderiv]
  simp only [add_zero, FunLike.coe_sum, Finset.sum_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private noncomputable def w₁EntryCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d w : ℕ)
    (r : Fin w) (c : Fin d) : NetWeights p q h d w →L[ℝ] ℝ :=
  ({ toFun := fun Θ ↦ Θ.w₁ r c
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : NetWeights p q h d w →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp]
private theorem w₁EntryCLM_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d w : ℕ)
    (r : Fin w) (c : Fin d) (Θ : NetWeights p q h d w) :
    w₁EntryCLM p q h d w r c Θ = Θ.w₁ r c := rfl

private noncomputable def wMidEntryCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d w : ℕ)
    (i : Fin h) (r c : Fin w) : NetWeights p q h d w →L[ℝ] ℝ :=
  ({ toFun := fun Θ ↦ Θ.wMid i r c
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : NetWeights p q h d w →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp]
private theorem wMidEntryCLM_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d w : ℕ)
    (i : Fin h) (r c : Fin w) (Θ : NetWeights p q h d w) :
    wMidEntryCLM p q h d w i r c Θ = Θ.wMid i r c := rfl

private noncomputable def wLastEntryCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d w : ℕ)
    (c : Fin w) : NetWeights p q h d w →L[ℝ] ℝ :=
  ({ toFun := fun Θ ↦ Θ.wLast 0 c
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : NetWeights p q h d w →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp]
private theorem wLastEntryCLM_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d w : ℕ)
    (c : Fin w) (Θ : NetWeights p q h d w) :
    wLastEntryCLM p q h d w c Θ = Θ.wLast 0 c := rfl

private noncomputable def b₁EntryCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d w : ℕ)
    (r : Fin w) : NetWeights p q h d w →L[ℝ] ℝ :=
  ({ toFun := fun Θ ↦ Θ.b₁ r
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : NetWeights p q h d w →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp]
private theorem b₁EntryCLM_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d w : ℕ)
    (r : Fin w) (Θ : NetWeights p q h d w) :
    b₁EntryCLM p q h d w r Θ = Θ.b₁ r := rfl

private noncomputable def bMidEntryCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d w : ℕ)
    (i : Fin h) (r : Fin w) : NetWeights p q h d w →L[ℝ] ℝ :=
  ({ toFun := fun Θ ↦ Θ.bMid i r
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : NetWeights p q h d w →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp]
private theorem bMidEntryCLM_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d w : ℕ)
    (i : Fin h) (r : Fin w) (Θ : NetWeights p q h d w) :
    bMidEntryCLM p q h d w i r Θ = Θ.bMid i r := rfl

private noncomputable def bLastCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d w : ℕ) :
    NetWeights p q h d w →L[ℝ] ℝ :=
  ({ toFun := fun Θ ↦ Θ.bLast
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : NetWeights p q h d w →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp]
private theorem bLastCLM_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d w : ℕ)
    (Θ : NetWeights p q h d w) :
    bLastCLM p q h d w Θ = Θ.bLast := rfl

/-- Each hidden-layer coordinate `Θ ↦ preActHidden σ x Θ k hk r` and
`Θ ↦ actHidden σ x Θ k hk r` is `C^2` whenever `σ` is `C^2`. -/
theorem contDiff_preActHidden_and_actHidden {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {h d w : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ h) :
    (∀ r : Fin w, ContDiff ℝ 2 (fun Θ : NetWeights p q h d w ↦ preActHidden σ x Θ k hk r)) ∧
    (∀ r : Fin w, ContDiff ℝ 2 (fun Θ : NetWeights p q h d w ↦ actHidden σ x Θ k hk r)) := by
  induction k with
  | zero =>
    have hpre : ∀ r : Fin w,
        ContDiff ℝ 2 (fun Θ : NetWeights p q h d w ↦ preActHidden σ x Θ 0 hk r) := fun r ↦ by
      have heq : (fun Θ : NetWeights p q h d w ↦ preActHidden σ x Θ 0 hk r) =
          fun Θ ↦ (∑ j : Fin d, w₁EntryCLM p q h d w r j Θ * (fun _ ↦ x j) Θ) +
            b₁EntryCLM p q h d w r Θ := by
        ext Θ
        simp [preActHidden_zero, Matrix.mulVec, dotProduct]
      rw [heq]
      exact contDiff_sum_clm_mul _ _ _ fun _ ↦ contDiff_const
    refine ⟨hpre, fun r ↦ ?_⟩
    have hact : (fun Θ : NetWeights p q h d w ↦ actHidden σ x Θ 0 hk r) =
        fun Θ ↦ σ (preActHidden σ x Θ 0 hk r) := by
      ext Θ; exact actHidden_eq_comp_preAct σ x Θ 0 hk r
    rw [hact]
    exact contDiff_comp_scalar hσ (hpre r)
  | succ k ih =>
    have hk' : k ≤ h := Nat.le_of_succ_le hk
    have hact_prev := (ih hk').2
    have hpre : ∀ r : Fin w,
        ContDiff ℝ 2 (fun Θ : NetWeights p q h d w ↦ preActHidden σ x Θ (k + 1) hk r) :=
      fun r ↦ by
      have heq : (fun Θ : NetWeights p q h d w ↦ preActHidden σ x Θ (k + 1) hk r) =
          fun Θ ↦ (∑ j : Fin w, wMidEntryCLM p q h d w ⟨k, hk⟩ r j Θ *
            actHidden σ x Θ k hk' j) + bMidEntryCLM p q h d w ⟨k, hk⟩ r Θ := by
        ext Θ
        simp [preActHidden_succ, Matrix.mulVec, dotProduct]
      rw [heq]
      exact contDiff_sum_clm_mul _ _ _ hact_prev
    refine ⟨hpre, fun r ↦ ?_⟩
    have hact : (fun Θ : NetWeights p q h d w ↦ actHidden σ x Θ (k + 1) hk r) =
        fun Θ ↦ σ (preActHidden σ x Θ (k + 1) hk r) := by
      ext Θ; exact actHidden_eq_comp_preAct σ x Θ (k + 1) hk r
    rw [hact]
    exact contDiff_comp_scalar hσ (hpre r)

theorem contDiff_preActHidden {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ h) (r : Fin w) :
    ContDiff ℝ 2 (fun Θ : NetWeights p q h d w ↦ preActHidden σ x Θ k hk r) :=
  (contDiff_preActHidden_and_actHidden hσ x k hk).1 r

theorem contDiff_actHidden {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ h) (r : Fin w) :
    ContDiff ℝ 2 (fun Θ : NetWeights p q h d w ↦ actHidden σ x Θ k hk r) :=
  (contDiff_preActHidden_and_actHidden hσ x k hk).2 r

theorem contDiff_preActLast {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) :
    ContDiff ℝ 2 (preActLast (p := p) (q := q) (h := h) (d := d) (w := w) σ x) := by
  have heq : preActLast (p := p) (q := q) (h := h) (d := d) (w := w) σ x =
      fun Θ ↦ (∑ j : Fin w, wLastEntryCLM p q h d w j Θ * actHidden σ x Θ h le_rfl j) +
        bLastCLM p q h d w Θ := by
    ext Θ
    simp [preActLast_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact contDiff_sum_clm_mul _ _ _ fun j ↦ contDiff_actHidden hσ x h le_rfl j

theorem contDiff_evalNet {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) :
    ContDiff ℝ 2 (evalNet (p := p) (q := q) (h := h) (d := d) (w := w) σ x) :=
  contDiff_comp_scalar hσ (contDiff_preActLast hσ x)

/-- `C^2` regularity of the network loss `netLoss σ loss x` on `NetWeights p q h d w`. -/
theorem contDiff_netLoss {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ loss : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (hloss : ContDiff ℝ 2 loss) (x : Fin d → ℝ) :
    ContDiff ℝ 2 (netLoss (p := p) (q := q) (h := h) (d := d) (w := w) σ loss x) :=
  contDiff_comp_scalar hloss (contDiff_evalNet hσ x)

/-- First-order directional derivative vector of `preActHidden σ x · k hk` along `Δ`. -/
noncomputable def dPreActHidden {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ h) (Θ Δ : NetWeights p q h d w) : Fin w → ℝ :=
  fun r ↦ fderiv ℝ (fun t ↦ preActHidden σ x t k hk r) Θ Δ

/-- First-order directional derivative vector of `actHidden σ x · k hk` along `Δ`. -/
noncomputable def dActHidden {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ h) (Θ Δ : NetWeights p q h d w) : Fin w → ℝ :=
  fun r ↦ fderiv ℝ (fun t ↦ actHidden σ x t k hk r) Θ Δ

/-- Second-order directional derivative vector of `preActHidden σ x · k hk` along `(Δ₁, Δ₂)`. -/
noncomputable def d2PreActHidden {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ h)
    (Θ Δ₁ Δ₂ : NetWeights p q h d w) : Fin w → ℝ :=
  fun r ↦ fderiv ℝ (fderiv ℝ (fun t ↦ preActHidden σ x t k hk r)) Θ Δ₂ Δ₁

/-- Second-order directional derivative vector of `actHidden σ x · k hk` along `(Δ₁, Δ₂)`. -/
noncomputable def d2ActHidden {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ h)
    (Θ Δ₁ Δ₂ : NetWeights p q h d w) : Fin w → ℝ :=
  fun r ↦ fderiv ℝ (fderiv ℝ (fun t ↦ actHidden σ x t k hk r)) Θ Δ₂ Δ₁

@[simp]
theorem dPreActHidden_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ h) (Θ Δ : NetWeights p q h d w) (r : Fin w) :
    dPreActHidden σ x k hk Θ Δ r = fderiv ℝ (fun t ↦ preActHidden σ x t k hk r) Θ Δ := by rfl

@[simp]
theorem dActHidden_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ h) (Θ Δ : NetWeights p q h d w) (r : Fin w) :
    dActHidden σ x k hk Θ Δ r = fderiv ℝ (fun t ↦ actHidden σ x t k hk r) Θ Δ := by rfl

@[simp]
theorem d2PreActHidden_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ h)
    (Θ Δ₁ Δ₂ : NetWeights p q h d w) (r : Fin w) :
    d2PreActHidden σ x k hk Θ Δ₁ Δ₂ r =
      fderiv ℝ (fderiv ℝ (fun t ↦ preActHidden σ x t k hk r)) Θ Δ₂ Δ₁ := by rfl

@[simp]
theorem d2ActHidden_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ h)
    (Θ Δ₁ Δ₂ : NetWeights p q h d w) (r : Fin w) :
    d2ActHidden σ x k hk Θ Δ₁ Δ₂ r =
      fderiv ℝ (fderiv ℝ (fun t ↦ actHidden σ x t k hk r)) Θ Δ₂ Δ₁ := by rfl

/-- Exact first-order chain rule at hidden layer `k`. -/
theorem dActHidden_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ h)
    (Θ Δ : NetWeights p q h d w) :
    dActHidden σ x k hk Θ Δ =
      (fun r ↦ deriv σ (preActHidden σ x Θ k hk r)) * dPreActHidden σ x k hk Θ Δ := by
  ext r
  simp only [dActHidden_apply, dPreActHidden_apply, Pi.mul_apply, actHidden_eq_comp_preAct]
  exact fderiv_comp_scalar_apply (hσ.differentiable (by norm_num))
    ((contDiff_preActHidden hσ x k hk r).differentiable (by norm_num)) Θ Δ

theorem dPreActHidden_zero_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (hk : 0 ≤ h) (Θ Δ : NetWeights p q h d w) :
    dPreActHidden σ x 0 hk Θ Δ = Δ.w₁ *ᵥ x + Δ.b₁ := by
  ext r
  have heq : (fun t : NetWeights p q h d w ↦ preActHidden σ x t 0 hk r) =
      fun t ↦ (∑ j : Fin d, w₁EntryCLM p q h d w r j t * (fun _ ↦ x j) t) +
        b₁EntryCLM p q h d w r t := by
    ext t
    simp [preActHidden_zero, Matrix.mulVec, dotProduct]
  rw [dPreActHidden_apply, heq, fderiv_sum_clm_mul_apply _ _ _ (fun _ ↦ differentiable_const _)]
  simp [Matrix.mulVec, dotProduct]

theorem dPreActHidden_succ_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (k : ℕ) (hk : k + 1 ≤ h)
    (Θ Δ : NetWeights p q h d w) :
    dPreActHidden σ x (k + 1) hk Θ Δ =
      (Δ.wMid ⟨k, hk⟩) *ᵥ actHidden σ x Θ k (Nat.le_of_succ_le hk) +
        (Θ.wMid ⟨k, hk⟩) *ᵥ dActHidden σ x k (Nat.le_of_succ_le hk) Θ Δ +
        Δ.bMid ⟨k, hk⟩ := by
  have hk' : k ≤ h := Nat.le_of_succ_le hk
  ext r
  have heq : (fun t : NetWeights p q h d w ↦ preActHidden σ x t (k + 1) hk r) =
      fun t ↦ (∑ j : Fin w, wMidEntryCLM p q h d w ⟨k, hk⟩ r j t *
        actHidden σ x t k hk' j) + bMidEntryCLM p q h d w ⟨k, hk⟩ r t := by
    ext t
    simp [preActHidden_succ, Matrix.mulVec, dotProduct]
  rw [dPreActHidden_apply, heq, fderiv_sum_clm_mul_apply _ _ _
    (fun j ↦ (contDiff_actHidden hσ x k hk' j).differentiable (by norm_num))]
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

theorem fderiv_preActLast_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (Θ Δ : NetWeights p q h d w) :
    fderiv ℝ (preActLast σ x) Θ Δ =
      (Δ.wLast *ᵥ actHidden σ x Θ h le_rfl) 0 +
        (Θ.wLast *ᵥ dActHidden σ x h le_rfl Θ Δ) 0 + Δ.bLast := by
  have heq : preActLast (p := p) (q := q) (h := h) (d := d) (w := w) σ x =
      fun t ↦ (∑ j : Fin w, wLastEntryCLM p q h d w j t * actHidden σ x t h le_rfl j) +
        bLastCLM p q h d w t := by
    ext t
    simp [preActLast_apply, Matrix.mulVec, dotProduct]
  rw [heq, fderiv_sum_clm_mul_apply _ _ _
    (fun j ↦ (contDiff_actHidden hσ x h le_rfl j).differentiable (by norm_num))]
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

theorem fderiv_evalNet_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (Θ Δ : NetWeights p q h d w) :
    fderiv ℝ (evalNet σ x) Θ Δ =
      deriv σ (preActLast σ x Θ) * fderiv ℝ (preActLast σ x) Θ Δ :=
  fderiv_comp_scalar_apply (hσ.differentiable (by norm_num))
    ((contDiff_preActLast hσ x).differentiable (by norm_num)) Θ Δ

theorem fderiv_netLoss_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ loss : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (hloss : ContDiff ℝ 2 loss) (x : Fin d → ℝ)
    (Θ Δ : NetWeights p q h d w) :
    fderiv ℝ (netLoss σ loss x) Θ Δ =
      deriv loss (evalNet σ x Θ) * fderiv ℝ (evalNet σ x) Θ Δ :=
  fderiv_comp_scalar_apply (hloss.differentiable (by norm_num))
    ((contDiff_evalNet hσ x).differentiable (by norm_num)) Θ Δ

/-- Exact second-order chain rule at hidden layer `k` (Section `\label{subsection:selectpq}`). -/
theorem d2ActHidden_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ h)
    (Θ Δ₁ Δ₂ : NetWeights p q h d w) :
    d2ActHidden σ x k hk Θ Δ₁ Δ₂ =
      (fun r ↦ deriv (deriv σ) (preActHidden σ x Θ k hk r)) *
        (dPreActHidden σ x k hk Θ Δ₂ * dPreActHidden σ x k hk Θ Δ₁) +
      (fun r ↦ deriv σ (preActHidden σ x Θ k hk r)) * d2PreActHidden σ x k hk Θ Δ₁ Δ₂ := by
  ext r
  simp only [d2ActHidden_apply, dPreActHidden_apply, d2PreActHidden_apply, Pi.add_apply,
    Pi.mul_apply, actHidden_eq_comp_preAct]
  rw [fderiv2_comp_scalar_apply hσ (contDiff_preActHidden hσ x k hk r) Θ Δ₁ Δ₂]
  ring

theorem d2PreActHidden_zero_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (hk : 0 ≤ h) (Θ Δ₁ Δ₂ : NetWeights p q h d w) :
    d2PreActHidden σ x 0 hk Θ Δ₁ Δ₂ = 0 := by
  ext r
  have heq : (fun t : NetWeights p q h d w ↦ preActHidden σ x t 0 hk r) =
      fun t ↦ (∑ j : Fin d, w₁EntryCLM p q h d w r j t * (fun _ ↦ x j) t) +
        b₁EntryCLM p q h d w r t := by
    ext t
    simp [preActHidden_zero, Matrix.mulVec, dotProduct]
  rw [d2PreActHidden_apply, heq, fderiv2_sum_clm_mul_apply _ _ _ (fun _ ↦ contDiff_const)]
  simp

theorem d2PreActHidden_succ_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (k : ℕ) (hk : k + 1 ≤ h)
    (Θ Δ₁ Δ₂ : NetWeights p q h d w) :
    d2PreActHidden σ x (k + 1) hk Θ Δ₁ Δ₂ =
      (Δ₁.wMid ⟨k, hk⟩) *ᵥ dActHidden σ x k (Nat.le_of_succ_le hk) Θ Δ₂ +
      (Δ₂.wMid ⟨k, hk⟩) *ᵥ dActHidden σ x k (Nat.le_of_succ_le hk) Θ Δ₁ +
      (Θ.wMid ⟨k, hk⟩) *ᵥ d2ActHidden σ x k (Nat.le_of_succ_le hk) Θ Δ₁ Δ₂ := by
  have hk' : k ≤ h := Nat.le_of_succ_le hk
  ext r
  have heq : (fun t : NetWeights p q h d w ↦ preActHidden σ x t (k + 1) hk r) =
      fun t ↦ (∑ j : Fin w, wMidEntryCLM p q h d w ⟨k, hk⟩ r j t *
        actHidden σ x t k hk' j) + bMidEntryCLM p q h d w ⟨k, hk⟩ r t := by
    ext t
    simp [preActHidden_succ, Matrix.mulVec, dotProduct]
  rw [d2PreActHidden_apply, heq,
    fderiv2_sum_clm_mul_apply _ _ _ (fun j ↦ contDiff_actHidden hσ x k hk' j)]
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

theorem fderiv2_preActLast_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (Θ Δ₁ Δ₂ : NetWeights p q h d w) :
    fderiv ℝ (fderiv ℝ (preActLast σ x)) Θ Δ₂ Δ₁ =
      (Δ₁.wLast *ᵥ dActHidden σ x h le_rfl Θ Δ₂) 0 +
      (Δ₂.wLast *ᵥ dActHidden σ x h le_rfl Θ Δ₁) 0 +
      (Θ.wLast *ᵥ d2ActHidden σ x h le_rfl Θ Δ₁ Δ₂) 0 := by
  have heq : preActLast (p := p) (q := q) (h := h) (d := d) (w := w) σ x =
      fun t ↦ (∑ j : Fin w, wLastEntryCLM p q h d w j t * actHidden σ x t h le_rfl j) +
        bLastCLM p q h d w t := by
    ext t
    simp [preActLast_apply, Matrix.mulVec, dotProduct]
  rw [heq, fderiv2_sum_clm_mul_apply _ _ _ (fun j ↦ contDiff_actHidden hσ x h le_rfl j)]
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

theorem fderiv2_evalNet_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (Θ Δ₁ Δ₂ : NetWeights p q h d w) :
    fderiv ℝ (fderiv ℝ (evalNet σ x)) Θ Δ₂ Δ₁ =
      deriv (deriv σ) (preActLast σ x Θ) *
          fderiv ℝ (preActLast σ x) Θ Δ₂ * fderiv ℝ (preActLast σ x) Θ Δ₁ +
        deriv σ (preActLast σ x Θ) * fderiv ℝ (fderiv ℝ (preActLast σ x)) Θ Δ₂ Δ₁ :=
  fderiv2_comp_scalar_apply hσ (contDiff_preActLast hσ x) Θ Δ₁ Δ₂

theorem fderiv2_netLoss_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ loss : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (hloss : ContDiff ℝ 2 loss) (x : Fin d → ℝ)
    (Θ Δ₁ Δ₂ : NetWeights p q h d w) :
    fderiv ℝ (fderiv ℝ (netLoss σ loss x)) Θ Δ₂ Δ₁ =
      deriv (deriv loss) (evalNet σ x Θ) *
          fderiv ℝ (evalNet σ x) Θ Δ₂ * fderiv ℝ (evalNet σ x) Θ Δ₁ +
        deriv loss (evalNet σ x Θ) * fderiv ℝ (fderiv ℝ (evalNet σ x)) Θ Δ₂ Δ₁ :=
  fderiv2_comp_scalar_apply hloss (contDiff_evalNet hσ x) Θ Δ₁ Δ₂

end FrechetCalculus

section FirstOrderBounds

/-- Width-independent recursive bound on `‖dPreActHidden σ x k hk Θ Δ‖_{(q, mean)}` for `Θ ∈ Ω_C`
and `‖Δ‖_{block} ≤ 1`. -/
def dPreActBound (B_x C Lσ A₀ : ℝ) : ℕ → ℝ
  | 0 => B_x + 1
  | k + 1 => forwardBound B_x C Lσ A₀ k + C * (Lσ * dPreActBound B_x C Lσ A₀ k) + 1

/-- Width-independent recursive bound on `‖dActHidden σ x k hk Θ Δ‖_{(q, mean)}` for `Θ ∈ Ω_C`
and `‖Δ‖_{block} ≤ 1`. -/
def dActBound (B_x C Lσ A₀ : ℝ) (k : ℕ) : ℝ :=
  Lσ * dPreActBound B_x C Lσ A₀ k

/-- Width-independent bound on `|fderiv ℝ (preActLast σ x) Θ Δ|` for `Θ ∈ Ω_C` and `‖Δ‖ ≤ 1`. -/
def preActLastDerivBound (B_x C Lσ A₀ : ℝ) (h : ℕ) : ℝ :=
  forwardBound B_x C Lσ A₀ h + C * dActBound B_x C Lσ A₀ h + 1

/-- Width-independent bound on `|fderiv ℝ (evalNet σ x) Θ Δ|` for `Θ ∈ Ω_C` and `‖Δ‖ ≤ 1`. -/
def evalDerivBound (B_x C Lσ A₀ : ℝ) (h : ℕ) : ℝ :=
  Lσ * preActLastDerivBound B_x C Lσ A₀ h

@[simp]
theorem dPreActBound_zero (B_x C Lσ A₀ : ℝ) :
    dPreActBound B_x C Lσ A₀ 0 = B_x + 1 := by rfl

@[simp]
theorem dPreActBound_succ (B_x C Lσ A₀ : ℝ) (k : ℕ) :
    dPreActBound B_x C Lσ A₀ (k + 1) =
      forwardBound B_x C Lσ A₀ k + C * (Lσ * dPreActBound B_x C Lσ A₀ k) + 1 := by rfl

@[simp]
theorem dActBound_apply (B_x C Lσ A₀ : ℝ) (k : ℕ) :
    dActBound B_x C Lσ A₀ k = Lσ * dPreActBound B_x C Lσ A₀ k := by rfl

@[simp]
theorem preActLastDerivBound_apply (B_x C Lσ A₀ : ℝ) (h : ℕ) :
    preActLastDerivBound B_x C Lσ A₀ h =
      forwardBound B_x C Lσ A₀ h + C * dActBound B_x C Lσ A₀ h + 1 := by rfl

@[simp]
theorem evalDerivBound_apply (B_x C Lσ A₀ : ℝ) (h : ℕ) :
    evalDerivBound B_x C Lσ A₀ h = Lσ * preActLastDerivBound B_x C Lσ A₀ h := by rfl

theorem dPreActBound_nonneg {B_x C Lσ A₀ : ℝ} (hBx : 0 ≤ B_x) (hC : 0 ≤ C) (hL : 0 ≤ Lσ)
    (hA : 0 ≤ A₀) (k : ℕ) : 0 ≤ dPreActBound B_x C Lσ A₀ k := by
  induction k with
  | zero =>
    rw [dPreActBound_zero]
    linarith
  | succ k ih =>
    rw [dPreActBound_succ]
    have hf := forwardBound_nonneg hBx hC hL hA k
    positivity

/-- Simultaneous width-independent bounds on `‖dPreActHidden‖_{(q, mean)}` and
`‖dActHidden‖_{(q, mean)}` along any unit-ball perturbation `‖Δ‖ ≤ 1`. -/
theorem norm_dPreActHidden_and_dActHidden_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ}
    {σ : ℝ → ℝ} {Lσ A₀ B_x C : ℝ} (hσ : ContDiff ℝ 2 σ) (hL : ∀ z, |deriv σ z| ≤ Lσ)
    (hA : |σ 0| ≤ A₀) (hC : 0 ≤ C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ B_x)
    {Θ Δ : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C) (hΔ : ‖Δ‖ ≤ 1)
    (k : ℕ) (hk : k ≤ h) :
    ‖toMeanLp q (dPreActHidden σ x k hk Θ Δ)‖ ≤ dPreActBound B_x C Lσ A₀ k ∧
    ‖toMeanLp q (dActHidden σ x k hk Θ Δ)‖ ≤ dActBound B_x C Lσ A₀ k := by
  have hp : 1 ≤ p := Fact.out
  have hq : 1 ≤ q := Fact.out
  have hσ1 : Differentiable ℝ σ := hσ.differentiable (by norm_num)
  have hL0 : 0 ≤ Lσ := (abs_nonneg _).trans (hL 0)
  have hΘ_norm : ‖Θ‖ ≤ C := mem_weightBall_iff.mp hΘ
  induction k with
  | zero =>
    have hpre : ‖toMeanLp q (dPreActHidden σ x 0 hk Θ Δ)‖ ≤ B_x + 1 := by
      rw [dPreActHidden_zero_eq, map_add]
      calc ‖toMeanLp q (Δ.w₁ *ᵥ x) + toMeanLp q Δ.b₁‖
          ≤ ‖toMeanLp q (Δ.w₁ *ᵥ x)‖ + ‖toMeanLp q Δ.b₁‖ := norm_add_le _ _
        _ ≤ lpToMeanOpNorm 1 q Δ.w₁ * ‖WithLp.toLp 1 x‖ + ‖WithLp.toLp ⊤ Δ.b₁‖ :=
            add_le_add (lpToMeanOpNorm_mul_vec_le 1 q Δ.w₁ x) (norm_toMeanLp_le_top hq Δ.b₁)
        _ ≤ 1 * B_x + 1 := by
            refine add_le_add ?_ ((norm_b₁_le Δ).trans hΔ)
            exact mul_le_mul ((lpToMeanOpNorm_w₁_le Δ).trans hΔ) hx (norm_nonneg _) zero_le_one
        _ = B_x + 1 := by ring
    refine ⟨by simpa only [dPreActBound_zero] using hpre, ?_⟩
    rw [dActHidden_eq hσ, dActBound_apply, dPreActBound_zero]
    exact (norm_toMeanLp_mul_le_const hq hL0 _ _ fun r ↦ hL _).trans
      (mul_le_mul_of_nonneg_left hpre hL0)
  | succ k ih =>
    have hk' : k ≤ h := Nat.le_of_succ_le hk
    have hdAct_prev := (ih hk').2
    have hact_prev := norm_actHidden_le hpq hσ1 hL hA hC hx hΘ k hk'
    have hpre : ‖toMeanLp q (dPreActHidden σ x (k + 1) hk Θ Δ)‖ ≤
        dPreActBound B_x C Lσ A₀ (k + 1) := by
      rw [dPreActHidden_succ_eq hσ, map_add, map_add, dPreActBound_succ]
      calc ‖toMeanLp q ((Δ.wMid ⟨k, hk⟩) *ᵥ actHidden σ x Θ k hk') +
              toMeanLp q ((Θ.wMid ⟨k, hk⟩) *ᵥ dActHidden σ x k hk' Θ Δ) +
              toMeanLp q (Δ.bMid ⟨k, hk⟩)‖
          ≤ (‖toMeanLp q ((Δ.wMid ⟨k, hk⟩) *ᵥ actHidden σ x Θ k hk')‖ +
              ‖toMeanLp q ((Θ.wMid ⟨k, hk⟩) *ᵥ dActHidden σ x k hk' Θ Δ)‖) +
              ‖toMeanLp q (Δ.bMid ⟨k, hk⟩)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (meanOpNorm p q (Δ.wMid ⟨k, hk⟩) * ‖toMeanLp p (actHidden σ x Θ k hk')‖ +
              meanOpNorm p q (Θ.wMid ⟨k, hk⟩) * ‖toMeanLp p (dActHidden σ x k hk' Θ Δ)‖) +
              ‖WithLp.toLp ⊤ (Δ.bMid ⟨k, hk⟩)‖ :=
            add_le_add (add_le_add (meanOpNorm_mul_vec_le p q _ _)
              (meanOpNorm_mul_vec_le p q _ _)) (norm_toMeanLp_le_top hq _)
        _ ≤ (1 * ‖toMeanLp q (actHidden σ x Θ k hk')‖ +
              C * ‖toMeanLp q (dActHidden σ x k hk' Θ Δ)‖) + 1 := by
            refine add_le_add (add_le_add ?_ ?_) ((norm_bMid_le Δ ⟨k, hk⟩).trans hΔ)
            · exact mul_le_mul ((meanOpNorm_wMid_le Δ ⟨k, hk⟩).trans hΔ)
                (norm_toMeanLp_mono hp hpq _) (norm_nonneg _) zero_le_one
            · exact mul_le_mul ((meanOpNorm_wMid_le Θ ⟨k, hk⟩).trans hΘ_norm)
                (norm_toMeanLp_mono hp hpq _) (norm_nonneg _) hC
        _ ≤ forwardBound B_x C Lσ A₀ k + C * (Lσ * dPreActBound B_x C Lσ A₀ k) + 1 := by
            rw [one_mul]
            rw [dActBound_apply] at hdAct_prev
            gcongr
    refine ⟨hpre, ?_⟩
    rw [dActHidden_eq hσ, dActBound_apply]
    exact (norm_toMeanLp_mul_le_const hq hL0 _ _ fun r ↦ hL _).trans
      (mul_le_mul_of_nonneg_left hpre hL0)

theorem norm_dPreActHidden_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) {h d w : ℕ}
    {σ : ℝ → ℝ} {Lσ A₀ B_x C : ℝ} (hσ : ContDiff ℝ 2 σ) (hL : ∀ z, |deriv σ z| ≤ Lσ)
    (hA : |σ 0| ≤ A₀) (hC : 0 ≤ C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ B_x)
    {Θ Δ : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C) (hΔ : ‖Δ‖ ≤ 1)
    (k : ℕ) (hk : k ≤ h) :
    ‖toMeanLp q (dPreActHidden σ x k hk Θ Δ)‖ ≤ dPreActBound B_x C Lσ A₀ k :=
  (norm_dPreActHidden_and_dActHidden_le hpq hσ hL hA hC hx hΘ hΔ k hk).1

theorem norm_dActHidden_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) {h d w : ℕ}
    {σ : ℝ → ℝ} {Lσ A₀ B_x C : ℝ} (hσ : ContDiff ℝ 2 σ) (hL : ∀ z, |deriv σ z| ≤ Lσ)
    (hA : |σ 0| ≤ A₀) (hC : 0 ≤ C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ B_x)
    {Θ Δ : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C) (hΔ : ‖Δ‖ ≤ 1)
    (k : ℕ) (hk : k ≤ h) :
    ‖toMeanLp q (dActHidden σ x k hk Θ Δ)‖ ≤ dActBound B_x C Lσ A₀ k :=
  (norm_dPreActHidden_and_dActHidden_le hpq hσ hL hA hC hx hΘ hΔ k hk).2

/-- Scalar output-row bound `|(W *ᵥ v) 0| ≤ ‖W‖_{(p, mean) → ∞} * ‖v‖_{(p, mean)}`. -/
theorem abs_mulVec_fin_one_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℕ}
    (W : Matrix (Fin 1) (Fin w) ℝ) (v : Fin w → ℝ) :
    |(W *ᵥ v) 0| ≤ meanOpNorm p ⊤ W * ‖toMeanLp p v‖ := by
  have h0 : |(W *ᵥ v) 0| ≤ ‖WithLp.toLp ⊤ (W *ᵥ v)‖ := by
    simpa using PiLp.norm_apply_le (WithLp.toLp (p := ⊤) (W *ᵥ v)) 0
  have h1 := meanOpNorm_mul_vec_le p ⊤ W v
  rw [norm_toMeanLp_top] at h1
  exact h0.trans h1

/-- Uniform first-order bound on `|fderiv ℝ (preActLast σ x) Θ Δ|` over `Θ ∈ Ω_C` and
`‖Δ‖ ≤ 1`. -/
theorem abs_fderiv_preActLast_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ}
    {σ : ℝ → ℝ} {Lσ A₀ B_x C : ℝ} (hσ : ContDiff ℝ 2 σ) (hL : ∀ z, |deriv σ z| ≤ Lσ)
    (hA : |σ 0| ≤ A₀) (hC : 0 ≤ C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ B_x)
    {Θ Δ : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C) (hΔ : ‖Δ‖ ≤ 1) :
    |fderiv ℝ (preActLast σ x) Θ Δ| ≤ preActLastDerivBound B_x C Lσ A₀ h := by
  have hp : 1 ≤ p := Fact.out
  have hσ1 : Differentiable ℝ σ := hσ.differentiable (by norm_num)
  have hΘ_norm : ‖Θ‖ ≤ C := mem_weightBall_iff.mp hΘ
  have hact := norm_actHidden_le hpq hσ1 hL hA hC hx hΘ h le_rfl
  have hdAct := norm_dActHidden_le hpq hσ hL hA hC hx hΘ hΔ h le_rfl
  rw [fderiv_preActLast_apply hσ, preActLastDerivBound_apply]
  calc |(Δ.wLast *ᵥ actHidden σ x Θ h le_rfl) 0 +
          (Θ.wLast *ᵥ dActHidden σ x h le_rfl Θ Δ) 0 + Δ.bLast|
      ≤ (|(Δ.wLast *ᵥ actHidden σ x Θ h le_rfl) 0| +
          |(Θ.wLast *ᵥ dActHidden σ x h le_rfl Θ Δ) 0|) + |Δ.bLast| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (meanOpNorm p ⊤ Δ.wLast * ‖toMeanLp p (actHidden σ x Θ h le_rfl)‖ +
          meanOpNorm p ⊤ Θ.wLast * ‖toMeanLp p (dActHidden σ x h le_rfl Θ Δ)‖) + |Δ.bLast| :=
        add_le_add (add_le_add (abs_mulVec_fin_one_le _ _) (abs_mulVec_fin_one_le _ _)) le_rfl
    _ ≤ (1 * ‖toMeanLp q (actHidden σ x Θ h le_rfl)‖ +
          C * ‖toMeanLp q (dActHidden σ x h le_rfl Θ Δ)‖) + 1 := by
        refine add_le_add (add_le_add ?_ ?_) ((abs_bLast_le Δ).trans hΔ)
        · exact mul_le_mul ((meanOpNorm_wLast_le Δ).trans hΔ)
            (norm_toMeanLp_mono hp hpq _) (norm_nonneg _) zero_le_one
        · exact mul_le_mul ((meanOpNorm_wLast_le Θ).trans hΘ_norm)
            (norm_toMeanLp_mono hp hpq _) (norm_nonneg _) hC
    _ ≤ forwardBound B_x C Lσ A₀ h + C * dActBound B_x C Lσ A₀ h + 1 := by
        rw [one_mul]
        gcongr

/-- Uniform first-order bound on `|fderiv ℝ (evalNet σ x) Θ Δ|` over `Θ ∈ Ω_C` and `‖Δ‖ ≤ 1`. -/
theorem abs_fderiv_evalNet_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ}
    {σ : ℝ → ℝ} {Lσ A₀ B_x C : ℝ} (hσ : ContDiff ℝ 2 σ) (hL : ∀ z, |deriv σ z| ≤ Lσ)
    (hA : |σ 0| ≤ A₀) (hC : 0 ≤ C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ B_x)
    {Θ Δ : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C) (hΔ : ‖Δ‖ ≤ 1) :
    |fderiv ℝ (evalNet σ x) Θ Δ| ≤ evalDerivBound B_x C Lσ A₀ h := by
  have hL0 : 0 ≤ Lσ := (abs_nonneg _).trans (hL 0)
  rw [fderiv_evalNet_apply hσ, abs_mul, evalDerivBound_apply]
  exact mul_le_mul (hL _) (abs_fderiv_preActLast_le hpq hσ hL hA hC hx hΘ hΔ)
    (abs_nonneg _) hL0

end FirstOrderBounds

end Papers.arxiv_2603_09952
