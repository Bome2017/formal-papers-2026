module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Pivi, Jiachang Liu, Andrea Lodi,
   "First-Order Primal-Dual Repairs for Scalable Branch and Bound", arXiv:2610.26509,
   https://arxiv.org/abs/2610.26509. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26509.CondatVuSplitting
public import Papers.arxiv_2610_26509.PrimalRepair

import PaperLib.Analysis.Convex.ConjugateSmoothness
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Safe Dual Lower Bounds and Conjugate Bregman Estimates (`arXiv:2610.26509`)

Formalization under standard Lean axioms of the safe dual lower bound constructions
(Algorithm 1), conjugate Bregman divergence identities (Lemma 1), and violation-controlled
surrogate lower-bound estimates (Lemma 2) from Section 4.2 and Appendix C of
*First-Order Primal-Dual Repairs for Scalable Branch and Bound* by Francesco Pivi, Jiachang Liu,
and Andrea Lodi (`arXiv:2610.26509`).

## Main declarations

* **Algorithmic Dual Reconstruction & Residuals**: `algDualZeta`, `algDualU`, `algRepairedDualU`,
  `algSafeLowerBoundRepair`, `algSafeLowerBoundViolation`, `repairDualGap`, `violationDualGap`,
  `nodeResidualVec`, `nodeResidualNorm`, `nodeResidualNorm_nonneg`.
* **Conjugate Bregman Divergences & Exact Gap Identities**: `bregmanF`, `bregmanG`, `bregmanH`,
  `totalBregman`, `bregmanF_nonneg`, `bregmanG_nonneg`, `bregmanH_nonneg`,
  `totalBregman_nonneg`, `dualOptimalValue_sub_dualObj_eq_totalBregman_add_inner`,
  `lemma_lower_bounds_are_valid_repair`, `lemma_lower_bounds_are_valid_violation`,
  `lemma_lower_bounds_are_valid`.
* **Surrogate Dual-Gap Estimates**: `lemma_surrogate_lower_bounds_repair`,
  `lemma_surrogate_lower_bounds_violation`, `lemma_surrogate_lower_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_2610_26509

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

/-! ### 1. Algorithmic Dual Reconstruction and Fixed-Point Residual -/

/-- Reconstructed dual gradient multiplier `ζ⁺ = gradf (A β)` at iterate `z = (β, ν)`. -/
noncomputable def algDualZeta {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) : PrimalSpace n := gradf (A z.ofLp.1)

/-- Definitional formula for `algDualZeta`. -/
theorem algDualZeta_def {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    algDualZeta gradf A z = gradf (A z.ofLp.1) := rfl

/-- Reconstructed dual multiplier `u⁺ = σ⁻¹ • (β - β⁺) - A† ζ⁺ - K† ν` from one step. -/
noncomputable def algDualU {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) : PrimalSpace p :=
  (σ : ℝ)⁻¹ • (z.ofLp.1 - (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.1) -
    ContinuousLinearMap.adjoint A (algDualZeta gradf A z) -
    ContinuousLinearMap.adjoint (stackedIdOp m p) z.ofLp.2

/-- Definitional formula for `algDualU`. -/
theorem algDualU_def {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) : algDualU gradf A g C₀ C σ τ z =
    (σ : ℝ)⁻¹ • (z.ofLp.1 - (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.1) -
      ContinuousLinearMap.adjoint A (algDualZeta gradf A z) -
      ContinuousLinearMap.adjoint (stackedIdOp m p) z.ofLp.2 := rfl

/-- Repaired dual multiplier `ũ = -A† ζ⁺ - K† ν⁺` eliminating the dual equality violation. -/
noncomputable def algRepairedDualU {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) : PrimalSpace p :=
  repairedDualU A m (algDualZeta gradf A z) (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2

/-- Definitional formula for `algRepairedDualU`. -/
theorem algRepairedDualU_def {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    algRepairedDualU gradf A g C₀ C σ τ z =
      repairedDualU A m (algDualZeta gradf A z)
        (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2 := rfl

/-- Repaired dual lower bound evaluated at the one-step Condat–Vũ reconstruction. -/
noncomputable def algSafeLowerBoundRepair {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (gradf : PrimalSpace n → PrimalSpace n) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) : EReal :=
  lbRepair f A g C₀ C (algDualZeta gradf A z) (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2

/-- Definitional formula for `algSafeLowerBoundRepair`. -/
theorem algSafeLowerBoundRepair_def {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (gradf : PrimalSpace n → PrimalSpace n) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    algSafeLowerBoundRepair f A g C₀ C gradf σ τ z =
      lbRepair f A g C₀ C (algDualZeta gradf A z)
        (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2 := rfl

/-- Violation-penalized dual lower bound evaluated at the one-step Condat–Vũ reconstruction. -/
noncomputable def algSafeLowerBoundViolation {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (gradf : PrimalSpace n → PrimalSpace n)
    (D : Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) : EReal :=
  lbViolation f A g C₀ C D (algDualZeta gradf A z) (algDualU gradf A g C₀ C σ τ z)
    (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2

/-- Definitional formula for `algSafeLowerBoundViolation`. -/
theorem algSafeLowerBoundViolation_def {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (gradf : PrimalSpace n → PrimalSpace n)
    (D : Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    algSafeLowerBoundViolation f A g C₀ C gradf D σ τ z = lbViolation f A g C₀ C D
      (algDualZeta gradf A z) (algDualU gradf A g C₀ C σ τ z)
      (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2 := rfl

/-- Dual optimality gap `d⋆ - LB_repair(z)` of the repaired dual lower bound. -/
noncomputable def repairDualGap {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (gradf : PrimalSpace n → PrimalSpace n) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) : EReal :=
  dualOptimalValue f A g C₀ C - algSafeLowerBoundRepair f A g C₀ C gradf σ τ z

/-- Definitional formula for `repairDualGap`. -/
theorem repairDualGap_def {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (gradf : PrimalSpace n → PrimalSpace n) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    repairDualGap f A g C₀ C gradf σ τ z =
      dualOptimalValue f A g C₀ C - algSafeLowerBoundRepair f A g C₀ C gradf σ τ z := rfl

/-- Dual optimality gap `d⋆ - LB_violation(z)` of the violation-penalized lower bound. -/
noncomputable def violationDualGap {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (gradf : PrimalSpace n → PrimalSpace n)
    (D : Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) : EReal :=
  dualOptimalValue f A g C₀ C - algSafeLowerBoundViolation f A g C₀ C gradf D σ τ z

/-- Definitional formula for `violationDualGap`. -/
theorem violationDualGap_def {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (gradf : PrimalSpace n → PrimalSpace n)
    (D : Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    violationDualGap f A g C₀ C gradf D σ τ z =
      dualOptimalValue f A g C₀ C - algSafeLowerBoundViolation f A g C₀ C gradf D σ τ z := rfl

/-- One-step fixed-point residual vector `r = z - nodeCondatVuStep gradf A g C₀ C σ τ z`. -/
noncomputable def nodeResidualVec {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    WithLp 2 (PrimalSpace p × DualConstraintSpace m p) := z - nodeCondatVuStep gradf A g C₀ C σ τ z

/-- Definitional formula for `nodeResidualVec`. -/
theorem nodeResidualVec_def {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    nodeResidualVec gradf A g C₀ C σ τ z = z - nodeCondatVuStep gradf A g C₀ C σ τ z := rfl

/-- `nodeMetricOp`-weighted fixed-point residual norm `‖z - nodeCondatVuStep ... z‖_M`. -/
noncomputable def nodeResidualNorm {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) : ℝ :=
  MonotoneOperator.metricNorm (nodeMetricOp m p σ τ) (nodeResidualVec gradf A g C₀ C σ τ z)

/-- Definitional formula for `nodeResidualNorm`. -/
theorem nodeResidualNorm_def {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    nodeResidualNorm gradf A g C₀ C σ τ z =
      MonotoneOperator.metricNorm (nodeMetricOp m p σ τ)
        (nodeResidualVec gradf A g C₀ C σ τ z) := rfl

/-- Nonnegativity of `nodeResidualNorm`. -/
theorem nodeResidualNorm_nonneg {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    0 ≤ nodeResidualNorm gradf A g C₀ C σ τ z := MonotoneOperator.metricNorm_nonneg _ _

private lemma algDualTriple_conjugates_ne_top {m n p : ℕ} {f : PrimalSpace n → ℝ}
    {gradf : PrimalSpace n → PrimalSpace n} (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    {g : PrimalSpace p → EReal} {C₀ : Set (PrimalSpace p)} {C : Fin m → Set (PrimalSpace p)}
    {σ τ : ℝ≥0} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : ∀ y, HasFDerivAt f (innerSL ℝ (gradf y)) y) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {qr : PrimalSpace p × ℝ | g qr.1 ≤ qr.2})
    (hg_lsc : LowerSemicontinuous g) (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
    (hC₀_conv : Convex ℝ C₀) (hC_conv : ∀ i, Convex ℝ (C i))
    (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i)) (hσ : 0 < σ) (hτ : 0 < τ)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal))
        (algDualZeta gradf A z) ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g (algDualU gradf A g C₀ C σ τ z) ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
        (nodeConstraintIndicator C₀ C) (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2 ≠ ⊤ := by
  refine ⟨TauCeti.fenchelConjugate_coe_grad_ne_top (g := gradf) hf_conv (hf_diff (A z.ofLp.1)),
    ?_, ?_⟩
  · have hsub := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
      (innerₗ (PrimalSpace p)) (mem_subdifferential_nodeCondatVuStep_fst gradf A C₀ C τ
        hg_prop hg_conv hg_lsc hσ z)
    rw [show (innerₗ (PrimalSpace p)).flip = innerₗ (PrimalSpace p) from
      LinearMap.ext₂ fun x y ↦ real_inner_comm x y] at hsub
    exact TauCeti.ne_top_of_mem_subdifferential (innerₗ (PrimalSpace p)) hsub
  · exact TauCeti.ne_top_of_mem_subdifferential (innerₗ (DualConstraintSpace m p))
      (mem_subdifferential_nodeCondatVuStep_snd gradf A g σ
        hne hC₀_conv hC_conv hC₀_closed hC_closed hτ z)


/-! ### 2. Conjugate Bregman Divergences and Valid Lower-Bound Identities -/

/-- Conjugate Bregman divergence `B_f(ζ) = f*(ζ) - f*(ζ⋆) - ⟪A β⋆, ζ - ζ⋆⟫` for `f`. -/
noncomputable def bregmanF {n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (βStar : PrimalSpace p)
    (ζStar ζ : PrimalSpace n) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal)) ζ -
    TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal)) ζStar -
    ((⟪A βStar, ζ - ζStar⟫_ℝ : ℝ) : EReal)

/-- Definitional formula for `bregmanF`. -/
theorem bregmanF_def {n p : ℕ} (f : PrimalSpace n → ℝ) (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    (βStar : PrimalSpace p) (ζStar ζ : PrimalSpace n) : bregmanF f A βStar ζStar ζ =
    TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal)) ζ -
      TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal)) ζStar -
      ((⟪A βStar, ζ - ζStar⟫_ℝ : ℝ) : EReal) := rfl

/-- Conjugate Bregman divergence `B_g(u) = g*(u) - g*(u⋆) - ⟪β⋆, u - u⋆⟫` for `g`. -/
noncomputable def bregmanG {p : ℕ} (g : PrimalSpace p → EReal) (βStar uStar u : PrimalSpace p) :
    EReal :=
  TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u -
    TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g uStar -
    ((⟪βStar, u - uStar⟫_ℝ : ℝ) : EReal)

/-- Definitional formula for `bregmanG`. -/
theorem bregmanG_def {p : ℕ} (g : PrimalSpace p → EReal) (βStar uStar u : PrimalSpace p) :
    bregmanG g βStar uStar u = TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u -
      TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g uStar -
      ((⟪βStar, u - uStar⟫_ℝ : ℝ) : EReal) := rfl

/-- Conjugate Bregman divergence `B_h(ν) = h*(ν) - h*(ν⋆) - ⟪K β⋆, ν - ν⋆⟫` for `h`. -/
noncomputable def bregmanH {m p : ℕ} (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (βStar : PrimalSpace p) (νStar ν : DualConstraintSpace m p) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p)) (nodeConstraintIndicator C₀ C) ν -
    TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) νStar -
    ((⟪stackedIdOp m p βStar, ν - νStar⟫_ℝ : ℝ) : EReal)

/-- Definitional formula for `bregmanH`. -/
theorem bregmanH_def {m p : ℕ} (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (βStar : PrimalSpace p) (νStar ν : DualConstraintSpace m p) : bregmanH C₀ C βStar νStar ν =
    TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p)) (nodeConstraintIndicator C₀ C) ν -
      TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
        (nodeConstraintIndicator C₀ C) νStar -
      ((⟪stackedIdOp m p βStar, ν - νStar⟫_ℝ : ℝ) : EReal) := rfl

/-- Total conjugate Bregman divergence `B(ζ, u, ν) = B_f(ζ) + B_g(u) + B_h(ν)`. -/
noncomputable def totalBregman {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (βStar : PrimalSpace p) (ζStar : PrimalSpace n) (uStar : PrimalSpace p)
    (νStar : DualConstraintSpace m p) (ζ : PrimalSpace n) (u : PrimalSpace p)
    (ν : DualConstraintSpace m p) : EReal :=
  bregmanF f A βStar ζStar ζ + bregmanG g βStar uStar u + bregmanH C₀ C βStar νStar ν

/-- Definitional formula for `totalBregman`. -/
theorem totalBregman_def {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (βStar : PrimalSpace p) (ζStar : PrimalSpace n) (uStar : PrimalSpace p)
    (νStar : DualConstraintSpace m p) (ζ : PrimalSpace n) (u : PrimalSpace p)
    (ν : DualConstraintSpace m p) : totalBregman f A g C₀ C βStar ζStar uStar νStar ζ u ν =
    bregmanF f A βStar ζStar ζ + bregmanG g βStar uStar u + bregmanH C₀ C βStar νStar ν := rfl

lemma ereal_exists_coe {x : EReal} (htop : x ≠ ⊤) (hbot : x ≠ ⊥) : ∃ r : ℝ, x = r :=
  ⟨x.toReal, (EReal.coe_toReal htop hbot).symm⟩

private lemma ereal_sub_sub_nonneg_of_subdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} {x yStar y : H} (hx : x ∈ TauCeti.subdifferential
    (innerₗ H) φ yStar) : (0 : EReal) ≤ φ y - φ yStar - ((⟪x, y - yStar⟫_ℝ : ℝ) : EReal) := by
  obtain ⟨rStar, hrStar⟩ := ereal_exists_coe (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hx)
    (TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hx)
  rcases eq_or_ne (φ y) ⊤ with hy_top | hy_top
  · rw [hy_top, hrStar, EReal.top_sub_coe, EReal.top_sub_coe]; exact le_top
  · have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hx hy_top
    rw [innerₗ_apply_apply, real_inner_comm] at hineq
    have hy_bot := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hx y
    obtain ⟨r, hr⟩ := ereal_exists_coe hy_top hy_bot
    rw [hr, hrStar, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have hr_eq : (φ y).toReal = r := by rw [hr, EReal.toReal_coe]
    have hrStar_eq : (φ yStar).toReal = rStar := by rw [hrStar, EReal.toReal_coe]
    linarith

/-- Nonnegativity of `bregmanF` at any KKT pair `(βStar, ζStar)`. -/
theorem bregmanF_nonneg {n p : ℕ} {f : PrimalSpace n → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (A :
    PrimalSpace p →L[ℝ] PrimalSpace n) (βStar : PrimalSpace p) {ζStar : PrimalSpace n} (hderiv :
    HasFDerivAt f (innerSL ℝ ζStar) (A βStar)) (ζ : PrimalSpace n) : (0 : EReal) ≤ bregmanF f A
    βStar ζStar ζ :=
  ereal_sub_sub_nonneg_of_subdiff
    ((TauCeti.mem_subdifferential_fenchelConjugate_coe_iff (g := fun _ ↦ ζStar)
      hf_conv hderiv).mpr rfl)

/-- Nonnegativity of `bregmanG` at any KKT pair `(βStar, uStar)`. -/
theorem bregmanG_nonneg {p : ℕ} (g : PrimalSpace p → EReal) {βStar uStar : PrimalSpace p} (hu :
    uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar) (u : PrimalSpace p) : (0 :
    EReal) ≤ bregmanG g βStar uStar u := by
  have hsub := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
    (innerₗ (PrimalSpace p)) hu
  rw [show (innerₗ (PrimalSpace p)).flip = innerₗ (PrimalSpace p) from
    LinearMap.ext₂ fun x y ↦ real_inner_comm x y] at hsub
  exact ereal_sub_sub_nonneg_of_subdiff hsub

/-- Nonnegativity of `bregmanH` at any KKT pair `(βStar, νStar)`. -/
theorem bregmanH_nonneg {m p : ℕ} (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    {βStar : PrimalSpace p} {νStar : DualConstraintSpace m p} (hν : νStar ∈
    TauCeti.subdifferential (innerₗ (DualConstraintSpace m p)) (nodeConstraintIndicator C₀ C)
    (stackedIdOp m p βStar)) (ν : DualConstraintSpace m p) : (0 : EReal) ≤ bregmanH C₀ C βStar
    νStar ν := by
  have hsub := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
    (innerₗ (DualConstraintSpace m p)) hν
  rw [show (innerₗ (DualConstraintSpace m p)).flip = innerₗ (DualConstraintSpace m p) from
    LinearMap.ext₂ fun x y ↦ real_inner_comm x y] at hsub
  exact ereal_sub_sub_nonneg_of_subdiff hsub

/-- Nonnegativity of `totalBregman` at any KKT tuple `(βStar, ζStar, uStar, νStar)`. -/
theorem totalBregman_nonneg {m n p : ℕ} {f : PrimalSpace n → ℝ} (hf_conv : ConvexOn ℝ Set.univ
    f) (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set
    (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p)) {βStar uStar : PrimalSpace p} {ζStar :
    PrimalSpace n} {νStar : DualConstraintSpace m p} (hderiv : HasFDerivAt f (innerSL ℝ ζStar)
    (A βStar)) (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar) (hν :
    νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p)) (nodeConstraintIndicator
    C₀ C) (stackedIdOp m p βStar)) (ζ : PrimalSpace n) (u : PrimalSpace p) (ν :
    DualConstraintSpace m p) : (0 : EReal) ≤ totalBregman f A g C₀ C βStar ζStar uStar νStar ζ u
    ν := by
  rw [totalBregman_def]
  simpa using add_le_add (add_le_add (bregmanF_nonneg hf_conv A βStar hderiv ζ)
    (bregmanG_nonneg g hu u)) (bregmanH_nonneg C₀ C hν ν)

private lemma ereal_add_three_top_of_mem {a b c : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (htop : a = ⊤ ∨ b = ⊤ ∨ c = ⊤) : a + b + c = ⊤ := by
  rcases htop with rfl | rfl | rfl
  · rw [EReal.top_add_of_ne_bot hb, EReal.top_add_of_ne_bot hc]
  · rw [EReal.add_top_of_ne_bot ha, EReal.top_add_of_ne_bot hc]
  · exact EReal.add_top_of_ne_bot (by simp [EReal.add_eq_bot_iff, ha, hb])

private lemma bregman_eq_top_of_arg_eq_top {H : Type*} {φ : H → EReal} {yStar y : H} {c : ℝ}
    (hbot : φ yStar ≠ ⊥) (htop : φ yStar ≠ ⊤) (hy : φ y = ⊤) :
    φ y - φ yStar - (c : EReal) = ⊤ := by
  obtain ⟨r, hr⟩ := ereal_exists_coe htop hbot; rw [hy, hr, EReal.top_sub_coe, EReal.top_sub_coe]

private lemma nodeOptimalValue_eq_of_isMinOn {m n p : ℕ} {f : PrimalSpace n → ℝ} {A :
    PrimalSpace p →L[ℝ] PrimalSpace n} {g : PrimalSpace p → EReal} {C₀ : Set (PrimalSpace p)} {C
    : Fin m → Set (PrimalSpace p)} {βStar : PrimalSpace p} (hmin : IsMinOn (nodePrimalObj f A g
    C₀ C) Set.univ βStar) : nodeOptimalValue f A g C₀ C = nodePrimalObj f A g C₀ C βStar :=
  le_antisymm (iInf_le _ βStar) (le_iInf fun β ↦ hmin (Set.mem_univ β))

section ValidLowerBounds

variable {m n p : ℕ} {f : PrimalSpace n → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
  (A : PrimalSpace p →L[ℝ] PrimalSpace n) {g : PrimalSpace p → EReal}
  (hg_prop : TauCeti.IsProper g) {C₀ : Set (PrimalSpace p)}
  {C : Fin m → Set (PrimalSpace p)} (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
  {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
  (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
  (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
  (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
    (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))

include hf_conv A hg_prop hne hderiv hu hν

lemma kkt_conjugates_coe :
    ∃ rf0 rg0 rh0 : ℝ,
      TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal)) ζStar = rf0 ∧
      TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g uStar = rg0 ∧
      TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
        (nodeConstraintIndicator C₀ C) νStar = rh0 := by
  obtain ⟨rf0, hrf0⟩ := ereal_exists_coe
    (TauCeti.fenchelConjugate_coe_grad_ne_top (g := fun _ ↦ ζStar) hf_conv hderiv)
    (TauCeti.fenchelConjugate_ne_bot (innerₗ (PrimalSpace n))
      (f := fun y ↦ (f y : EReal)) (x := 0) (EReal.coe_ne_top (f 0)) ζStar)
  obtain ⟨rg0, hrg0⟩ := ereal_exists_coe
    (TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ (PrimalSpace p)) hu)
    (hg_prop.fenchelConjugate_ne_bot _ _)
  obtain ⟨rh0, hrh0⟩ := ereal_exists_coe
    (TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ (DualConstraintSpace m p)) hν)
    ((isProper_nodeConstraintIndicator hne).fenchelConjugate_ne_bot _ _)
  exact ⟨rf0, rg0, rh0, hrf0, hrg0, hrh0⟩

lemma dualOptimalValue_eq_coe (hV : dualViolation A m ζStar uStar νStar = 0) :
    ∃ r₀ : ℝ, dualOptimalValue f A g C₀ C = r₀ := by
  obtain ⟨hp_eq, hd_gap, hmin, _⟩ :=
    kkt_strong_duality hf_conv A g C₀ C βStar ζStar uStar νStar hderiv hu hν hV
  obtain ⟨rf0, rg0, rh0, hrf0, hrg0, hrh0⟩ :=
    kkt_conjugates_coe hf_conv A hg_prop hne hderiv hu hν
  refine ⟨-rf0 - rg0 - rh0, ?_⟩
  have hp_eq' : nodePrimalObj f A g C₀ C βStar =
      -TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal)) ζStar -
        TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g uStar -
        TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
          (nodeConstraintIndicator C₀ C) νStar := hp_eq
  rw [hd_gap, nodeOptimalValue_eq_of_isMinOn hmin, hp_eq', hrf0, hrg0, hrh0,
    ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub]

lemma kkt_betaStar_mem_domain (hV : dualViolation A m ζStar uStar νStar = 0)
    {D : Set (PrimalSpace p)} (hD_sub : {β | nodePrimalObj f A g C₀ C β ≠ ⊤} ⊆ D) :
    βStar ∈ D := by
  obtain ⟨hp_eq, _, _, _⟩ :=
    kkt_strong_duality hf_conv A g C₀ C βStar ζStar uStar νStar hderiv hu hν hV
  obtain ⟨rf0, rg0, rh0, hrf0, hrg0, hrh0⟩ :=
    kkt_conjugates_coe hf_conv A hg_prop hne hderiv hu hν
  refine hD_sub ?_; change nodePrimalObj f A g C₀ C βStar ≠ ⊤
  have hp_eq' : nodePrimalObj f A g C₀ C βStar =
      -TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal)) ζStar -
        TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g uStar -
        TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
          (nodeConstraintIndicator C₀ C) νStar := hp_eq
  rw [hp_eq', hrf0, hrg0, hrh0, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub]
  exact EReal.coe_ne_top _

omit hf_conv A hg_prop hne hderiv hu hν

private lemma ereal_sub_sub_assoc_of_ne_top {ra : ℝ} {b c : EReal} (hb : b ≠ ⊤) (hc : c ≠ ⊥) :
    (ra : EReal) - (b - c) = ((ra : EReal) - b) + c := by
  rcases eq_or_ne b ⊥ with rfl | hb'
  · rcases eq_or_ne c ⊤ with rfl | hc' <;> simp_rw [sub_eq_add_neg] <;> simp [hc]
  · obtain ⟨rb, rfl⟩ := ereal_exists_coe hb hb'
    rcases eq_or_ne c ⊤ with rfl | hc'
    · simp_rw [sub_eq_add_neg]; simp
    · obtain ⟨rc, rfl⟩ := ereal_exists_coe hc' hc
      simp_rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring

private lemma dualObj_ne_top {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) {g : PrimalSpace p → EReal}
    (hg_prop : TauCeti.IsProper g) {C₀ : Set (PrimalSpace p)}
    {C : Fin m → Set (PrimalSpace p)} (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
    (ζ : PrimalSpace n) (u : PrimalSpace p) (ν : DualConstraintSpace m p) :
    dualObj f A g C₀ C ζ u ν ≠ ⊤ := by
  intro htop
  change -TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal)) ζ -
    TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u -
    TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) ν = ⊤ at htop
  rcases EReal.add_eq_top_iff.mp htop with ⟨h1, _⟩ | ⟨_, h2⟩
  · rcases EReal.add_eq_top_iff.mp h1 with ⟨h3, _⟩ | ⟨_, h4⟩
    · exact TauCeti.fenchelConjugate_ne_bot (innerₗ (PrimalSpace n))
        (f := fun y ↦ (f y : EReal)) (x := 0) (EReal.coe_ne_top (f 0)) ζ
        (EReal.neg_eq_top_iff.mp h3)
    · exact hg_prop.fenchelConjugate_ne_bot (innerₗ (PrimalSpace p)) u
        (EReal.neg_eq_top_iff.mp h4)
  · exact (isProper_nodeConstraintIndicator hne).fenchelConjugate_ne_bot
      (innerₗ (DualConstraintSpace m p)) ν (EReal.neg_eq_top_iff.mp h2)

include hf_conv A hg_prop hne hderiv hu hν




/-- Exact identity `d⋆ - D(ζ, u, ν) = B(ζ, u, ν) + ⟪β⋆, V(ζ, u, ν)⟫` measuring dual suboptimality
via total conjugate Bregman divergence and inner product against dual equality violation. -/
theorem dualOptimalValue_sub_dualObj_eq_totalBregman_add_inner
    (hV : dualViolation A m ζStar uStar νStar = 0)
    (ζ : PrimalSpace n) (u : PrimalSpace p) (ν : DualConstraintSpace m p) :
    dualOptimalValue f A g C₀ C - dualObj f A g C₀ C ζ u ν =
      totalBregman f A g C₀ C βStar ζStar uStar νStar ζ u ν +
        ((⟪βStar, dualViolation A m ζ u ν⟫_ℝ : ℝ) : EReal) := by
  let fS := TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal))
  let gS := TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g
  let hS := TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
    (nodeConstraintIndicator C₀ C)
  obtain ⟨rf0, rg0, rh0, hrf0, hrg0, hrh0⟩ := kkt_conjugates_coe hf_conv A hg_prop hne hderiv hu hν
  obtain ⟨r₀, hr₀⟩ := dualOptimalValue_eq_coe hf_conv A hg_prop hne hderiv hu hν hV
  have hfS_bot : fS ζ ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot (innerₗ (PrimalSpace n))
    (f := fun y ↦ (f y : EReal)) (x := 0) (EReal.coe_ne_top (f 0)) ζ
  have hgS_bot : gS u ≠ ⊥ := hg_prop.fenchelConjugate_ne_bot (innerₗ (PrimalSpace p)) u
  have hhS_bot : hS ν ≠ ⊥ :=
    (isProper_nodeConstraintIndicator hne).fenchelConjugate_ne_bot _ ν
  have hbf_bot : bregmanF f A βStar ζStar ζ ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (bregmanF_nonneg hf_conv A βStar hderiv ζ)
  have hbg_bot := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (bregmanG_nonneg g hu u)
  have hbh_bot := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (bregmanH_nonneg C₀ C hν ν)
  by_cases htop : fS ζ = ⊤ ∨ gS u = ⊤ ∨ hS ν = ⊤
  · have hdobj_bot : dualObj f A g C₀ C ζ u ν = ⊥ := by
      change -fS ζ - gS u - hS ν = ⊥
      rcases htop with h1 | h2 | h3 <;> [change -fS ζ - gS u - hS ν = ⊥;
        change -fS ζ - gS u - hS ν = ⊥; change -fS ζ - gS u - hS ν = ⊥] <;>
        [rw [h1]; rw [h2]; rw [h3]] <;> simp [sub_eq_add_neg]
    have htb_top : totalBregman f A g C₀ C βStar ζStar uStar νStar ζ u ν = ⊤ := by
      refine ereal_add_three_top_of_mem hbf_bot hbg_bot hbh_bot ?_
      have hrf0' : fS ζStar = ↑rf0 := hrf0
      have hrg0' : gS uStar = ↑rg0 := hrg0
      have hrh0' : hS νStar = ↑rh0 := hrh0
      rcases htop with h1 | h2 | h3
      · exact Or.inl (bregman_eq_top_of_arg_eq_top (φ := fS)
          (by rw [hrf0']; exact EReal.coe_ne_bot _) (by rw [hrf0']; exact EReal.coe_ne_top _) h1)
      · exact Or.inr (Or.inl (bregman_eq_top_of_arg_eq_top (φ := gS)
          (by rw [hrg0']; exact EReal.coe_ne_bot _) (by rw [hrg0']; exact EReal.coe_ne_top _) h2))
      · exact Or.inr (Or.inr (bregman_eq_top_of_arg_eq_top (φ := hS)
          (by rw [hrh0']; exact EReal.coe_ne_bot _) (by rw [hrh0']; exact EReal.coe_ne_top _) h3))
    rw [hr₀, hdobj_bot, sub_eq_add_neg, EReal.neg_bot, EReal.coe_add_top, htb_top,
      EReal.top_add_coe]
  · push Not at htop
    obtain ⟨rf, hrf⟩ := ereal_exists_coe htop.1 hfS_bot
    obtain ⟨rg, hrg⟩ := ereal_exists_coe htop.2.1 hgS_bot
    obtain ⟨rh, hrh⟩ := ereal_exists_coe htop.2.2 hhS_bot
    obtain ⟨hp_eq, hd_gap, hmin, _⟩ :=
      kkt_strong_duality hf_conv A g C₀ C βStar ζStar uStar νStar hderiv hu hν hV
    have hd_eq : dualOptimalValue f A g C₀ C = ((-rf0 - rg0 - rh0 : ℝ) : EReal) := by
      have hp_eq' : nodePrimalObj f A g C₀ C βStar =
          -fS ζStar - gS uStar - hS νStar := hp_eq
      have hrf0' : fS ζStar = ↑rf0 := hrf0
      have hrg0' : gS uStar = ↑rg0 := hrg0
      have hrh0' : hS νStar = ↑rh0 := hrh0
      rw [hd_gap, nodeOptimalValue_eq_of_isMinOn hmin, hp_eq', hrf0', hrg0', hrh0']
      simp_rw [← EReal.coe_neg, ← EReal.coe_sub]
    have hdobj_eq : dualObj f A g C₀ C ζ u ν = ((-rf - rg - rh : ℝ) : EReal) := by
      change -fS ζ - gS u - hS ν = _; rw [hrf, hrg, hrh]; simp_rw [← EReal.coe_neg, ← EReal.coe_sub]
    have hbf_eq : bregmanF f A βStar ζStar ζ =
        ((rf - rf0 - ⟪A βStar, ζ - ζStar⟫_ℝ : ℝ) : EReal) := by
      change fS ζ - fS ζStar - _ = _
      have hrf0' : fS ζStar = ↑rf0 := hrf0; rw [hrf, hrf0', ← EReal.coe_sub, ← EReal.coe_sub]
    have hbg_eq : bregmanG g βStar uStar u = ((rg - rg0 - ⟪βStar, u - uStar⟫_ℝ : ℝ) : EReal) := by
      change gS u - gS uStar - _ = _
      have hrg0' : gS uStar = ↑rg0 := hrg0; rw [hrg, hrg0', ← EReal.coe_sub, ← EReal.coe_sub]
    have hbh_eq : bregmanH C₀ C βStar νStar ν =
        ((rh - rh0 - ⟪stackedIdOp m p βStar, ν - νStar⟫_ℝ : ℝ) : EReal) := by
      change hS ν - hS νStar - _ = _
      have hrh0' : hS νStar = ↑rh0 := hrh0; rw [hrh, hrh0', ← EReal.coe_sub, ← EReal.coe_sub]
    have hV_star :
        ⟪A βStar, ζStar⟫_ℝ + ⟪βStar, uStar⟫_ℝ + ⟪stackedIdOp m p βStar, νStar⟫_ℝ = 0 := by
      rw [← inner_dualViolation_eq A βStar ζStar uStar νStar, hV, inner_zero_right]
    have htot_eq : totalBregman f A g C₀ C βStar ζStar uStar νStar ζ u ν =
        bregmanF f A βStar ζStar ζ + bregmanG g βStar uStar u +
          bregmanH C₀ C βStar νStar ν := rfl
    rw [hd_eq, hdobj_eq, htot_eq, hbf_eq, hbg_eq, hbh_eq, ← EReal.coe_sub, ← EReal.coe_add,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff, inner_dualViolation_eq A βStar ζ u ν,
      inner_sub_right, inner_sub_right, inner_sub_right]
    linarith

/-- Valid lower-bound identity and nonnegativity for the repaired dual bound. -/
theorem lemma_lower_bounds_are_valid_repair (hV : dualViolation A m ζStar uStar νStar = 0)
    (gradf : PrimalSpace n → PrimalSpace n) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    repairDualGap f A g C₀ C gradf σ τ z = totalBregman f A g C₀ C βStar ζStar uStar νStar
        (algDualZeta gradf A z) (algRepairedDualU gradf A g C₀ C σ τ z)
        (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2 ∧
      (0 : EReal) ≤ repairDualGap f A g C₀ C gradf σ τ z := by
  have heq := dualOptimalValue_sub_dualObj_eq_totalBregman_add_inner hf_conv A hg_prop hne
    hderiv hu hν hV (algDualZeta gradf A z) (algRepairedDualU gradf A g C₀ C σ τ z)
    (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2
  have hV0 : dualViolation A m (algDualZeta gradf A z) (algRepairedDualU gradf A g C₀ C σ τ z)
      (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2 = 0 := dualViolation_repairedDualU A m _ _
  rw [hV0, inner_zero_right, EReal.coe_zero, add_zero] at heq
  change repairDualGap f A g C₀ C gradf σ τ z = _ at heq
  exact ⟨heq, heq ▸ totalBregman_nonneg hf_conv A g C₀ C hderiv hu hν _ _ _⟩

/-- Valid lower-bound identity and nonnegativity for the violation-penalized dual bound. -/
theorem lemma_lower_bounds_are_valid_violation (hV : dualViolation A m ζStar uStar νStar = 0)
    {D : Set (PrimalSpace p)} (hD_ne : D.Nonempty)
    (hD_sub : {β | nodePrimalObj f A g C₀ C β ≠ ⊤} ⊆ D)
    (gradf : PrimalSpace n → PrimalSpace n) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    violationDualGap f A g C₀ C gradf D σ τ z = totalBregman f A g C₀ C βStar ζStar uStar νStar
        (algDualZeta gradf A z) (algDualU gradf A g C₀ C σ τ z)
        (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2 +
      supportFun ((fun β ↦ β - βStar) '' D) (-dualViolation A m (algDualZeta gradf A z)
        (algDualU gradf A g C₀ C σ τ z) (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2) ∧
      (0 : EReal) ≤ violationDualGap f A g C₀ C gradf D σ τ z := by
  let ζPlus := algDualZeta gradf A z; let uPlus := algDualU gradf A g C₀ C σ τ z
  let νPlus := (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2
  let V := dualViolation A m ζPlus uPlus νPlus
  have heq := dualOptimalValue_sub_dualObj_eq_totalBregman_add_inner hf_conv A hg_prop hne
    hderiv hu hν hV ζPlus uPlus νPlus
  have hβStar_mem := kkt_betaStar_mem_domain hf_conv A hg_prop hne hderiv hu hν hV hD_sub
  have h0_mem : (0 : PrimalSpace p) ∈ (fun β ↦ β - βStar) '' D :=
    ⟨βStar, hβStar_mem, sub_self βStar⟩
  have hsup_nn : (0 : EReal) ≤ supportFun ((fun β ↦ β - βStar) '' D) (-V) := by
    simpa using le_supportFun h0_mem (v := -V)
  have hdobj_top := dualObj_ne_top f A hg_prop hne ζPlus uPlus νPlus
  have hV_bot : supportFun D (-V) ≠ ⊥ := by
    obtain ⟨β₀, hβ₀⟩ := hD_ne; exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_supportFun hβ₀)
  have hgap_eq : violationDualGap f A g C₀ C gradf D σ τ z =
      totalBregman f A g C₀ C βStar ζStar uStar νStar ζPlus uPlus νPlus +
        supportFun ((fun β ↦ β - βStar) '' D) (-V) := by
    change dualOptimalValue f A g C₀ C -
      (dualObj f A g C₀ C ζPlus uPlus νPlus - supportFun D (-V)) = _
    obtain ⟨r₀, hr₀⟩ := dualOptimalValue_eq_coe hf_conv A hg_prop hne hderiv hu hν hV
    rw [hr₀, ereal_sub_sub_assoc_of_ne_top hdobj_top hV_bot, ← hr₀, heq,
      supportFun_sub_singleton D βStar V, add_comm (supportFun D (-V)), ← add_assoc]
  refine ⟨hgap_eq, hgap_eq ▸ add_nonneg (totalBregman_nonneg hf_conv A g C₀ C hderiv hu hν _ _ _)
    hsup_nn⟩

/-- Combined valid lower-bound identities and nonnegativity for repaired and violation-penalized
dual bounds. -/
theorem lemma_lower_bounds_are_valid (hV : dualViolation A m ζStar uStar νStar = 0)
    {D : Set (PrimalSpace p)} (hD_ne : D.Nonempty)
    (hD_sub : {β | nodePrimalObj f A g C₀ C β ≠ ⊤} ⊆ D)
    (gradf : PrimalSpace n → PrimalSpace n) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    let ζPlus := algDualZeta gradf A z; let uPlus := algDualU gradf A g C₀ C σ τ z
    let νPlus := (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2
    (repairDualGap f A g C₀ C gradf σ τ z = totalBregman f A g C₀ C βStar ζStar uStar νStar
        ζPlus (algRepairedDualU gradf A g C₀ C σ τ z) νPlus ∧
      (0 : EReal) ≤ repairDualGap f A g C₀ C gradf σ τ z) ∧
    (violationDualGap f A g C₀ C gradf D σ τ z = totalBregman f A g C₀ C βStar ζStar uStar νStar
        ζPlus uPlus νPlus + supportFun ((fun β ↦ β - βStar) '' D)
          (-dualViolation A m ζPlus uPlus νPlus) ∧
      (0 : EReal) ≤ violationDualGap f A g C₀ C gradf D σ τ z) :=
  ⟨lemma_lower_bounds_are_valid_repair hf_conv A hg_prop hne hderiv hu hν hV gradf σ τ z,
    lemma_lower_bounds_are_valid_violation hf_conv A hg_prop hne hderiv hu hν hV
      hD_ne hD_sub gradf σ τ z⟩




end ValidLowerBounds

/-! ### 3. Surrogate Lower Bounds via Dual Equality Violation -/

section SurrogateLowerBounds

variable {m n p : ℕ} {f : PrimalSpace n → ℝ} {gradf : PrimalSpace n → PrimalSpace n}
  (A : PrimalSpace p →L[ℝ] PrimalSpace n) {g : PrimalSpace p → EReal}
  {C₀ : Set (PrimalSpace p)} {C : Fin m → Set (PrimalSpace p)} {σ τ : ℝ≥0}
  (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : ∀ y, HasFDerivAt f (innerSL ℝ (gradf y)) y)
  (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {qr : PrimalSpace p × ℝ | g qr.1 ≤ qr.2})
  (hg_lsc : LowerSemicontinuous g) (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
  (hC₀_conv : Convex ℝ C₀) (hC_conv : ∀ i, Convex ℝ (C i))
  (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i))
  (hσ : 0 < σ) (hτ : 0 < τ)

include A hf_conv hf_diff hg_prop hg_conv hg_lsc hne
  hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ

lemma algDualTriple_conjugates_coe
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    ∃ rf rg rh : ℝ,
      TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal))
        (algDualZeta gradf A z) = rf ∧
      TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g (algDualU gradf A g C₀ C σ τ z) = rg ∧
      TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
        (nodeConstraintIndicator C₀ C) (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2 = rh := by
  obtain ⟨ht1, ht2, ht3⟩ := algDualTriple_conjugates_ne_top A hf_conv hf_diff hg_prop hg_conv hg_lsc
    hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ z
  obtain ⟨rf, hrf⟩ := ereal_exists_coe ht1 (TauCeti.fenchelConjugate_ne_bot
    (innerₗ (PrimalSpace n)) (f := fun y ↦ (f y : EReal)) (x := 0) (EReal.coe_ne_top (f 0)) _)
  obtain ⟨rg, hrg⟩ := ereal_exists_coe ht2 (hg_prop.fenchelConjugate_ne_bot _ _)
  obtain ⟨rh, hrh⟩ := ereal_exists_coe ht3
    ((isProper_nodeConstraintIndicator hne).fenchelConjugate_ne_bot _ _)
  exact ⟨rf, rg, rh, hrf, hrg, hrh⟩

lemma totalBregman_algDualTriple_ne_top
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    totalBregman f A g C₀ C βStar ζStar uStar νStar (algDualZeta gradf A z)
        (algDualU gradf A g C₀ C σ τ z) (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2 ≠ ⊤ ∧
      totalBregman f A g C₀ C βStar ζStar uStar νStar (algDualZeta gradf A z)
        (algDualU gradf A g C₀ C σ τ z) (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2 ≠ ⊥ := by
  let ζPlus := algDualZeta gradf A z; let uPlus := algDualU gradf A g C₀ C σ τ z
  let νPlus := (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2
  obtain ⟨rf0, rg0, rh0, hrf0, hrg0, hrh0⟩ := kkt_conjugates_coe hf_conv A hg_prop hne hderiv hu hν
  obtain ⟨rf, rg, rh, hrf, hrg, hrh⟩ := algDualTriple_conjugates_coe A hf_conv hf_diff hg_prop
    hg_conv hg_lsc hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ z
  have hbf_bot :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (bregmanF_nonneg hf_conv A βStar hderiv ζPlus)
  have hbg_bot := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (bregmanG_nonneg g hu uPlus)
  have hbh_bot := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (bregmanH_nonneg C₀ C hν νPlus)
  have hbf_top : bregmanF f A βStar ζStar ζPlus ≠ ⊤ := by
    rw [bregmanF, hrf, hrf0]; simp_rw [← EReal.coe_sub]; exact EReal.coe_ne_top _
  have hbg_top : bregmanG g βStar uStar uPlus ≠ ⊤ := by
    rw [bregmanG, hrg, hrg0]; simp_rw [← EReal.coe_sub]; exact EReal.coe_ne_top _
  have hbh_top : bregmanH C₀ C βStar νStar νPlus ≠ ⊤ := by
    rw [bregmanH, hrh, hrh0]; simp_rw [← EReal.coe_sub]; exact EReal.coe_ne_top _
  obtain ⟨rbf, hrbf⟩ := ereal_exists_coe hbf_top hbf_bot
  obtain ⟨rbg, hrbg⟩ := ereal_exists_coe hbg_top hbg_bot
  obtain ⟨rbh, hrbh⟩ := ereal_exists_coe hbh_top hbh_bot
  rw [totalBregman, hrbf, hrbg, hrbh, ← EReal.coe_add, ← EReal.coe_add]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- Surrogate dual-gap estimate for the repaired lower bound under `Lgs`-Lipschitz `g*`. -/
theorem lemma_surrogate_lower_bounds_repair
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0)
    (hg_dom : ∀ u : PrimalSpace p, TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u ≠ ⊤)
    {Lgs : ℝ} (hLgs : ∀ u₁ u₂ : PrimalSpace p,
      |(TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u₁).toReal -
        (TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u₂).toReal| ≤ Lgs * ‖u₁ - u₂‖)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    let ζPlus := algDualZeta gradf A z; let uPlus := algDualU gradf A g C₀ C σ τ z
    let νPlus := (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2
    repairDualGap f A g C₀ C gradf σ τ z ≤
        totalBregman f A g C₀ C βStar ζStar uStar νStar ζPlus uPlus νPlus +
          (((Lgs + ‖βStar‖) * ‖dualViolation A m ζPlus uPlus νPlus‖ : ℝ) : EReal) ∧
      repairDualGap f A g C₀ C gradf σ τ z ≠ ⊤ ∧
      repairDualGap f A g C₀ C gradf σ τ z ≠ ⊥ := by
  intro ζPlus uPlus νPlus
  let uTilde := algRepairedDualU gradf A g C₀ C σ τ z
  let V := dualViolation A m ζPlus uPlus νPlus
  obtain ⟨hgap_eq, hgap_nn⟩ :=
    lemma_lower_bounds_are_valid_repair hf_conv A hg_prop hne hderiv hu hν hV gradf σ τ z
  obtain ⟨htb_top, htb_bot⟩ := totalBregman_algDualTriple_ne_top A hf_conv hf_diff
    hg_prop hg_conv hg_lsc hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hderiv hu hν z
  have hu_diff : uTilde - uPlus = -V := by
    change (-ContinuousLinearMap.adjoint A ζPlus -
        ContinuousLinearMap.adjoint (stackedIdOp m p) νPlus) - uPlus =
      -(ContinuousLinearMap.adjoint A ζPlus + uPlus +
        ContinuousLinearMap.adjoint (stackedIdOp m p) νPlus)
    abel
  obtain ⟨_, rg0, _, _, hrg0, _⟩ := kkt_conjugates_coe hf_conv A hg_prop hne hderiv hu hν
  obtain ⟨_, rg, _, _, hrg, _⟩ := algDualTriple_conjugates_coe A hf_conv hf_diff
    hg_prop hg_conv hg_lsc hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ z
  obtain ⟨rgT, hrgT⟩ := ereal_exists_coe (hg_dom uTilde) (hg_prop.fenchelConjugate_ne_bot _ _)
  have hlip_bound : rgT - rg ≤ Lgs * ‖V‖ := by
    have hL := hLgs uTilde uPlus; rw [hrgT, hrg, EReal.toReal_coe, EReal.toReal_coe] at hL
    have h1 := (le_abs_self (rgT - rg)).trans hL; rwa [hu_diff, norm_neg] at h1
  have hbg_le : bregmanG g βStar uStar uTilde ≤
      bregmanG g βStar uStar uPlus + (((Lgs + ‖βStar‖) * ‖V‖ : ℝ) : EReal) := by
    rw [bregmanG, bregmanG, hrgT, hrg, hrg0]
    simp_rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hinner : ⟪βStar, uTilde - uStar⟫_ℝ = ⟪βStar, uPlus - uStar⟫_ℝ - ⟪βStar, V⟫_ℝ := by
      rw [show uTilde - uStar = (uPlus - uStar) + (uTilde - uPlus) by abel,
        inner_add_right, hu_diff, inner_neg_right]; ring
    linarith [real_inner_le_norm βStar V]
  have hgap_le : repairDualGap f A g C₀ C gradf σ τ z ≤
      totalBregman f A g C₀ C βStar ζStar uStar νStar ζPlus uPlus νPlus +
        (((Lgs + ‖βStar‖) * ‖V‖ : ℝ) : EReal) := by
    rw [hgap_eq]
    change bregmanF f A βStar ζStar ζPlus + bregmanG g βStar uStar uTilde +
        bregmanH C₀ C βStar νStar νPlus ≤
      bregmanF f A βStar ζStar ζPlus + bregmanG g βStar uStar uPlus +
        bregmanH C₀ C βStar νStar νPlus + (((Lgs + ‖βStar‖) * ‖V‖ : ℝ) : EReal)
    exact (add_le_add (add_le_add (le_refl (bregmanF f A βStar ζStar ζPlus)) hbg_le)
      (le_refl (bregmanH C₀ C βStar νStar νPlus))).trans_eq (by abel)
  refine ⟨hgap_le, ne_top_of_le_ne_top ?_ hgap_le, ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hgap_nn⟩
  rw [← EReal.coe_toReal htb_top htb_bot, ← EReal.coe_add]; exact EReal.coe_ne_top _

/-- Surrogate dual-gap estimate for the violation-penalized lower bound on a compact domain. -/
theorem lemma_surrogate_lower_bounds_violation
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0)
    {D : Set (PrimalSpace p)} (hD_ne : D.Nonempty) (hD_comp : IsCompact D)
    (hD_sub : {β | nodePrimalObj f A g C₀ C β ≠ ⊤} ⊆ D)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    let ζPlus := algDualZeta gradf A z; let uPlus := algDualU gradf A g C₀ C σ τ z
    let νPlus := (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2
    let Rβ := sSup ((fun β ↦ ‖β - βStar‖) '' D)
    violationDualGap f A g C₀ C gradf D σ τ z ≤
        totalBregman f A g C₀ C βStar ζStar uStar νStar ζPlus uPlus νPlus +
          ((Rβ * ‖dualViolation A m ζPlus uPlus νPlus‖ : ℝ) : EReal) ∧
      violationDualGap f A g C₀ C gradf D σ τ z ≠ ⊤ ∧
      violationDualGap f A g C₀ C gradf D σ τ z ≠ ⊥ := by
  intro ζPlus uPlus νPlus Rβ
  let V := dualViolation A m ζPlus uPlus νPlus
  obtain ⟨hgap_eq, hgap_nn⟩ := lemma_lower_bounds_are_valid_violation hf_conv A hg_prop hne
    hderiv hu hν hV hD_ne hD_sub gradf σ τ z
  obtain ⟨htb_top, htb_bot⟩ := totalBregman_algDualTriple_ne_top A hf_conv hf_diff
    hg_prop hg_conv hg_lsc hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hderiv hu hν z
  have hbdd : BddAbove ((fun β ↦ ‖β - βStar‖) '' D) :=
    (hD_comp.image (continuous_id.sub continuous_const).norm).bddAbove
  have hsup_le : supportFun ((fun β ↦ β - βStar) '' D) (-V) ≤ ((Rβ * ‖V‖ : ℝ) : EReal) := by
    rw [supportFun_le_iff]; rintro _ ⟨β, hβ, rfl⟩; rw [EReal.coe_le_coe_iff]
    exact ((by simpa [norm_neg] using real_inner_le_norm (β - βStar) (-V)) :
        ⟪β - βStar, -V⟫_ℝ ≤ ‖β - βStar‖ * ‖V‖).trans
      (mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨β, hβ, rfl⟩) (norm_nonneg V))
  have hgap_le := hgap_eq ▸ add_le_add le_rfl hsup_le
  refine ⟨hgap_le, ne_top_of_le_ne_top ?_ hgap_le, ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hgap_nn⟩
  rw [← EReal.coe_toReal htb_top htb_bot, ← EReal.coe_add]; exact EReal.coe_ne_top _

/-- Combined surrogate dual-gap bounds for repaired and violation-penalized lower bounds. -/
theorem lemma_surrogate_lower_bounds
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0)
    (hg_dom : ∀ u : PrimalSpace p, TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u ≠ ⊤)
    {Lgs : ℝ} (hLgs : ∀ u₁ u₂ : PrimalSpace p,
      |(TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u₁).toReal -
        (TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u₂).toReal| ≤ Lgs * ‖u₁ - u₂‖)
    {D : Set (PrimalSpace p)} (hD_ne : D.Nonempty) (hD_comp : IsCompact D)
    (hD_sub : {β | nodePrimalObj f A g C₀ C β ≠ ⊤} ⊆ D)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    let ζPlus := algDualZeta gradf A z; let uPlus := algDualU gradf A g C₀ C σ τ z
    let νPlus := (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2
    let Rβ := sSup ((fun β ↦ ‖β - βStar‖) '' D)
    (repairDualGap f A g C₀ C gradf σ τ z ≤
        totalBregman f A g C₀ C βStar ζStar uStar νStar ζPlus uPlus νPlus +
          (((Lgs + ‖βStar‖) * ‖dualViolation A m ζPlus uPlus νPlus‖ : ℝ) : EReal) ∧
      repairDualGap f A g C₀ C gradf σ τ z ≠ ⊤ ∧
      repairDualGap f A g C₀ C gradf σ τ z ≠ ⊥) ∧
    (violationDualGap f A g C₀ C gradf D σ τ z ≤
        totalBregman f A g C₀ C βStar ζStar uStar νStar ζPlus uPlus νPlus +
          ((Rβ * ‖dualViolation A m ζPlus uPlus νPlus‖ : ℝ) : EReal) ∧
      violationDualGap f A g C₀ C gradf D σ τ z ≠ ⊤ ∧
      violationDualGap f A g C₀ C gradf D σ τ z ≠ ⊥) :=
  ⟨lemma_surrogate_lower_bounds_repair A hf_conv hf_diff hg_prop hg_conv hg_lsc
      hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hderiv hu hν hV hg_dom hLgs z,
    lemma_surrogate_lower_bounds_violation A hf_conv hf_diff hg_prop hg_conv hg_lsc
      hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hderiv hu hν hV hD_ne hD_comp hD_sub z⟩

end SurrogateLowerBounds

end Papers.arxiv_2610_26509
