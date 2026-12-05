module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixia Lin, Ziyang Zeng, Yangjing Zhang,
   "Graph-Guided Fused Regularization for Single- and Multi-Task Regression on Spatiotemporal Data",
   arXiv:2602.14480 (2026-02-16), https://arxiv.org/abs/2602.14480v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_14480/README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Halpern
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Papers.arxiv_2602_14480.KKTSystem
public import TauCeti.Topology.Instances.Matrix

/-!
# Halpern Peaceman–Rachford Algorithm and Douglas–Rachford Firm Nonexpansiveness

This module formalizes the augmented Lagrangian `\mathcal{L}_\sigma`, Algorithm 1, the two-block
reformulation, and the Douglas–Rachford reduction
(`drOp` firm nonexpansiveness, `1`-Lipschitz reflected Peaceman–Rachford operator, and
KKT-to-fixed-point lifting) from Section 4 (`\label{sec: alg}`, lines 555–660 of
`GGFL_arxiv.tex`) of `arXiv:2602.14480v1`. Global convergence
(`Theorem 2`), non-ergodic `O(1/k)` rates (`Theorem 3`), and practical restart acceleration
(`Algorithm 2`) are proved in `Papers.arxiv_2602_14480.HPRConvergence`.

## Main declarations

* **Augmented Lagrangian & Algorithm 1**: `multiGgflAugLag`,
  `step1RhsSlice`, `hprBarState`, `hprNextState`, `hprSeq`, `hprBarSeq`,
  `hprBarTheta_isMinOn_augLag`, `hprBarSlack_isMinOn_augLag`.
* **Two-block reformulation & Douglas–Rachford reduction**: `twoBlockB1`, `twoBlockB2`,
  `twoBlockB1_adjoint_comp_posDef`, `twoBlockB2_adjoint_comp_posDef`, `drVar`, `drOp`,
  `drVar_hprBarState_eq`, `drVar_hprSeq`, `isFirmlyNonexpansive_drOp`,
  `lipschitzWith_one_reflected_drOp`, `hprInitDistConst`, `optMultiplierNorm`,
  `hprInitDistConst_eq_mul_norm_drVar`, `drVar_mem_fixedPoints_drOp_of_kkt`.

## Source correspondence

Corresponds to `GGFL_arxiv.tex`, Section `\label{sec: alg}`:
* Augmented Lagrangian & Algorithm 1 `\label{alg:hpr}` (lines 555–633): `multiGgflAugLag`,
  `step1RhsSlice`, `hprBarState`, `hprNextState`, `hprSeq`, `hprBarSeq`,
  `hprBarTheta_isMinOn_augLag`, `hprBarSlack_isMinOn_augLag`.
* Two-block reformulation & Douglas–Rachford reduction (lines 636–660): `twoBlockB1`,
  `twoBlockB2`, `twoBlockB1_adjoint_comp_posDef`, `twoBlockB2_adjoint_comp_posDef`, `drVar`,
  `drOp`, `drVar_hprBarState_eq`, `drVar_hprSeq`, `isFirmlyNonexpansive_drOp`,
  `lipschitzWith_one_reflected_drOp`, `drVar_mem_fixedPoints_drOp_of_kkt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_14480

open scoped Matrix Matrix.Norms.Frobenius Papers.arxiv_2602_14480 ENNReal NNReal InnerProductSpace
  Topology WithLp
open Filter

/-! ### 1. Augmented Lagrangian and Algorithm 1 -/

/-- Augmented Lagrangian `\mathcal{L}_\sigma(\Theta, W, Z, U; S, T, R)` for `\sigma > 0`
(lines 555–571 of `GGFL_arxiv.tex`). -/
noncomputable def multiGgflAugLag {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (H : HPRState t m G) : ℝ :=
  let Θ := H.ofLp.1
  let W := H.ofLp.2.ofLp.1.ofLp.1
  let Z := H.ofLp.2.ofLp.1.ofLp.2.ofLp.1
  let U := H.ofLp.2.ofLp.1.ofLp.2.ofLp.2
  let S := H.ofLp.2.ofLp.2.ofLp.1
  let T := H.ofLp.2.ofLp.2.ofLp.2.ofLp.1
  let R := H.ofLp.2.ofLp.2.ofLp.2.ofLp.2
  multiGgflConstrainedObj p q G w X y lam1 lam2 lamt lamg Θ W Z U +
    (⟪S, tempDiffOp t s m Θ - W⟫_ℝ +
     ⟪T, spatialDiffOp G t m Θ - Z⟫_ℝ +
     ⟪R, Θ - U⟫_ℝ) +
    (σ / 2) * (‖tempDiffOp t s m Θ - W‖ ^ 2 +
     ‖spatialDiffOp G t m Θ - Z‖ ^ 2 + ‖Θ - U‖ ^ 2)

/-- Right-hand side `b_k^{(r)}` of the Step-1 linear system `\label{eq: linear system}`
(lines 768–773 of `GGFL_arxiv.tex`). -/
noncomputable def step1RhsSlice {t s m n : ℕ}
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (H : HPRState t m G) (r : Fin m) : Matrix (Fin t) (Fin s) ℝ :=
  let W := H.ofLp.2.ofLp.1.ofLp.1
  let Z := H.ofLp.2.ofLp.1.ofLp.2.ofLp.1
  let U := H.ofLp.2.ofLp.1.ofLp.2.ofLp.2
  let S := H.ofLp.2.ofLp.2.ofLp.1
  let T := H.ofLp.2.ofLp.2.ofLp.2.ofLp.1
  let R := H.ofLp.2.ofLp.2.ofLp.2.ofLp.2
  (predOp X).adjoint (y r) +
    (tempDiffMatrix t)ᵀ * (σ • W r - S r) +
    (σ • Z r - T r) * (incidenceMatrix G)ᵀ +
    (σ • U r - R r)

/-- Definitional expansion of `step1RhsSlice`. -/
theorem step1RhsSlice_def {t s m n : ℕ}
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (H : HPRState t m G) (r : Fin m) :
    step1RhsSlice G X y σ H r =
      (predOp X).adjoint (y r) +
        (tempDiffMatrix t)ᵀ * (σ • H.ofLp.2.ofLp.1.ofLp.1 r - H.ofLp.2.ofLp.2.ofLp.1 r) +
        (σ • H.ofLp.2.ofLp.1.ofLp.2.ofLp.1 r - H.ofLp.2.ofLp.2.ofLp.2.ofLp.1 r) *
          (incidenceMatrix G)ᵀ +
        (σ • H.ofLp.2.ofLp.1.ofLp.2.ofLp.2 r - H.ofLp.2.ofLp.2.ofLp.2.ofLp.2 r) := rfl

/-- Steps 1–3 of Algorithm 1: computes `\overline{H}_{k+1}` from `H_k`. -/
noncomputable def hprBarState {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (H : HPRState t m G) : HPRState t m G :=
  let W := H.ofLp.2.ofLp.1.ofLp.1
  let Z := H.ofLp.2.ofLp.1.ofLp.2.ofLp.1
  let U := H.ofLp.2.ofLp.1.ofLp.2.ofLp.2
  let S := H.ofLp.2.ofLp.2.ofLp.1
  let T := H.ofLp.2.ofLp.2.ofLp.2.ofLp.1
  let R := H.ofLp.2.ofLp.2.ofLp.2.ofLp.2
  let Θbar : MultiTensor t s m :=
    WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm (step1RhsSlice G X y σ H r)
  let Sbar : MultiTensor (t - 1) s m := S + σ • (tempDiffOp t s m Θbar - W)
  let Tbar : MultiTensor t (Fintype.card (SpatialEdge G)) m :=
    T + σ • (spatialDiffOp G t m Θbar - Z)
  let Rbar : MultiTensor t s m := R + σ • (Θbar - U)
  let Wbar : MultiTensor (t - 1) s m :=
    VariationalAnalysis.proximalOp
      (fun W' : MultiTensor (t - 1) s m ↦ (((1 / σ) * tempReg p lamt W' : ℝ) : EReal)) 1
      (tempDiffOp t s m Θbar + σ⁻¹ • Sbar)
  let Zbar : MultiTensor t (Fintype.card (SpatialEdge G)) m :=
    VariationalAnalysis.proximalOp
      (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
        (((1 / σ) * spatialReg q G w lamg Z' : ℝ) : EReal)) 1
      (spatialDiffOp G t m Θbar + σ⁻¹ • Tbar)
  let Ubar : MultiTensor t s m :=
    VariationalAnalysis.proximalOp
      (fun U' : MultiTensor t s m ↦ (((1 / σ) * sparseGroupReg lam1 lam2 U' : ℝ) : EReal)) 1
      (Θbar + σ⁻¹ • Rbar)
  mkHPRState Θbar Wbar Zbar Ubar Sbar Tbar Rbar

/-- Definitional expansion of `hprBarState`. -/
theorem hprBarState_def {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (H : HPRState t m G) :
    hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ H =
      let Θbar : MultiTensor t s m :=
        WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm (step1RhsSlice G X y σ H r)
      let Sbar : MultiTensor (t - 1) s m :=
        H.ofLp.2.ofLp.2.ofLp.1 + σ • (tempDiffOp t s m Θbar - H.ofLp.2.ofLp.1.ofLp.1)
      let Tbar : MultiTensor t (Fintype.card (SpatialEdge G)) m :=
        H.ofLp.2.ofLp.2.ofLp.2.ofLp.1 +
          σ • (spatialDiffOp G t m Θbar - H.ofLp.2.ofLp.1.ofLp.2.ofLp.1)
      let Rbar : MultiTensor t s m :=
        H.ofLp.2.ofLp.2.ofLp.2.ofLp.2 + σ • (Θbar - H.ofLp.2.ofLp.1.ofLp.2.ofLp.2)
      let Wbar : MultiTensor (t - 1) s m :=
        VariationalAnalysis.proximalOp
          (fun W' : MultiTensor (t - 1) s m ↦ (((1 / σ) * tempReg p lamt W' : ℝ) : EReal)) 1
          (tempDiffOp t s m Θbar + σ⁻¹ • Sbar)
      let Zbar : MultiTensor t (Fintype.card (SpatialEdge G)) m :=
        VariationalAnalysis.proximalOp
          (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
            (((1 / σ) * spatialReg q G w lamg Z' : ℝ) : EReal)) 1
          (spatialDiffOp G t m Θbar + σ⁻¹ • Tbar)
      let Ubar : MultiTensor t s m :=
        VariationalAnalysis.proximalOp
          (fun U' : MultiTensor t s m ↦ (((1 / σ) * sparseGroupReg lam1 lam2 U' : ℝ) : EReal)) 1
          (Θbar + σ⁻¹ • Rbar)
      mkHPRState Θbar Wbar Zbar Ubar Sbar Tbar Rbar := rfl

/-- Steps 4–5 of Algorithm 1: extrapolation `\widehat{H}_{k+1} =
2\overline{H}_{k+1} - H_k` and Halpern averaging `H_{k+1} = \frac{1}{k+2} H_0 +
\frac{k+1}{k+2} \widehat{H}_{k+1}`. -/
noncomputable def hprNextState {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (H₀ : HPRState t m G) (k : ℕ)
    (Hk : HPRState t m G) : HPRState t m G :=
  let Hbar := hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ Hk
  let Hhat := (2 : ℝ) • Hbar - Hk
  (1 / (k + 2 : ℝ)) • H₀ + ((k + 1 : ℝ) / (k + 2 : ℝ)) • Hhat

/-- Inner Halpern sequence `\{H_k\}_{k \ge 0}` generated by Algorithm 1. -/
noncomputable def hprSeq {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (H₀ : HPRState t m G) : ℕ → HPRState t m G
  | 0 => H₀
  | k + 1 => hprNextState p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k
      (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k)

/-- Initial iterate of `hprSeq`. -/
@[simp, grind =]
theorem hprSeq_zero {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (H₀ : HPRState t m G) :
    hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ 0 = H₀ := rfl

/-- Step recurrence of `hprSeq`. -/
@[simp, grind =]
theorem hprSeq_succ {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (H₀ : HPRState t m G) (k : ℕ) :
    hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ (k + 1) =
      hprNextState p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k
        (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k) := rfl

/-- Output sequence `\{\overline{H}_{k+1}\}_{k \ge 0}` produced at Step 3 of each loop
`k = 0, 1, \dots` of Algorithm 1. -/
noncomputable def hprBarSeq {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (H₀ : HPRState t m G) (k : ℕ) : HPRState t m G :=
  hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ
    (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k)

/-- Definitional expansion of `hprBarSeq`. -/
theorem hprBarSeq_def {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (H₀ : HPRState t m G) (k : ℕ) :
    hprBarSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k =
      hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ
        (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k) := rfl

/-- Step-1 + Step-2 stationarity: `∇ℓ(Θ̄) + 𝒫^* S̄ + 𝒬^* T̄ + R̄ = 0` at every iterate of
`hprBarState`. -/
theorem gradQuadLoss_hprBarState_eq_zero {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (H : HPRState t m G) :
    let Hbar := hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ H
    gradQuadLoss X y Hbar.ofLp.1 +
      (tempDiffOp t s m).adjoint Hbar.ofLp.2.ofLp.2.ofLp.1 +
      (spatialDiffOp G t m).adjoint Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1 +
      Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2 = 0 := by
  intro Hbar
  ext r i j
  have hlin := step1LinOp_step1LinEquiv_symm G X hσ (step1RhsSlice G X y σ H r)
  have hentry := congr_arg (fun M : Matrix (Fin t) (Fin s) ℝ ↦ M i j) hlin
  rw [step1RhsSlice_def, step1LinOp_apply, tempLaplacian_def, spatialLaplacian_def,
    Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.sub_mul, Matrix.smul_mul] at hentry
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_assoc,
    smul_eq_mul] at hentry
  simp only [Hbar, hprBarState, step1RhsSlice_def, mkHPRState_def, mkSlack_def, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, gradQuadLoss_apply, tempDiffOp_adjoint_apply,
    tempDiffOp_apply, spatialDiffOp_adjoint_apply, spatialDiffOp_apply, map_sub,
    Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
    Matrix.mul_assoc, smul_eq_mul, mul_sub]
  linarith

/-- Step-1 optimality: `\overline{\Theta}` in `hprBarState` globally minimizes
`\Theta \mapsto \mathcal{L}_\sigma(\Theta, W, Z, U; S, T, R)` (lines 588–594). -/
theorem hprBarTheta_isMinOn_augLag {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (H : HPRState t m G) :
    let Hbar := hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ H
    IsMinOn (fun Θ' : MultiTensor t s m ↦
        multiGgflAugLag p q G w X y lam1 lam2 lamt lamg σ
          (mkHPRState Θ' H.ofLp.2.ofLp.1.ofLp.1 H.ofLp.2.ofLp.1.ofLp.2.ofLp.1
            H.ofLp.2.ofLp.1.ofLp.2.ofLp.2 H.ofLp.2.ofLp.2.ofLp.1
            H.ofLp.2.ofLp.2.ofLp.2.ofLp.1 H.ofLp.2.ofLp.2.ofLp.2.ofLp.2))
      Set.univ Hbar.ofLp.1 := by
  intro Hbar Θ' _
  dsimp only
  set Θb := Hbar.ofLp.1
  set W := H.ofLp.2.ofLp.1.ofLp.1
  set Z := H.ofLp.2.ofLp.1.ofLp.2.ofLp.1
  set U := H.ofLp.2.ofLp.1.ofLp.2.ofLp.2
  set S := H.ofLp.2.ofLp.2.ofLp.1
  set T := H.ofLp.2.ofLp.2.ofLp.2.ofLp.1
  set R := H.ofLp.2.ofLp.2.ofLp.2.ofLp.2
  set Sb := Hbar.ofLp.2.ofLp.2.ofLp.1
  set Tb := Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1
  set Rb := Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2
  have hgrad0 := gradQuadLoss_hprBarState_eq_zero p q G w X y lam1 lam2 lamt lamg σ hσ H
  have hgrad_eq : gradQuadLoss X y Θb =
      -((tempDiffOp t s m).adjoint Sb + (spatialDiffOp G t m).adjoint Tb + Rb) := by
    have : gradQuadLoss X y Θb + ((tempDiffOp t s m).adjoint Sb +
        (spatialDiffOp G t m).adjoint Tb + Rb) = 0 := by
      simpa only [Θb, Sb, Tb, Rb, Hbar, add_assoc] using hgrad0
    exact eq_neg_of_add_eq_zero_left this
  have hl_ineq : quadLoss X y Θb + ⟪gradQuadLoss X y Θb, Θ' - Θb⟫_ℝ ≤ quadLoss X y Θ' := by
    rw [quadLoss_def, quadLoss_def, PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [PiLp.sub_apply, gradQuadLoss_apply]
    have hadj := ContinuousLinearMap.adjoint_inner_left (predOp X)
      (Θ'.ofLp r - Θb.ofLp r) (predOp X (Θb.ofLp r) - y r)
    rw [hadj]
    have hdiff : y r - predOp X (Θ'.ofLp r) =
        (y r - predOp X (Θb.ofLp r)) - predOp X (Θ'.ofLp r - Θb.ofLp r) := by
      rw [map_sub]; abel
    have hnorm : ‖y r - predOp X (Θ'.ofLp r)‖ ^ 2 =
        ‖y r - predOp X (Θb.ofLp r)‖ ^ 2 -
          2 * ⟪y r - predOp X (Θb.ofLp r), predOp X (Θ'.ofLp r - Θb.ofLp r)⟫_ℝ +
          ‖predOp X (Θ'.ofLp r - Θb.ofLp r)‖ ^ 2 := by
      rw [hdiff, norm_sub_sq_real]
    have hneg : ⟪predOp X (Θb.ofLp r) - y r, predOp X (Θ'.ofLp r - Θb.ofLp r)⟫_ℝ =
        -⟪y r - predOp X (Θb.ofLp r), predOp X (Θ'.ofLp r - Θb.ofLp r)⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    have hsq : 0 ≤ ‖predOp X (Θ'.ofLp r - Θb.ofLp r)‖ ^ 2 := sq_nonneg _
    change 1 / 2 * ‖y r - predOp X (Θb.ofLp r)‖ ^ 2 +
        ⟪predOp X (Θb.ofLp r) - y r, predOp X (Θ'.ofLp r - Θb.ofLp r)⟫_ℝ ≤
      1 / 2 * ‖y r - predOp X (Θ'.ofLp r)‖ ^ 2
    linarith
  have hSb : Sb = S + σ • (tempDiffOp t s m Θb - W) := rfl
  have hTb : Tb = T + σ • (spatialDiffOp G t m Θb - Z) := rfl
  have hRb : Rb = R + σ • (Θb - U) := rfl
  have hsq1 : ‖tempDiffOp t s m Θ' - W‖ ^ 2 =
      ‖tempDiffOp t s m Θb - W‖ ^ 2 +
        2 * ⟪tempDiffOp t s m Θb - W, tempDiffOp t s m (Θ' - Θb)⟫_ℝ +
        ‖tempDiffOp t s m (Θ' - Θb)‖ ^ 2 := by
    rw [show tempDiffOp t s m Θ' - W = (tempDiffOp t s m Θb - W) + tempDiffOp t s m (Θ' - Θb) by
      rw [map_sub]; abel, norm_add_sq_real]
  have hsq2 : ‖spatialDiffOp G t m Θ' - Z‖ ^ 2 =
      ‖spatialDiffOp G t m Θb - Z‖ ^ 2 +
        2 * ⟪spatialDiffOp G t m Θb - Z, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ +
        ‖spatialDiffOp G t m (Θ' - Θb)‖ ^ 2 := by
    rw [show spatialDiffOp G t m Θ' - Z =
      (spatialDiffOp G t m Θb - Z) + spatialDiffOp G t m (Θ' - Θb) by rw [map_sub]; abel,
      norm_add_sq_real]
  have hsq3 : ‖Θ' - U‖ ^ 2 = ‖Θb - U‖ ^ 2 + 2 * ⟪Θb - U, Θ' - Θb⟫_ℝ + ‖Θ' - Θb‖ ^ 2 := by
    rw [show Θ' - U = (Θb - U) + (Θ' - Θb) by abel, norm_add_sq_real]
  have hin1 : ⟪S, tempDiffOp t s m Θ' - W⟫_ℝ =
      ⟪S, tempDiffOp t s m Θb - W⟫_ℝ + ⟪S, tempDiffOp t s m (Θ' - Θb)⟫_ℝ := by
    rw [show tempDiffOp t s m Θ' - W = (tempDiffOp t s m Θb - W) + tempDiffOp t s m (Θ' - Θb) by
      rw [map_sub]; abel, inner_add_right]
  have hin2 : ⟪T, spatialDiffOp G t m Θ' - Z⟫_ℝ =
      ⟪T, spatialDiffOp G t m Θb - Z⟫_ℝ + ⟪T, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ := by
    rw [show spatialDiffOp G t m Θ' - Z =
      (spatialDiffOp G t m Θb - Z) + spatialDiffOp G t m (Θ' - Θb) by rw [map_sub]; abel,
      inner_add_right]
  have hin3 : ⟪R, Θ' - U⟫_ℝ = ⟪R, Θb - U⟫_ℝ + ⟪R, Θ' - Θb⟫_ℝ := by
    rw [show Θ' - U = (Θb - U) + (Θ' - Θb) by abel, inner_add_right]
  have hadj1 := ContinuousLinearMap.adjoint_inner_left (tempDiffOp t s m) (Θ' - Θb) Sb
  have hadj2 := ContinuousLinearMap.adjoint_inner_left (spatialDiffOp G t m) (Θ' - Θb) Tb
  rw [hgrad_eq, inner_neg_left, inner_add_left, inner_add_left, neg_add, neg_add, hadj1, hadj2,
    hSb, hTb, hRb, inner_add_left, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left] at hl_ineq
  simp only [Set.mem_ofPred_eq, multiGgflAugLag, multiGgflConstrainedObj_def, mkHPRState_def,
    mkSlack_def]
  have hquad_id :
      (σ / 2) *
        ((‖tempDiffOp t s m Θb - W‖ ^ 2 +
            2 * ⟪tempDiffOp t s m Θb - W, tempDiffOp t s m (Θ' - Θb)⟫_ℝ +
            ‖tempDiffOp t s m (Θ' - Θb)‖ ^ 2) +
          (‖spatialDiffOp G t m Θb - Z‖ ^ 2 +
            2 * ⟪spatialDiffOp G t m Θb - Z, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ +
            ‖spatialDiffOp G t m (Θ' - Θb)‖ ^ 2) +
          (‖Θb - U‖ ^ 2 + 2 * ⟪Θb - U, Θ' - Θb⟫_ℝ + ‖Θ' - Θb‖ ^ 2)) =
      (σ / 2) * (‖tempDiffOp t s m Θb - W‖ ^ 2 +
          ‖spatialDiffOp G t m Θb - Z‖ ^ 2 + ‖Θb - U‖ ^ 2) +
        (σ * ⟪tempDiffOp t s m Θb - W, tempDiffOp t s m (Θ' - Θb)⟫_ℝ +
          σ * ⟪spatialDiffOp G t m Θb - Z, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ +
          σ * ⟪Θb - U, Θ' - Θb⟫_ℝ) +
        (σ / 2) * (‖tempDiffOp t s m (Θ' - Θb)‖ ^ 2 +
          ‖spatialDiffOp G t m (Θ' - Θb)‖ ^ 2 + ‖Θ' - Θb‖ ^ 2) := by ring
  rw [hsq1, hsq2, hsq3, hin1, hin2, hin3, hquad_id]
  have hnn_quad : 0 ≤ (σ / 2) * (‖tempDiffOp t s m (Θ' - Θb)‖ ^ 2 +
      ‖spatialDiffOp G t m (Θ' - Θb)‖ ^ 2 + ‖Θ' - Θb‖ ^ 2) := by
    have : 0 ≤ ‖tempDiffOp t s m (Θ' - Θb)‖ ^ 2 +
        ‖spatialDiffOp G t m (Θ' - Θb)‖ ^ 2 + ‖Θ' - Θb‖ ^ 2 := by positivity
    positivity
  have hlin : (⟪S, tempDiffOp t s m Θb - W⟫_ℝ + ⟪S, tempDiffOp t s m (Θ' - Θb)⟫_ℝ +
        (⟪T, spatialDiffOp G t m Θb - Z⟫_ℝ + ⟪T, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ) +
        (⟪R, Θb - U⟫_ℝ + ⟪R, Θ' - Θb⟫_ℝ)) +
      ((σ / 2) * (‖tempDiffOp t s m Θb - W‖ ^ 2 +
          ‖spatialDiffOp G t m Θb - Z‖ ^ 2 + ‖Θb - U‖ ^ 2) +
        (σ * ⟪tempDiffOp t s m Θb - W, tempDiffOp t s m (Θ' - Θb)⟫_ℝ +
          σ * ⟪spatialDiffOp G t m Θb - Z, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ +
          σ * ⟪Θb - U, Θ' - Θb⟫_ℝ) +
        (σ / 2) * (‖tempDiffOp t s m (Θ' - Θb)‖ ^ 2 +
          ‖spatialDiffOp G t m (Θ' - Θb)‖ ^ 2 + ‖Θ' - Θb‖ ^ 2)) =
      (⟪S, tempDiffOp t s m Θb - W⟫_ℝ + ⟪T, spatialDiffOp G t m Θb - Z⟫_ℝ + ⟪R, Θb - U⟫_ℝ) +
      (σ / 2) * (‖tempDiffOp t s m Θb - W‖ ^ 2 +
        ‖spatialDiffOp G t m Θb - Z‖ ^ 2 + ‖Θb - U‖ ^ 2) +
      ((⟪S, tempDiffOp t s m (Θ' - Θb)⟫_ℝ +
          σ * ⟪tempDiffOp t s m Θb - W, tempDiffOp t s m (Θ' - Θb)⟫_ℝ) +
        (⟪T, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ +
          σ * ⟪spatialDiffOp G t m Θb - Z, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ) +
        (⟪R, Θ' - Θb⟫_ℝ + σ * ⟪Θb - U, Θ' - Θb⟫_ℝ)) +
      (σ / 2) * (‖tempDiffOp t s m (Θ' - Θb)‖ ^ 2 +
        ‖spatialDiffOp G t m (Θ' - Θb)‖ ^ 2 + ‖Θ' - Θb‖ ^ 2) := by ring
  have h1 : quadLoss X y Θb +
      (⟪S, tempDiffOp t s m Θb - W⟫_ℝ + ⟪T, spatialDiffOp G t m Θb - Z⟫_ℝ + ⟪R, Θb - U⟫_ℝ) +
      (σ / 2) * (‖tempDiffOp t s m Θb - W‖ ^ 2 +
        ‖spatialDiffOp G t m Θb - Z‖ ^ 2 + ‖Θb - U‖ ^ 2) ≤
      quadLoss X y Θ' +
      ((⟪S, tempDiffOp t s m Θb - W⟫_ℝ + ⟪S, tempDiffOp t s m (Θ' - Θb)⟫_ℝ +
          (⟪T, spatialDiffOp G t m Θb - Z⟫_ℝ + ⟪T, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ) +
          (⟪R, Θb - U⟫_ℝ + ⟪R, Θ' - Θb⟫_ℝ)) +
        ((σ / 2) * (‖tempDiffOp t s m Θb - W‖ ^ 2 +
            ‖spatialDiffOp G t m Θb - Z‖ ^ 2 + ‖Θb - U‖ ^ 2) +
          (σ * ⟪tempDiffOp t s m Θb - W, tempDiffOp t s m (Θ' - Θb)⟫_ℝ +
            σ * ⟪spatialDiffOp G t m Θb - Z, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ +
            σ * ⟪Θb - U, Θ' - Θb⟫_ℝ) +
          (σ / 2) * (‖tempDiffOp t s m (Θ' - Θb)‖ ^ 2 +
            ‖spatialDiffOp G t m (Θ' - Θb)‖ ^ 2 + ‖Θ' - Θb‖ ^ 2))) := by
    rw [hlin]
    have hl' : quadLoss X y Θb ≤ quadLoss X y Θ' +
        ((⟪S, tempDiffOp t s m (Θ' - Θb)⟫_ℝ +
            σ * ⟪tempDiffOp t s m Θb - W, tempDiffOp t s m (Θ' - Θb)⟫_ℝ) +
          (⟪T, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ +
            σ * ⟪spatialDiffOp G t m Θb - Z, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ) +
          (⟪R, Θ' - Θb⟫_ℝ + σ * ⟪Θb - U, Θ' - Θb⟫_ℝ)) := by
      calc quadLoss X y Θb
          = (quadLoss X y Θb +
              (-(⟪S, tempDiffOp t s m (Θ' - Θb)⟫_ℝ +
                  σ * ⟪tempDiffOp t s m Θb - W, tempDiffOp t s m (Θ' - Θb)⟫_ℝ) +
                -(⟪T, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ +
                  σ * ⟪spatialDiffOp G t m Θb - Z, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ) +
                -(⟪R, Θ' - Θb⟫_ℝ + σ * ⟪Θb - U, Θ' - Θb⟫_ℝ))) +
            ((⟪S, tempDiffOp t s m (Θ' - Θb)⟫_ℝ +
                σ * ⟪tempDiffOp t s m Θb - W, tempDiffOp t s m (Θ' - Θb)⟫_ℝ) +
              (⟪T, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ +
                σ * ⟪spatialDiffOp G t m Θb - Z, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ) +
              (⟪R, Θ' - Θb⟫_ℝ + σ * ⟪Θb - U, Θ' - Θb⟫_ℝ)) := by ring
        _ ≤ quadLoss X y Θ' + _ := add_le_add hl_ineq le_rfl
    calc quadLoss X y Θb +
          (⟪S, tempDiffOp t s m Θb - W⟫_ℝ + ⟪T, spatialDiffOp G t m Θb - Z⟫_ℝ + ⟪R, Θb - U⟫_ℝ) +
          (σ / 2) * (‖tempDiffOp t s m Θb - W‖ ^ 2 +
            ‖spatialDiffOp G t m Θb - Z‖ ^ 2 + ‖Θb - U‖ ^ 2)
        ≤ (quadLoss X y Θ' +
            ((⟪S, tempDiffOp t s m (Θ' - Θb)⟫_ℝ +
                σ * ⟪tempDiffOp t s m Θb - W, tempDiffOp t s m (Θ' - Θb)⟫_ℝ) +
              (⟪T, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ +
                σ * ⟪spatialDiffOp G t m Θb - Z, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ) +
              (⟪R, Θ' - Θb⟫_ℝ + σ * ⟪Θb - U, Θ' - Θb⟫_ℝ))) +
          (⟪S, tempDiffOp t s m Θb - W⟫_ℝ + ⟪T, spatialDiffOp G t m Θb - Z⟫_ℝ + ⟪R, Θb - U⟫_ℝ) +
          (σ / 2) * (‖tempDiffOp t s m Θb - W‖ ^ 2 +
            ‖spatialDiffOp G t m Θb - Z‖ ^ 2 + ‖Θb - U‖ ^ 2) + 0 := by
          rw [add_zero]; gcongr
      _ ≤ _ := by
          have hring2 : quadLoss X y Θ' +
              ((⟪S, tempDiffOp t s m Θb - W⟫_ℝ +
                  ⟪T, spatialDiffOp G t m Θb - Z⟫_ℝ + ⟪R, Θb - U⟫_ℝ) +
                (σ / 2) * (‖tempDiffOp t s m Θb - W‖ ^ 2 +
                  ‖spatialDiffOp G t m Θb - Z‖ ^ 2 + ‖Θb - U‖ ^ 2) +
                ((⟪S, tempDiffOp t s m (Θ' - Θb)⟫_ℝ +
                    σ * ⟪tempDiffOp t s m Θb - W, tempDiffOp t s m (Θ' - Θb)⟫_ℝ) +
                  (⟪T, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ +
                    σ * ⟪spatialDiffOp G t m Θb - Z, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ) +
                  (⟪R, Θ' - Θb⟫_ℝ + σ * ⟪Θb - U, Θ' - Θb⟫_ℝ)) +
                (σ / 2) * (‖tempDiffOp t s m (Θ' - Θb)‖ ^ 2 +
                  ‖spatialDiffOp G t m (Θ' - Θb)‖ ^ 2 + ‖Θ' - Θb‖ ^ 2)) =
              ((quadLoss X y Θ' +
                ((⟪S, tempDiffOp t s m (Θ' - Θb)⟫_ℝ +
                    σ * ⟪tempDiffOp t s m Θb - W, tempDiffOp t s m (Θ' - Θb)⟫_ℝ) +
                  (⟪T, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ +
                    σ * ⟪spatialDiffOp G t m Θb - Z, spatialDiffOp G t m (Θ' - Θb)⟫_ℝ) +
                  (⟪R, Θ' - Θb⟫_ℝ + σ * ⟪Θb - U, Θ' - Θb⟫_ℝ))) +
                (⟪S, tempDiffOp t s m Θb - W⟫_ℝ +
                  ⟪T, spatialDiffOp G t m Θb - Z⟫_ℝ + ⟪R, Θb - U⟫_ℝ) +
                (σ / 2) * (‖tempDiffOp t s m Θb - W‖ ^ 2 +
                  ‖spatialDiffOp G t m Θb - Z‖ ^ 2 + ‖Θb - U‖ ^ 2) + 0) +
              (σ / 2) * (‖tempDiffOp t s m (Θ' - Θb)‖ ^ 2 +
                ‖spatialDiffOp G t m (Θ' - Θb)‖ ^ 2 + ‖Θ' - Θb‖ ^ 2) := by ring
          rw [hring2]
          exact le_add_of_nonneg_right hnn_quad
  have hreg_eq : tempReg p lamt W + spatialReg q G w lamg Z + sparseGroupReg lam1 lam2 U =
      tempReg p lamt W + spatialReg q G w lamg Z + sparseGroupReg lam1 lam2 U := rfl
  have htot := add_le_add h1 hreg_eq.le
  calc quadLoss X y Θb + tempReg p lamt W + spatialReg q G w lamg Z + sparseGroupReg lam1 lam2 U +
        (⟪S, tempDiffOp t s m Θb - W⟫_ℝ + ⟪T, spatialDiffOp G t m Θb - Z⟫_ℝ + ⟪R, Θb - U⟫_ℝ) +
        (σ / 2) * (‖tempDiffOp t s m Θb - W‖ ^ 2 +
          ‖spatialDiffOp G t m Θb - Z‖ ^ 2 + ‖Θb - U‖ ^ 2)
      = (quadLoss X y Θb +
          (⟪S, tempDiffOp t s m Θb - W⟫_ℝ + ⟪T, spatialDiffOp G t m Θb - Z⟫_ℝ + ⟪R, Θb - U⟫_ℝ) +
          (σ / 2) * (‖tempDiffOp t s m Θb - W‖ ^ 2 +
            ‖spatialDiffOp G t m Θb - Z‖ ^ 2 + ‖Θb - U‖ ^ 2)) +
        (tempReg p lamt W + spatialReg q G w lamg Z + sparseGroupReg lam1 lam2 U) := by ring
    _ ≤ _ := htot
    _ = _ := by ring

private lemma prox_augLag_block_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    {σ : ℝ} (hσ : 0 < σ) (A B W' : E) :
    let Wb := VariationalAnalysis.proximalOp
      (fun z : E ↦ (((1 / σ) * f z : ℝ) : EReal)) 1 (A + σ⁻¹ • B)
    f Wb + ⟪B, A - Wb⟫_ℝ + (σ / 2) * ‖A - Wb‖ ^ 2 ≤
      f W' + ⟪B, A - W'⟫_ℝ + (σ / 2) * ‖A - W'‖ ^ 2 := by
  intro Wb
  have hconv_s : ConvexOn ℝ Set.univ (fun z : E ↦ (1 / σ) * f z) := by
    simpa only [smul_eq_mul] using hf_conv.smul (by positivity : 0 ≤ 1 / σ)
  have hspec := proximalOp_coe_spec hconv_s (continuous_const.mul hf_cont) (A + σ⁻¹ • B) W'
  change (1 / σ) * f Wb + ⟪A + σ⁻¹ • B - Wb, W' - Wb⟫_ℝ ≤ (1 / σ) * f W' at hspec
  have hm := mul_le_mul_of_nonneg_left hspec hσ.le
  have hsub_arg : A + σ⁻¹ • B - Wb = σ⁻¹ • (B + σ • (A - Wb)) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]; abel
  rw [mul_add, hsub_arg, real_inner_smul_left] at hm
  have h1 : σ * ((1 / σ) * f Wb) = f Wb := by field_simp [hσ.ne']
  have h2 : σ * ((1 / σ) * f W') = f W' := by field_simp [hσ.ne']
  have h3 : σ * (σ⁻¹ * ⟪B + σ • (A - Wb), W' - Wb⟫_ℝ) = ⟪B + σ • (A - Wb), W' - Wb⟫_ℝ := by
    field_simp [hσ.ne']
  rw [h1, h2, h3, inner_add_left, real_inner_smul_left] at hm
  have hdiff_in : ⟪B, A - W'⟫_ℝ = ⟪B, A - Wb⟫_ℝ - ⟪B, W' - Wb⟫_ℝ := by
    rw [show A - W' = (A - Wb) - (W' - Wb) by abel, inner_sub_right]
  have hdiff_sq : ‖A - W'‖ ^ 2 =
      ‖A - Wb‖ ^ 2 - 2 * ⟪A - Wb, W' - Wb⟫_ℝ + ‖W' - Wb‖ ^ 2 := by
    rw [show A - W' = (A - Wb) - (W' - Wb) by abel, norm_sub_sq_real]
  have hnn : 0 ≤ (σ / 2) * ‖W' - Wb‖ ^ 2 := by positivity
  rw [hdiff_in, hdiff_sq]
  linarith

/-- Step-3 optimality: `(\overline{W}, \overline{Z}, \overline{U})` in `hprBarState` globally
minimizes `(W, Z, U) \mapsto \mathcal{L}_\sigma(\overline{\Theta}, W, Z, U;
\overline{S}, \overline{T}, \overline{R})` (lines 604–613). -/
theorem hprBarSlack_isMinOn_augLag {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    {lam1 lam2 lamt lamg σ : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt)
    (hlamg : 0 ≤ lamg) (hw : ∀ e, 0 ≤ w e) (hσ : 0 < σ) (H : HPRState t m G) :
    let Hbar := hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ H
    IsMinOn (fun Y' : SlackSpace t m G ↦
        multiGgflAugLag p q G w X y lam1 lam2 lamt lamg σ
          (mkHPRState Hbar.ofLp.1 Y'.ofLp.1 Y'.ofLp.2.ofLp.1 Y'.ofLp.2.ofLp.2
            Hbar.ofLp.2.ofLp.2.ofLp.1 Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1
            Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2))
      Set.univ Hbar.ofLp.2.ofLp.1 := by
  intro Hbar Y' _
  have hW_eq : Hbar.ofLp.2.ofLp.1.ofLp.1 = VariationalAnalysis.proximalOp
      (fun W' : MultiTensor (t - 1) s m ↦ (((1 / σ) * tempReg p lamt W' : ℝ) : EReal)) 1
      (tempDiffOp t s m Hbar.ofLp.1 + σ⁻¹ • Hbar.ofLp.2.ofLp.2.ofLp.1) := rfl
  have hZ_eq : Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1 = VariationalAnalysis.proximalOp
      (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
        (((1 / σ) * spatialReg q G w lamg Z' : ℝ) : EReal)) 1
      (spatialDiffOp G t m Hbar.ofLp.1 + σ⁻¹ • Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1) := rfl
  have hU_eq : Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2 = VariationalAnalysis.proximalOp
      (fun U' : MultiTensor t s m ↦ (((1 / σ) * sparseGroupReg lam1 lam2 U' : ℝ) : EReal)) 1
      (Hbar.ofLp.1 + σ⁻¹ • Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2) := rfl
  have hW := prox_augLag_block_le (convexOn_tempReg p hlamt) (continuous_tempReg p lamt) hσ
    (tempDiffOp t s m Hbar.ofLp.1) Hbar.ofLp.2.ofLp.2.ofLp.1 Y'.ofLp.1
  have hZ := prox_augLag_block_le (convexOn_spatialReg q G w hlamg hw)
    (continuous_spatialReg q G w lamg) hσ
    (spatialDiffOp G t m Hbar.ofLp.1) Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1 Y'.ofLp.2.ofLp.1
  have hU := prox_augLag_block_le (convexOn_sparseGroupReg hlam1 hlam2)
    (continuous_sparseGroupReg lam1 lam2) hσ
    Hbar.ofLp.1 Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2 Y'.ofLp.2.ofLp.2
  dsimp only at hW hZ hU ⊢
  rw [← hW_eq] at hW
  rw [← hZ_eq] at hZ
  rw [← hU_eq] at hU
  simp only [multiGgflAugLag, multiGgflConstrainedObj_def, mkHPRState_def, mkSlack_def]
  change quadLoss X y Hbar.ofLp.1 + tempReg p lamt Hbar.ofLp.2.ofLp.1.ofLp.1 +
      spatialReg q G w lamg Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1 +
      sparseGroupReg lam1 lam2 Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2 +
      (⟪Hbar.ofLp.2.ofLp.2.ofLp.1,
          tempDiffOp t s m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.1⟫_ℝ +
        ⟪Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1,
          spatialDiffOp G t m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1⟫_ℝ +
        ⟪Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2,
          Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2⟫_ℝ) +
      (σ / 2) * (‖tempDiffOp t s m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.1‖ ^ 2 +
        ‖spatialDiffOp G t m Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.1‖ ^ 2 +
        ‖Hbar.ofLp.1 - Hbar.ofLp.2.ofLp.1.ofLp.2.ofLp.2‖ ^ 2) ≤
    quadLoss X y Hbar.ofLp.1 + tempReg p lamt Y'.ofLp.1 +
      spatialReg q G w lamg Y'.ofLp.2.ofLp.1 + sparseGroupReg lam1 lam2 Y'.ofLp.2.ofLp.2 +
      (⟪Hbar.ofLp.2.ofLp.2.ofLp.1, tempDiffOp t s m Hbar.ofLp.1 - Y'.ofLp.1⟫_ℝ +
        ⟪Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.1,
          spatialDiffOp G t m Hbar.ofLp.1 - Y'.ofLp.2.ofLp.1⟫_ℝ +
        ⟪Hbar.ofLp.2.ofLp.2.ofLp.2.ofLp.2, Hbar.ofLp.1 - Y'.ofLp.2.ofLp.2⟫_ℝ) +
      (σ / 2) * (‖tempDiffOp t s m Hbar.ofLp.1 - Y'.ofLp.1‖ ^ 2 +
        ‖spatialDiffOp G t m Hbar.ofLp.1 - Y'.ofLp.2.ofLp.1‖ ^ 2 +
        ‖Hbar.ofLp.1 - Y'.ofLp.2.ofLp.2‖ ^ 2)
  linarith

/-! ### 2. Two-Block Reformulation and Douglas–Rachford Firm Nonexpansiveness -/

/-- Two-block linear operator `B₁ = -I` in `\label{thm:thm-convergence-1}` (line 666). -/
noncomputable def twoBlockB1 {t s m : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] :
    SlackSpace t m G →L[ℝ] SlackSpace t m G :=
  ({ toFun := fun y ↦ -y
     map_add' := fun y₁ y₂ ↦ neg_add y₁ y₂
     map_smul' := fun c y ↦ (smul_neg c y).symm } :
    SlackSpace t m G →ₗ[ℝ] SlackSpace t m G).mkContinuous 1 fun y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, norm_neg, le_rfl]

/-- Two-block linear operator `B₂(Θ) = (𝒫Θ, 𝒬Θ, Θ)` in `\label{thm:thm-convergence-1}`
(lines 668–673). -/
noncomputable def twoBlockB2 {t s m : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] :
    MultiTensor t s m →L[ℝ] SlackSpace t m G :=
  ({ toFun := fun Θ ↦ mkSlack (tempDiffOp t s m Θ) (spatialDiffOp G t m Θ) Θ
     map_add' := fun Θ₁ Θ₂ ↦ by
       apply WithLp.ofLp_injective; apply Prod.ext
       · exact map_add (tempDiffOp t s m) Θ₁ Θ₂
       · apply WithLp.ofLp_injective; exact Prod.ext (map_add (spatialDiffOp G t m) Θ₁ Θ₂) rfl
     map_smul' := fun c Θ ↦ by
       apply WithLp.ofLp_injective; apply Prod.ext
       · exact map_smul (tempDiffOp t s m) c Θ
       · apply WithLp.ofLp_injective; exact Prod.ext (map_smul (spatialDiffOp G t m) c Θ) rfl } :
    MultiTensor t s m →ₗ[ℝ] SlackSpace t m G).mkContinuous
    (‖tempDiffMatrix t‖ + ‖incidenceMatrix G‖ + 1) fun Θ ↦ by
      have h1 : ‖tempDiffOp t s m Θ‖ ≤ ‖tempDiffMatrix t‖ * ‖Θ‖ := by
        have hnn : 0 ≤ ‖tempDiffMatrix t‖ * ‖Θ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have hsq : ‖tempDiffOp t s m Θ‖ ^ 2 ≤ (‖tempDiffMatrix t‖ * ‖Θ‖) ^ 2 := by
          simp only [tempDiffOp_def, PiLp.norm_sq_eq_of_L2, mul_pow, Finset.mul_sum]
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hmul : ‖tempDiffMatrix t * Θ r‖ ≤ ‖tempDiffMatrix t‖ * ‖Θ r‖ := by
            have hnn' : 0 ≤ ‖tempDiffMatrix t‖ * ‖Θ r‖ :=
              mul_nonneg (norm_nonneg _) (norm_nonneg _)
            have hsq' : ‖tempDiffMatrix t * Θ r‖ ^ 2 ≤ (‖tempDiffMatrix t‖ * ‖Θ r‖) ^ 2 := by
              simp only [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
                mul_pow, ← sq]
              calc ∑ i : Fin (t - 1), ∑ j : Fin s, ((tempDiffMatrix t * Θ r) i j) ^ 2
                  ≤ ∑ i : Fin (t - 1), ∑ j : Fin s,
                      (∑ k : Fin t, tempDiffMatrix t i k ^ 2) * (∑ k : Fin t, Θ r k j ^ 2) := by
                    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                    rw [Matrix.mul_apply]
                    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                      (fun k ↦ tempDiffMatrix t i k) (fun k ↦ Θ r k j)
                _ = (∑ i : Fin (t - 1), ∑ k : Fin t, tempDiffMatrix t i k ^ 2) *
                      (∑ k : Fin t, ∑ j : Fin s, Θ r k j ^ 2) := by
                    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
                    congr 1; exact Finset.sum_comm
            exact (sq_le_sq₀ (norm_nonneg _) hnn').mp hsq'
          calc ‖tempDiffMatrix t * Θ r‖ ^ 2
              ≤ (‖tempDiffMatrix t‖ * ‖Θ r‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hmul 2
            _ = ‖tempDiffMatrix t‖ ^ 2 * ‖Θ r‖ ^ 2 := by ring
        exact (sq_le_sq₀ (norm_nonneg _) hnn).mp hsq
      have h2 : ‖spatialDiffOp G t m Θ‖ ≤ ‖incidenceMatrix G‖ * ‖Θ‖ := by
        have hnn : 0 ≤ ‖incidenceMatrix G‖ * ‖Θ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have hsq : ‖spatialDiffOp G t m Θ‖ ^ 2 ≤ (‖incidenceMatrix G‖ * ‖Θ‖) ^ 2 := by
          simp only [spatialDiffOp_def, PiLp.norm_sq_eq_of_L2, mul_pow, Finset.mul_sum]
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hmul : ‖Θ r * incidenceMatrix G‖ ≤ ‖incidenceMatrix G‖ * ‖Θ r‖ := by
            have hnn' : 0 ≤ ‖incidenceMatrix G‖ * ‖Θ r‖ :=
              mul_nonneg (norm_nonneg _) (norm_nonneg _)
            have hsq' : ‖Θ r * incidenceMatrix G‖ ^ 2 ≤ (‖incidenceMatrix G‖ * ‖Θ r‖) ^ 2 := by
              simp only [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
                mul_pow, ← sq]
              calc ∑ i : Fin t, ∑ idx : Fin (Fintype.card (SpatialEdge G)),
                      ((Θ r * incidenceMatrix G) i idx) ^ 2
                  ≤ ∑ i : Fin t, ∑ idx : Fin (Fintype.card (SpatialEdge G)),
                      (∑ k : Fin s, Θ r i k ^ 2) *
                        (∑ k : Fin s, incidenceMatrix G k idx ^ 2) := by
                    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun idx _ ↦ ?_
                    rw [Matrix.mul_apply]
                    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                      (fun k ↦ Θ r i k) (fun k ↦ incidenceMatrix G k idx)
                _ = (∑ k : Fin s, ∑ idx : Fin (Fintype.card (SpatialEdge G)),
                        incidenceMatrix G k idx ^ 2) *
                      (∑ i : Fin t, ∑ k : Fin s, Θ r i k ^ 2) := by
                    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
                    rw [mul_comm]; congr 1; exact Finset.sum_comm
            exact (sq_le_sq₀ (norm_nonneg _) hnn').mp hsq'
          calc ‖Θ r * incidenceMatrix G‖ ^ 2
              ≤ (‖incidenceMatrix G‖ * ‖Θ r‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hmul 2
            _ = ‖incidenceMatrix G‖ ^ 2 * ‖Θ r‖ ^ 2 := by ring
        exact (sq_le_sq₀ (norm_nonneg _) hnn).mp hsq
      have hnn : 0 ≤ (‖tempDiffMatrix t‖ + ‖incidenceMatrix G‖ + 1) * ‖Θ‖ := by positivity
      have hsq : ‖mkSlack (tempDiffOp t s m Θ) (spatialDiffOp G t m Θ) Θ‖ ^ 2 ≤
          ((‖tempDiffMatrix t‖ + ‖incidenceMatrix G‖ + 1) * ‖Θ‖) ^ 2 := by
        simp only [mkSlack_def, WithLp.prod_norm_sq_eq_of_L2]
        change ‖tempDiffOp t s m Θ‖ ^ 2 + (‖spatialDiffOp G t m Θ‖ ^ 2 + ‖Θ‖ ^ 2) ≤
          ((‖tempDiffMatrix t‖ + ‖incidenceMatrix G‖ + 1) * ‖Θ‖) ^ 2
        have ha : ‖tempDiffOp t s m Θ‖ ^ 2 ≤ (‖tempDiffMatrix t‖ * ‖Θ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hb : ‖spatialDiffOp G t m Θ‖ ^ 2 ≤ (‖incidenceMatrix G‖ * ‖Θ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
        have hc : (‖tempDiffMatrix t‖ * ‖Θ‖) ^ 2 + ((‖incidenceMatrix G‖ * ‖Θ‖) ^ 2 + ‖Θ‖ ^ 2) ≤
            ((‖tempDiffMatrix t‖ + ‖incidenceMatrix G‖ + 1) * ‖Θ‖) ^ 2 := by
          nlinarith [mul_nonneg (norm_nonneg (tempDiffMatrix t)) (norm_nonneg (incidenceMatrix G)),
            mul_nonneg (norm_nonneg (tempDiffMatrix t)) (sq_nonneg ‖Θ‖),
            mul_nonneg (norm_nonneg (incidenceMatrix G)) (sq_nonneg ‖Θ‖), sq_nonneg ‖Θ‖]
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) hnn).mp hsq

/-- Positive definiteness `B₁^* B₁ = I ≻ 0` (line 675). -/
theorem twoBlockB1_adjoint_comp_posDef {t s m : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (y : SlackSpace t m G) :
    ‖y‖ ^ 2 ≤ ⟪y, ((twoBlockB1 G).adjoint ∘L twoBlockB1 G) y⟫_ℝ := by
  have hadj := ContinuousLinearMap.adjoint_inner_right (twoBlockB1 G) y (twoBlockB1 G y)
  have hnorm : ⟪(twoBlockB1 G) y, (twoBlockB1 G) y⟫_ℝ = ‖(twoBlockB1 G) y‖ ^ 2 :=
    real_inner_self_eq_norm_sq ((twoBlockB1 G) y)
  have hcomp : ⟪y, ((twoBlockB1 G).adjoint ∘L twoBlockB1 G) y⟫_ℝ =
      ⟪y, (twoBlockB1 G).adjoint (twoBlockB1 G y)⟫_ℝ := rfl
  have heq : ⟪y, ((twoBlockB1 G).adjoint ∘L twoBlockB1 G) y⟫_ℝ = ‖(twoBlockB1 G) y‖ ^ 2 :=
    hcomp.trans (hadj.trans hnorm)
  have happly : (twoBlockB1 G) y = -y := rfl
  rw [heq, happly, norm_neg]

/-- Positive definiteness `B₂^* B₂ = 𝒫^*𝒫 + 𝒬^*𝒬 + I ⪰ I ≻ 0` (line 675). -/
theorem twoBlockB2_adjoint_comp_posDef {t s m : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (Θ : MultiTensor t s m) :
    ‖Θ‖ ^ 2 ≤ ⟪Θ, ((twoBlockB2 G).adjoint ∘L twoBlockB2 G) Θ⟫_ℝ := by
  have hadj := ContinuousLinearMap.adjoint_inner_right (twoBlockB2 G) Θ (twoBlockB2 G Θ)
  have hnorm : ⟪(twoBlockB2 G) Θ, (twoBlockB2 G) Θ⟫_ℝ = ‖(twoBlockB2 G) Θ‖ ^ 2 :=
    real_inner_self_eq_norm_sq ((twoBlockB2 G) Θ)
  have hcomp : ⟪Θ, ((twoBlockB2 G).adjoint ∘L twoBlockB2 G) Θ⟫_ℝ =
      ⟪Θ, (twoBlockB2 G).adjoint (twoBlockB2 G Θ)⟫_ℝ := rfl
  have heq : ⟪Θ, ((twoBlockB2 G).adjoint ∘L twoBlockB2 G) Θ⟫_ℝ = ‖(twoBlockB2 G) Θ‖ ^ 2 :=
    hcomp.trans (hadj.trans hnorm)
  rw [heq]
  simp only [WithLp.prod_norm_sq_eq_of_L2]
  change ‖Θ‖ ^ 2 ≤ ‖tempDiffOp t s m Θ‖ ^ 2 + (‖spatialDiffOp G t m Θ‖ ^ 2 + ‖Θ‖ ^ 2)
  have h1 : 0 ≤ ‖tempDiffOp t s m Θ‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖spatialDiffOp G t m Θ‖ ^ 2 := sq_nonneg _
  linarith

/-- Total separable slack regularizer `f₁(W, Z, U) = Ω(W) + Φ(Z) + Ψ(U)` on `SlackSpace`. -/
noncomputable def slackReg {t s m : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (lam1 lam2 lamt lamg : ℝ) (y : SlackSpace t m G) : ℝ :=
  tempReg p lamt y.ofLp.1 + spatialReg q G w lamg y.ofLp.2.ofLp.1 +
    sparseGroupReg lam1 lam2 y.ofLp.2.ofLp.2

/-- Douglas–Rachford state projection `w = (W, Z, U) - σ⁻¹ (S, T, R)` on `SlackSpace`. -/
noncomputable def drVar {t s m : ℕ} {G : SimpleGraph (Fin s)} [DecidableRel G.Adj]
    (σ : ℝ) (H : HPRState t m G) : SlackSpace t m G :=
  H.ofLp.2.ofLp.1 - σ⁻¹ • H.ofLp.2.ofLp.2

/-- Definitional expansion of `drVar`. -/
theorem drVar_def {t s m : ℕ} {G : SimpleGraph (Fin s)} [DecidableRel G.Adj]
    (σ : ℝ) (H : HPRState t m G) :
    drVar σ H = H.ofLp.2.ofLp.1 - σ⁻¹ • H.ofLp.2.ofLp.2 := rfl

/-- Reduced Douglas–Rachford operator `T_DR : SlackSpace → SlackSpace` advancing
`w_k ↦ w̄_{k+1} = ȳ_{k+1} - σ⁻¹ μ̄_{k+1}`. -/
noncomputable def drOp {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (u : SlackSpace t m G) : SlackSpace t m G :=
  let H0 : HPRState t m G := mkHPRState 0 u.ofLp.1 u.ofLp.2.ofLp.1 u.ofLp.2.ofLp.2 0 0 0
  drVar σ (hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ H0)

/-- Reduction identity `drVar σ (hprBarState ... H) = drOp ... (drVar σ H)`. -/
theorem drVar_hprBarState_eq {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (H : HPRState t m G) :
    drVar σ (hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ H) =
      drOp p q G w X y lam1 lam2 lamt lamg σ hσ (drVar σ H) := by
  let u := drVar σ H
  have hu_mul (r : Fin m) :
      σ • H.ofLp.2.ofLp.1.ofLp.1 r - H.ofLp.2.ofLp.2.ofLp.1 r = σ • u.ofLp.1 r := by
    simp only [u, drVar_def, WithLp.ofLp_sub, Prod.fst_sub, WithLp.ofLp_smul, Prod.smul_fst,
      PiLp.sub_apply, PiLp.smul_apply, smul_sub, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  have hu_mulZ (r : Fin m) :
      σ • H.ofLp.2.ofLp.1.ofLp.2.ofLp.1 r - H.ofLp.2.ofLp.2.ofLp.2.ofLp.1 r =
        σ • u.ofLp.2.ofLp.1 r := by
    simp only [u, drVar_def, WithLp.ofLp_sub, Prod.snd_sub, Prod.fst_sub, WithLp.ofLp_smul,
      Prod.smul_snd, Prod.smul_fst, PiLp.sub_apply, PiLp.smul_apply, smul_sub, smul_smul,
      mul_inv_cancel₀ hσ.ne', one_smul]
  have hu_mulU (r : Fin m) :
      σ • H.ofLp.2.ofLp.1.ofLp.2.ofLp.2 r - H.ofLp.2.ofLp.2.ofLp.2.ofLp.2 r =
        σ • u.ofLp.2.ofLp.2 r := by
    simp only [u, drVar_def, WithLp.ofLp_sub, Prod.snd_sub, WithLp.ofLp_smul, Prod.smul_snd,
      PiLp.sub_apply, PiLp.smul_apply, smul_sub, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  have hrhs (r : Fin m) :
      step1RhsSlice G X y σ H r =
        step1RhsSlice G X y σ (mkHPRState 0 u.ofLp.1 u.ofLp.2.ofLp.1 u.ofLp.2.ofLp.2 0 0 0) r := by
    simp only [step1RhsSlice_def, mkHPRState_def, mkSlack_def, PiLp.zero_apply, sub_zero,
      hu_mul, hu_mulZ, hu_mulU]
  have hmS : H.ofLp.2.ofLp.2.ofLp.1 + σ • (tempDiffOp t s m
      (WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm (step1RhsSlice G X y σ H r)) -
      H.ofLp.2.ofLp.1.ofLp.1) =
      0 + σ • (tempDiffOp t s m (WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm
        (step1RhsSlice G X y σ (mkHPRState 0 u.ofLp.1 u.ofLp.2.ofLp.1 u.ofLp.2.ofLp.2 0 0 0) r)) -
        u.ofLp.1) := by
    simp only [hrhs]; ext r i j
    have h := congr_arg (fun M : Matrix (Fin (t - 1)) (Fin s) ℝ ↦ M i j) (hu_mul r)
    simp only [PiLp.add_apply, PiLp.zero_apply, PiLp.sub_apply, PiLp.smul_apply,
      Matrix.add_apply, Matrix.zero_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul] at h ⊢; linarith
  have hmT : H.ofLp.2.ofLp.2.ofLp.2.ofLp.1 + σ • (spatialDiffOp G t m
      (WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm (step1RhsSlice G X y σ H r)) -
      H.ofLp.2.ofLp.1.ofLp.2.ofLp.1) =
      0 + σ • (spatialDiffOp G t m (WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm
        (step1RhsSlice G X y σ (mkHPRState 0 u.ofLp.1 u.ofLp.2.ofLp.1 u.ofLp.2.ofLp.2 0 0 0) r)) -
        u.ofLp.2.ofLp.1) := by
    simp only [hrhs]; ext r i idx
    have h := congr_arg (fun M : Matrix (Fin t) (Fin (Fintype.card (SpatialEdge G))) ℝ ↦ M i idx)
      (hu_mulZ r)
    simp only [PiLp.add_apply, PiLp.zero_apply, PiLp.sub_apply, PiLp.smul_apply,
      Matrix.add_apply, Matrix.zero_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul] at h ⊢; linarith
  have hmR : H.ofLp.2.ofLp.2.ofLp.2.ofLp.2 + σ • ((WithLp.toLp 2 fun r ↦
      (step1LinEquiv G X hσ).symm (step1RhsSlice G X y σ H r)) -
      H.ofLp.2.ofLp.1.ofLp.2.ofLp.2) =
      0 + σ • ((WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm
        (step1RhsSlice G X y σ (mkHPRState 0 u.ofLp.1 u.ofLp.2.ofLp.1 u.ofLp.2.ofLp.2 0 0 0) r)) -
        u.ofLp.2.ofLp.2) := by
    simp only [hrhs]; ext r i j
    have h := congr_arg (fun M : Matrix (Fin t) (Fin s) ℝ ↦ M i j) (hu_mulU r)
    simp only [PiLp.add_apply, PiLp.zero_apply, PiLp.sub_apply, PiLp.smul_apply,
      Matrix.add_apply, Matrix.zero_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul] at h ⊢; linarith
  have hbar_eq : hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ H =
      hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ
        (mkHPRState 0 u.ofLp.1 u.ofLp.2.ofLp.1 u.ofLp.2.ofLp.2 0 0 0) := by
    simp only [hprBarState_def]
    rw [hmS, hmT, hmR]
    simp only [hrhs, mkHPRState_def, mkSlack_def]
  rw [hbar_eq]; rfl

/-- Exact identity `drVar σ (hprSeq ... k) = halpernIter (reflectedOp drOp) (drVar σ H₀) k`. -/
theorem drVar_hprSeq {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (H₀ : HPRState t m G) (k : ℕ) :
    drVar σ (hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k) =
      MonotoneOperator.halpernIter
        (MonotoneOperator.reflectedOp (drOp p q G w X y lam1 lam2 lamt lamg σ hσ))
        (drVar σ H₀) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [hprSeq, hprNextState, MonotoneOperator.halpernIter_succ,
      MonotoneOperator.reflectedOp_apply]
    have hlin_add (A B : HPRState t m G) : drVar σ (A + B) = drVar σ A + drVar σ B := by
      apply WithLp.ofLp_injective; apply Prod.ext
      · change A.ofLp.2.ofLp.1.ofLp.1 + B.ofLp.2.ofLp.1.ofLp.1 -
            σ⁻¹ • (A.ofLp.2.ofLp.2.ofLp.1 + B.ofLp.2.ofLp.2.ofLp.1) =
          (A.ofLp.2.ofLp.1.ofLp.1 - σ⁻¹ • A.ofLp.2.ofLp.2.ofLp.1) +
            (B.ofLp.2.ofLp.1.ofLp.1 - σ⁻¹ • B.ofLp.2.ofLp.2.ofLp.1)
        rw [smul_add]; abel
      · apply WithLp.ofLp_injective; apply Prod.ext
        · change A.ofLp.2.ofLp.1.ofLp.2.ofLp.1 + B.ofLp.2.ofLp.1.ofLp.2.ofLp.1 -
              σ⁻¹ • (A.ofLp.2.ofLp.2.ofLp.2.ofLp.1 + B.ofLp.2.ofLp.2.ofLp.2.ofLp.1) =
            (A.ofLp.2.ofLp.1.ofLp.2.ofLp.1 - σ⁻¹ • A.ofLp.2.ofLp.2.ofLp.2.ofLp.1) +
              (B.ofLp.2.ofLp.1.ofLp.2.ofLp.1 - σ⁻¹ • B.ofLp.2.ofLp.2.ofLp.2.ofLp.1)
          rw [smul_add]; abel
        · change A.ofLp.2.ofLp.1.ofLp.2.ofLp.2 + B.ofLp.2.ofLp.1.ofLp.2.ofLp.2 -
              σ⁻¹ • (A.ofLp.2.ofLp.2.ofLp.2.ofLp.2 + B.ofLp.2.ofLp.2.ofLp.2.ofLp.2) =
            (A.ofLp.2.ofLp.1.ofLp.2.ofLp.2 - σ⁻¹ • A.ofLp.2.ofLp.2.ofLp.2.ofLp.2) +
              (B.ofLp.2.ofLp.1.ofLp.2.ofLp.2 - σ⁻¹ • B.ofLp.2.ofLp.2.ofLp.2.ofLp.2)
          rw [smul_add]; abel
    have hlin_sub (A B : HPRState t m G) : drVar σ (A - B) = drVar σ A - drVar σ B := by
      apply WithLp.ofLp_injective; apply Prod.ext
      · change A.ofLp.2.ofLp.1.ofLp.1 - B.ofLp.2.ofLp.1.ofLp.1 -
            σ⁻¹ • (A.ofLp.2.ofLp.2.ofLp.1 - B.ofLp.2.ofLp.2.ofLp.1) =
          (A.ofLp.2.ofLp.1.ofLp.1 - σ⁻¹ • A.ofLp.2.ofLp.2.ofLp.1) -
            (B.ofLp.2.ofLp.1.ofLp.1 - σ⁻¹ • B.ofLp.2.ofLp.2.ofLp.1)
        rw [smul_sub]; abel
      · apply WithLp.ofLp_injective; apply Prod.ext
        · change A.ofLp.2.ofLp.1.ofLp.2.ofLp.1 - B.ofLp.2.ofLp.1.ofLp.2.ofLp.1 -
              σ⁻¹ • (A.ofLp.2.ofLp.2.ofLp.2.ofLp.1 - B.ofLp.2.ofLp.2.ofLp.2.ofLp.1) =
            (A.ofLp.2.ofLp.1.ofLp.2.ofLp.1 - σ⁻¹ • A.ofLp.2.ofLp.2.ofLp.2.ofLp.1) -
              (B.ofLp.2.ofLp.1.ofLp.2.ofLp.1 - σ⁻¹ • B.ofLp.2.ofLp.2.ofLp.2.ofLp.1)
          rw [smul_sub]; abel
        · change A.ofLp.2.ofLp.1.ofLp.2.ofLp.2 - B.ofLp.2.ofLp.1.ofLp.2.ofLp.2 -
              σ⁻¹ • (A.ofLp.2.ofLp.2.ofLp.2.ofLp.2 - B.ofLp.2.ofLp.2.ofLp.2.ofLp.2) =
            (A.ofLp.2.ofLp.1.ofLp.2.ofLp.2 - σ⁻¹ • A.ofLp.2.ofLp.2.ofLp.2.ofLp.2) -
              (B.ofLp.2.ofLp.1.ofLp.2.ofLp.2 - σ⁻¹ • B.ofLp.2.ofLp.2.ofLp.2.ofLp.2)
          rw [smul_sub]; abel
    have hlin_smul (c : ℝ) (A : HPRState t m G) : drVar σ (c • A) = c • drVar σ A := by
      apply WithLp.ofLp_injective; apply Prod.ext
      · change c • A.ofLp.2.ofLp.1.ofLp.1 - σ⁻¹ • (c • A.ofLp.2.ofLp.2.ofLp.1) =
          c • (A.ofLp.2.ofLp.1.ofLp.1 - σ⁻¹ • A.ofLp.2.ofLp.2.ofLp.1)
        rw [smul_sub, smul_comm]
      · apply WithLp.ofLp_injective; apply Prod.ext
        · change c • A.ofLp.2.ofLp.1.ofLp.2.ofLp.1 - σ⁻¹ • (c • A.ofLp.2.ofLp.2.ofLp.2.ofLp.1) =
            c • (A.ofLp.2.ofLp.1.ofLp.2.ofLp.1 - σ⁻¹ • A.ofLp.2.ofLp.2.ofLp.2.ofLp.1)
          rw [smul_sub, smul_comm]
        · change c • A.ofLp.2.ofLp.1.ofLp.2.ofLp.2 - σ⁻¹ • (c • A.ofLp.2.ofLp.2.ofLp.2.ofLp.2) =
            c • (A.ofLp.2.ofLp.1.ofLp.2.ofLp.2 - σ⁻¹ • A.ofLp.2.ofLp.2.ofLp.2.ofLp.2)
          rw [smul_sub, smul_comm]
    rw [hlin_add, hlin_smul, hlin_smul, hlin_sub, hlin_smul, drVar_hprBarState_eq, ih, add_comm]

private lemma firmlyNonexpansive_sub_inner_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → E} (hf : IsFirmlyNonexpansive f) (x y : E) :
    0 ≤ ⟪(x - y) - (f x - f y), f x - f y⟫_ℝ := by
  have h1 := hf x y
  rw [show (x - f x) - (y - f y) = (x - y) - (f x - f y) by abel] at h1
  have h2 : ‖(x - y) - (f x - f y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * ⟪x - y, f x - f y⟫_ℝ + ‖f x - f y‖ ^ 2 := norm_sub_sq_real _ _
  rw [h2] at h1
  rw [inner_sub_left, real_inner_self_eq_norm_sq]
  linarith

/-- Firm nonexpansiveness of `drOp` on `SlackSpace t m G`. -/
theorem isFirmlyNonexpansive_drOp {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    {lam1 lam2 lamt lamg σ : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg) (hw : ∀ e, 0 ≤ w e) (hσ : 0 < σ) :
    IsFirmlyNonexpansive (drOp p q G w X y lam1 lam2 lamt lamg σ hσ) := by
  intro u₁ u₂
  let H₀₁ := mkHPRState 0 u₁.ofLp.1 u₁.ofLp.2.ofLp.1 u₁.ofLp.2.ofLp.2 0 0 0
  let H₀₂ := mkHPRState 0 u₂.ofLp.1 u₂.ofLp.2.ofLp.1 u₂.ofLp.2.ofLp.2 0 0 0
  let Hb₁ := hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ H₀₁
  let Hb₂ := hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ H₀₂
  let Θ₁ := Hb₁.ofLp.1; let Θ₂ := Hb₂.ofLp.1
  let y₁ := Hb₁.ofLp.2.ofLp.1; let y₂ := Hb₂.ofLp.2.ofLp.1
  let μ₁ := Hb₁.ofLp.2.ofLp.2; let μ₂ := Hb₂.ofLp.2.ofLp.2
  have hu₁_eq : drOp p q G w X y lam1 lam2 lamt lamg σ hσ u₁ = y₁ - σ⁻¹ • μ₁ := rfl
  have hu₂_eq : drOp p q G w X y lam1 lam2 lamt lamg σ hσ u₂ = y₂ - σ⁻¹ • μ₂ := rfl
  have hmono_l : 0 ≤ ⟪gradQuadLoss X y Θ₁ - gradQuadLoss X y Θ₂, Θ₁ - Θ₂⟫_ℝ := by
    simp only [PiLp.inner_apply, PiLp.sub_apply, gradQuadLoss_apply, ← map_sub,
      sub_sub_sub_cancel_right]
    refine Finset.sum_nonneg fun r _ ↦ ?_
    have hadj := ContinuousLinearMap.adjoint_inner_left (predOp X)
      (Θ₁.ofLp r - Θ₂.ofLp r) (predOp X (Θ₁.ofLp r - Θ₂.ofLp r))
    rw [hadj]
    exact real_inner_self_nonneg
  have hgrad1 := gradQuadLoss_hprBarState_eq_zero p q G w X y lam1 lam2 lamt lamg σ hσ H₀₁
  have hgrad2 := gradQuadLoss_hprBarState_eq_zero p q G w X y lam1 lam2 lamt lamg σ hσ H₀₂
  have hgrad_sub : gradQuadLoss X y Θ₁ - gradQuadLoss X y Θ₂ =
      -((twoBlockB2 G).adjoint (μ₁ - μ₂)) := by
    apply ext_inner_right ℝ; intro Θ
    have h1 := congr_arg (fun V : MultiTensor t s m ↦ ⟪V, Θ⟫_ℝ) hgrad1
    have h2 := congr_arg (fun V : MultiTensor t s m ↦ ⟪V, Θ⟫_ℝ) hgrad2
    simp only [inner_zero_left, inner_add_left] at h1 h2
    have hadjP1 := ContinuousLinearMap.adjoint_inner_left (tempDiffOp t s m) Θ μ₁.ofLp.1
    have hadjQ1 := ContinuousLinearMap.adjoint_inner_left (spatialDiffOp G t m) Θ μ₁.ofLp.2.ofLp.1
    have hadjP2 := ContinuousLinearMap.adjoint_inner_left (tempDiffOp t s m) Θ μ₂.ofLp.1
    have hadjQ2 := ContinuousLinearMap.adjoint_inner_left (spatialDiffOp G t m) Θ μ₂.ofLp.2.ofLp.1
    change ⟪gradQuadLoss X y Θ₁, Θ⟫_ℝ + ⟪(tempDiffOp t s m).adjoint μ₁.ofLp.1, Θ⟫_ℝ +
        ⟪(spatialDiffOp G t m).adjoint μ₁.ofLp.2.ofLp.1, Θ⟫_ℝ + ⟪μ₁.ofLp.2.ofLp.2, Θ⟫_ℝ = 0 at h1
    change ⟪gradQuadLoss X y Θ₂, Θ⟫_ℝ + ⟪(tempDiffOp t s m).adjoint μ₂.ofLp.1, Θ⟫_ℝ +
        ⟪(spatialDiffOp G t m).adjoint μ₂.ofLp.2.ofLp.1, Θ⟫_ℝ + ⟪μ₂.ofLp.2.ofLp.2, Θ⟫_ℝ = 0 at h2
    rw [hadjP1, hadjQ1] at h1
    rw [hadjP2, hadjQ2] at h2
    have hadj : ⟪(twoBlockB2 G).adjoint (μ₁ - μ₂), Θ⟫_ℝ = ⟪μ₁ - μ₂, (twoBlockB2 G) Θ⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    have htwoB2 : ⟪μ₁ - μ₂, (twoBlockB2 G) Θ⟫_ℝ =
        (⟪μ₁.ofLp.1, tempDiffOp t s m Θ⟫_ℝ + ⟪μ₁.ofLp.2.ofLp.1, spatialDiffOp G t m Θ⟫_ℝ +
          ⟪μ₁.ofLp.2.ofLp.2, Θ⟫_ℝ) -
        (⟪μ₂.ofLp.1, tempDiffOp t s m Θ⟫_ℝ + ⟪μ₂.ofLp.2.ofLp.1, spatialDiffOp G t m Θ⟫_ℝ +
          ⟪μ₂.ofLp.2.ofLp.2, Θ⟫_ℝ) := by
      simp only [WithLp.prod_inner_apply, inner_sub_left]
      have hfst : ((twoBlockB2 G) Θ).ofLp.1 = tempDiffOp t s m Θ := rfl
      have hsnd1 : ((twoBlockB2 G) Θ).ofLp.2.ofLp.1 = spatialDiffOp G t m Θ := rfl
      have hsnd2 : ((twoBlockB2 G) Θ).ofLp.2.ofLp.2 = Θ := rfl
      rw [hfst, hsnd1, hsnd2]; ring
    have hg1 : ⟪gradQuadLoss X y Θ₁, Θ⟫_ℝ =
        -(⟪μ₁.ofLp.1, tempDiffOp t s m Θ⟫_ℝ + ⟪μ₁.ofLp.2.ofLp.1, spatialDiffOp G t m Θ⟫_ℝ +
          ⟪μ₁.ofLp.2.ofLp.2, Θ⟫_ℝ) := by
      calc ⟪gradQuadLoss X y Θ₁, Θ⟫_ℝ
          = (⟪gradQuadLoss X y Θ₁, Θ⟫_ℝ + ⟪μ₁.ofLp.1, tempDiffOp t s m Θ⟫_ℝ +
              ⟪μ₁.ofLp.2.ofLp.1, spatialDiffOp G t m Θ⟫_ℝ + ⟪μ₁.ofLp.2.ofLp.2, Θ⟫_ℝ) -
            (⟪μ₁.ofLp.1, tempDiffOp t s m Θ⟫_ℝ + ⟪μ₁.ofLp.2.ofLp.1, spatialDiffOp G t m Θ⟫_ℝ +
              ⟪μ₁.ofLp.2.ofLp.2, Θ⟫_ℝ) := by ring
        _ = 0 - _ := congrArg (· - _) h1
        _ = _ := zero_sub _
    have hg2 : ⟪gradQuadLoss X y Θ₂, Θ⟫_ℝ =
        -(⟪μ₂.ofLp.1, tempDiffOp t s m Θ⟫_ℝ + ⟪μ₂.ofLp.2.ofLp.1, spatialDiffOp G t m Θ⟫_ℝ +
          ⟪μ₂.ofLp.2.ofLp.2, Θ⟫_ℝ) := by
      calc ⟪gradQuadLoss X y Θ₂, Θ⟫_ℝ
          = (⟪gradQuadLoss X y Θ₂, Θ⟫_ℝ + ⟪μ₂.ofLp.1, tempDiffOp t s m Θ⟫_ℝ +
              ⟪μ₂.ofLp.2.ofLp.1, spatialDiffOp G t m Θ⟫_ℝ + ⟪μ₂.ofLp.2.ofLp.2, Θ⟫_ℝ) -
            (⟪μ₂.ofLp.1, tempDiffOp t s m Θ⟫_ℝ + ⟪μ₂.ofLp.2.ofLp.1, spatialDiffOp G t m Θ⟫_ℝ +
              ⟪μ₂.ofLp.2.ofLp.2, Θ⟫_ℝ) := by ring
        _ = 0 - _ := congrArg (· - _) h2
        _ = _ := zero_sub _
    calc ⟪gradQuadLoss X y Θ₁ - gradQuadLoss X y Θ₂, Θ⟫_ℝ
        = ⟪gradQuadLoss X y Θ₁, Θ⟫_ℝ - ⟪gradQuadLoss X y Θ₂, Θ⟫_ℝ := inner_sub_left _ _ _
      _ = -⟪μ₁ - μ₂, (twoBlockB2 G) Θ⟫_ℝ := by rw [hg1, hg2, htwoB2]; ring
      _ = -⟪(twoBlockB2 G).adjoint (μ₁ - μ₂), Θ⟫_ℝ := congrArg Neg.neg hadj.symm
      _ = ⟪-((twoBlockB2 G).adjoint (μ₁ - μ₂)), Θ⟫_ℝ := (inner_neg_left _ _).symm
  have hB2_1_fst : ((twoBlockB2 G) Θ₁).ofLp.1 = tempDiffOp t s m Θ₁ := rfl
  have hB2_1_snd1 : ((twoBlockB2 G) Θ₁).ofLp.2.ofLp.1 = spatialDiffOp G t m Θ₁ := rfl
  have hB2_1_snd2 : ((twoBlockB2 G) Θ₁).ofLp.2.ofLp.2 = Θ₁ := rfl
  have hB2_1 : twoBlockB2 G Θ₁ = u₁ + σ⁻¹ • μ₁ := by
    apply WithLp.ofLp_injective; apply Prod.ext
    · rw [hB2_1_fst]; ext r i j
      have h : μ₁.ofLp.1 r i j = (0 + σ • (tempDiffOp t s m Θ₁ - u₁.ofLp.1)) r i j := rfl
      simp only [PiLp.smul_apply, PiLp.sub_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul, zero_add] at h
      simp only [WithLp.ofLp_add, Prod.fst_add, WithLp.ofLp_smul, Prod.smul_fst,
        PiLp.add_apply, PiLp.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [h]; field_simp [hσ.ne']; ring_nf
    · apply WithLp.ofLp_injective; apply Prod.ext
      · rw [hB2_1_snd1]; ext r i idx
        have h : μ₁.ofLp.2.ofLp.1 r i idx =
            (0 + σ • (spatialDiffOp G t m Θ₁ - u₁.ofLp.2.ofLp.1)) r i idx := rfl
        simp only [PiLp.smul_apply, PiLp.sub_apply, Matrix.smul_apply, Matrix.sub_apply,
          smul_eq_mul, zero_add] at h
        simp only [WithLp.ofLp_add, Prod.snd_add, Prod.fst_add, WithLp.ofLp_smul,
          Prod.smul_snd, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        rw [h]; field_simp [hσ.ne']; ring_nf
      · rw [hB2_1_snd2]; ext r i j
        have h : μ₁.ofLp.2.ofLp.2 r i j = (0 + σ • (Θ₁ - u₁.ofLp.2.ofLp.2)) r i j := rfl
        simp only [PiLp.smul_apply, PiLp.sub_apply, Matrix.smul_apply, Matrix.sub_apply,
          smul_eq_mul, zero_add] at h
        simp only [WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_smul, Prod.smul_snd,
          PiLp.add_apply, PiLp.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rw [h]; field_simp [hσ.ne']; ring_nf
  have hB2_2_fst : ((twoBlockB2 G) Θ₂).ofLp.1 = tempDiffOp t s m Θ₂ := rfl
  have hB2_2_snd1 : ((twoBlockB2 G) Θ₂).ofLp.2.ofLp.1 = spatialDiffOp G t m Θ₂ := rfl
  have hB2_2_snd2 : ((twoBlockB2 G) Θ₂).ofLp.2.ofLp.2 = Θ₂ := rfl
  have hB2_2 : twoBlockB2 G Θ₂ = u₂ + σ⁻¹ • μ₂ := by
    apply WithLp.ofLp_injective; apply Prod.ext
    · rw [hB2_2_fst]; ext r i j
      have h : μ₂.ofLp.1 r i j = (0 + σ • (tempDiffOp t s m Θ₂ - u₂.ofLp.1)) r i j := rfl
      simp only [PiLp.smul_apply, PiLp.sub_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul, zero_add] at h
      simp only [WithLp.ofLp_add, Prod.fst_add, WithLp.ofLp_smul, Prod.smul_fst,
        PiLp.add_apply, PiLp.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [h]; field_simp [hσ.ne']; ring_nf
    · apply WithLp.ofLp_injective; apply Prod.ext
      · rw [hB2_2_snd1]; ext r i idx
        have h : μ₂.ofLp.2.ofLp.1 r i idx =
            (0 + σ • (spatialDiffOp G t m Θ₂ - u₂.ofLp.2.ofLp.1)) r i idx := rfl
        simp only [PiLp.smul_apply, PiLp.sub_apply, Matrix.smul_apply, Matrix.sub_apply,
          smul_eq_mul, zero_add] at h
        simp only [WithLp.ofLp_add, Prod.snd_add, Prod.fst_add, WithLp.ofLp_smul,
          Prod.smul_snd, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        rw [h]; field_simp [hσ.ne']; ring_nf
      · rw [hB2_2_snd2]; ext r i j
        have h : μ₂.ofLp.2.ofLp.2 r i j = (0 + σ • (Θ₂ - u₂.ofLp.2.ofLp.2)) r i j := rfl
        simp only [PiLp.smul_apply, PiLp.sub_apply, Matrix.smul_apply, Matrix.sub_apply,
          smul_eq_mul, zero_add] at h
        simp only [WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_smul, Prod.smul_snd,
          PiLp.add_apply, PiLp.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rw [h]; field_simp [hσ.ne']; ring_nf
  have hsub_y : 0 ≤ ⟪(u₁ - (y₁ - σ⁻¹ • μ₁)) - (u₂ - (y₂ - σ⁻¹ • μ₂)) +
      σ⁻¹ • (μ₁ - μ₂), y₁ - y₂⟫_ℝ := by
    have hconvW : ConvexOn ℝ Set.univ (fun W' : MultiTensor (t - 1) s m ↦
        (1 / σ) * tempReg p lamt W') := by
      simpa only [smul_eq_mul] using
        (convexOn_tempReg p hlamt).smul (div_nonneg zero_le_one hσ.le)
    have hconvZ : ConvexOn ℝ Set.univ
        (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
          (1 / σ) * spatialReg q G w lamg Z') := by
      simpa only [smul_eq_mul] using
        (convexOn_spatialReg q G w hlamg hw).smul (div_nonneg zero_le_one hσ.le)
    have hconvU : ConvexOn ℝ Set.univ (fun U' : MultiTensor t s m ↦
        (1 / σ) * sparseGroupReg lam1 lam2 U') := by
      simpa only [smul_eq_mul] using
        (convexOn_sparseGroupReg hlam1 hlam2).smul (div_nonneg zero_le_one hσ.le)
    have hW := firmlyNonexpansive_sub_inner_nonneg
      (isFirmlyNonexpansive_proximalOp_coe (E := MultiTensor (t - 1) s m)
        (h := fun W' ↦ (1 / σ) * tempReg p lamt W') hconvW
        (continuous_const.mul (continuous_tempReg p lamt)))
      (tempDiffOp t s m Θ₁ + σ⁻¹ • μ₁.ofLp.1) (tempDiffOp t s m Θ₂ + σ⁻¹ • μ₂.ofLp.1)
    have hZ := firmlyNonexpansive_sub_inner_nonneg
      (isFirmlyNonexpansive_proximalOp_coe
        (E := MultiTensor t (Fintype.card (SpatialEdge G)) m)
        (h := fun Z' ↦ (1 / σ) * spatialReg q G w lamg Z') hconvZ
        (continuous_const.mul (continuous_spatialReg q G w lamg)))
      (spatialDiffOp G t m Θ₁ + σ⁻¹ • μ₁.ofLp.2.ofLp.1)
      (spatialDiffOp G t m Θ₂ + σ⁻¹ • μ₂.ofLp.2.ofLp.1)
    have hU := firmlyNonexpansive_sub_inner_nonneg
      (isFirmlyNonexpansive_proximalOp_coe (E := MultiTensor t s m)
        (h := fun U' ↦ (1 / σ) * sparseGroupReg lam1 lam2 U') hconvU
        (continuous_const.mul (continuous_sparseGroupReg lam1 lam2)))
      (Θ₁ + σ⁻¹ • μ₁.ofLp.2.ofLp.2) (Θ₂ + σ⁻¹ • μ₂.ofLp.2.ofLp.2)
    have hP1 : tempDiffOp t s m Θ₁ = u₁.ofLp.1 + σ⁻¹ • μ₁.ofLp.1 :=
      congrArg (fun V : SlackSpace t m G ↦ V.ofLp.1) hB2_1
    have hP2 : tempDiffOp t s m Θ₂ = u₂.ofLp.1 + σ⁻¹ • μ₂.ofLp.1 :=
      congrArg (fun V : SlackSpace t m G ↦ V.ofLp.1) hB2_2
    have hQ1 : spatialDiffOp G t m Θ₁ = u₁.ofLp.2.ofLp.1 + σ⁻¹ • μ₁.ofLp.2.ofLp.1 :=
      congrArg (fun V : SlackSpace t m G ↦ V.ofLp.2.ofLp.1) hB2_1
    have hQ2 : spatialDiffOp G t m Θ₂ = u₂.ofLp.2.ofLp.1 + σ⁻¹ • μ₂.ofLp.2.ofLp.1 :=
      congrArg (fun V : SlackSpace t m G ↦ V.ofLp.2.ofLp.1) hB2_2
    have hI1 : Θ₁ = u₁.ofLp.2.ofLp.2 + σ⁻¹ • μ₁.ofLp.2.ofLp.2 :=
      congrArg (fun V : SlackSpace t m G ↦ V.ofLp.2.ofLp.2) hB2_1
    have hI2 : Θ₂ = u₂.ofLp.2.ofLp.2 + σ⁻¹ • μ₂.ofLp.2.ofLp.2 :=
      congrArg (fun V : SlackSpace t m G ↦ V.ofLp.2.ofLp.2) hB2_2
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
      WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd]
    have hW' : 0 ≤ ⟪(u₁.ofLp.1 - (y₁.ofLp.1 - σ⁻¹ • μ₁.ofLp.1)) -
        (u₂.ofLp.1 - (y₂.ofLp.1 - σ⁻¹ • μ₂.ofLp.1)) + σ⁻¹ • (μ₁.ofLp.1 - μ₂.ofLp.1),
        y₁.ofLp.1 - y₂.ofLp.1⟫_ℝ := by
      have harg : (u₁.ofLp.1 - (y₁.ofLp.1 - σ⁻¹ • μ₁.ofLp.1)) -
          (u₂.ofLp.1 - (y₂.ofLp.1 - σ⁻¹ • μ₂.ofLp.1)) + σ⁻¹ • (μ₁.ofLp.1 - μ₂.ofLp.1) =
          ((tempDiffOp t s m Θ₁ + σ⁻¹ • μ₁.ofLp.1) -
            (tempDiffOp t s m Θ₂ + σ⁻¹ • μ₂.ofLp.1)) - (y₁.ofLp.1 - y₂.ofLp.1) := by
        rw [hP1, hP2, smul_sub]; abel
      rw [harg]; exact hW
    have hZ' : 0 ≤ ⟪(u₁.ofLp.2.ofLp.1 - (y₁.ofLp.2.ofLp.1 - σ⁻¹ • μ₁.ofLp.2.ofLp.1)) -
        (u₂.ofLp.2.ofLp.1 - (y₂.ofLp.2.ofLp.1 - σ⁻¹ • μ₂.ofLp.2.ofLp.1)) +
        σ⁻¹ • (μ₁.ofLp.2.ofLp.1 - μ₂.ofLp.2.ofLp.1), y₁.ofLp.2.ofLp.1 - y₂.ofLp.2.ofLp.1⟫_ℝ := by
      have harg : (u₁.ofLp.2.ofLp.1 - (y₁.ofLp.2.ofLp.1 - σ⁻¹ • μ₁.ofLp.2.ofLp.1)) -
          (u₂.ofLp.2.ofLp.1 - (y₂.ofLp.2.ofLp.1 - σ⁻¹ • μ₂.ofLp.2.ofLp.1)) +
          σ⁻¹ • (μ₁.ofLp.2.ofLp.1 - μ₂.ofLp.2.ofLp.1) =
          ((spatialDiffOp G t m Θ₁ + σ⁻¹ • μ₁.ofLp.2.ofLp.1) -
            (spatialDiffOp G t m Θ₂ + σ⁻¹ • μ₂.ofLp.2.ofLp.1)) -
            (y₁.ofLp.2.ofLp.1 - y₂.ofLp.2.ofLp.1) := by
        rw [hQ1, hQ2, smul_sub]; abel
      rw [harg]; exact hZ
    have hU' : 0 ≤ ⟪(u₁.ofLp.2.ofLp.2 - (y₁.ofLp.2.ofLp.2 - σ⁻¹ • μ₁.ofLp.2.ofLp.2)) -
        (u₂.ofLp.2.ofLp.2 - (y₂.ofLp.2.ofLp.2 - σ⁻¹ • μ₂.ofLp.2.ofLp.2)) +
        σ⁻¹ • (μ₁.ofLp.2.ofLp.2 - μ₂.ofLp.2.ofLp.2), y₁.ofLp.2.ofLp.2 - y₂.ofLp.2.ofLp.2⟫_ℝ := by
      have harg : (u₁.ofLp.2.ofLp.2 - (y₁.ofLp.2.ofLp.2 - σ⁻¹ • μ₁.ofLp.2.ofLp.2)) -
          (u₂.ofLp.2.ofLp.2 - (y₂.ofLp.2.ofLp.2 - σ⁻¹ • μ₂.ofLp.2.ofLp.2)) +
          σ⁻¹ • (μ₁.ofLp.2.ofLp.2 - μ₂.ofLp.2.ofLp.2) =
          ((Θ₁ + σ⁻¹ • μ₁.ofLp.2.ofLp.2) - (Θ₂ + σ⁻¹ • μ₂.ofLp.2.ofLp.2)) -
            (y₁.ofLp.2.ofLp.2 - y₂.ofLp.2.ofLp.2) := by
        rw [hI1, hI2, smul_sub]; abel
      rw [harg]; exact hU
    linarith
  have hadj_B2 : ⟪(twoBlockB2 G).adjoint (μ₁ - μ₂), Θ₁ - Θ₂⟫_ℝ =
      ⟪μ₁ - μ₂, (twoBlockB2 G) (Θ₁ - Θ₂)⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left (twoBlockB2 G) (Θ₁ - Θ₂) (μ₁ - μ₂)
  rw [hgrad_sub, inner_neg_left, hadj_B2, map_sub, hB2_1, hB2_2] at hmono_l
  have hmono_l' : 0 ≤ -⟪σ⁻¹ • (μ₁ - μ₂), (u₁ + σ⁻¹ • μ₁) - (u₂ + σ⁻¹ • μ₂)⟫_ℝ := by
    have hsm := mul_nonneg (inv_nonneg.mpr hσ.le) hmono_l
    rw [mul_neg, ← real_inner_smul_left] at hsm; exact hsm
  have hy_decomp : y₁ - y₂ = ((y₁ - σ⁻¹ • μ₁) - (y₂ - σ⁻¹ • μ₂)) + σ⁻¹ • (μ₁ - μ₂) := by
    rw [smul_sub]; abel
  have hu_decomp : (u₁ + σ⁻¹ • μ₁) - (u₂ + σ⁻¹ • μ₂) =
      ((u₁ - (y₁ - σ⁻¹ • μ₁)) - (u₂ - (y₂ - σ⁻¹ • μ₂))) +
      ((y₁ - σ⁻¹ • μ₁) - (y₂ - σ⁻¹ • μ₂)) + σ⁻¹ • (μ₁ - μ₂) := by
    rw [smul_sub]; abel
  rw [hy_decomp, inner_add_left, inner_add_right, inner_add_right] at hsub_y
  rw [hu_decomp, inner_add_right, inner_add_right] at hmono_l'
  have hcomm : ⟪σ⁻¹ • (μ₁ - μ₂),
      (u₁ - (y₁ - σ⁻¹ • μ₁)) - (u₂ - (y₂ - σ⁻¹ • μ₂))⟫_ℝ =
      ⟪(u₁ - (y₁ - σ⁻¹ • μ₁)) - (u₂ - (y₂ - σ⁻¹ • μ₂)),
      σ⁻¹ • (μ₁ - μ₂)⟫_ℝ := real_inner_comm _ _
  rw [hu₁_eq, hu₂_eq,
    show u₁ - u₂ = ((u₁ - (y₁ - σ⁻¹ • μ₁)) - (u₂ - (y₂ - σ⁻¹ • μ₂))) +
      ((y₁ - σ⁻¹ • μ₁) - (y₂ - σ⁻¹ • μ₂)) by abel,
    norm_add_sq_real]
  linarith

/-- The reflected Peaceman–Rachford operator `N_PR = 2 T_DR - I` is `1`-Lipschitz. -/
theorem lipschitzWith_one_reflected_drOp {t s m n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg σ : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) (hσ : 0 < σ) :
    LipschitzWith 1
      (MonotoneOperator.reflectedOp (drOp p q G w X y lam1 lam2 lamt lamg σ hσ)) :=
  MonotoneOperator.isMetricNonexpansive_id_iff.mp
    ((MonotoneOperator.isMetricFirmlyNonexpansive_iff_isMetricNonexpansive_reflectedOp
        ContinuousLinearMap.isPositive_id).mp
      (MonotoneOperator.isMetricFirmlyNonexpansive_id_iff.mpr
        (isFirmlyNonexpansive_drOp p q G w X y hlam1 hlam2 hlamt hlamg hw hσ)))

/-! ### 3. Initial Constants and KKT-to-Fixed-Point Lifting -/

/-- Initial distance constant `c = ‖σ(W₀ - W*, Z₀ - Z*, U₀ - U*) - (S₀ - S*, T₀ - T*, R₀ - R*)‖_F`
in Theorem 3 (line 740 of `GGFL_arxiv.tex`). -/
noncomputable def hprInitDistConst {t s m : ℕ} {G : SimpleGraph (Fin s)} [DecidableRel G.Adj]
    (σ : ℝ) (H₀ Hstar : HPRState t m G) : ℝ :=
  ‖σ • (H₀.ofLp.2.ofLp.1 - Hstar.ofLp.2.ofLp.1) -
    (H₀.ofLp.2.ofLp.2 - Hstar.ofLp.2.ofLp.2)‖

/-- Optimal dual multiplier norm `d = ‖(S*, T*, R*)‖_F` in Theorem 3 (line 750). -/
noncomputable def optMultiplierNorm {t s m : ℕ} {G : SimpleGraph (Fin s)} [DecidableRel G.Adj]
    (Hstar : HPRState t m G) : ℝ :=
  ‖Hstar.ofLp.2.ofLp.2‖

/-- `hprInitDistConst σ H₀ Hstar = σ * ‖drVar σ H₀ - drVar σ Hstar‖` for `0 < σ`. -/
theorem hprInitDistConst_eq_mul_norm_drVar {t s m : ℕ} {G : SimpleGraph (Fin s)}
    [DecidableRel G.Adj] {σ : ℝ} (hσ : 0 < σ) (H₀ Hstar : HPRState t m G) :
    hprInitDistConst σ H₀ Hstar = σ * ‖drVar σ H₀ - drVar σ Hstar‖ := by
  have heq : σ • (H₀.ofLp.2.ofLp.1 - Hstar.ofLp.2.ofLp.1) -
      (H₀.ofLp.2.ofLp.2 - Hstar.ofLp.2.ofLp.2) = σ • (drVar σ H₀ - drVar σ Hstar) := by
    simp only [drVar, smul_sub, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]; abel
  rw [hprInitDistConst, heq, norm_smul, Real.norm_of_nonneg hσ.le]

/-- Every KKT pair `H*` maps under `drVar σ` to a fixed point of `drOp`. -/
theorem drVar_mem_fixedPoints_drOp_of_kkt {t s m n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg σ : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) (hσ : 0 < σ) {Hstar : HPRState t m G}
    (hKKT : IsMultiGGFLKKT p q G w X y lam1 lam2 lamt lamg Hstar) :
    drVar σ Hstar ∈
      Function.fixedPoints (drOp p q G w X y lam1 lam2 lamt lamg σ hσ) := by
  obtain ⟨hgrad, hW_sub, hZ_sub, hU_sub, hPW, hQZ, hΘU⟩ := hKKT
  have hPW' : tempDiffOp t s m Hstar.ofLp.1 = Hstar.ofLp.2.ofLp.1.ofLp.1 := sub_eq_zero.mp hPW
  have hQZ' : spatialDiffOp G t m Hstar.ofLp.1 = Hstar.ofLp.2.ofLp.1.ofLp.2.ofLp.1 :=
    sub_eq_zero.mp hQZ
  have hΘU' : Hstar.ofLp.1 = Hstar.ofLp.2.ofLp.1.ofLp.2.ofLp.2 := sub_eq_zero.mp hΘU
  have hΘ_eq : (WithLp.toLp 2 fun r ↦ (step1LinEquiv G X hσ).symm
      (step1RhsSlice G X y σ Hstar r)) = Hstar.ofLp.1 := by
    ext r i j
    change (step1LinEquiv G X hσ).symm (step1RhsSlice G X y σ Hstar r) i j =
      Hstar.ofLp.1.ofLp r i j
    have h1 := (step1LinEquiv G X hσ).injective (a₁ := (step1LinEquiv G X hσ).symm
      (step1RhsSlice G X y σ Hstar r)) (a₂ := Hstar.ofLp.1 r)
    suffices hlin : step1LinOp G X σ ((step1LinEquiv G X hσ).symm
        (step1RhsSlice G X y σ Hstar r)) = step1LinOp G X σ (Hstar.ofLp.1 r) by
      rw [h1 hlin]
    rw [step1LinOp_step1LinEquiv_symm]
    ext i' j'
    have hg := congr_arg (fun V : MultiTensor t s m ↦ V r i' j') hgrad
    simp only [PiLp.add_apply, PiLp.zero_apply, gradQuadLoss_apply, map_sub,
      tempDiffOp_adjoint_apply, spatialDiffOp_adjoint_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.zero_apply] at hg
    have hP_entry := congr_arg (fun V : MultiTensor (t - 1) s m ↦ V r) hPW'
    have hQ_entry := congr_arg (fun V : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦ V r) hQZ'
    have hU_entry := congr_arg (fun V : MultiTensor t s m ↦ V r) hΘU'
    simp only [tempDiffOp_apply] at hP_entry
    simp only [spatialDiffOp_apply] at hQ_entry
    rw [step1RhsSlice_def, step1LinOp_apply, tempLaplacian_def, spatialLaplacian_def,
      ← hP_entry, ← hQ_entry, ← hU_entry, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_assoc,
      smul_eq_mul]
    linarith
  have hbar_self : hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ Hstar = Hstar := by
    simp only [hprBarState_def]
    rw [hΘ_eq, hPW, hQZ, hΘU]
    simp only [smul_zero, add_zero]
    have hconvW : ConvexOn ℝ Set.univ (fun W' : MultiTensor (t - 1) s m ↦
        (1 / σ) * tempReg p lamt W') := by
      simpa only [smul_eq_mul] using
        (convexOn_tempReg p hlamt).smul (div_nonneg zero_le_one hσ.le)
    have hconvZ : ConvexOn ℝ Set.univ
        (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
          (1 / σ) * spatialReg q G w lamg Z') := by
      simpa only [smul_eq_mul] using
        (convexOn_spatialReg q G w hlamg hw).smul (div_nonneg zero_le_one hσ.le)
    have hconvU : ConvexOn ℝ Set.univ (fun U' : MultiTensor t s m ↦
        (1 / σ) * sparseGroupReg lam1 lam2 U') := by
      simpa only [smul_eq_mul] using
        (convexOn_sparseGroupReg hlam1 hlam2).smul (div_nonneg zero_le_one hσ.le)
    have hW_prox : VariationalAnalysis.proximalOp
        (fun W' : MultiTensor (t - 1) s m ↦ (((1 / σ) * tempReg p lamt W' : ℝ) : EReal)) 1
        (tempDiffOp t s m Hstar.ofLp.1 + σ⁻¹ • Hstar.ofLp.2.ofLp.2.ofLp.1) =
        Hstar.ofLp.2.ofLp.1.ofLp.1 := by
      rw [hPW', proximalOp_coe_eq_iff hconvW (continuous_const.mul (continuous_tempReg p lamt))]
      intro W'; simp only [add_sub_cancel_left, real_inner_smul_left]
      have := hW_sub W'; have hinv : 0 ≤ σ⁻¹ := inv_nonneg.mpr hσ.le
      have h1 : 1 / σ = σ⁻¹ := one_div σ
      rw [h1]; nlinarith
    have hZ_prox : VariationalAnalysis.proximalOp
        (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
          (((1 / σ) * spatialReg q G w lamg Z' : ℝ) : EReal)) 1
        (spatialDiffOp G t m Hstar.ofLp.1 + σ⁻¹ • Hstar.ofLp.2.ofLp.2.ofLp.2.ofLp.1) =
        Hstar.ofLp.2.ofLp.1.ofLp.2.ofLp.1 := by
      rw [hQZ', proximalOp_coe_eq_iff hconvZ
        (continuous_const.mul (continuous_spatialReg q G w lamg))]
      intro Z'; simp only [add_sub_cancel_left, real_inner_smul_left]
      have := hZ_sub Z'; have hinv : 0 ≤ σ⁻¹ := inv_nonneg.mpr hσ.le
      have h1 : 1 / σ = σ⁻¹ := one_div σ
      rw [h1]; nlinarith
    have hU_prox : VariationalAnalysis.proximalOp
        (fun U' : MultiTensor t s m ↦ (((1 / σ) * sparseGroupReg lam1 lam2 U' : ℝ) : EReal)) 1
        (Hstar.ofLp.1 + σ⁻¹ • Hstar.ofLp.2.ofLp.2.ofLp.2.ofLp.2) =
        Hstar.ofLp.2.ofLp.1.ofLp.2.ofLp.2 := by
      rw [hΘU', proximalOp_coe_eq_iff hconvU
        (continuous_const.mul (continuous_sparseGroupReg lam1 lam2))]
      intro U'; simp only [add_sub_cancel_left, real_inner_smul_left]
      have := hU_sub U'; have hinv : 0 ≤ σ⁻¹ := inv_nonneg.mpr hσ.le
      have h1 : 1 / σ = σ⁻¹ := one_div σ
      rw [h1]; nlinarith
    rw [hW_prox, hZ_prox, hU_prox]; rfl
  change drOp p q G w X y lam1 lam2 lamt lamg σ hσ (drVar σ Hstar) = drVar σ Hstar
  rw [← drVar_hprBarState_eq, hbar_self]

end Papers.arxiv_2602_14480
