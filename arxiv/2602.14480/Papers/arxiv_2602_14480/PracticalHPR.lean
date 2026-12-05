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

public import Papers.arxiv_2602_14480.HPRConvergence

/-!
# Practical Restart HPR (`Algorithm 2`) and Normalized KKT Residual (`\eta_{\mathrm{KKT}}`)

This module formalizes the practical restart and adaptive penalty acceleration scheme
(`Algorithm 2`), parameter admissibility,
unconditional restart termination and step specifications, the normalized KKT residual
`\eta_{\mathrm{KKT}}`, and a concrete `2 × 2` active convergence witness from Sections 4.3 and 5.1
(lines 837–922 of `GGFL_arxiv.tex`) of `arXiv:2602.14480v1`.

## Main declarations

* **Practical HPR (`Algorithm 2`)**: `hprHatState`,
  `hprProgressMonitor`, `IsRestartParams`, `isRestartParams_default`, `ShouldHPRRestart`,
  `primalMotion`, `dualMotion`, `exists_shouldHPRRestart_hprProgressMonitor`, `practicalHPRStopIdx`,
  `practicalHPRInner`, `practicalHPRInner_snd_pos`, `practicalHPRInner_snd_le`,
  `practicalHPRInner_fst_eq`, `practicalHPRInner_spec`, `practicalHPRInner_fifty_dvd`,
  `practicalHPRInner_min`, `practicalHPRStep`, `practicalHPRStep_sigma_pos`,
  `practicalHPRStep_sigma_update`, `practicalHPRStep_total_add`, `practicalHPRSeq`,
  `practicalHPRSeq_total_strictMono`.
* **Normalized KKT residual & non-vacuity witness**: `normalizedPrimalResidual`,
  `normalizedDualResidual`, `normalizedKKTResidual`,
  `normalizedKKTResidual_eq_zero_iff_isMultiGGFLKKT`, `exists_hpr_convergence_witness_fin2`.

## Source correspondence

Corresponds to `GGFL_arxiv.tex`:
* Practical acceleration `\label{sec: acceleration}` and Algorithm 2 `\label{alg: hpr-restart}`
  (lines 837–898): `hprHatState`, `hprProgressMonitor`, `IsRestartParams`,
  `isRestartParams_default`, `ShouldHPRRestart`, `primalMotion`, `dualMotion`,
  `exists_shouldHPRRestart_hprProgressMonitor`, `practicalHPRStopIdx`, `practicalHPRInner`,
  `practicalHPRInner_spec`, `practicalHPRStep`, `practicalHPRStep_sigma_update`,
  `practicalHPRSeq`.
* Normalized KKT residual `\eta_{\mathrm{KKT}}` (lines 908–922): `normalizedPrimalResidual`,
  `normalizedDualResidual`, `normalizedKKTResidual`,
  `normalizedKKTResidual_eq_zero_iff_isMultiGGFLKKT`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_14480

open scoped Matrix Matrix.Norms.Frobenius Papers.arxiv_2602_14480 ENNReal NNReal InnerProductSpace
  Topology
open Filter

/-! ### 1. Practical Acceleration (`Algorithm 2`) -/

/-- Step-4 extrapolated state `\widehat{H}_{k+1} = 2 \overline{H}_{k+1} - H_k`
(line 617 of `GGFL_arxiv.tex`). -/
noncomputable def hprHatState {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (H : HPRState t m G) : HPRState t m G :=
  (2 : ℝ) • hprBarState p q G w X y lam1 lam2 lamt lamg σ hσ H - H

/-- Progress monitor residual `c_k := ‖σ(Ŵ_{k+1} - W_k, Ẑ_{k+1} - Z_k, Û_{k+1} - U_k) -
(Ŝ_{k+1} - S_k, T̂_{k+1} - T_k, R̂_{k+1} - R_k)‖_F` (lines 844–854 of `GGFL_arxiv.tex`). -/
noncomputable def hprProgressMonitor {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg σ : ℝ) (hσ : 0 < σ) (H₀ : HPRState t m G) (k : ℕ) : ℝ :=
  let Hk := hprSeq p q G w X y lam1 lam2 lamt lamg σ hσ H₀ k
  let Hhat := hprHatState p q G w X y lam1 lam2 lamt lamg σ hσ Hk
  ‖σ • (Hhat.ofLp.2.ofLp.1 - Hk.ofLp.2.ofLp.1) -
    (Hhat.ofLp.2.ofLp.2 - Hk.ofLp.2.ofLp.2)‖

/-- Parameter admissibility conditions for `\label{eq:restart}` (lines 859–861 of
`GGFL_arxiv.tex`): `α₁ ∈ (0, 1)`, `α₂ ∈ (0, α₁)`, and `α₃ > 0`. -/
def IsRestartParams (α₁ α₂ α₃ : ℝ) : Prop :=
  0 < α₁ ∧ α₁ < 1 ∧ 0 < α₂ ∧ α₂ < α₁ ∧ 0 < α₃

/-- Default restart parameters `(α₁, α₂, α₃) = (0.6, 0.2, 0.25)` (line 864) satisfy
`IsRestartParams`. -/
theorem isRestartParams_default : IsRestartParams (3 / 5) (1 / 5) (1 / 4) := by
  norm_num [IsRestartParams]

/-- Restart criterion `\label{eq:restart}` (lines 857–863 of `GGFL_arxiv.tex`) evaluated at
checkpoint inner iteration `k` (`50 ∣ k + 1`) with total accumulated history `t_total`. -/
def ShouldHPRRestart (c_prev c_curr c_init α₁ α₂ α₃ : ℝ) (k t_total : ℕ) : Prop :=
  50 ∣ (k + 1) ∧
    ((0 < k ∧ c_prev < c_curr ∧ c_curr ≤ α₁ * c_init) ∨
     (c_curr ≤ α₂ * c_init) ∨
     ((k + 1 : ℝ) ≥ α₃ * (t_total : ℝ)))

/-- Relative primal motion `Δ_p = ‖(W̄_{κ+1} - W̄_κ, Z̄_{κ+1} - Z̄_κ, Ū_{κ+1} - Ū_κ)‖_F`
in `\label{eq:delta-def}` (lines 869–874 of `GGFL_arxiv.tex`). -/
noncomputable def primalMotion {t s m : ℕ} {G : SimpleGraph (Fin s)} [DecidableRel G.Adj]
    (H_prev H_next : HPRState t m G) : ℝ :=
  ‖H_next.ofLp.2.ofLp.1 - H_prev.ofLp.2.ofLp.1‖

/-- Relative dual motion `Δ_d = ‖(S̄_{κ+1} - S̄_κ, T̄_{κ+1} - T̄_κ, R̄_{κ+1} - R̄_κ)‖_F`
in `\label{eq:delta-def}` (lines 875–880 of `GGFL_arxiv.tex`). -/
noncomputable def dualMotion {t s m : ℕ} {G : SimpleGraph (Fin s)} [DecidableRel G.Adj]
    (H_prev H_next : HPRState t m G) : ℝ :=
  ‖H_next.ofLp.2.ofLp.2 - H_prev.ofLp.2.ofLp.2‖

/-- Unconditional termination of the Algorithm 2 inner checkpoint loop under `0 < α₃`: there
exists a checkpoint index `k` (`50 ∣ k + 1`) satisfying `\label{eq:restart}` within
`k + 1 ≤ α₃ * t_total + 50`. -/
theorem exists_shouldHPRRestart_hprProgressMonitor {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg α₁ α₂ α₃ σ : ℝ) (hα₃ : 0 < α₃) (hσ : 0 < σ)
    (H_init : HPRState t m G) (t_total : ℕ) :
    ∃ k : ℕ,
      let c₀ := hprProgressMonitor p q G w X y lam1 lam2 lamt lamg σ hσ H_init 0
      let ck := hprProgressMonitor p q G w X y lam1 lam2 lamt lamg σ hσ H_init k
      let c_prev := match k with
        | 0 => c₀
        | k' + 1 => hprProgressMonitor p q G w X y lam1 lam2 lamt lamg σ hσ H_init k'
      ShouldHPRRestart c_prev ck c₀ α₁ α₂ α₃ k t_total ∧
        (k + 1 : ℝ) ≤ α₃ * (t_total : ℝ) + 50 := by
  let N : ℕ := Nat.floor (α₃ * (t_total : ℝ) / 50)
  have hnonneg : 0 ≤ α₃ * (t_total : ℝ) / 50 :=
    div_nonneg (mul_nonneg hα₃.le (Nat.cast_nonneg _)) (by norm_num)
  have hN_le : (N : ℝ) ≤ α₃ * (t_total : ℝ) / 50 := Nat.floor_le hnonneg
  have hN_gt : α₃ * (t_total : ℝ) / 50 < (N : ℝ) + 1 := by
    simpa only [Nat.cast_succ] using Nat.lt_succ_floor (α₃ * (t_total : ℝ) / 50)
  have h1 : 50 * (N + 1) - 1 + 1 = 50 * (N + 1) := by omega
  have h2 : (((50 * (N + 1) - 1 : ℕ) : ℝ) + 1) = 50 * ((N : ℝ) + 1) := by
    calc (((50 * (N + 1) - 1 : ℕ) : ℝ) + 1)
        = ((50 * (N + 1) - 1 + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ = ((50 * (N + 1) : ℕ) : ℝ) := by rw [h1]
      _ = 50 * ((N : ℝ) + 1) := by push_cast; ring
  refine ⟨50 * (N + 1) - 1, ⟨⟨N + 1, by omega⟩, Or.inr (Or.inr ?_)⟩, ?_⟩ <;>
    rw [h2] <;> linarith

/-- Earliest checkpoint inner index `k` at which `\label{eq:restart}` holds under `0 < α₃`. -/
noncomputable def practicalHPRStopIdx {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg α₁ α₂ α₃ σ : ℝ) (hα₃ : 0 < α₃) (hσ : 0 < σ)
    (H_init : HPRState t m G) (t_total : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _)
    (let ⟨k, hk⟩ := exists_shouldHPRRestart_hprProgressMonitor p q G w X y lam1 lam2 lamt lamg
      α₁ α₂ α₃ σ hα₃ hσ H_init t_total
    ⟨k, hk.1⟩)

/-- Inner HPR call `(\overline{H}_{κ+1}, Δt) ← \mathbf{HPR}(\overline{H}_κ, σ_κ)` in Step 1 of
Algorithm 2 (`\label{alg: hpr-restart}`, line 892), running until `\label{eq:restart}` holds at
`k = practicalHPRStopIdx ...` and returning `(\overline{H}_{k+1}, k + 1)`. -/
noncomputable def practicalHPRInner {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg α₁ α₂ α₃ σ : ℝ) (hα₃ : 0 < α₃) (hσ : 0 < σ)
    (H_init : HPRState t m G) (t_total : ℕ) : HPRState t m G × ℕ :=
  let k := practicalHPRStopIdx p q G w X y lam1 lam2 lamt lamg α₁ α₂ α₃ σ hα₃ hσ H_init t_total
  (hprBarSeq p q G w X y lam1 lam2 lamt lamg σ hσ H_init k, k + 1)

/-- The inner iteration count `Δt = (practicalHPRInner ...).2` is strictly positive. -/
theorem practicalHPRInner_snd_pos {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg α₁ α₂ α₃ σ : ℝ) (hα₃ : 0 < α₃) (hσ : 0 < σ)
    (H_init : HPRState t m G) (t_total : ℕ) :
    0 < (practicalHPRInner p q G w X y lam1 lam2 lamt lamg α₁ α₂ α₃ σ hα₃ hσ
      H_init t_total).2 :=
  Nat.succ_pos _

/-- Explicit restart upper bound `Δt ≤ α₃ * t_total + 50` on the inner iteration count under
`0 < α₃`. -/
theorem practicalHPRInner_snd_le {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg α₁ α₂ α₃ σ : ℝ) (hα₃ : 0 < α₃) (hσ : 0 < σ)
    (H_init : HPRState t m G) (t_total : ℕ) :
    ((practicalHPRInner p q G w X y lam1 lam2 lamt lamg α₁ α₂ α₃ σ hα₃ hσ
      H_init t_total).2 : ℝ) ≤ α₃ * (t_total : ℝ) + 50 := by
  obtain ⟨k, hk1, hk2⟩ := exists_shouldHPRRestart_hprProgressMonitor p q G w X y lam1 lam2 lamt lamg
    α₁ α₂ α₃ σ hα₃ hσ H_init t_total
  have hle : practicalHPRStopIdx p q G w X y lam1 lam2 lamt lamg α₁ α₂ α₃ σ hα₃ hσ
      H_init t_total ≤ k :=
    @Nat.find_min' _ (Classical.decPred _)
      (let ⟨k', hk'⟩ := exists_shouldHPRRestart_hprProgressMonitor p q G w X y lam1 lam2 lamt lamg
        α₁ α₂ α₃ σ hα₃ hσ H_init t_total
      ⟨k', hk'.1⟩) k hk1
  change ((practicalHPRStopIdx p q G w X y lam1 lam2 lamt lamg α₁ α₂ α₃ σ hα₃ hσ
      H_init t_total + 1 : ℕ) : ℝ) ≤ α₃ * (t_total : ℝ) + 50
  have hle' : (practicalHPRStopIdx p q G w X y lam1 lam2 lamt lamg α₁ α₂ α₃ σ hα₃ hσ
      H_init t_total : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
  push_cast; linarith

/-- The returned state of `practicalHPRInner` is `hprBarSeq` evaluated at `Δt - 1`. -/
theorem practicalHPRInner_fst_eq {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg α₁ α₂ α₃ σ : ℝ) (hα₃ : 0 < α₃) (hσ : 0 < σ)
    (H_init : HPRState t m G) (t_total : ℕ) :
    let res := practicalHPRInner p q G w X y lam1 lam2 lamt lamg α₁ α₂ α₃ σ hα₃ hσ
      H_init t_total
    res.1 = hprBarSeq p q G w X y lam1 lam2 lamt lamg σ hσ H_init (res.2 - 1) := rfl

/-- At termination, `practicalHPRInner` satisfies `\label{eq:restart}` at `k = Δt - 1`. -/
theorem practicalHPRInner_spec {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg α₁ α₂ α₃ σ : ℝ) (hα₃ : 0 < α₃) (hσ : 0 < σ)
    (H_init : HPRState t m G) (t_total : ℕ) :
    let k := (practicalHPRInner p q G w X y lam1 lam2 lamt lamg α₁ α₂ α₃ σ hα₃ hσ
      H_init t_total).2 - 1
    let c₀ := hprProgressMonitor p q G w X y lam1 lam2 lamt lamg σ hσ H_init 0
    let ck := hprProgressMonitor p q G w X y lam1 lam2 lamt lamg σ hσ H_init k
    let c_prev := match k with
      | 0 => c₀
      | k' + 1 => hprProgressMonitor p q G w X y lam1 lam2 lamt lamg σ hσ H_init k'
    ShouldHPRRestart c_prev ck c₀ α₁ α₂ α₃ k t_total :=
  @Nat.find_spec _ (Classical.decPred _)
    (let ⟨k, hk⟩ := exists_shouldHPRRestart_hprProgressMonitor p q G w X y lam1 lam2 lamt lamg
      α₁ α₂ α₃ σ hα₃ hσ H_init t_total
    ⟨k, hk.1⟩)

/-- The inner iteration count `Δt` of `practicalHPRInner` is a positive multiple of `50`. -/
theorem practicalHPRInner_fifty_dvd {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg α₁ α₂ α₃ σ : ℝ) (hα₃ : 0 < α₃) (hσ : 0 < σ)
    (H_init : HPRState t m G) (t_total : ℕ) :
    50 ∣ (practicalHPRInner p q G w X y lam1 lam2 lamt lamg α₁ α₂ α₃ σ hα₃ hσ
      H_init t_total).2 :=
  (practicalHPRInner_spec p q G w X y lam1 lam2 lamt lamg α₁ α₂ α₃ σ hα₃ hσ H_init t_total).1

/-- Minimality: no strictly smaller inner index `j < Δt - 1` triggers `\label{eq:restart}`. -/
theorem practicalHPRInner_min {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg α₁ α₂ α₃ σ : ℝ) (hα₃ : 0 < α₃) (hσ : 0 < σ)
    (H_init : HPRState t m G) (t_total : ℕ) {j : ℕ} :
    j < (practicalHPRInner p q G w X y lam1 lam2 lamt lamg α₁ α₂ α₃ σ hα₃ hσ
      H_init t_total).2 - 1 →
    let c₀ := hprProgressMonitor p q G w X y lam1 lam2 lamt lamg σ hσ H_init 0
    let cj := hprProgressMonitor p q G w X y lam1 lam2 lamt lamg σ hσ H_init j
    let c_prev := match j with
      | 0 => c₀
      | j' + 1 => hprProgressMonitor p q G w X y lam1 lam2 lamt lamg σ hσ H_init j'
    ¬ ShouldHPRRestart c_prev cj c₀ α₁ α₂ α₃ j t_total :=
  @Nat.find_min _ (Classical.decPred _)
    (let ⟨k, hk⟩ := exists_shouldHPRRestart_hprProgressMonitor p q G w X y lam1 lam2 lamt lamg
      α₁ α₂ α₃ σ hα₃ hσ H_init t_total
    ⟨k, hk.1⟩) j

/-- Single outer iteration `κ ↦ (\overline{H}_{κ+1}, σ_{κ+1}, t + Δt)` of Algorithm 2
(`\label{alg: hpr-restart}`, lines 891–895 of `GGFL_arxiv.tex`), under admissible parameters
`IsRestartParams α₁ α₂ α₃`. -/
noncomputable def practicalHPRStep {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) {α₁ α₂ α₃ : ℝ} (hα : IsRestartParams α₁ α₂ α₃)
    (state : HPRState t m G × {σ : ℝ // 0 < σ} × ℕ) :
    HPRState t m G × {σ : ℝ // 0 < σ} × ℕ :=
  let H_curr := state.1
  let σ_curr := state.2.1
  let t_curr := state.2.2
  let res := practicalHPRInner p q G w X y lam1 lam2 lamt lamg α₁ α₂ α₃
    σ_curr.1 hα.2.2.2.2 σ_curr.2 H_curr t_curr
  let H_next := res.1
  let Δt := res.2
  let Δp := primalMotion H_curr H_next
  let Δd := dualMotion H_curr H_next
  let σ_next : {σ : ℝ // 0 < σ} :=
    if h : 0 < Δp ∧ 0 < Δd then ⟨Δd / Δp, div_pos h.2 h.1⟩ else σ_curr
  (H_next, σ_next, t_curr + Δt)

/-- Positivity of the updated penalty parameter `σ_{κ+1}` in `practicalHPRStep`. -/
theorem practicalHPRStep_sigma_pos {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) {α₁ α₂ α₃ : ℝ} (hα : IsRestartParams α₁ α₂ α₃)
    (state : HPRState t m G × {σ : ℝ // 0 < σ} × ℕ) :
    0 < (practicalHPRStep p q G w X y lam1 lam2 lamt lamg hα state).2.1.1 :=
  (practicalHPRStep p q G w X y lam1 lam2 lamt lamg hα state).2.1.2

/-- Exact adaptive penalty update formula `σ_{κ+1} = Δ_d / Δ_p` in `practicalHPRStep` whenever
`0 < Δ_p` and `0 < Δ_d` (`line 883` and `894`). -/
theorem practicalHPRStep_sigma_update {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) {α₁ α₂ α₃ : ℝ} (hα : IsRestartParams α₁ α₂ α₃)
    (state : HPRState t m G × {σ : ℝ // 0 < σ} × ℕ)
    (hp : 0 < primalMotion state.1
      (practicalHPRStep p q G w X y lam1 lam2 lamt lamg hα state).1)
    (hd : 0 < dualMotion state.1
      (practicalHPRStep p q G w X y lam1 lam2 lamt lamg hα state).1) :
    (practicalHPRStep p q G w X y lam1 lam2 lamt lamg hα state).2.1.1 =
      dualMotion state.1 (practicalHPRStep p q G w X y lam1 lam2 lamt lamg hα state).1 /
        primalMotion state.1 (practicalHPRStep p q G w X y lam1 lam2 lamt lamg hα state).1 := by
  dsimp only [practicalHPRStep] at hp hd ⊢
  simp only [hp, hd, and_self, ↓reduceDIte]

/-- Total iteration accumulation `t ← t + Δt` with `0 < Δt` and `50 ∣ Δt` in `practicalHPRStep`. -/
theorem practicalHPRStep_total_add {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) {α₁ α₂ α₃ : ℝ} (hα : IsRestartParams α₁ α₂ α₃)
    (state : HPRState t m G × {σ : ℝ // 0 < σ} × ℕ) :
    let res := practicalHPRInner p q G w X y lam1 lam2 lamt lamg α₁ α₂ α₃
      state.2.1.1 hα.2.2.2.2 state.2.1.2 state.1 state.2.2
    (practicalHPRStep p q G w X y lam1 lam2 lamt lamg hα state).2.2 = state.2.2 + res.2 ∧
      0 < res.2 ∧ 50 ∣ res.2 :=
  ⟨rfl, practicalHPRInner_snd_pos p q G w X y lam1 lam2 lamt lamg α₁ α₂ α₃
      state.2.1.1 hα.2.2.2.2 state.2.1.2 state.1 state.2.2,
    practicalHPRInner_fifty_dvd p q G w X y lam1 lam2 lamt lamg α₁ α₂ α₃
      state.2.1.1 hα.2.2.2.2 state.2.1.2 state.1 state.2.2⟩

/-- Outer sequence `\{\overline{H}_κ\}_{κ \ge 0}` generated by Algorithm 2 initialized at
`(\overline{H}_0, σ_0 = 1, t = 0)` with default
parameters `α₁ = 0.6`, `α₂ = 0.2`, `α₃ = 0.25`. -/
noncomputable def practicalHPRSeq {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) (H₀ : HPRState t m G) :
    ℕ → HPRState t m G × {σ : ℝ // 0 < σ} × ℕ
  | 0 => (H₀, ⟨1, zero_lt_one⟩, 0)
  | κ + 1 => practicalHPRStep p q G w X y lam1 lam2 lamt lamg isRestartParams_default
      (practicalHPRSeq p q G w X y lam1 lam2 lamt lamg H₀ κ)

/-- The accumulated total iteration count in `practicalHPRSeq` strictly increases at every outer
iteration. -/
theorem practicalHPRSeq_total_strictMono {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) (H₀ : HPRState t m G) :
    StrictMono (fun κ ↦ (practicalHPRSeq p q G w X y lam1 lam2 lamt lamg H₀ κ).2.2) := by
  refine strictMono_nat_of_lt_succ fun κ ↦ ?_
  have hadd := practicalHPRStep_total_add p q G w X y lam1 lam2 lamt lamg
    isRestartParams_default (practicalHPRSeq p q G w X y lam1 lam2 lamt lamg H₀ κ)
  dsimp only at hadd
  change (practicalHPRSeq p q G w X y lam1 lam2 lamt lamg H₀ κ).2.2 <
    (practicalHPRStep p q G w X y lam1 lam2 lamt lamg isRestartParams_default
      (practicalHPRSeq p q G w X y lam1 lam2 lamt lamg H₀ κ)).2.2
  linarith [hadd.1, hadd.2.1]

/-! ### 2. Normalized KKT Residual (`\eta_{\mathrm{KKT}}`, Section 5.1) and Witness -/

/-- Normalized primal KKT residual `R_p` (lines 914–918 of `GGFL_arxiv.tex`). -/
noncomputable def normalizedPrimalResidual {t s m : ℕ}
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (H : HPRState t m G) : ℝ :=
  let Θ := H.ofLp.1
  let W := H.ofLp.2.ofLp.1.ofLp.1
  let Z := H.ofLp.2.ofLp.1.ofLp.2.ofLp.1
  let U := H.ofLp.2.ofLp.1.ofLp.2.ofLp.2
  max (‖tempDiffOp t s m Θ - W‖ / (1 + ‖W‖))
    (max (‖spatialDiffOp G t m Θ - Z‖ / (1 + ‖Z‖))
      (‖Θ - U‖ / (1 + ‖U‖)))

/-- Normalized dual KKT residual `R_d` (lines 919–922 of `GGFL_arxiv.tex`). -/
noncomputable def normalizedDualResidual {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) (H : HPRState t m G) : ℝ :=
  let Θ := H.ofLp.1
  let W := H.ofLp.2.ofLp.1.ofLp.1
  let Z := H.ofLp.2.ofLp.1.ofLp.2.ofLp.1
  let U := H.ofLp.2.ofLp.1.ofLp.2.ofLp.2
  let S := H.ofLp.2.ofLp.2.ofLp.1
  let T := H.ofLp.2.ofLp.2.ofLp.2.ofLp.1
  let R := H.ofLp.2.ofLp.2.ofLp.2.ofLp.2
  max (‖gradQuadLoss X y Θ + (tempDiffOp t s m).adjoint S +
        (spatialDiffOp G t m).adjoint T + R‖ / (1 + ‖R‖))
    (max (‖W - VariationalAnalysis.proximalOp
            (fun z ↦ (tempReg p lamt z : EReal)) 1 (W + S)‖ / (1 + ‖W‖))
      (max (‖Z - VariationalAnalysis.proximalOp
              (fun z ↦ (spatialReg q G w lamg z : EReal)) 1 (Z + T)‖ / (1 + ‖Z‖))
        (‖U - VariationalAnalysis.proximalOp
            (fun z ↦ (sparseGroupReg lam1 lam2 z : EReal)) 1 (U + R)‖ / (1 + ‖U‖))))

/-- Normalized KKT residual `\eta_{\mathrm{KKT}} := \max\{R_d, R_p\}`
(line 910 of `GGFL_arxiv.tex`). -/
noncomputable def normalizedKKTResidual {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) (H : HPRState t m G) : ℝ :=
  max (normalizedDualResidual p q G w X y lam1 lam2 lamt lamg H)
    (normalizedPrimalResidual G H)

/-- Vanishing of the normalized KKT residual `\eta_{\mathrm{KKT}}(H) = 0` characterizes exact
KKT optimality `IsMultiGGFLKKT ... H`. -/
theorem normalizedKKTResidual_eq_zero_iff_isMultiGGFLKKT {t s m n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) (H : HPRState t m G) :
    normalizedKKTResidual p q G w X y lam1 lam2 lamt lamg H = 0 ↔
      IsMultiGGFLKKT p q G w X y lam1 lam2 lamt lamg H := by
  have hd_nn : 0 ≤ normalizedDualResidual p q G w X y lam1 lam2 lamt lamg H :=
    le_max_of_le_left (div_nonneg (norm_nonneg _) (by positivity))
  have hp_nn : 0 ≤ normalizedPrimalResidual G H :=
    le_max_of_le_left (div_nonneg (norm_nonneg _) (by positivity))
  have hmax0 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : max a b = 0 ↔ a = 0 ∧ b = 0 :=
    ⟨fun h ↦ ⟨le_antisymm (h ▸ le_max_left a b) ha, le_antisymm (h ▸ le_max_right a b) hb⟩,
     fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  have hdiv0 (v n : ℝ) (hn : 0 ≤ n) :
      v / (1 + n) = 0 ↔ v = 0 := by
    have hden : 0 < 1 + n := by linarith
    rw [div_eq_zero_iff]; exact ⟨fun h ↦ h.resolve_right hden.ne', fun h ↦ Or.inl h⟩
  rw [normalizedKKTResidual, hmax0 _ _ hd_nn hp_nn, normalizedDualResidual,
    normalizedPrimalResidual,
    hmax0 _ _ (div_nonneg (norm_nonneg _) (by positivity))
      (le_max_of_le_left (div_nonneg (norm_nonneg _) (by positivity))),
    hmax0 _ _ (div_nonneg (norm_nonneg _) (by positivity))
      (le_max_of_le_left (div_nonneg (norm_nonneg _) (by positivity))),
    hmax0 _ _ (div_nonneg (norm_nonneg _) (by positivity))
      (div_nonneg (norm_nonneg _) (by positivity)),
    hmax0 _ _ (div_nonneg (norm_nonneg _) (by positivity))
      (le_max_of_le_left (div_nonneg (norm_nonneg _) (by positivity))),
    hmax0 _ _ (div_nonneg (norm_nonneg _) (by positivity))
      (div_nonneg (norm_nonneg _) (by positivity)),
    hdiv0 _ _ (norm_nonneg _), hdiv0 _ _ (norm_nonneg _), hdiv0 _ _ (norm_nonneg _),
    hdiv0 _ _ (norm_nonneg _), hdiv0 _ _ (norm_nonneg _), hdiv0 _ _ (norm_nonneg _),
    hdiv0 _ _ (norm_nonneg _), norm_eq_zero, norm_eq_zero, norm_eq_zero, norm_eq_zero,
    norm_eq_zero, norm_eq_zero, norm_eq_zero]
  have hW_iff : H.ofLp.2.ofLp.1.ofLp.1 -
      VariationalAnalysis.proximalOp (fun z ↦ (tempReg p lamt z : EReal)) 1
        (H.ofLp.2.ofLp.1.ofLp.1 + H.ofLp.2.ofLp.2.ofLp.1) = 0 ↔
      ∀ W', tempReg p lamt H.ofLp.2.ofLp.1.ofLp.1 +
        ⟪H.ofLp.2.ofLp.2.ofLp.1, W' - H.ofLp.2.ofLp.1.ofLp.1⟫_ℝ ≤ tempReg p lamt W' := by
    rw [sub_eq_zero, eq_comm (a := H.ofLp.2.ofLp.1.ofLp.1),
      proximalOp_coe_eq_iff (convexOn_tempReg p hlamt) (continuous_tempReg p lamt)]
    simp only [add_sub_cancel_left]
  have hZ_iff : H.ofLp.2.ofLp.1.ofLp.2.ofLp.1 -
      VariationalAnalysis.proximalOp (fun z ↦ (spatialReg q G w lamg z : EReal)) 1
        (H.ofLp.2.ofLp.1.ofLp.2.ofLp.1 + H.ofLp.2.ofLp.2.ofLp.2.ofLp.1) = 0 ↔
      ∀ Z', spatialReg q G w lamg H.ofLp.2.ofLp.1.ofLp.2.ofLp.1 +
        ⟪H.ofLp.2.ofLp.2.ofLp.2.ofLp.1, Z' - H.ofLp.2.ofLp.1.ofLp.2.ofLp.1⟫_ℝ ≤
        spatialReg q G w lamg Z' := by
    rw [sub_eq_zero, eq_comm (a := H.ofLp.2.ofLp.1.ofLp.2.ofLp.1),
      proximalOp_coe_eq_iff (convexOn_spatialReg q G w hlamg hw) (continuous_spatialReg q G w lamg)]
    simp only [add_sub_cancel_left]
  have hU_iff : H.ofLp.2.ofLp.1.ofLp.2.ofLp.2 -
      VariationalAnalysis.proximalOp (fun z ↦ (sparseGroupReg lam1 lam2 z : EReal)) 1
        (H.ofLp.2.ofLp.1.ofLp.2.ofLp.2 + H.ofLp.2.ofLp.2.ofLp.2.ofLp.2) = 0 ↔
      ∀ U', sparseGroupReg lam1 lam2 H.ofLp.2.ofLp.1.ofLp.2.ofLp.2 +
        ⟪H.ofLp.2.ofLp.2.ofLp.2.ofLp.2, U' - H.ofLp.2.ofLp.1.ofLp.2.ofLp.2⟫_ℝ ≤
        sparseGroupReg lam1 lam2 U' := by
    rw [sub_eq_zero, eq_comm (a := H.ofLp.2.ofLp.1.ofLp.2.ofLp.2),
      proximalOp_coe_eq_iff (convexOn_sparseGroupReg hlam1 hlam2)
        (continuous_sparseGroupReg lam1 lam2)]
    simp only [add_sub_cancel_left]
  rw [hW_iff, hZ_iff, hU_iff]
  exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩⟩⟩

/-- Non-vacuity witness on a `2 × 2` spatiotemporal grid (`t = 2, s = 2`) with `m = 2` tasks,
complete graph `⊤ : SimpleGraph (Fin 2)`, unit edge weights, basis design `fin2BasisPredictors`,
and strictly positive penalty and augmented-Lagrangian parameters `(λ₁, λ₂, λ_t, λ_g, σ) =
(1, 1, 1, 1, 1)`: Algorithm 1 converges globally to a KKT point `Hlim` with vanishing
normalized KKT residual `\eta_{\mathrm{KKT}}(H_{\mathrm{lim}}) = 0`. -/
theorem exists_hpr_convergence_witness_fin2
    (y : Fin 2 → EuclideanSpace ℝ (Fin 4)) (H₀ : HPRState 2 2 (⊤ : SimpleGraph (Fin 2))) :
    ∃ Hlim : HPRState 2 2 (⊤ : SimpleGraph (Fin 2)),
      IsMultiGGFLKKT 2 2 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) fin2BasisPredictors y
        1 1 1 1 Hlim ∧
      normalizedKKTResidual 2 2 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) fin2BasisPredictors y
        1 1 1 1 Hlim = 0 ∧
      Tendsto (hprBarSeq 2 2 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) fin2BasisPredictors y
        1 1 1 1 1 zero_lt_one H₀) atTop (𝓝 Hlim) := by
  obtain ⟨Hlim, hKKT, htend⟩ := tendsto_hprBarSeq_isMultiGGFLKKT 2 2
    (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) fin2BasisPredictors y
    zero_le_one zero_le_one zero_le_one zero_le_one (fun _ ↦ zero_le_one) zero_lt_one
    (Or.inl zero_lt_one) H₀
  exact ⟨Hlim, hKKT,
    (normalizedKKTResidual_eq_zero_iff_isMultiGGFLKKT 2 2 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1)
      fin2BasisPredictors y zero_le_one zero_le_one zero_le_one zero_le_one
      (fun _ ↦ zero_le_one) Hlim).mpr hKKT, htend⟩

end Papers.arxiv_2602_14480
