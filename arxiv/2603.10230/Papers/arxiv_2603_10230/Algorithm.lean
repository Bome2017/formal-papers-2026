module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, Jihun Kim, Sen Na, James
   Demmel, Javad Lavaei, "A Trust-Region Interior-Point Stochastic Sequential Quadratic
   Programming Method", arXiv:2603.10230, https://arxiv.org/abs/2603.10230v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2603_10230.Subproblem

/-!
# Probabilistic Oracles and TR-IP-SSQP Algorithm Dynamics

Stochastic oracle definitions and single-loop TR-IP-SSQP algorithm dynamics of Fang, Kim, Na,
Demmel, and Lavaei (`arXiv:2603.10230v1`, Section 3):

1. **Algorithm hyperparameters and step merit functionals**: `TRIPSQPInput`, Line 4 stationarity
   gate `acc1Holds`, rescaled and unscaled predicted reductions `predReduction` and
   `predReductionUnscaled` with their equivalence `predReduction_eq_unscaled`, merit-parameter
   threshold `predThreshold` and `whileUpdateMu`, $\ell_2$ log-barrier merit function `meritFunc`,
   estimated merit `estMeritFunc`, and actual reduction `aredReduction`.
2. **Filtered stochastic trajectories (`TRIPSQPRun`)**: interleaved filtrations `ℱ_prev`
   ($\mathcal{F}_{k-1}$) and `ℱ_half` ($\mathcal{F}_{k-1/2}$), trial steps, merit-parameter
   evolution `prevMu` / `barMu`, successful / reliable / unreliable / unsuccessful step updates,
   and positivity invariants (`0 < Δ_k ≤ Δ_max`, `0 < ε̄_k`, `s_k > 0`).
3. **Probabilistic first- and zeroth-order oracles**: `eventA`, `IsFirstOrderOracle`, `errF`,
   `errFs`, `eventB`, `IsZerothOrderOracle`, and `WhileLoopTerminates`.

## Main declarations

- `Papers.arxiv_2603_10230.TRIPSQPInput`
- `Papers.arxiv_2603_10230.acc1Holds`, `predReduction`, `predReductionUnscaled`,
  `predReduction_eq_unscaled`, `predThreshold`, `whileUpdateMu`, `meritFunc`, `estMeritFunc`,
  `aredReduction`, `aredReduction_eq`
- `Papers.arxiv_2603_10230.TRIPSQPRun`, `WhileLoopTerminates`
- `Papers.arxiv_2603_10230.IsFirstOrderOracle`, `IsZerothOrderOracle`

## Source correspondence

Anchored to `arXiv:2603.10230v1` (`sec3.tex`, `sec3_alg_design.tex`):

- `sec3.tex:17-22`:
  `TRIPSQPRun.eventA`, `IsFirstOrderOracle`.
- `sec3.tex:27-40`: `TRIPSQPRun.errF`, `TRIPSQPRun.errFs`, `TRIPSQPRun.eventB`,
  `IsZerothOrderOracle`.
- `sec3_alg_design.tex:4-36`: `TRIPSQPInput`, `TRIPSQPRun`,
  `WhileLoopTerminates`.
- `sec3_alg_design.tex:56-115`:
  `acc1Holds`, `predReduction`, `predReductionUnscaled`, `predReduction_eq_unscaled`,
  `predThreshold`, `meritFunc`, `aredReduction`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_10230

open Filter Matrix MeasureTheory Optimization Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ### 1. Hyperparameters, Predicted and Actual Reductions, and Merit Function -/

/-- User-specified hyperparameters and diminishing barrier schedule of the TR-IP-SSQP method. -/
structure TRIPSQPInput where
  /-- First-order gradient oracle failure probability bound `p_g ∈ (0, 1)`. -/ pg : ℝ
  /-- Zeroth-order value oracle failure probability bound `p_f ∈ (0, 1)`. -/ pf : ℝ
  /-- Step acceptance threshold and stationarity gate constant `η ∈ (0, 1)`. -/ eta : ℝ
  /-- Normal-step trust-region and fraction-to-boundary split factor `ζ ∈ (0, 1)`. -/ zeta : ℝ
  /-- Fraction-to-boundary parameter `ε_s ∈ (0, 1)`. -/ epsS : ℝ
  /-- Fraction of Cauchy decrease `κ_fcd ∈ (0, 1]`. -/ kappaFcd : ℝ
  /-- Maximum trust-region radius `Δ_max > 0`. -/ deltaMax : ℝ
  /-- Merit-parameter geometric growth factor `ρ > 1`. -/ rho : ℝ
  /-- Trust-region and reliability multiplicative factor `γ > 1`. -/ gamma : ℝ
  /-- First-order gradient accuracy constant `κ_g > 0`. -/ kappaG : ℝ
  /-- Zeroth-order objective accuracy constant `κ_f`. -/ kappaF : ℝ
  /-- Initial merit parameter `μ̄_0 > 0`. -/ mu0 : ℝ
  /-- Diminishing barrier parameter schedule `{θ_k} ↓ 0`. -/ theta : ℕ → ℝ
  /-- Bounds `0 < p_g < 1`. -/ hpg : 0 < pg ∧ pg < 1
  /-- Bounds `0 < p_f < 1`. -/ hpf : 0 < pf ∧ pf < 1
  /-- Bounds `0 < η < 1`. -/ heta : 0 < eta ∧ eta < 1
  /-- Bounds `0 < ζ < 1`. -/ hzeta : 0 < zeta ∧ zeta < 1
  /-- Bounds `0 < ε_s < 1`. -/ hepsS : 0 < epsS ∧ epsS < 1
  /-- Bounds `0 < κ_fcd ≤ 1`. -/ hkappaFcd : 0 < kappaFcd ∧ kappaFcd ≤ 1
  /-- Positivity `0 < Δ_max`. -/ hdeltaMax : 0 < deltaMax
  /-- Strict growth `1 < ρ`. -/ hrho : 1 < rho
  /-- Strict growth `1 < γ`. -/ hgamma : 1 < gamma
  /-- Positivity `0 < κ_g`. -/ hkappaG : 0 < kappaG
  /-- Bounds `0 < κ_f ≤ κ_fcd ε_s η³ / (16 max(1, Δ_max))`. -/
  hkappaF : 0 < kappaF ∧ kappaF ≤ kappaFcd * epsS * eta ^ 3 / (16 * max 1 deltaMax)
  /-- Positivity `0 < μ̄_0`. -/ hmu0 : 0 < mu0
  /-- Positivity `0 < θ_k` for all `k`. -/ htheta_pos : ∀ k : ℕ, 0 < theta k
  /-- Monotone decrease `θ_{k+1} ≤ θ_k`. -/ htheta_anti : Antitone theta
  /-- Convergence `θ_k → 0` as `k → ∞`. -/ htheta_tendsto : Tendsto theta atTop (𝓝 0)

theorem TRIPSQPInput.theta_le_theta_zero (inp : TRIPSQPInput) (k : ℕ) : inp.theta k ≤ inp.theta 0 :=
  inp.htheta_anti (Nat.zero_le k)

/-- Stationarity accuracy gate `‖Q̄_k‖ / max(1, ‖W̄_k‖) ≥ η Δ_k`. -/
def acc1Holds {d m n : ℕ} (eta Δ : ℝ)
    (barQ : EuclideanSpace ℝ ((Fin d ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)))
    (barW : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) : Prop :=
  eta * Δ ≤ ‖barQ‖ / max 1 ‖barW‖

@[simp] theorem acc1Holds_iff {d m n : ℕ} (eta Δ : ℝ)
    (barQ : EuclideanSpace ℝ ((Fin d ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)))
    (barW : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) :
    acc1Holds eta Δ barQ barW ↔ eta * Δ ≤ ‖barQ‖ / max 1 ‖barW‖ := by rfl

/-- Predicted reduction `Pred_k` formulated in terms of the rescaled trial step `d̃_k`. -/
noncomputable def predReduction {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (barG : EuclideanSpace ℝ (Fin d)) (barH : Matrix (Fin d) (Fin d) ℝ)
    (θ barMu : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n))
    (dTilde : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : ℝ :=
  ⟪estPsi barG θ, dTilde⟫_ℝ +
    (1 / 2 : ℝ) * ⟪dTilde, (augmentedHessian barH θ).toEuclideanLin dTilde⟫_ℝ +
    barMu *
      (‖constraintResidual c h x s + (augmentedJacobian c h x s).toEuclideanLin dTilde‖ -
        ‖constraintResidual c h x s‖)

theorem predReduction_def {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (barG : EuclideanSpace ℝ (Fin d)) (barH : Matrix (Fin d) (Fin d) ℝ)
    (θ barMu : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n))
    (dTilde : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    predReduction c h barG barH θ barMu x s dTilde =
      ⟪estPsi barG θ, dTilde⟫_ℝ +
        (1 / 2 : ℝ) * ⟪dTilde, (augmentedHessian barH θ).toEuclideanLin dTilde⟫_ℝ +
        barMu *
          (‖constraintResidual c h x s + (augmentedJacobian c h x s).toEuclideanLin dTilde‖ -
            ‖constraintResidual c h x s‖) := by rfl

/-- Equivalent formula for `Pred_k` in terms of the unscaled trial step `(Δx_k, Δs_k)`. -/
noncomputable def predReductionUnscaled {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (barG : EuclideanSpace ℝ (Fin d)) (barH : Matrix (Fin d) (Fin d) ℝ)
    (θ barMu : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n))
    (dx : EuclideanSpace ℝ (Fin d)) (ds : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪barG, dx⟫_ℝ + (1 / 2 : ℝ) * ⟪dx, barH.toEuclideanLin dx⟫_ℝ -
    θ * ⟪onesVec n, (slackDiagInv s).toEuclideanLin ds⟫_ℝ +
    (1 / 2 : ℝ) * θ * ‖(slackDiagInv s).toEuclideanLin ds‖ ^ 2 +
    barMu *
      (‖vcat (c x + (jacobianMatrix c x).toEuclideanLin dx)
          (h x + s + (jacobianMatrix h x).toEuclideanLin dx + ds)‖ -
        ‖vcat (c x) (h x + s)‖)

/-- Equivalence of rescaled and unscaled predicted-reduction formulas under `s_k > 0`. -/
theorem predReduction_eq_unscaled {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (barG : EuclideanSpace ℝ (Fin d)) (barH : Matrix (Fin d) (Fin d) ℝ)
    (θ barMu : ℝ) (x : EuclideanSpace ℝ (Fin d)) {s : EuclideanSpace ℝ (Fin n)}
    (hs : IsStrictlyPositiveSlack s)
    (dx : EuclideanSpace ℝ (Fin d)) (ds : EuclideanSpace ℝ (Fin n)) :
    predReduction c h barG barH θ barMu x s (vcat dx ((slackDiagInv s).toEuclideanLin ds)) =
      predReductionUnscaled c h barG barH θ barMu x s dx ds := by
  have hobj := (rescaledSubproblem_equiv c h barG barH θ 0 0 x hs dx ds).1
  have hS : (slackDiag s).toEuclideanLin ((slackDiagInv s).toEuclideanLin ds) = ds := by
    ext i
    rw [toEuclideanLin_slackDiag_apply, toEuclideanLin_slackDiagInv_apply,
      mul_inv_cancel_left₀ (hs.pos i).ne']
  simp only [predReduction, predReductionUnscaled, rescaledSubproblemObj_def,
    unscaledSubproblemObj_def] at hobj ⊢
  have hres :
      constraintResidual c h x s +
          (augmentedJacobian c h x s).toEuclideanLin
            (vcat dx ((slackDiagInv s).toEuclideanLin ds)) =
        vcat (c x + (jacobianMatrix c x).toEuclideanLin dx)
          (h x + s + (jacobianMatrix h x).toEuclideanLin dx + ds) := by
    rw [constraintResidual_def, toEuclideanLin_augmentedJacobian_vcat, hS, ← vcat_add]
    simp only [add_assoc]
  rw [hres, constraintResidual_def]
  linarith

/-- Target upper bound `-(κ_fcd / 2) ‖Q̄_k‖ min { Δ_k, ε_s, ‖Q̄_k‖ / ‖W̄_k‖ }` for `Pred_k`. -/
noncomputable def predThreshold {d m n : ℕ} (κfcd εs Δ : ℝ)
    (barQ : EuclideanSpace ℝ ((Fin d ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)))
    (barW : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) : ℝ :=
  -(κfcd / 2) * ‖barQ‖ * cauchyRadius (min Δ εs) ‖barQ‖ ‖barW‖
theorem predThreshold_def {d m n : ℕ} (κfcd εs Δ : ℝ)
    (barQ : EuclideanSpace ℝ ((Fin d ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)))
    (barW : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ) :
    predThreshold κfcd εs Δ barQ barW =
      -(κfcd / 2) * ‖barQ‖ * cauchyRadius (min Δ εs) ‖barQ‖ ‖barW‖ := by rfl

/-- Merit-parameter `while`-loop update `μ̄_k ← ρ^l μ_prev` for the least `l : ℕ` satisfying
`predAt (ρ^l μ_prev) ≤ thresh` (returning `μ_prev` if no such `l` exists). -/
noncomputable def whileUpdateMu (ρ prevMu : ℝ) (predAt : ℝ → ℝ) (thresh : ℝ) : ℝ := by
  classical
  exact if h : ∃ l : ℕ, predAt (ρ ^ l * prevMu) ≤ thresh then ρ ^ (Nat.find h) * prevMu else prevMu
theorem whileUpdateMu_def (ρ prevMu : ℝ) (predAt : ℝ → ℝ) (thresh : ℝ) :
    whileUpdateMu ρ prevMu predAt thresh = by
      classical
      exact if h : ∃ l : ℕ, predAt (ρ ^ l * prevMu) ≤ thresh then
        ρ ^ (Nat.find h) * prevMu
      else prevMu := by rfl

theorem whileUpdateMu_spec {ρ prevMu : ℝ} {predAt : ℝ → ℝ} {thresh : ℝ}
    (h : ∃ l : ℕ, predAt (ρ ^ l * prevMu) ≤ thresh) :
    predAt (whileUpdateMu ρ prevMu predAt thresh) ≤ thresh := by
  classical simp only [whileUpdateMu, h, ↓reduceDIte]; exact Nat.find_spec h

theorem whileUpdateMu_ge_prev {ρ prevMu : ℝ} (hρ : 1 ≤ ρ) (hμ : 0 ≤ prevMu)
    (predAt : ℝ → ℝ) (thresh : ℝ) : prevMu ≤ whileUpdateMu ρ prevMu predAt thresh := by
  classical unfold whileUpdateMu; split_ifs with h
  · exact le_mul_of_one_le_left hμ (one_le_pow₀ hρ)
  · exact le_rfl

theorem whileUpdateMu_pos {ρ prevMu : ℝ} (hρ : 0 < ρ) (hμ : 0 < prevMu)
    (predAt : ℝ → ℝ) (thresh : ℝ) : 0 < whileUpdateMu ρ prevMu predAt thresh := by
  classical unfold whileUpdateMu; split_ifs with h
  · exact mul_pos (pow_pos hρ _) hμ
  · exact hμ

theorem whileUpdateMu_eq_prev_of_holds {ρ prevMu : ℝ} {predAt : ℝ → ℝ} {thresh : ℝ}
    (h0 : predAt prevMu ≤ thresh) : whileUpdateMu ρ prevMu predAt thresh = prevMu := by
  classical
  have hex : ∃ l : ℕ, predAt (ρ ^ l * prevMu) ≤ thresh := ⟨0, by simpa using h0⟩
  have hfind : Nat.find hex = 0 := (Nat.find_eq_zero hex).mpr (by simpa using h0)
  simp [whileUpdateMu, hex, hfind]

/-- If `predAt μ ≤ thresh` holds for every `μ ≥ muBar`, then the `while` loop terminates and its
output satisfies `whileUpdateMu ρ prevMu predAt thresh ≤ max prevMu (ρ * muBar)`. -/
theorem whileUpdateMu_le_of_threshold_bound {ρ prevMu muBar : ℝ}
    {predAt : ℝ → ℝ} {thresh : ℝ} (hρ : 1 < ρ) (hprev : 0 < prevMu)
    (hbar : ∀ μ : ℝ, muBar ≤ μ → predAt μ ≤ thresh) :
    (∃ l : ℕ, predAt (ρ ^ l * prevMu) ≤ thresh) ∧
      whileUpdateMu ρ prevMu predAt thresh ≤ max prevMu (ρ * muBar) := by
  classical
  have hex : ∃ l : ℕ, predAt (ρ ^ l * prevMu) ≤ thresh := by
    obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (muBar / prevMu) hρ
    have hm := mul_lt_mul_of_pos_right hl hprev; rw [div_mul_cancel₀ _ hprev.ne'] at hm
    exact ⟨l, hbar _ hm.le⟩
  refine ⟨hex, ?_⟩; simp only [whileUpdateMu, hex, ↓reduceDIte]
  cases hfind : Nat.find hex with
  | zero => simp only [pow_zero, one_mul, le_max_left]
  | succ m =>
      have hnot : ¬ predAt (ρ ^ m * prevMu) ≤ thresh :=
        Nat.find_min hex (hfind ▸ Nat.lt_succ_self m)
      have hmu_lt : ρ ^ m * prevMu < muBar := by by_contra hge; exact hnot (hbar _ (not_lt.mp hge))
      have hstep : ρ ^ (m + 1) * prevMu ≤ ρ * muBar := by
        calc ρ ^ (m + 1) * prevMu = ρ * (ρ ^ m * prevMu) := by rw [pow_succ']; ring
          _ ≤ ρ * muBar := mul_le_mul_of_nonneg_left hmu_lt.le (zero_lt_one.trans hρ).le
      exact hstep.trans (le_max_right _ _)

/-- Exact $\ell_2$ log-barrier merit function
`L_{μ̄, θ}(x, s) = f(x) - θ ∑ᵢ ln(s⁽ⁱ⁾) + μ̄ ‖(c(x) ; h(x) + s)‖`. -/
noncomputable def meritFunc {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (barMu θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x - θ * (∑ i : Fin n, Real.log (s i)) + barMu * ‖constraintResidual c h x s‖
theorem meritFunc_def {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (barMu θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    meritFunc f c h barMu θ x s =
      f x - θ * (∑ i : Fin n, Real.log (s i)) + barMu * ‖constraintResidual c h x s‖ := by rfl

/-- Stochastic estimate `L̄_{μ̄, θ}(x, s)` of the $\ell_2$ log-barrier merit function. -/
noncomputable def estMeritFunc {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (barF barMu θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  barF - θ * (∑ i : Fin n, Real.log (s i)) + barMu * ‖constraintResidual c h x s‖
theorem estMeritFunc_def {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (barF barMu θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    estMeritFunc c h barF barMu θ x s =
      barF - θ * (∑ i : Fin n, Real.log (s i)) + barMu * ‖constraintResidual c h x s‖ := by rfl

@[simp] theorem meritFunc_sub_estMeritFunc {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (barF barMu θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    meritFunc f c h barMu θ x s - estMeritFunc c h barF barMu θ x s = f x - barF := by
  simp only [meritFunc, estMeritFunc]; ring

/-- Estimated actual reduction `Ared_k = L̄_{μ̄_k, θ_k}^{s_k} - L̄_{μ̄_k, θ_k}^k`. -/
noncomputable def aredReduction {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (barF barFs barMu θ : ℝ)
    (x xTrial : EuclideanSpace ℝ (Fin d)) (s sTrial : EuclideanSpace ℝ (Fin n)) : ℝ :=
  estMeritFunc c h barFs barMu θ xTrial sTrial - estMeritFunc c h barF barMu θ x s

theorem aredReduction_eq {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (barF barFs barMu θ : ℝ)
    (x xTrial : EuclideanSpace ℝ (Fin d)) (s sTrial : EuclideanSpace ℝ (Fin n)) :
    aredReduction c h barF barFs barMu θ x xTrial s sTrial =
      barFs - barF - θ * (∑ i : Fin n, (Real.log (sTrial i) - Real.log (s i))) +
        barMu * (‖constraintResidual c h xTrial sTrial‖ - ‖constraintResidual c h x s‖) := by
  simp only [aredReduction, estMeritFunc, Finset.sum_sub_distrib]; ring

/-! ### 2. Filtered Stochastic Trajectory of TR-IP-SSQP (`TRIPSQPRun`) -/

/-- Auxiliary merit-parameter evolution `(prevMu_k, barMu_k)` along a sequence of active-gate
events, predicted-reduction functions, and thresholds. -/
noncomputable def evolveMuAux (ρ mu0 : ℝ)
    (active : ℕ → Prop) (predAt : ℕ → ℝ → ℝ) (thresh : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 =>
      let prev := mu0
      let cur := by
        classical exact if active 0 then whileUpdateMu ρ prev (predAt 0) (thresh 0) else prev
      (prev, cur)
  | k + 1 =>
      let prev := (evolveMuAux ρ mu0 active predAt thresh k).2
      let cur := by
        classical
        exact if active (k + 1) then
          whileUpdateMu ρ prev (predAt (k + 1)) (thresh (k + 1))
        else prev
      (prev, cur)

@[simp] theorem evolveMuAux_zero (ρ mu0 : ℝ)
    (active : ℕ → Prop) (predAt : ℕ → ℝ → ℝ) (thresh : ℕ → ℝ) :
    evolveMuAux ρ mu0 active predAt thresh 0 =
      (mu0, by
        classical exact if active 0 then whileUpdateMu ρ mu0 (predAt 0) (thresh 0) else mu0) := by
  rfl

@[simp] theorem evolveMuAux_succ (ρ mu0 : ℝ)
    (active : ℕ → Prop) (predAt : ℕ → ℝ → ℝ) (thresh : ℕ → ℝ) (k : ℕ) :
    evolveMuAux ρ mu0 active predAt thresh (k + 1) =
      let prev := (evolveMuAux ρ mu0 active predAt thresh k).2
      (prev, by
        classical
        exact if active (k + 1) then
          whileUpdateMu ρ prev (predAt (k + 1)) (thresh (k + 1))
        else prev) := by
  rfl

/-- Filtered stochastic trajectory of the TR-IP-SSQP method on a measurable space `(Ω, mΩ)`. -/
structure TRIPSQPRun (d m n : ℕ) (Ω : Type*) [mΩ : MeasurableSpace Ω] where
  /-- Objective function `f : ℝᵈ → ℝ`. -/ f : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Equality constraint map `c : ℝᵈ → ℝᵐ`. -/
  c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)
  /-- Inequality constraint map `h : ℝᵈ → ℝⁿ`. -/
  h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)
  /-- Algorithm input hyperparameters and barrier parameter sequence. -/ inp : TRIPSQPInput
  /-- Pre-iteration filtration `ℱ_prev k = ℱ_{k-1}`. -/ ℱ_prev : Filtration ℕ mΩ
  /-- Mid-iteration filtration `ℱ_half k = ℱ_{k-1/2}` including `ḡ_k`. -/ ℱ_half : Filtration ℕ mΩ
  /-- Interleaving `ℱ_{k-1} ≤ ℱ_{k-1/2}`. -/ h_filt_half : ∀ k : ℕ, ℱ_prev k ≤ ℱ_half k
  /-- Interleaving `ℱ_{k-1/2} ≤ ℱ_k`. -/ h_filt_next : ∀ k : ℕ, ℱ_half k ≤ ℱ_prev (k + 1)
  /-- Primal iterate sequence `x_k`. -/ x : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  /-- Slack iterate sequence `s_k`. -/ s : ℕ → Ω → EuclideanSpace ℝ (Fin n)
  /-- Trust-region radius sequence `Δ_k`. -/ delta : ℕ → Ω → ℝ
  /-- Reliability parameter sequence `ε̄_k`. -/ barEps : ℕ → Ω → ℝ
  /-- Stochastic gradient estimates `ḡ_k`. -/ barG : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  /-- Symmetric Hessian approximations `H̄_k`. -/ barH : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ
  /-- Computed rescaled tangential steps `t̃_k`. -/
  tangentialStep : ℕ → Ω → EuclideanSpace ℝ (Fin d ⊕ Fin n)
  /-- Zeroth-order objective estimates `f̄_k` at `x_k`. -/ barF : ℕ → Ω → ℝ
  /-- Zeroth-order objective estimates `f̄_{s_k}` at `x_{s_k}`. -/ barFs : ℕ → Ω → ℝ
  /-- `x_0` is `ℱ_{-1}`-measurable. -/ hx0_meas : StronglyMeasurable[ℱ_prev 0] (x 0)
  /-- `s_0` is `ℱ_{-1}`-measurable. -/ hs0_meas : StronglyMeasurable[ℱ_prev 0] (s 0)
  /-- `Δ_0` is `ℱ_{-1}`-measurable. -/ hdelta0_meas : Measurable[ℱ_prev 0] (delta 0)
  /-- `ε̄_0` is `ℱ_{-1}`-measurable. -/ hbarEps0_meas : Measurable[ℱ_prev 0] (barEps 0)
  /-- Initial bounds `0 < Δ_0 ≤ Δ_max`. -/
  hdelta0_bounds : ∀ ω : Ω, 0 < delta 0 ω ∧ delta 0 ω ≤ inp.deltaMax
  /-- Initial positivity `0 < ε̄_0`. -/ hbarEps0_pos : ∀ ω : Ω, 0 < barEps 0 ω
  /-- Initial slack positivity `s_0 > 0`. -/ hs0_pos : ∀ ω : Ω, IsStrictlyPositiveSlack (s 0 ω)
  /-- `ḡ_k` is `ℱ_{k-1/2}`-measurable. -/
  hbarG_meas : ∀ k : ℕ, StronglyMeasurable[ℱ_half k] (barG k)
  /-- Entries of `H̄_k` are `ℱ_{k-1/2}`-measurable. -/
  hbarH_meas : ∀ (k : ℕ) (i j : Fin d), Measurable[ℱ_half k] (fun ω ↦ barH k ω i j)
  /-- Symmetry of `H̄_k`. -/ hbarH_symm : ∀ (k : ℕ) (ω : Ω), (barH k ω).IsSymm
  /-- `t̃_k` is `ℱ_{k-1/2}`-measurable. -/
  htang_meas : ∀ k : ℕ, StronglyMeasurable[ℱ_half k] (tangentialStep k)
  /-- `f̄_k` is `ℱ_k`-measurable. -/ hbarF_meas : ∀ k : ℕ, Measurable[ℱ_prev (k + 1)] (barF k)
  /-- `f̄_{s_k}` is `ℱ_k`-measurable. -/ hbarFs_meas : ∀ k : ℕ, Measurable[ℱ_prev (k + 1)] (barFs k)
  /-- Whenever the Line 4 stationarity gate holds, `t̃_k` satisfies `IsTangentialStep`. -/
  htang_valid : ∀ (k : ℕ) (ω : Ω),
    acc1Holds inp.eta (delta k ω)
      (estStationarity c h (barG k ω) (inp.theta k) (x k ω) (s k ω))
      (augmentedHessian (barH k ω) (inp.theta k)) →
    IsTangentialStep inp.kappaFcd inp.epsS (delta k ω)
      (augmentedJacobian c h (x k ω) (s k ω))
      (estPsi (barG k ω) (inp.theta k))
      (augmentedHessian (barH k ω) (inp.theta k))
      (rescaledNormalStep inp.zeta inp.epsS (delta k ω)
        (augmentedJacobian c h (x k ω) (s k ω))
        (constraintResidual c h (x k ω) (s k ω)))
      (tangentialStep k ω)
  /-- Iteration transition equations of Algorithm 1 for `(x_{k+1}, s_{k+1}, Δ_{k+1}, ε̄_{k+1})`. -/
  h_step : ∀ (k : ℕ) (ω : Ω),
    let A := augmentedJacobian c h (x k ω) (s k ω)
    let barW : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ :=
      augmentedHessian (barH k ω) (inp.theta k)
    let ϑ := constraintResidual c h (x k ω) (s k ω)
    let barQ := estStationarity c h (barG k ω) (inp.theta k) (x k ω) (s k ω)
    let wTilde := rescaledNormalStep inp.zeta inp.epsS (delta k ω) A ϑ
    let dTilde := wTilde + tangentialStep k ω
    let xTr := x k ω + vfst dTilde
    let sTr := s k ω + (slackDiag (s k ω)).toEuclideanLin (vsnd dTilde)
    let muCur := (evolveMuAux inp.rho inp.mu0
      (fun j ↦ acc1Holds inp.eta (delta j ω)
        (estStationarity c h (barG j ω) (inp.theta j) (x j ω) (s j ω))
        (augmentedHessian (barH j ω) (inp.theta j)))
      (fun j μ ↦ predReduction c h (barG j ω) (barH j ω) (inp.theta j) μ (x j ω) (s j ω)
        (rescaledNormalStep inp.zeta inp.epsS (delta j ω)
          (augmentedJacobian c h (x j ω) (s j ω))
          (constraintResidual c h (x j ω) (s j ω)) + tangentialStep j ω))
      (fun j ↦ predThreshold inp.kappaFcd inp.epsS (delta j ω)
        (estStationarity c h (barG j ω) (inp.theta j) (x j ω) (s j ω))
        (augmentedHessian (barH j ω) (inp.theta j))) k).2
    let pred :=
      predReduction c h (barG k ω) (barH k ω) (inp.theta k) muCur (x k ω) (s k ω) dTilde
    let ared :=
      aredReduction c h (barF k ω) (barFs k ω) muCur (inp.theta k) (x k ω) xTr (s k ω) sTr
    by
      classical
      exact if acc1Holds inp.eta (delta k ω) barQ barW ∧ inp.eta ≤ ared / pred then
        x (k + 1) ω = xTr ∧ s (k + 1) ω = sTr ∧
          delta (k + 1) ω = min (inp.gamma * delta k ω) inp.deltaMax ∧
          barEps (k + 1) ω =
            (if barEps k ω ≤ -pred then inp.gamma * barEps k ω else barEps k ω / inp.gamma)
      else
        x (k + 1) ω = x k ω ∧ s (k + 1) ω = s k ω ∧
          delta (k + 1) ω = delta k ω / inp.gamma ∧ barEps (k + 1) ω = barEps k ω / inp.gamma

namespace TRIPSQPRun

variable {d m n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] (run : TRIPSQPRun d m n Ω)

/-- Augmented constraint Jacobian `A_k` at iteration `k`. -/
noncomputable def A (k : ℕ) (ω : Ω) : Matrix (Fin m ⊕ Fin n) (Fin d ⊕ Fin n) ℝ :=
  augmentedJacobian run.c run.h (run.x k ω) (run.s k ω)
theorem A_def (k : ℕ) (ω : Ω) : run.A k ω = augmentedJacobian run.c run.h (run.x k ω) (run.s k ω) :=
  by rfl

/-- Augmented Hessian approximation `W̄_k` at iteration `k`. -/
def barW (k : ℕ) (ω : Ω) : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ :=
  augmentedHessian (run.barH k ω) (run.inp.theta k)
theorem barW_def (k : ℕ) (ω : Ω) :
    run.barW k ω = augmentedHessian (run.barH k ω) (run.inp.theta k) := by rfl

/-- Constraint violation vector `ϑ_k = (c_k ; h_k + s_k)` at iteration `k`. -/
noncomputable def vartheta (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
  constraintResidual run.c run.h (run.x k ω) (run.s k ω)
theorem vartheta_def (k : ℕ) (ω : Ω) :
    run.vartheta k ω = constraintResidual run.c run.h (run.x k ω) (run.s k ω) := by rfl

/-- Deterministic stationarity measure `Q_k` at iteration `k`. -/
noncomputable def Q (k : ℕ) (ω : Ω) : EuclideanSpace ℝ ((Fin d ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) :=
  trueStationarity run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω)
theorem Q_def (k : ℕ) (ω : Ω) :
    run.Q k ω = trueStationarity run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω) := by
  rfl

/-- Estimated stationarity measure `Q̄_k` at iteration `k`. -/
noncomputable def barQ (k : ℕ) (ω : Ω) : EuclideanSpace ℝ ((Fin d ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) :=
  estStationarity run.c run.h (run.barG k ω) (run.inp.theta k) (run.x k ω) (run.s k ω)
theorem barQ_def (k : ℕ) (ω : Ω) :
    run.barQ k ω =
      estStationarity run.c run.h (run.barG k ω) (run.inp.theta k) (run.x k ω) (run.s k ω) := by rfl

/-- Line 4 stationarity gate event at iteration `k`. -/
def acc1At (k : ℕ) (ω : Ω) : Prop :=
  acc1Holds run.inp.eta (run.delta k ω) (run.barQ k ω) (run.barW k ω)
theorem acc1At_def (k : ℕ) (ω : Ω) :
    run.acc1At k ω = acc1Holds run.inp.eta (run.delta k ω) (run.barQ k ω) (run.barW k ω) := by rfl

/-- Unscaled normal direction `v_k` at iteration `k`. -/
noncomputable def vDir (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  unscaledNormalDir (run.A k ω) (run.vartheta k ω)
theorem vDir_def (k : ℕ) (ω : Ω) :
    run.vDir k ω = unscaledNormalDir (run.A k ω) (run.vartheta k ω) := by rfl

/-- Normal-step scaling factor `γ̄_k` at iteration `k`. -/
noncomputable def barGamma (k : ℕ) (ω : Ω) : ℝ :=
  normalStepScale run.inp.zeta run.inp.epsS (run.delta k ω) (run.vDir k ω)
theorem barGamma_def (k : ℕ) (ω : Ω) :
    run.barGamma k ω = normalStepScale run.inp.zeta run.inp.epsS (run.delta k ω) (run.vDir k ω) :=
  by rfl

/-- Rescaled normal step `w̃_k = γ̄_k v_k` at iteration `k`. -/
noncomputable def wStep (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  rescaledNormalStep run.inp.zeta run.inp.epsS (run.delta k ω) (run.A k ω) (run.vartheta k ω)
theorem wStep_def (k : ℕ) (ω : Ω) :
    run.wStep k ω =
      rescaledNormalStep run.inp.zeta run.inp.epsS (run.delta k ω) (run.A k ω) (run.vartheta k ω) :=
  by rfl

/-- Rescaled trial step `d̃_k = w̃_k + t̃_k` when `acc1At k ω` holds. -/
noncomputable def dTilde (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  run.wStep k ω + run.tangentialStep k ω
theorem dTilde_def (k : ℕ) (ω : Ω) : run.dTilde k ω = run.wStep k ω + run.tangentialStep k ω := by
  rfl

theorem tangentialStep_valid {k : ℕ} {ω : Ω} (hacc : run.acc1At k ω) :
    IsTangentialStep run.inp.kappaFcd run.inp.epsS (run.delta k ω)
      (run.A k ω) (estPsi (run.barG k ω) (run.inp.theta k)) (run.barW k ω)
      (run.wStep k ω) (run.tangentialStep k ω) :=
  run.htang_valid k ω hacc

/-- Primal trial step `Δx_k` (zero when Line 4 is triggered). -/
noncomputable def deltaX (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) := by
  classical exact if run.acc1At k ω then vfst (run.dTilde k ω) else 0
theorem deltaX_def (k : ℕ) (ω : Ω) :
    run.deltaX k ω = by classical exact if run.acc1At k ω then vfst (run.dTilde k ω) else 0 := by
  rfl

/-- Unscaled slack trial step `Δs_k = S_k Δ̃s_k` (zero when Line 4 is triggered). -/
noncomputable def deltaS (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if run.acc1At k ω then (slackDiag (run.s k ω)).toEuclideanLin (vsnd (run.dTilde k ω)) else 0
theorem deltaS_def (k : ℕ) (ω : Ω) :
    run.deltaS k ω = by
      classical
      exact if run.acc1At k ω then
        (slackDiag (run.s k ω)).toEuclideanLin (vsnd (run.dTilde k ω))
      else 0 := by rfl

/-- Primal trial point `x_{s_k} = x_k + Δx_k`. -/
noncomputable def xTrial (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) := run.x k ω + run.deltaX k ω
theorem xTrial_def (k : ℕ) (ω : Ω) : run.xTrial k ω = run.x k ω + run.deltaX k ω := by rfl

/-- Slack trial point `s_{s_k} = s_k + Δs_k`. -/
noncomputable def sTrial (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) := run.s k ω + run.deltaS k ω
theorem sTrial_def (k : ℕ) (ω : Ω) : run.sTrial k ω = run.s k ω + run.deltaS k ω := by rfl

/-- Predicted reduction as a function of candidate merit parameter `μ` at `(k, ω)`. -/
noncomputable def predAt (k : ℕ) (ω : Ω) (μ : ℝ) : ℝ :=
  predReduction run.c run.h (run.barG k ω) (run.barH k ω) (run.inp.theta k) μ
    (run.x k ω) (run.s k ω) (run.dTilde k ω)
theorem predAt_def (k : ℕ) (ω : Ω) (μ : ℝ) :
    run.predAt k ω μ =
      predReduction run.c run.h (run.barG k ω) (run.barH k ω) (run.inp.theta k) μ
        (run.x k ω) (run.s k ω) (run.dTilde k ω) := by rfl

/-- Target predicted-reduction threshold at `(k, ω)`. -/
noncomputable def predThreshAt (k : ℕ) (ω : Ω) : ℝ :=
  predThreshold run.inp.kappaFcd run.inp.epsS (run.delta k ω) (run.barQ k ω) (run.barW k ω)
theorem predThreshAt_def (k : ℕ) (ω : Ω) :
    run.predThreshAt k ω =
      predThreshold run.inp.kappaFcd run.inp.epsS (run.delta k ω) (run.barQ k ω) (run.barW k ω) :=
  by rfl

/-- Merit parameter `prevMu k ω` entering iteration `k` before the `while` loop. -/
noncomputable def prevMu (k : ℕ) (ω : Ω) : ℝ :=
  (evolveMuAux run.inp.rho run.inp.mu0 (fun j ↦ run.acc1At j ω)
    (fun j ↦ run.predAt j ω) (fun j ↦ run.predThreshAt j ω) k).1

/-- Merit parameter `μ̄_k` at iteration `k` after the `while` loop. -/
noncomputable def barMu (k : ℕ) (ω : Ω) : ℝ :=
  (evolveMuAux run.inp.rho run.inp.mu0 (fun j ↦ run.acc1At j ω)
    (fun j ↦ run.predAt j ω) (fun j ↦ run.predThreshAt j ω) k).2

@[simp] theorem prevMu_zero (ω : Ω) : run.prevMu 0 ω = run.inp.mu0 := by rfl
@[simp] theorem prevMu_succ (k : ℕ) (ω : Ω) : run.prevMu (k + 1) ω = run.barMu k ω := by rfl

theorem barMu_eq (k : ℕ) (ω : Ω) :
    run.barMu k ω = by
      classical
      exact if run.acc1At k ω then
        whileUpdateMu run.inp.rho (run.prevMu k ω) (run.predAt k ω) (run.predThreshAt k ω)
      else run.prevMu k ω := by cases k <;> rfl

theorem barMu_pos (k : ℕ) (ω : Ω) : 0 < run.barMu k ω := by
  induction k with
  | zero =>
      rw [barMu_eq]; classical split_ifs
      · exact whileUpdateMu_pos (zero_lt_one.trans run.inp.hrho) run.inp.hmu0 _ _
      · exact run.inp.hmu0
  | succ k ih =>
      rw [barMu_eq, prevMu_succ]; classical split_ifs
      · exact whileUpdateMu_pos (zero_lt_one.trans run.inp.hrho) ih _ _
      · exact ih

theorem barMu_mono (ω : Ω) : Monotone (fun k ↦ run.barMu k ω) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [run.barMu_eq (k + 1), prevMu_succ]; classical split_ifs
  · exact whileUpdateMu_ge_prev run.inp.hrho.le (run.barMu_pos k ω).le _ _
  · exact le_rfl

/-- Evaluated predicted reduction `Pred_k` at `(k, ω)` (zero when Line 4 is triggered). -/
noncomputable def predVal (k : ℕ) (ω : Ω) : ℝ := by
  classical exact if run.acc1At k ω then run.predAt k ω (run.barMu k ω) else 0
theorem predVal_def (k : ℕ) (ω : Ω) :
    run.predVal k ω = by
      classical exact if run.acc1At k ω then run.predAt k ω (run.barMu k ω) else 0 := by rfl
theorem predVal_of_acc1At {k : ℕ} {ω : Ω} (hacc : run.acc1At k ω) :
    run.predVal k ω = run.predAt k ω (run.barMu k ω) := by simp [predVal, hacc]
theorem predVal_of_not_acc1At {k : ℕ} {ω : Ω} (hacc : ¬ run.acc1At k ω) :
    run.predVal k ω = 0 := by simp [predVal, hacc]

/-- Evaluated actual reduction `Ared_k` at `(k, ω)`. -/
noncomputable def aredVal (k : ℕ) (ω : Ω) : ℝ :=
  aredReduction run.c run.h (run.barF k ω) (run.barFs k ω) (run.barMu k ω) (run.inp.theta k)
    (run.x k ω) (run.xTrial k ω) (run.s k ω) (run.sTrial k ω)
theorem aredVal_def (k : ℕ) (ω : Ω) :
    run.aredVal k ω =
      aredReduction run.c run.h (run.barF k ω) (run.barFs k ω) (run.barMu k ω) (run.inp.theta k)
        (run.x k ω) (run.xTrial k ω) (run.s k ω) (run.sTrial k ω) := by rfl

/-- Successful iteration event: Line 4 is not triggered and `Ared_k / Pred_k ≥ η`. -/
def IsSuccessfulIter (k : ℕ) (ω : Ω) : Prop :=
  run.acc1At k ω ∧ run.inp.eta ≤ run.aredVal k ω / run.predVal k ω
theorem isSuccessfulIter_def (k : ℕ) (ω : Ω) :
    run.IsSuccessfulIter k ω =
      (run.acc1At k ω ∧ run.inp.eta ≤ run.aredVal k ω / run.predVal k ω) := by rfl
/-- Reliable successful iteration event: `IsSuccessfulIter` and `-Pred_k ≥ ε̄_k`. -/
def IsReliableIter (k : ℕ) (ω : Ω) : Prop :=
  run.IsSuccessfulIter k ω ∧ run.barEps k ω ≤ -run.predVal k ω
theorem isReliableIter_def (k : ℕ) (ω : Ω) :
    run.IsReliableIter k ω = (run.IsSuccessfulIter k ω ∧ run.barEps k ω ≤ -run.predVal k ω) := by
  rfl
/-- Unreliable successful iteration event: `IsSuccessfulIter` and `-Pred_k < ε̄_k`. -/
def IsUnreliableIter (k : ℕ) (ω : Ω) : Prop :=
  run.IsSuccessfulIter k ω ∧ -run.predVal k ω < run.barEps k ω
theorem isUnreliableIter_def (k : ℕ) (ω : Ω) :
    run.IsUnreliableIter k ω = (run.IsSuccessfulIter k ω ∧ -run.predVal k ω < run.barEps k ω) := by
  rfl

private lemma prop_if_true {P A B : Prop} [Decidable P] (hP : P) (h : if P then A else B) : A := by
  split_ifs at h; exact h

private lemma prop_if_false {P A B : Prop} [Decidable P] (hP : ¬ P)
    (h : if P then A else B) : B := by
  split_ifs at h; exact h

theorem step_of_successful {k : ℕ} {ω : Ω} (h : run.IsSuccessfulIter k ω) :
    run.x (k + 1) ω = run.xTrial k ω ∧ run.s (k + 1) ω = run.sTrial k ω ∧
      run.delta (k + 1) ω = min (run.inp.gamma * run.delta k ω) run.inp.deltaMax ∧
      run.barEps (k + 1) ω =
        (if run.barEps k ω ≤ -run.predVal k ω then run.inp.gamma * run.barEps k ω
         else run.barEps k ω / run.inp.gamma) := by
  classical
  have hcond :
      acc1Holds run.inp.eta (run.delta k ω) (run.barQ k ω) (run.barW k ω) ∧
        run.inp.eta ≤
          aredReduction run.c run.h (run.barF k ω) (run.barFs k ω) (run.barMu k ω)
            (run.inp.theta k) (run.x k ω) (run.x k ω + vfst (run.dTilde k ω)) (run.s k ω)
            (run.s k ω + (slackDiag (run.s k ω)).toEuclideanLin (vsnd (run.dTilde k ω))) /
            run.predAt k ω (run.barMu k ω) := by
    obtain ⟨hacc, hrat⟩ := h
    exact ⟨hacc, by simpa [aredVal, xTrial, sTrial, deltaX, deltaS, predVal, hacc] using hrat⟩
  obtain ⟨hx, hs, hδ, hε⟩ := prop_if_true hcond (run.h_step k ω)
  refine ⟨?_, ?_, hδ, ?_⟩
  · simp only [xTrial, deltaX, h.1, ↓reduceIte]; exact hx
  · simp only [sTrial, deltaS, h.1, ↓reduceIte]; exact hs
  · rw [run.predVal_of_acc1At h.1]; exact hε

theorem step_of_unsuccessful {k : ℕ} {ω : Ω} (h : ¬ run.IsSuccessfulIter k ω) :
    run.x (k + 1) ω = run.x k ω ∧ run.s (k + 1) ω = run.s k ω ∧
      run.delta (k + 1) ω = run.delta k ω / run.inp.gamma ∧
      run.barEps (k + 1) ω = run.barEps k ω / run.inp.gamma := by
  classical
  have hcond :
      ¬ (acc1Holds run.inp.eta (run.delta k ω) (run.barQ k ω) (run.barW k ω) ∧
        run.inp.eta ≤
          aredReduction run.c run.h (run.barF k ω) (run.barFs k ω) (run.barMu k ω)
            (run.inp.theta k) (run.x k ω) (run.x k ω + vfst (run.dTilde k ω)) (run.s k ω)
            (run.s k ω + (slackDiag (run.s k ω)).toEuclideanLin (vsnd (run.dTilde k ω))) /
            run.predAt k ω (run.barMu k ω)) := by
    rintro ⟨hacc, hrat⟩
    have hacc' : run.acc1At k ω := hacc
    exact h ⟨hacc', by simpa [aredVal, xTrial, sTrial, deltaX, deltaS, predVal, hacc'] using hrat⟩
  exact prop_if_false hcond (run.h_step k ω)

/-- Trust-region radius invariant `0 < Δ_k ≤ Δ_max` for all iterations `k` and outcomes `ω`. -/
theorem delta_bounds (k : ℕ) (ω : Ω) :
    0 < run.delta k ω ∧ run.delta k ω ≤ run.inp.deltaMax := by
  induction k with
  | zero => exact run.hdelta0_bounds ω
  | succ k ih =>
      have hγ : 0 < run.inp.gamma := zero_lt_one.trans run.inp.hgamma
      by_cases hsucc : run.IsSuccessfulIter k ω
      · obtain ⟨_, _, hδ, _⟩ := run.step_of_successful hsucc
        rw [hδ]; exact ⟨lt_min (mul_pos hγ ih.1) run.inp.hdeltaMax, min_le_right _ _⟩
      · obtain ⟨_, _, hδ, _⟩ := run.step_of_unsuccessful hsucc
        rw [hδ]; exact ⟨div_pos ih.1 hγ, (div_le_self ih.1.le run.inp.hgamma.le).trans ih.2⟩

/-- Reliability parameter positivity `0 < ε̄_k` for all `k` and `ω`. -/
theorem barEps_pos (k : ℕ) (ω : Ω) : 0 < run.barEps k ω := by
  induction k with
  | zero => exact run.hbarEps0_pos ω
  | succ k ih =>
      have hγ : 0 < run.inp.gamma := zero_lt_one.trans run.inp.hgamma
      by_cases hsucc : run.IsSuccessfulIter k ω
      · obtain ⟨_, _, _, hε⟩ := run.step_of_successful hsucc
        rw [hε]; split_ifs
        · exact mul_pos hγ ih
        · exact div_pos ih hγ
      · obtain ⟨_, _, _, hε⟩ := run.step_of_unsuccessful hsucc
        rw [hε]; exact div_pos ih hγ

private lemma ftb_trial_aux {k : ℕ} {ω : Ω} (hsk : IsStrictlyPositiveSlack (run.s k ω)) :
    ∀ i : Fin n, (1 - run.inp.epsS) * run.s k ω i ≤ run.sTrial k ω i := by
  intro i
  by_cases hacc : run.acc1At k ω
  · have hv := run.htang_valid k ω hacc
    rw [isTangentialStep_def] at hv
    have hftb_t : -run.inp.epsS - vsnd (run.wStep k ω) i ≤ vsnd (run.tangentialStep k ω) i := by
      simpa [wStep, A, vartheta] using hv.2.2.1 i
    have hsum : -run.inp.epsS ≤ vsnd (run.dTilde k ω) i := by
      have h1 : vsnd (run.dTilde k ω) i =
          vsnd (run.wStep k ω) i + vsnd (run.tangentialStep k ω) i := by simp [dTilde]
      linarith
    have hm := mul_le_mul_of_nonneg_left hsum (hsk.pos i).le
    simp only [sTrial, deltaS, hacc, ↓reduceIte, PiLp.add_apply, toEuclideanLin_slackDiag_apply]
    linarith
  · simp only [sTrial, deltaS, hacc, ↓reduceIte, add_zero]
    nlinarith [hsk.pos i, run.inp.hepsS.1]

/-- Fraction-to-boundary positivity invariant: `s_k > 0`, `s_{s_k} ≥ (1 - ε_s) s_k > 0`, and
`s_k⁽ⁱ⁾ ≥ (1 - ε_s)^k s_0⁽ⁱ⁾` for all `k` and `ω`. -/
theorem slack_pos_and_fraction_to_boundary (k : ℕ) (ω : Ω) :
    IsStrictlyPositiveSlack (run.s k ω) ∧
      (∀ i : Fin n, (1 - run.inp.epsS) * run.s k ω i ≤ run.sTrial k ω i) ∧
      (∀ i : Fin n, (1 - run.inp.epsS) ^ k * run.s 0 ω i ≤ run.s k ω i) := by
  have h1mε : 0 < 1 - run.inp.epsS := sub_pos.mpr run.inp.hepsS.2
  induction k with
  | zero => exact ⟨run.hs0_pos ω, run.ftb_trial_aux (run.hs0_pos ω), fun i ↦ by simp⟩
  | succ k ih =>
      obtain ⟨hsk_pos, hftb_k, hpow_k⟩ := ih
      have hsk1_ge : ∀ i : Fin n, (1 - run.inp.epsS) * run.s k ω i ≤ run.s (k + 1) ω i := by
        intro i
        by_cases hsucc : run.IsSuccessfulIter k ω
        · rw [(run.step_of_successful hsucc).2.1]; exact hftb_k i
        · rw [(run.step_of_unsuccessful hsucc).2.1]; nlinarith [hsk_pos.pos i, run.inp.hepsS.1]
      have hsk1_pos : IsStrictlyPositiveSlack (run.s (k + 1) ω) :=
        (isStrictlyPositiveSlack_iff (run.s (k + 1) ω)).mpr fun i ↦
          (mul_pos h1mε (hsk_pos.pos i)).trans_le (hsk1_ge i)
      refine ⟨hsk1_pos, run.ftb_trial_aux hsk1_pos, fun i ↦ ?_⟩
      calc (1 - run.inp.epsS) ^ (k + 1) * run.s 0 ω i
          = (1 - run.inp.epsS) * ((1 - run.inp.epsS) ^ k * run.s 0 ω i) := by rw [pow_succ']; ring
        _ ≤ (1 - run.inp.epsS) * run.s k ω i := mul_le_mul_of_nonneg_left (hpow_k i) h1mε.le
        _ ≤ run.s (k + 1) ω i := hsk1_ge i

/-- First-order gradient accuracy event `𝒜_k = {ω | ‖ḡ_k - ∇ f_k‖ ≤ κ_g Δ_k}`. -/
def eventA (k : ℕ) : Set Ω :=
  {ω | ‖run.barG k ω - gradient run.f (run.x k ω)‖ ≤ run.inp.kappaG * run.delta k ω}
theorem eventA_def (k : ℕ) :
    run.eventA k =
      {ω | ‖run.barG k ω - gradient run.f (run.x k ω)‖ ≤ run.inp.kappaG * run.delta k ω} := by rfl

/-- Absolute objective error `e_k = |f̄_k - f_k|` at `x_k`. -/
noncomputable def errF (k : ℕ) (ω : Ω) : ℝ := |run.barF k ω - run.f (run.x k ω)|
theorem errF_def (k : ℕ) (ω : Ω) : run.errF k ω = |run.barF k ω - run.f (run.x k ω)| := by rfl

/-- Absolute objective error `e_{s_k} = |f̄_{s_k} - f_{s_k}|` at `x_{s_k}`. -/
noncomputable def errFs (k : ℕ) (ω : Ω) : ℝ := |run.barFs k ω - run.f (run.xTrial k ω)|
theorem errFs_def (k : ℕ) (ω : Ω) :
    run.errFs k ω = |run.barFs k ω - run.f (run.xTrial k ω)| := by rfl

/-- Zeroth-order objective accuracy event `ℬ_k = {ω | max(e_k, e_{s_k}) ≤ κ_f Δ_k²}`. -/
def eventB (k : ℕ) : Set Ω :=
  {ω | max (run.errF k ω) (run.errFs k ω) ≤ run.inp.kappaF * (run.delta k ω) ^ 2}
theorem eventB_def (k : ℕ) :
    run.eventB k =
      {ω | max (run.errF k ω) (run.errFs k ω) ≤ run.inp.kappaF * (run.delta k ω) ^ 2} := by rfl

end TRIPSQPRun

/-! ### 3. Probabilistic First- and Zeroth-Order Oracles -/

/-- Probabilistic first-order oracle condition: `ℙ(𝒜_k ∣ ℱ_{k-1}) ≥ 1 - p_g` almost surely. -/
def IsFirstOrderOracle {d m n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (P : Measure Ω) : Prop :=
  ∀ k : ℕ,
    (fun _ : Ω ↦ 1 - run.inp.pg) ≤ᵐ[P]
      P[(run.eventA k).indicator (fun _ ↦ (1 : ℝ)) | run.ℱ_prev k]

theorem isFirstOrderOracle_def {d m n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (P : Measure Ω) :
    IsFirstOrderOracle run P =
      ∀ k : ℕ,
        (fun _ : Ω ↦ 1 - run.inp.pg) ≤ᵐ[P]
          P[(run.eventA k).indicator (fun _ ↦ (1 : ℝ)) | run.ℱ_prev k] := by rfl

/-- Probabilistic zeroth-order oracle condition:
(i) `ℙ(ℬ_k ∣ ℱ_{k-1/2}) ≥ 1 - p_f` almost surely, and
(ii) `e_k²` and `e_{s_k}²` are integrable with `𝔼[e_k² ∣ ℱ_{k-1/2}] ≤ ε̄_k²` and
`𝔼[e_{s_k}² ∣ ℱ_{k-1/2}] ≤ ε̄_k²` almost surely. -/
def IsZerothOrderOracle {d m n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (P : Measure Ω) : Prop :=
  ∀ k : ℕ,
    ((fun _ : Ω ↦ 1 - run.inp.pf) ≤ᵐ[P]
      P[(run.eventB k).indicator (fun _ ↦ (1 : ℝ)) | run.ℱ_half k]) ∧
    Integrable (fun ω ↦ (run.errF k ω) ^ 2) P ∧
    Integrable (fun ω ↦ (run.errFs k ω) ^ 2) P ∧
    (P[fun ω ↦ (run.errF k ω) ^ 2 | run.ℱ_half k] ≤ᵐ[P] fun ω ↦ (run.barEps k ω) ^ 2) ∧
    (P[fun ω ↦ (run.errFs k ω) ^ 2 | run.ℱ_half k] ≤ᵐ[P] fun ω ↦ (run.barEps k ω) ^ 2)

theorem isZerothOrderOracle_def {d m n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (P : Measure Ω) :
    IsZerothOrderOracle run P =
      ∀ k : ℕ,
        ((fun _ : Ω ↦ 1 - run.inp.pf) ≤ᵐ[P]
          P[(run.eventB k).indicator (fun _ ↦ (1 : ℝ)) | run.ℱ_half k]) ∧
        Integrable (fun ω ↦ (run.errF k ω) ^ 2) P ∧
        Integrable (fun ω ↦ (run.errFs k ω) ^ 2) P ∧
        (P[fun ω ↦ (run.errF k ω) ^ 2 | run.ℱ_half k] ≤ᵐ[P] fun ω ↦ (run.barEps k ω) ^ 2) ∧
        (P[fun ω ↦ (run.errFs k ω) ^ 2 | run.ℱ_half k] ≤ᵐ[P] fun ω ↦ (run.barEps k ω) ^ 2) := by
  rfl

/-- Termination of the merit-parameter `while` loop whenever Line 4 is not triggered. -/
def WhileLoopTerminates {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) : Prop :=
  ∀ (k : ℕ) (ω : Ω), run.acc1At k ω →
    ∃ l : ℕ, run.predAt k ω (run.inp.rho ^ l * run.prevMu k ω) ≤ run.predThreshAt k ω

theorem whileLoopTerminates_def {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) :
    WhileLoopTerminates run =
      ∀ (k : ℕ) (ω : Ω), run.acc1At k ω →
        ∃ l : ℕ, run.predAt k ω (run.inp.rho ^ l * run.prevMu k ω) ≤ run.predThreshAt k ω := by rfl

theorem WhileLoopTerminates.predVal_le_predThreshAt {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (hTerm : WhileLoopTerminates run)
    {k : ℕ} {ω : Ω} (hacc : run.acc1At k ω) :
    run.predVal k ω ≤ run.predThreshAt k ω := by
  have hbar : run.barMu k ω =
      whileUpdateMu run.inp.rho (run.prevMu k ω) (run.predAt k ω) (run.predThreshAt k ω) := by
    rw [run.barMu_eq]; simp [hacc]
  rw [run.predVal_of_acc1At hacc, hbar]
  exact whileUpdateMu_spec (hTerm k ω hacc)

end Papers.arxiv_2603_10230
