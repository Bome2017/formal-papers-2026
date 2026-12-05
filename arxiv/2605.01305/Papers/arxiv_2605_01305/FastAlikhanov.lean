module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Kumar Dwivedi, Matthias Ehrhardt,
   Rajeev, "Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs
   on Nonuniform Meshes", arXiv:2605.01305, https://arxiv.org/abs/2605.01305. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Papers.arxiv_2605_01305.ComplementaryKernels
public import Papers.arxiv_2605_01305.SOEApproximation
public import Papers.arxiv_2605_01305.XfPINNFramework

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast SOE Alikhanov Operator, Time-Marching Residual, and Local Peano Bound

Formalization of the sum-of-exponentials (SOE) accelerated Alikhanov Caputo operator, recursive
history updates, local Peano kernel consistency error bound, and the sequential time-marching
`Alikhanov-fPINN-M` residual and loss functional from Sections 2.2.3 and 2.6 of Himanshu Kumar
Dwivedi, Matthias Ehrhardt, and Rajeev, *Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for
Nonlinear Fractional PDEs on Nonuniform Meshes* (`arXiv:2605.01305`,
<https://arxiv.org/abs/2605.01305>).

## Main declarations

* **Section 2.2.3 — SOE coefficients, recursive history state, and fast Caputo operator**:
  `Papers.«arxiv-2605.01305».quadInterpDeriv`, `Papers.«arxiv-2605.01305».soeCoeffC`,
  `Papers.«arxiv-2605.01305».soeCoeffD`, `Papers.«arxiv-2605.01305».soeHistoryState`,
  `Papers.«arxiv-2605.01305».soeHistoryState_eq_interpolant_integral`,
  `Papers.«arxiv-2605.01305».fastAlikhanovCaputo`,
  `Papers.«arxiv-2605.01305».fastAlikhanovCaputo_eq_interpolant_integral`,
  `Papers.«arxiv-2605.01305».alikhanovDiscreteCaputo_sub_fastAlikhanovCaputo`, and
  `Papers.«arxiv-2605.01305».fastConsistencyError`.
* **Section 2.6 — Sequential time-marching (`Alikhanov-fPINN-M`)**:
  `Papers.«arxiv-2605.01305».timeMarchingCandidate`,
  `Papers.«arxiv-2605.01305».timeMarchingResidual`,
  `Papers.«arxiv-2605.01305».timeMarchingLoss`, `timeMarchingLoss_nonneg`,
  `timeMarchingLoss_eq_zero_iff`, and `timeMarchingResidual_eq_zero_iff`.
* **Section 2.2.3 — Peano functionals and local Peano consistency bound**:
  `Papers.«arxiv-2605.01305».peanoLocBound`, `Papers.«arxiv-2605.01305».peanoHisBound`,
  `Papers.«arxiv-2605.01305».peanoHisRefined`, `peanoLocBound_nonneg`, `peanoHisRefined_nonneg`,
  `peanoHisRefined_le_peanoHisBound`, `taylor2_left_deriv`, `taylor2_left_val`,
  `taylor2_right_val`, `fubini_triangle_integral`, `intervalIntegrable_abs_deriv_of_v3`, and
  `peano_local_bound` (history Peano bounds and Lemma 2.3 follow in `FastConsistency.lean`).

## Source correspondence

* `arXiv_preprint.tex`:
  - Section 2.2.3 (`\eqref{eq5.1_P4}`–`\eqref{recursive_1}`, local Peano kernel functional in
    `\label{lemma23}`, lines 454–538).
  - Section 2.6 (Algorithm 2 `\label{alg:asa_fpinn_m}`, `\eqref{residual_1}`,
    `\eqref{eq:loss_marching_step}`, lines 883–1074).
-/

namespace Papers.arxiv_2605_01305

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

/-! ### 1. SOE Coefficients, Recursive History State, and Fast Alikhanov Operator -/

section FastAlikhanovOperator

variable {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)

/-- Derivative of the quadratic Lagrange interpolant $(\mathcal{Q}_{2,n} v)'(\xi)$ constructed
from grid nodes $(t_{n-1}, t_n, t_{n+1})$ for $1 \le n \le K - 1$. -/
noncomputable def quadInterpDeriv (v : ℕ → ℝ) (n : ℕ) (hn1 : 1 ≤ n) (hnK : n + 1 ≤ K) (ξ : ℝ) :
    ℝ :=
  let hnle : n ≤ K := Nat.le_of_succ_le hnK
  let tn1 := G.timeLevel (n - 1) ((Nat.sub_le n 1).trans hnle)
  let tn := G.timeLevel n hnle
  let τn := G.localStep n hn1 hnle
  let τn1 := G.localStep (n + 1) (Nat.le_add_left 1 n) hnK
  backwardDiff v n / τn +
    (2 * (ξ - (tn1 + tn) / 2) / (τn * (τn + τn1))) *
      (G.stepRatio n hn1 hnK * backwardDiff v (n + 1) - backwardDiff v n)

/-- Definitional unfolding of `quadInterpDeriv`. -/
theorem quadInterpDeriv_def (v : ℕ → ℝ) (n : ℕ) (hn1 : 1 ≤ n) (hnK : n + 1 ≤ K) (ξ : ℝ) :
    quadInterpDeriv G v n hn1 hnK ξ =
      backwardDiff v n / G.localStep n hn1 (Nat.le_of_succ_le hnK) +
        (2 * (ξ - (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (Nat.le_of_succ_le hnK)) +
            G.timeLevel n (Nat.le_of_succ_le hnK)) / 2) /
          (G.localStep n hn1 (Nat.le_of_succ_le hnK) *
            (G.localStep n hn1 (Nat.le_of_succ_le hnK) +
              G.localStep (n + 1) (Nat.le_add_left 1 n) hnK))) *
          (G.stepRatio n hn1 hnK * backwardDiff v (n + 1) - backwardDiff v n) := rfl

/-- Proof-irrelevance congruence for `quadInterpDeriv`. -/
theorem quadInterpDeriv_congr (v : ℕ → ℝ) {n n' : ℕ} (hn : n = n')
    (hn1 : 1 ≤ n) (hnK : n + 1 ≤ K) (hn1' : 1 ≤ n') (hnK' : n' + 1 ≤ K) (ξ : ℝ) :
    quadInterpDeriv G v n hn1 hnK ξ = quadInterpDeriv G v n' hn1' hnK' ξ := by subst hn; rfl

/-- SOE linear quadrature coefficient
$\boldsymbol{c}^{(n,l)} = \frac{1}{\tau_n} \int_{t_{n-1}}^{t_n}
e^{-s (t_{n+1-\theta} - \xi)}\,\mathrm{d}\xi$ for $1 \le n \le K - 1$. -/
noncomputable def soeCoeffC (α s : ℝ) (n : ℕ) (hn1 : 1 ≤ n) (hnK : n + 1 ≤ K) : ℝ :=
  (1 / G.localStep n hn1 (Nat.le_of_succ_le hnK)) *
    ∫ ξ in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (Nat.le_of_succ_le hnK)))..
      (G.timeLevel n (Nat.le_of_succ_le hnK)),
      Real.exp (-s * (G.shiftedTimeLevel (offsetParam α) (n + 1) (Nat.le_add_left 1 n) hnK - ξ))

/-- Definitional unfolding of `soeCoeffC`. -/
theorem soeCoeffC_def (α s : ℝ) (n : ℕ) (hn1 : 1 ≤ n) (hnK : n + 1 ≤ K) :
    soeCoeffC G α s n hn1 hnK =
      (1 / G.localStep n hn1 (Nat.le_of_succ_le hnK)) *
        ∫ ξ in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (Nat.le_of_succ_le hnK)))..
          (G.timeLevel n (Nat.le_of_succ_le hnK)),
          Real.exp (-s *
            (G.shiftedTimeLevel (offsetParam α) (n + 1) (Nat.le_add_left 1 n) hnK - ξ)) := rfl

/-- SOE quadratic quadrature coefficient
$\boldsymbol{d}^{(n,l)} = \int_{t_{n-1}}^{t_n} e^{-s (t_{n+1-\theta} - \xi)}
\frac{2(\xi - t_{n-1/2})}{\tau_n (\tau_n + \tau_{n+1})}\,\mathrm{d}\xi$ for $1 \le n \le K - 1$. -/
noncomputable def soeCoeffD (α s : ℝ) (n : ℕ) (hn1 : 1 ≤ n) (hnK : n + 1 ≤ K) : ℝ :=
  let hnle : n ≤ K := Nat.le_of_succ_le hnK
  let tn1 := G.timeLevel (n - 1) ((Nat.sub_le n 1).trans hnle)
  let tn := G.timeLevel n hnle
  let τn := G.localStep n hn1 hnle
  let τn1 := G.localStep (n + 1) (Nat.le_add_left 1 n) hnK
  ∫ ξ in tn1..tn,
    Real.exp (-s * (G.shiftedTimeLevel (offsetParam α) (n + 1) (Nat.le_add_left 1 n) hnK - ξ)) *
      (2 * (ξ - (tn1 + tn) / 2) / (τn * (τn + τn1)))

/-- Definitional unfolding of `soeCoeffD`. -/
theorem soeCoeffD_def (α s : ℝ) (n : ℕ) (hn1 : 1 ≤ n) (hnK : n + 1 ≤ K) :
    soeCoeffD G α s n hn1 hnK =
      ∫ ξ in (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (Nat.le_of_succ_le hnK)))..
        (G.timeLevel n (Nat.le_of_succ_le hnK)),
        Real.exp (-s * (G.shiftedTimeLevel (offsetParam α) (n + 1) (Nat.le_add_left 1 n) hnK - ξ)) *
          (2 * (ξ - (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (Nat.le_of_succ_le hnK)) +
              G.timeLevel n (Nat.le_of_succ_le hnK)) / 2) /
            (G.localStep n hn1 (Nat.le_of_succ_le hnK) *
              (G.localStep n hn1 (Nat.le_of_succ_le hnK) +
                G.localStep (n + 1) (Nat.le_add_left 1 n) hnK))) := rfl

/-- Recursive SOE history variable $\mathcal{V}_{\mathrm{his}}^l(t_n)$ for $0 \le n \le K - 1$,
initialized at $\mathcal{V}_{\mathrm{his}}^l(t_0) = 0$ and updated via the shifted exponential
recurrence $\mathcal{V}_{\mathrm{his}}^l(t_{m+1}) =
e^{-s(\theta\tau_{m+1} + (1-\theta)\tau_{m+2})}\mathcal{V}_{\mathrm{his}}^l(t_m) +
\boldsymbol{c}^{(m+1,l)}\nabla_\tau v^{m+1} +
\boldsymbol{d}^{(m+1,l)}(\rho_{m+1}\nabla_\tau v^{m+2} - \nabla_\tau v^{m+1})$. -/
noncomputable def soeHistoryState (α s : ℝ) (v : ℕ → ℝ) : (n : ℕ) → (hnK : n + 1 ≤ K) → ℝ
  | 0, _ => 0
  | m + 1, hnK =>
    let θ := offsetParam α
    let τm1 := G.localStep (m + 1) (Nat.le_add_left 1 m) (Nat.le_of_succ_le hnK)
    let τm2 := G.localStep (m + 2) (Nat.le_add_left 1 (m + 1)) hnK
    Real.exp (-s * (θ * τm1 + (1 - θ) * τm2)) *
        soeHistoryState α s v m (Nat.le_of_succ_le hnK) +
      soeCoeffC G α s (m + 1) (Nat.le_add_left 1 m) hnK * backwardDiff v (m + 1) +
      soeCoeffD G α s (m + 1) (Nat.le_add_left 1 m) hnK *
        (G.stepRatio (m + 1) (Nat.le_add_left 1 m) hnK * backwardDiff v (m + 2) -
          backwardDiff v (m + 1))

/-- Initial condition $\mathcal{V}_{\mathrm{his}}^l(t_0) = 0$ for `soeHistoryState`. -/
@[simp] theorem soeHistoryState_zero (α s : ℝ) (v : ℕ → ℝ) (h0 : 0 + 1 ≤ K) :
    soeHistoryState G α s v 0 h0 = 0 := rfl

/-- Recursive step unfolding of `soeHistoryState` at $n = m + 1$. -/
theorem soeHistoryState_succ (α s : ℝ) (v : ℕ → ℝ) (m : ℕ) (hmK : m + 1 + 1 ≤ K) :
    soeHistoryState G α s v (m + 1) hmK =
      Real.exp (-s * (offsetParam α *
          G.localStep (m + 1) (Nat.le_add_left 1 m) (Nat.le_of_succ_le hmK) +
          (1 - offsetParam α) * G.localStep (m + 2) (Nat.le_add_left 1 (m + 1)) hmK)) *
        soeHistoryState G α s v m (Nat.le_of_succ_le hmK) +
      soeCoeffC G α s (m + 1) (Nat.le_add_left 1 m) hmK * backwardDiff v (m + 1) +
      soeCoeffD G α s (m + 1) (Nat.le_add_left 1 m) hmK *
        (G.stepRatio (m + 1) (Nat.le_add_left 1 m) hmK * backwardDiff v (m + 2) -
          backwardDiff v (m + 1)) := rfl

/-- Proof-irrelevance and index congruence for `soeHistoryState`. -/
theorem soeHistoryState_congr (α s : ℝ) (v : ℕ → ℝ) {n n' : ℕ} (hn : n = n')
    (hnK : n + 1 ≤ K) (hnK' : n' + 1 ≤ K) :
    soeHistoryState G α s v n hnK = soeHistoryState G α s v n' hnK' := by subst hn; rfl

/-- Exact distance between consecutive shifted time levels:
$t_{m+2-\theta} - t_{m+1-\theta} = \theta \tau_{m+1} + (1 - \theta) \tau_{m+2}$. -/
theorem shiftedTimeLevel_succ_sub (θ : ℝ) (m : ℕ) (hmK : m + 2 ≤ K) :
    G.shiftedTimeLevel θ (m + 2) (Nat.le_add_left 1 (m + 1)) hmK -
        G.shiftedTimeLevel θ (m + 1) (Nat.le_add_left 1 m) (Nat.le_of_succ_le hmK) =
      θ * G.localStep (m + 1) (Nat.le_add_left 1 m) (Nat.le_of_succ_le hmK) +
        (1 - θ) * G.localStep (m + 2) (Nat.le_add_left 1 (m + 1)) hmK := by
  simp only [NonuniformTimeGrid.shiftedTimeLevel_def, NonuniformTimeGrid.localStep_def,
    Nat.add_sub_cancel]
  rw [G.timeLevel_congr (j := m + 2 - 1) (k := m + 1) (by omega)
    ((Nat.sub_le (m + 2) 1).trans hmK) (Nat.le_of_succ_le hmK)]; ring

/-- Exact integral representation of `soeHistoryState`: for every $0 \le n \le K - 1$,
$\mathcal{V}_{\mathrm{his}}^l(t_n) = \sum_{m=1}^n \int_{t_{m-1}}^{t_m}
e^{-s(t_{n+1-\theta} - \xi)} (\mathcal{Q}_{2,m} v)'(\xi)\,\mathrm{d}\xi$. -/
theorem soeHistoryState_eq_interpolant_integral (α s : ℝ) (v : ℕ → ℝ) (n : ℕ) (hnK : n + 1 ≤ K) :
    soeHistoryState G α s v n hnK =
      ∑ m ∈ (Finset.Icc 1 n).attach,
        ∫ ξ in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
            ((Finset.mem_Icc.mp m.2).2.trans (Nat.le_of_succ_le hnK))))..
          (G.timeLevel m.1 ((Finset.mem_Icc.mp m.2).2.trans (Nat.le_of_succ_le hnK))),
          Real.exp (-s * (G.shiftedTimeLevel (offsetParam α) (n + 1)
            (Nat.le_add_left 1 n) hnK - ξ)) *
            quadInterpDeriv G v m.1 (Finset.mem_Icc.mp m.2).1
              (by have := (Finset.mem_Icc.mp m.2).2; omega) ξ := by
  induction n with
  | zero =>
    rw [soeHistoryState_zero, Finset.sum_eq_zero]
    intro m; exfalso; have := Finset.mem_Icc.mp m.2; omega
  | succ r ih =>
    have hrK : r + 1 ≤ K := Nat.le_of_succ_le hnK
    rw [soeHistoryState_succ G α s v r hnK, ih hrK, Finset.mul_sum]
    have hshift :
        (∑ m ∈ (Finset.Icc 1 r).attach,
          Real.exp (-s * (offsetParam α * G.localStep (r + 1) (Nat.le_add_left 1 r) hrK +
              (1 - offsetParam α) * G.localStep (r + 2) (Nat.le_add_left 1 (r + 1)) hnK)) *
            ∫ ξ in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
                ((Finset.mem_Icc.mp m.2).2.trans (Nat.le_of_succ_le hrK))))..
              (G.timeLevel m.1 ((Finset.mem_Icc.mp m.2).2.trans (Nat.le_of_succ_le hrK))),
              Real.exp (-s * (G.shiftedTimeLevel (offsetParam α) (r + 1)
                (Nat.le_add_left 1 r) hrK - ξ)) *
                quadInterpDeriv G v m.1 (Finset.mem_Icc.mp m.2).1
                  (by have := (Finset.mem_Icc.mp m.2).2; omega) ξ) =
        ∑ m ∈ (Finset.Icc 1 r).attach,
          ∫ ξ in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
              ((Finset.mem_Icc.mp m.2).2.trans (Nat.le_of_succ_le hrK))))..
            (G.timeLevel m.1 ((Finset.mem_Icc.mp m.2).2.trans (Nat.le_of_succ_le hrK))),
            Real.exp (-s * (G.shiftedTimeLevel (offsetParam α) (r + 2)
              (Nat.le_add_left 1 (r + 1)) hnK - ξ)) *
              quadInterpDeriv G v m.1 (Finset.mem_Icc.mp m.2).1
                (by have := (Finset.mem_Icc.mp m.2).2; omega) ξ :=
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun _ _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]; congr 2
        rw [← shiftedTimeLevel_succ_sub G (offsetParam α) r hnK]; ring
    let a := G.timeLevel r (Nat.le_of_succ_le hrK)
    let b := G.timeLevel (r + 1) (Nat.le_of_succ_le hnK)
    let tS := G.shiftedTimeLevel (offsetParam α) (r + 2) (Nat.le_add_left 1 (r + 1)) hnK
    let τ1 := G.localStep (r + 1) (Nat.le_add_left 1 r) (Nat.le_of_succ_le hnK)
    let τ2 := G.localStep (r + 2) (Nat.le_add_left 1 (r + 1)) hnK
    let c2 := G.stepRatio (r + 1) (Nat.le_add_left 1 r) hnK * backwardDiff v (r + 2) -
      backwardDiff v (r + 1)
    have hlast : soeCoeffC G α s (r + 1) (Nat.le_add_left 1 r) hnK * backwardDiff v (r + 1) +
        soeCoeffD G α s (r + 1) (Nat.le_add_left 1 r) hnK * c2 =
        ∫ ξ in a..b, Real.exp (-s * (tS - ξ)) *
          quadInterpDeriv G v (r + 1) (Nat.le_add_left 1 r) hnK ξ := by
      have hC : soeCoeffC G α s (r + 1) (Nat.le_add_left 1 r) hnK * backwardDiff v (r + 1) =
          ∫ ξ in a..b, Real.exp (-s * (tS - ξ)) * (backwardDiff v (r + 1) / τ1) := by
        rw [soeCoeffC_def, intervalIntegral.integral_mul_const]
        simp only [Nat.add_sub_cancel, a, b, tS, τ1]; ring
      have hD : soeCoeffD G α s (r + 1) (Nat.le_add_left 1 r) hnK * c2 =
          ∫ ξ in a..b, Real.exp (-s * (tS - ξ)) *
            ((2 * (ξ - (a + b) / 2) / (τ1 * (τ1 + τ2))) * c2) := by
        rw [soeCoeffD_def, ← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun _ _ ↦ by
          simp only [Nat.add_sub_cancel, a, b, tS, τ1, τ2]; ring
      rw [hC, hD, ← intervalIntegral.integral_add
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
      exact intervalIntegral.integral_congr fun _ _ ↦ by
        rw [quadInterpDeriv_def]; simp only [Nat.add_sub_cancel, a, b, tS, c2, τ1, τ2]; ring
    rw [hshift, add_assoc, hlast]; classical
    let F : ℕ → ℝ := fun m ↦ if h : 1 ≤ m ∧ m ≤ r + 1 then
      ∫ ξ in (G.timeLevel (m - 1) ((Nat.sub_le m 1).trans (h.2.trans (Nat.le_of_succ_le hnK))))..
        (G.timeLevel m (h.2.trans (Nat.le_of_succ_le hnK))),
        Real.exp (-s * (tS - ξ)) * quadInterpDeriv G v m h.1 (by omega) ξ else 0
    trans (∑ m ∈ Finset.Icc 1 r, F m) + F (r + 1)
    · congr 1
      · rw [← Finset.sum_attach (Finset.Icc 1 r) F]
        exact Finset.sum_congr rfl fun m _ ↦ by
          have hm := Finset.mem_Icc.mp m.2
          simp only [F, tS, hm.1, Nat.le_succ_of_le hm.2, and_self, ↓reduceDIte]
      · simp only [F, Nat.le_add_left 1 r, le_rfl, and_self, ↓reduceDIte, Nat.add_sub_cancel, a, b]
    · rw [← Finset.sum_Icc_succ_top (Nat.le_add_left 1 r),
        ← Finset.sum_attach (Finset.Icc 1 (r + 1)) F]
      exact Finset.sum_congr rfl fun m _ ↦ by
        have hm := Finset.mem_Icc.mp m.2; simp only [F, tS, hm.1, hm.2, and_self, ↓reduceDIte]

/-- Fast SOE-accelerated Alikhanov Caputo operator
$({}_0^{\mathcal{FC}}\partial_t^\alpha v)^{k-\theta} =
\boldsymbol{a}^{(0,k)}\nabla_\tau v^k +
\sum_{l=1}^{N_q} \nu_l \mathcal{V}_{\mathrm{his}}^l(t_{k-1})$ for $1 \le k \le K$. -/
noncomputable def fastAlikhanovCaputo {Nq : ℕ} (α : ℝ) (s ν : Fin Nq → ℝ)
    (v : ℕ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) : ℝ :=
  alikhanovA G α k k hk1 hkK hk1 le_rfl * backwardDiff v k +
    ∑ l : Fin Nq, ν l * soeHistoryState G α (s l) v (k - 1) (by omega)

/-- Definitional unfolding of `fastAlikhanovCaputo`. -/
theorem fastAlikhanovCaputo_def {Nq : ℕ} (α : ℝ) (s ν : Fin Nq → ℝ)
    (v : ℕ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    fastAlikhanovCaputo G α s ν v k hk1 hkK =
      alikhanovA G α k k hk1 hkK hk1 le_rfl * backwardDiff v k +
        ∑ l : Fin Nq, ν l * soeHistoryState G α (s l) v (k - 1) (by omega) := rfl

/-- Exact integral representation of `fastAlikhanovCaputo`: for $\alpha > 0$ and
$1 \le k \le K$,
$({}_0^{\mathcal{FC}}\partial_t^\alpha v)^{k-\theta} =
\int_{t_{k-1}}^{t_{k-\theta}} \omega_{1-\alpha}(t_{k-\theta} - \xi) (\mathcal{L}_{1,k} v)'(\xi)
\,\mathrm{d}\xi + \sum_{m=1}^{k-1} \int_{t_{m-1}}^{t_m} S(t_{k-\theta} - \xi)
(\mathcal{Q}_{2,m} v)'(\xi)\,\mathrm{d}\xi$. -/
theorem fastAlikhanovCaputo_eq_interpolant_integral {Nq : ℕ} {α : ℝ} (hα0 : 0 < α)
    (s ν : Fin Nq → ℝ) (v : ℕ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    fastAlikhanovCaputo G α s ν v k hk1 hkK =
      (∫ ξ in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..
          (G.shiftedTimeLevel (offsetParam α) k hk1 hkK),
          shiftedKernel G α k hk1 hkK ξ * (backwardDiff v k / G.localStep k hk1 hkK)) +
        ∑ m ∈ (Finset.Icc 1 (k - 1)).attach,
          ∫ ξ in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
              (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
            (G.timeLevel m.1 (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)),
            soeSurrogate s ν (G.shiftedTimeLevel (offsetParam α) k hk1 hkK - ξ) *
              quadInterpDeriv G v m.1 (Finset.mem_Icc.mp m.2).1
                ((by have := (Finset.mem_Icc.mp m.2).2; omega : m.1 + 1 ≤ k).trans hkK) ξ := by
  rw [fastAlikhanovCaputo_def]
  let tS := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
  have hloc : alikhanovA G α k k hk1 hkK hk1 le_rfl * backwardDiff v k =
      ∫ ξ in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..tS,
        shiftedKernel G α k hk1 hkK ξ * (backwardDiff v k / G.localStep k hk1 hkK) := by
    rw [alikhanovA_def, min_eq_right
      (G.shiftedTimeLevel_lt_timeLevel (offsetParam α) k hk1 hkK (offsetParam_pos hα0)).le,
      intervalIntegral.integral_mul_const]; ring
  rw [hloc]; congr 1
  have hkm1K : (k - 1) + 1 ≤ K := by omega
  have hshift_eq : G.shiftedTimeLevel (offsetParam α) ((k - 1) + 1)
      (Nat.le_add_left 1 (k - 1)) hkm1K = tS := by
    simp only [tS, NonuniformTimeGrid.shiftedTimeLevel_def, Nat.add_sub_cancel]
    congr 2; exact G.timeLevel_congr (by omega) _ _
  simp_rw [soeHistoryState_eq_interpolant_integral G α _ v (k - 1) hkm1K, hshift_eq,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : ∀ l : Fin Nq, ν l *
      ∫ ξ in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
          (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
        (G.timeLevel m.1 (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)),
        Real.exp (-s l * (tS - ξ)) * quadInterpDeriv G v m.1 (Finset.mem_Icc.mp m.2).1
          ((by have := (Finset.mem_Icc.mp m.2).2; omega : m.1 + 1 ≤ k).trans hkK) ξ =
      ∫ ξ in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
          (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
        (G.timeLevel m.1 (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)),
        (ν l * Real.exp (-s l * (tS - ξ))) * quadInterpDeriv G v m.1 (Finset.mem_Icc.mp m.2).1
          ((by have := (Finset.mem_Icc.mp m.2).2; omega : m.1 + 1 ≤ k).trans hkK) ξ := fun l ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl fun l _ ↦ h1 l, ← intervalIntegral.integral_finsetSum fun l _ ↦
    (Continuous.continuousOn (by unfold quadInterpDeriv; fun_prop)).intervalIntegrable]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [soeSurrogate_def, Finset.sum_mul]

/-- Exact difference between the direct and SOE-accelerated discrete Alikhanov Caputo operators:
$({}_0^{\mathcal{C}}\partial_t^\alpha v)^{k-\theta} -
({}_0^{\mathcal{FC}}\partial_t^\alpha v)^{k-\theta} =
\sum_{m=1}^{k-1} \int_{t_{m-1}}^{t_m}
(\omega_{1-\alpha}(t_{k-\theta} - \xi) - S(t_{k-\theta} - \xi))
(\mathcal{Q}_{2,m} v)'(\xi)\,\mathrm{d}\xi$. -/
theorem alikhanovDiscreteCaputo_sub_fastAlikhanovCaputo {Nq : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (s ν : Fin Nq → ℝ) (v : ℕ → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    alikhanovDiscreteCaputo G α v k hk1 hkK - fastAlikhanovCaputo G α s ν v k hk1 hkK =
      ∑ m ∈ (Finset.Icc 1 (k - 1)).attach,
        ∫ ξ in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
            (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
          (G.timeLevel m.1 (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)),
          (shiftedKernel G α k hk1 hkK ξ -
            soeSurrogate s ν (G.shiftedTimeLevel (offsetParam α) k hk1 hkK - ξ)) *
            quadInterpDeriv G v m.1 (Finset.mem_Icc.mp m.2).1
              ((by have := (Finset.mem_Icc.mp m.2).2; omega : m.1 + 1 ≤ k).trans hkK) ξ := by
  rw [alikhanovDiscreteCaputo_eq_interpolant_integral G hα0 hα1 v k hk1 hkK,
    fastAlikhanovCaputo_eq_interpolant_integral G hα0 s ν v k hk1 hkK,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm := Finset.mem_Icc.mp m.2
  have hmK : m.1 ≤ K := (hm.2.trans (Nat.sub_le k 1)).trans hkK
  have hmm1K : m.1 - 1 ≤ K := (Nat.sub_le m.1 1).trans hmK
  let a := G.timeLevel (m.1 - 1) hmm1K
  let b := G.timeLevel m.1 hmK
  have hq : ContinuousOn (quadInterpDeriv G v m.1 hm.1 ((by omega : m.1 + 1 ≤ k).trans hkK))
      (uIcc a b) :=
    (show Continuous (quadInterpDeriv G v m.1 hm.1 ((by omega : m.1 + 1 ≤ k).trans hkK)) by
      unfold quadInterpDeriv; fun_prop).continuousOn
  have hi1 := (intervalIntegrable_shiftedKernel G hα1 k hk1 hkK
    (G.timeLevel_mono hmm1K hmK (Nat.sub_le m.1 1))
    (timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK (by omega : m.1 < k)).le).mul_continuousOn hq
  have hi2 : IntervalIntegrable (fun ξ ↦
      soeSurrogate s ν (G.shiftedTimeLevel (offsetParam α) k hk1 hkK - ξ) *
        quadInterpDeriv G v m.1 hm.1 ((by omega : m.1 + 1 ≤ k).trans hkK) ξ) volume a b :=
    (((contDiff_soeSurrogate s ν).continuous.comp
      ((continuous_const (y := G.shiftedTimeLevel (offsetParam α) k hk1 hkK)).sub
        continuous_id)).continuousOn.mul hq).intervalIntegrable
  simp_rw [← quadInterpDeriv_def]
  rw [← intervalIntegral.integral_sub hi1 hi2]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Local consistency error of the fast SOE Alikhanov operator at shifted time level $t_{k-\theta}$:
$\Upsilon^k[v] = ({}_0^C \partial_t^\alpha v)(t_{k-\theta}) -
({}_0^{\mathcal{FC}}\partial_t^\alpha v)^{k-\theta}$ for $1 \le k \le K$. -/
noncomputable def fastConsistencyError {Nq : ℕ} (α : ℝ) (s ν : Fin Nq → ℝ)
    (v : ℝ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) : ℝ :=
  MeasureTheory.caputoDeriv α 0 v (G.shiftedTimeLevel (offsetParam α) k hk1 hkK) -
    fastAlikhanovCaputo G α s ν
      (fun j ↦ if hj : j ≤ K then v (G.timeLevel j hj) else 0) k hk1 hkK

/-- Definitional unfolding of `fastConsistencyError`. -/
theorem fastConsistencyError_def {Nq : ℕ} (α : ℝ) (s ν : Fin Nq → ℝ)
    (v : ℝ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    fastConsistencyError G α s ν v k hk1 hkK =
      MeasureTheory.caputoDeriv α 0 v (G.shiftedTimeLevel (offsetParam α) k hk1 hkK) -
        fastAlikhanovCaputo G α s ν
          (fun j ↦ if hj : j ≤ K then v (G.timeLevel j hj) else 0) k hk1 hkK := rfl

end FastAlikhanovOperator

/-! ### 2. Sequential Time-Marching Scheme (`Alikhanov-fPINN-M`, Section 2.6) -/

section TimeMarching

variable {X : Type*} {T : ℝ} {K Nq : ℕ}

/-- Candidate discrete temporal trajectory at marching step $k$ combining frozen prior snapshots
$\{\tilde{v}^j\}_{j < k}$ with the current trainable candidate snapshot $\tilde{v}_\Theta^k$. -/
def timeMarchingCandidate (frozen : ℕ → X → ℝ) (cand : X → ℝ) (k : ℕ) (x : X) (j : ℕ) : ℝ :=
  if j < k then frozen j x else cand x

/-- Definitional unfolding of `timeMarchingCandidate`. -/
theorem timeMarchingCandidate_def (frozen : ℕ → X → ℝ) (cand : X → ℝ) (k : ℕ) (x : X) (j : ℕ) :
    timeMarchingCandidate frozen cand k x j = if j < k then frozen j x else cand x := rfl

/-- Evaluation of `timeMarchingCandidate` at a frozen time index $j < k$. -/
@[simp] theorem timeMarchingCandidate_of_lt (frozen : ℕ → X → ℝ) (cand : X → ℝ)
    {k j : ℕ} (hjk : j < k) (x : X) :
    timeMarchingCandidate frozen cand k x j = frozen j x := by simp [timeMarchingCandidate, hjk]

/-- Evaluation of `timeMarchingCandidate` at the active marching step $j = k$. -/
@[simp] theorem timeMarchingCandidate_self (frozen : ℕ → X → ℝ) (cand : X → ℝ) (k : ℕ) (x : X) :
    timeMarchingCandidate frozen cand k x k = cand x := by simp [timeMarchingCandidate]

/-- Discretization-consistent time-marching residual $\mathcal{R}_\Theta^{k-\theta}(\mathbf{x})$
at shifted time level $t_{k-\theta}$ (`Alikhanov-fPINN-M`, Section 2.6). -/
noncomputable def timeMarchingResidual (G : NonuniformTimeGrid T K) (α : ℝ) (s ν : Fin Nq → ℝ)
    (spatialOp : ℝ → X → ℝ) (source : X → ℝ → ℝ) (frozen : ℕ → X → ℝ) (cand : X → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (x : X) : ℝ :=
  fastAlikhanovCaputo G α s ν (timeMarchingCandidate frozen cand k x) k hk1 hkK +
    spatialOp (shiftedGridValue (timeMarchingCandidate frozen cand k x) (offsetParam α) k) x -
    source x (G.shiftedTimeLevel (offsetParam α) k hk1 hkK)

/-- Definitional unfolding of `timeMarchingResidual`. -/
theorem timeMarchingResidual_def (G : NonuniformTimeGrid T K) (α : ℝ) (s ν : Fin Nq → ℝ)
    (spatialOp : ℝ → X → ℝ) (source : X → ℝ → ℝ) (frozen : ℕ → X → ℝ) (cand : X → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (x : X) :
    timeMarchingResidual G α s ν spatialOp source frozen cand k hk1 hkK x =
      fastAlikhanovCaputo G α s ν (timeMarchingCandidate frozen cand k x) k hk1 hkK +
        spatialOp (shiftedGridValue (timeMarchingCandidate frozen cand k x) (offsetParam α) k) x -
        source x (G.shiftedTimeLevel (offsetParam α) k hk1 hkK) := rfl

/-- Explicit split of `timeMarchingResidual` into the leading backward-difference term, the
SOE history sum, the shifted spatial/nonlinear operator, and the source evaluation at
$t_{k-\theta}$. -/
theorem timeMarchingResidual_eq_split (G : NonuniformTimeGrid T K) (α : ℝ) (s ν : Fin Nq → ℝ)
    (spatialOp : ℝ → X → ℝ) (source : X → ℝ → ℝ) (frozen : ℕ → X → ℝ) (cand : X → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (x : X) :
    timeMarchingResidual G α s ν spatialOp source frozen cand k hk1 hkK x =
      alikhanovA G α k k hk1 hkK hk1 le_rfl * (cand x - frozen (k - 1) x) +
        (∑ l : Fin Nq, ν l *
          soeHistoryState G α (s l) (timeMarchingCandidate frozen cand k x) (k - 1) (by omega)) +
        spatialOp (offsetParam α * frozen (k - 1) x + (1 - offsetParam α) * cand x) x -
        source x (G.shiftedTimeLevel (offsetParam α) k hk1 hkK) := by
  rw [timeMarchingResidual_def, fastAlikhanovCaputo_def, backwardDiff_def, shiftedGridValue_def,
    timeMarchingCandidate_self, timeMarchingCandidate_of_lt _ _ (Nat.sub_lt hk1 Nat.zero_lt_one)]

/-- Vanishing of `timeMarchingResidual` at $\mathbf{x}$ is equivalent to satisfying the
SOE-accelerated discrete fractional PDE at shifted level $t_{k-\theta}$. -/
theorem timeMarchingResidual_eq_zero_iff (G : NonuniformTimeGrid T K) (α : ℝ) (s ν : Fin Nq → ℝ)
    (spatialOp : ℝ → X → ℝ) (source : X → ℝ → ℝ) (frozen : ℕ → X → ℝ) (cand : X → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (x : X) :
    timeMarchingResidual G α s ν spatialOp source frozen cand k hk1 hkK x = 0 ↔
      fastAlikhanovCaputo G α s ν (timeMarchingCandidate frozen cand k x) k hk1 hkK +
        spatialOp (offsetParam α * frozen (k - 1) x + (1 - offsetParam α) * cand x) x =
      source x (G.shiftedTimeLevel (offsetParam α) k hk1 hkK) := by
  rw [timeMarchingResidual_def, sub_eq_zero, shiftedGridValue_def,
    timeMarchingCandidate_self, timeMarchingCandidate_of_lt _ _ (Nat.sub_lt hk1 Nat.zero_lt_one)]

/-- Stepwise mean-squared time-marching loss
$\mathcal{L}_M^k(\Theta) =
\frac{1}{N_x}\sum_{i=1}^{N_x} |\mathcal{R}_\Theta^{k-\theta}(\mathbf{x}_f^i)|^2$
from Section 2.6, built directly on `mseTerm`. -/
noncomputable def timeMarchingLoss {ιf : Type*} (G : NonuniformTimeGrid T K) (α : ℝ)
    (s ν : Fin Nq → ℝ) (spatialOp : ℝ → X → ℝ) (source : X → ℝ → ℝ)
    (frozen : ℕ → X → ℝ) (cand : X → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (Sf : Finset ιf) (xf : ιf → X) : ℝ :=
  mseTerm Sf (fun i ↦ timeMarchingResidual G α s ν spatialOp source frozen cand k hk1 hkK (xf i))

/-- Definitional unfolding of `timeMarchingLoss`. -/
theorem timeMarchingLoss_def {ιf : Type*} (G : NonuniformTimeGrid T K) (α : ℝ) (s ν : Fin Nq → ℝ)
    (spatialOp : ℝ → X → ℝ) (source : X → ℝ → ℝ) (frozen : ℕ → X → ℝ) (cand : X → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (Sf : Finset ιf) (xf : ιf → X) :
    timeMarchingLoss G α s ν spatialOp source frozen cand k hk1 hkK Sf xf =
      mseTerm Sf (fun i ↦
        timeMarchingResidual G α s ν spatialOp source frozen cand k hk1 hkK (xf i)) := rfl

/-- The stepwise time-marching loss $\mathcal{L}_M^k$ is always nonnegative. -/
theorem timeMarchingLoss_nonneg {ιf : Type*} (G : NonuniformTimeGrid T K) (α : ℝ) (s ν : Fin Nq → ℝ)
    (spatialOp : ℝ → X → ℝ) (source : X → ℝ → ℝ) (frozen : ℕ → X → ℝ) (cand : X → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (Sf : Finset ιf) (xf : ιf → X) :
    0 ≤ timeMarchingLoss G α s ν spatialOp source frozen cand k hk1 hkK Sf xf :=
  mseTerm_nonneg Sf _

/-- On a nonempty spatial collocation set, `timeMarchingLoss` vanishes if and only if the
candidate snapshot solves the SOE-accelerated discrete fractional PDE at every collocation point
at shifted time level $t_{k-\theta}$. -/
theorem timeMarchingLoss_eq_zero_iff {ιf : Type*} (G : NonuniformTimeGrid T K) (α : ℝ)
    (s ν : Fin Nq → ℝ) (spatialOp : ℝ → X → ℝ) (source : X → ℝ → ℝ)
    (frozen : ℕ → X → ℝ) (cand : X → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {Sf : Finset ιf} (hSf : Sf.Nonempty) (xf : ιf → X) :
    timeMarchingLoss G α s ν spatialOp source frozen cand k hk1 hkK Sf xf = 0 ↔
      ∀ i ∈ Sf,
        fastAlikhanovCaputo G α s ν (timeMarchingCandidate frozen cand k (xf i)) k hk1 hkK +
          spatialOp (offsetParam α * frozen (k - 1) (xf i) + (1 - offsetParam α) * cand (xf i))
            (xf i) =
        source (xf i) (G.shiftedTimeLevel (offsetParam α) k hk1 hkK) := by
  rw [timeMarchingLoss_def, mseTerm_eq_zero_iff hSf]
  exact forall₂_congr fun i _ ↦
    timeMarchingResidual_eq_zero_iff G α s ν spatialOp source frozen cand k hk1 hkK (xf i)

end TimeMarching

/-! ### 3. Peano Kernel Bounds and Lemma 2.3 (`\label{lemma23}`) -/

section PeanoAndLemma23

/-- Local Peano functional
$\mathcal{G}_{\mathrm{loc}}^k[v'''] = \frac{3}{2}\bigl(\int_{t_{k-1}}^{t_{k-1/2}}
(s - t_{k-1})^2 |v'''(s)|\,\mathrm{d}s + \tau_k \int_{t_{k-1/2}}^{t_k}
(t_k - s) |v'''(s)|\,\mathrm{d}s\bigr)$ for $1 \le k \le K$. -/
noncomputable def peanoLocBound {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (v3 : ℝ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) : ℝ :=
  let a := G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)
  let b := G.timeLevel k hkK
  (3 / 2 : ℝ) * ((∫ s in a..((a + b) / 2), (s - a) ^ 2 * |v3 s|) +
    G.localStep k hk1 hkK * ∫ s in ((a + b) / 2)..b, (b - s) * |v3 s|)

/-- Definitional unfolding of `peanoLocBound`. -/
theorem peanoLocBound_def {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (v3 : ℝ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    peanoLocBound G v3 k hk1 hkK =
      (3 / 2 : ℝ) *
        ((∫ s in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..
            ((G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK) + G.timeLevel k hkK) / 2),
            (s - G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) ^ 2 * |v3 s|) +
          G.localStep k hk1 hkK *
            ∫ s in ((G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK) + G.timeLevel k hkK) / 2)..
              (G.timeLevel k hkK), (G.timeLevel k hkK - s) * |v3 s|) := rfl

/-- Refined history Peano functional retaining the adjacent step-ratio weight
$\frac{\rho_i}{1 + \rho_i}$ on $[t_i, t_{i+1}]$:
$\mathcal{G}_{\mathrm{his,ref}}^i[v'''] = \frac{5}{2}\bigl(\int_{t_{i-1}}^{t_i}
(s - t_{i-1})^2 |v'''(s)|\,\mathrm{d}s + \frac{\rho_i}{1 + \rho_i} \int_{t_i}^{t_{i+1}}
(t_{i+1} - s)^2 |v'''(s)|\,\mathrm{d}s\bigr)$ for $1 \le i \le K - 1$. -/
noncomputable def peanoHisRefined {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (v3 : ℝ → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hiK : i + 1 ≤ K) : ℝ :=
  let hile : i ≤ K := Nat.le_of_succ_le hiK
  let a := G.timeLevel (i - 1) ((Nat.sub_le i 1).trans hile)
  let b := G.timeLevel i hile
  let c := G.timeLevel (i + 1) hiK
  let ρ := G.stepRatio i hi1 hiK
  (5 / 2 : ℝ) * ((∫ s in a..b, (s - a) ^ 2 * |v3 s|) +
    (ρ / (1 + ρ)) * ∫ s in b..c, (c - s) ^ 2 * |v3 s|)

/-- Definitional unfolding of `peanoHisRefined`. -/
theorem peanoHisRefined_def {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (v3 : ℝ → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hiK : i + 1 ≤ K) :
    peanoHisRefined G v3 i hi1 hiK =
      (5 / 2 : ℝ) *
        ((∫ s in (G.timeLevel (i - 1) ((Nat.sub_le i 1).trans (Nat.le_of_succ_le hiK)))..
            (G.timeLevel i (Nat.le_of_succ_le hiK)),
            (s - G.timeLevel (i - 1) ((Nat.sub_le i 1).trans (Nat.le_of_succ_le hiK))) ^ 2 *
              |v3 s|) +
          (G.stepRatio i hi1 hiK / (1 + G.stepRatio i hi1 hiK)) *
            ∫ s in (G.timeLevel i (Nat.le_of_succ_le hiK))..(G.timeLevel (i + 1) hiK),
              (G.timeLevel (i + 1) hiK - s) ^ 2 * |v3 s|) := rfl

/-- History Peano functional
$\mathcal{G}_{\mathrm{his}}^i[v'''] = \frac{5}{2}\bigl(\int_{t_{i-1}}^{t_i}
(s - t_{i-1})^2 |v'''(s)|\,\mathrm{d}s + \int_{t_i}^{t_{i+1}}
(t_{i+1} - s)^2 |v'''(s)|\,\mathrm{d}s\bigr)$ for $1 \le i \le K - 1$. -/
noncomputable def peanoHisBound {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (v3 : ℝ → ℝ) (i : ℕ) (_hi1 : 1 ≤ i) (hiK : i + 1 ≤ K) : ℝ :=
  let hile : i ≤ K := Nat.le_of_succ_le hiK
  let a := G.timeLevel (i - 1) ((Nat.sub_le i 1).trans hile)
  let b := G.timeLevel i hile
  let c := G.timeLevel (i + 1) hiK
  (5 / 2 : ℝ) * ((∫ s in a..b, (s - a) ^ 2 * |v3 s|) + ∫ s in b..c, (c - s) ^ 2 * |v3 s|)

/-- Definitional unfolding of `peanoHisBound`. -/
theorem peanoHisBound_def {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (v3 : ℝ → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hiK : i + 1 ≤ K) :
    peanoHisBound G v3 i hi1 hiK =
      (5 / 2 : ℝ) *
        ((∫ s in (G.timeLevel (i - 1) ((Nat.sub_le i 1).trans (Nat.le_of_succ_le hiK)))..
            (G.timeLevel i (Nat.le_of_succ_le hiK)),
            (s - G.timeLevel (i - 1) ((Nat.sub_le i 1).trans (Nat.le_of_succ_le hiK))) ^ 2 *
              |v3 s|) +
          ∫ s in (G.timeLevel i (Nat.le_of_succ_le hiK))..(G.timeLevel (i + 1) hiK),
            (G.timeLevel (i + 1) hiK - s) ^ 2 * |v3 s|) := rfl

/-- Nonnegativity of `peanoLocBound`. -/
theorem peanoLocBound_nonneg {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (v3 : ℝ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    0 ≤ peanoLocBound G v3 k hk1 hkK := by
  rw [peanoLocBound_def]
  have hab := G.timeLevel_mono ((Nat.sub_le k 1).trans hkK) hkK (Nat.sub_le k 1)
  have h1 := intervalIntegral.integral_nonneg (μ := volume)
    (a := G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))
    (b := (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK) + G.timeLevel k hkK) / 2)
    (f := fun s ↦ (s - G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) ^ 2 * |v3 s|)
    (by linarith) fun _ _ ↦ by positivity
  have h2 := intervalIntegral.integral_nonneg (μ := volume)
    (a := (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK) + G.timeLevel k hkK) / 2)
    (b := G.timeLevel k hkK) (f := fun s ↦ (G.timeLevel k hkK - s) * |v3 s|)
    (by linarith) fun _ hs ↦ mul_nonneg (sub_nonneg.mpr hs.2) (abs_nonneg _)
  have hτ := (G.localStep_pos k hk1 hkK).le; positivity

/-- Nonnegativity of `peanoHisRefined`. -/
theorem peanoHisRefined_nonneg {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (v3 : ℝ → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hiK : i + 1 ≤ K) :
    0 ≤ peanoHisRefined G v3 i hi1 hiK := by
  rw [peanoHisRefined_def]
  have hile : i ≤ K := Nat.le_of_succ_le hiK
  have h1 := intervalIntegral.integral_nonneg (μ := volume)
    (a := G.timeLevel (i - 1) ((Nat.sub_le i 1).trans hile))
    (b := G.timeLevel i hile)
    (f := fun s ↦ (s - G.timeLevel (i - 1) ((Nat.sub_le i 1).trans hile)) ^ 2 * |v3 s|)
    (G.timeLevel_mono _ _ (Nat.sub_le i 1)) fun _ _ ↦ by positivity
  have h2 := intervalIntegral.integral_nonneg (μ := volume) (a := G.timeLevel i hile)
    (b := G.timeLevel (i + 1) hiK) (f := fun s ↦ (G.timeLevel (i + 1) hiK - s) ^ 2 * |v3 s|)
    (G.timeLevel_mono _ _ (Nat.le_succ i)) fun _ _ ↦ by positivity
  have hρ := G.stepRatio_pos i hi1 hiK; positivity

/-- Comparison `peanoHisRefined ≤ peanoHisBound` since $\frac{\rho_i}{1 + \rho_i} \le 1$. -/
theorem peanoHisRefined_le_peanoHisBound {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (v3 : ℝ → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hiK : i + 1 ≤ K) :
    peanoHisRefined G v3 i hi1 hiK ≤ peanoHisBound G v3 i hi1 hiK := by
  rw [peanoHisRefined_def, peanoHisBound_def]
  have hρ := G.stepRatio_pos i hi1 hiK
  have hfrac : G.stepRatio i hi1 hiK / (1 + G.stepRatio i hi1 hiK) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  have h2 := intervalIntegral.integral_nonneg (μ := volume)
    (a := G.timeLevel i (Nat.le_of_succ_le hiK))
    (b := G.timeLevel (i + 1) hiK) (f := fun s ↦ (G.timeLevel (i + 1) hiK - s) ^ 2 * |v3 s|)
    (G.timeLevel_mono _ _ (Nat.le_succ i)) fun _ _ ↦ by positivity
  nlinarith

/-- First-order Taylor identity with integral remainder for `v'` on `[t, b] ⊆ (0, T]`. -/
theorem taylor2_left_deriv {T t b : ℝ} {v' v'' v3 : ℝ → ℝ}
    (ht0 : 0 < t) (htb : t ≤ b) (hbT : b ≤ T)
    (hv2 : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s)
    (hv3 : ∀ s ∈ Ioc 0 T, HasDerivAt v'' (v3 s) s) (hv3_cont : ContinuousOn v3 (Ioc 0 T)) :
    v' t = v' b + v'' b * (t - b) + ∫ ξ in t..b, (ξ - t) * v3 ξ := by
  have hsub : uIcc t b ⊆ Ioc 0 T := by
    rw [uIcc_of_le htb]; exact fun s hs ↦ ⟨ht0.trans_le hs.1, hs.2.trans hbT⟩
  have hv''_cont : ContinuousOn v'' (uIcc t b) :=
    fun s hs ↦ (hv3 s (hsub hs)).continuousAt.continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun ξ : ℝ ↦ ξ - t) (u' := fun _ : ℝ ↦ (1 : ℝ)) (v := v'') (v' := v3)
    (Continuous.continuousOn (by fun_prop)) hv''_cont
    (fun s _ ↦ by simpa using (hasDerivAt_id s).sub_const t)
    (fun s hs ↦ hv3 s (hsub (mem_Icc_of_Ioo hs)))
    continuousOn_const.intervalIntegrable (hv3_cont.mono hsub).intervalIntegrable
  have hftc : ∫ ξ in t..b, (1 : ℝ) * v'' ξ = v' b - v' t := by
    simpa only [one_mul] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hv2 s (hsub hs)) hv''_cont.intervalIntegrable
  rw [hibp, hftc]; ring

private lemma taylor2_val_of_pos {T t b : ℝ} {v v' v'' v3 : ℝ → ℝ}
    (ht : t ∈ Ioc 0 T) (hb : b ∈ Ioc 0 T)
    (hv1 : ∀ s ∈ Ioc 0 T, HasDerivAt v (v' s) s) (hv2 : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s)
    (hv3 : ∀ s ∈ Ioc 0 T, HasDerivAt v'' (v3 s) s) (hv3_cont : ContinuousOn v3 (Ioc 0 T)) :
    v t = v b + v' b * (t - b) + (1 / 2 : ℝ) * v'' b * (t - b) ^ 2 -
      (1 / 2 : ℝ) * ∫ ξ in t..b, (ξ - t) ^ 2 * v3 ξ := by
  have hsub : uIcc t b ⊆ Ioc 0 T := fun s hs ↦
    ⟨(lt_min ht.1 hb.1).trans_le hs.1, hs.2.trans (max_le ht.2 hb.2)⟩
  have hv'_cont : ContinuousOn v' (uIcc t b) :=
    fun s hs ↦ (hv2 s (hsub hs)).continuousAt.continuousWithinAt
  have hv''_cont : ContinuousOn v'' (uIcc t b) :=
    fun s hs ↦ (hv3 s (hsub hs)).continuousAt.continuousWithinAt
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun ξ : ℝ ↦ (ξ - t) ^ 2) (u' := fun ξ : ℝ ↦ 2 * (ξ - t)) (v := v'') (v' := v3)
    (Continuous.continuousOn (by fun_prop)) hv''_cont
    (fun s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x - t) 1 s := by simpa using (hasDerivAt_id s).sub_const t
      simpa [Function.comp_def] using (hasDerivAt_pow 2 (s - t)).comp s h1)
    (fun s hs ↦ hv3 s (hsub (mem_Icc_of_Ioo hs)))
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    (hv3_cont.mono hsub).intervalIntegrable
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun ξ : ℝ ↦ 2 * (ξ - t)) (u' := fun _ : ℝ ↦ (2 : ℝ)) (v := v') (v' := v'')
    (Continuous.continuousOn (by fun_prop)) hv'_cont
    (fun s _ ↦ by simpa using ((hasDerivAt_id s).sub_const t).const_mul 2)
    (fun s hs ↦ hv2 s (hsub (mem_Icc_of_Ioo hs)))
    continuousOn_const.intervalIntegrable hv''_cont.intervalIntegrable
  have hftc : ∫ ξ in t..b, (2 : ℝ) * v' ξ = 2 * (v b - v t) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hv1 s (hsub hs)) hv'_cont.intervalIntegrable]
  rw [hibp1, hibp2, hftc]; ring

/-- Integrability of $(ξ - a)^2 |v'''(ξ)|$ on `(a, b)` from
$\int_0^T s^2 |v'''(s)|\,ds < \infty$. -/
theorem integrableOn_sub_sq_mul_abs {T a b : ℝ} {v3 : ℝ → ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_int : IntervalIntegrable (fun s ↦ s ^ 2 * |v3 s|) volume 0 T) :
    IntegrableOn (fun ξ ↦ (ξ - a) ^ 2 * |v3 ξ|) (Ioo a b) := by
  have hdom0 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le
    (ha0.trans (hab.trans hbT))).mp hv3_int).mono_set (Ioo_subset_Ioo ha0 hbT)
  refine hdom0.mono' (((Continuous.continuousOn (by fun_prop)).mul
    (hv3_cont.mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc ha0 hbT))).abs)
    |>.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hξ.1]) (abs_nonneg _)

/-- Second-order Taylor expansion at the left endpoint $a \ge 0$ with integral remainder. -/
theorem taylor2_left_val {T a b : ℝ} {v v' v'' v3 : ℝ → ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hbT : b ≤ T) (hv_cont : ContinuousOn v (Icc 0 T))
    (hv1 : ∀ s ∈ Ioc 0 T, HasDerivAt v (v' s) s) (hv2 : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s)
    (hv3 : ∀ s ∈ Ioc 0 T, HasDerivAt v'' (v3 s) s) (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_int : IntervalIntegrable (fun s ↦ s ^ 2 * |v3 s|) volume 0 T) :
    v a = v b + v' b * (a - b) + (1 / 2 : ℝ) * v'' b * (a - b) ^ 2 -
      (1 / 2 : ℝ) * ∫ ξ in a..b, (ξ - a) ^ 2 * v3 ξ := by
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · have hdom : IntegrableOn (fun ξ ↦ ξ ^ 2 * |v3 ξ|) (Ioo 0 b) := by
      simpa using integrableOn_sub_sq_mul_abs le_rfl hab.le hbT hv3_cont hv3_int
    let F : ℝ → ℝ → ℝ := fun t ξ ↦ (Ioo t b).indicator (fun ξ ↦ (ξ - t) ^ 2 * v3 ξ) ξ
    have htend : Tendsto (fun t ↦ ∫ ξ in Ioo 0 b, F t ξ) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ ξ in Ioo 0 b, (ξ - 0) ^ 2 * v3 ξ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ξ ^ 2 * |v3 ξ|) ?_ ?_ hdom ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        exact (((Continuous.continuousOn (by fun_prop)).mul (hv3_cont.mono
          (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hbT))))
          |>.aestronglyMeasurable measurableSet_Ioo).indicator measurableSet_Ioo
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
        by_cases hm : ξ ∈ Ioo t b
        · simp only [F, indicator_of_mem hm, Real.norm_eq_abs, abs_mul, abs_pow,
            abs_of_pos (sub_pos.mpr hm.1)]
          exact mul_le_mul_of_nonneg_right (by nlinarith [hm.1]) (abs_nonneg _)
        · simp only [F, indicator_of_notMem hm, norm_zero]; positivity
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
        refine ((by fun_prop : Continuous fun t : ℝ ↦ (ξ - t) ^ 2 * v3 ξ).continuousAt.tendsto
          |>.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hξ.1] with t ht
        simp only [F, indicator_of_mem (show ξ ∈ Ioo t b from ⟨ht.2, hξ.2⟩)]
    have hev : (fun t ↦ v t) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t ↦ v b + v' b * (t - b) + (1 / 2 : ℝ) * v'' b * (t - b) ^ 2 -
          (1 / 2 : ℝ) * ∫ ξ in Ioo 0 b, F t ξ := by
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      rw [taylor2_val_of_pos ⟨ht.1, ht.2.le.trans hbT⟩ ⟨hab, hbT⟩ hv1 hv2 hv3 hv3_cont,
        intervalIntegral.integral_of_le ht.2.le, integral_Ioc_eq_integral_Ioo]
      dsimp only [F]; rw [integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left ht.1.le)]
    have hlhs : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (v 0)) :=
      (hv_cont 0 ⟨le_rfl, hab.le.trans hbT⟩).mono_left
        (nhdsWithin_le_iff.mpr
          (mem_of_superset (Ioo_mem_nhdsGT (hab.trans_le hbT)) Ioo_subset_Icc_self))
    have hrhs := ((by fun_prop : Continuous fun t : ℝ ↦
        v b + v' b * (t - b) + (1 / 2 : ℝ) * v'' b * (t - b) ^ 2).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).sub (htend.const_mul (1 / 2 : ℝ))
    rw [tendsto_nhds_unique (hlhs.congr' hev) hrhs,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  · exact taylor2_val_of_pos ⟨ha_pos, hab.le.trans hbT⟩ ⟨ha_pos.trans hab, hbT⟩
      hv1 hv2 hv3 hv3_cont

/-- Second-order Taylor expansion with right-endpoint integral remainder. -/
theorem taylor2_right_val {T b c : ℝ} {v v' v'' v3 : ℝ → ℝ}
    (hb0 : 0 < b) (hbc : b ≤ c) (hcT : c ≤ T)
    (hv1 : ∀ s ∈ Ioc 0 T, HasDerivAt v (v' s) s) (hv2 : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s)
    (hv3 : ∀ s ∈ Ioc 0 T, HasDerivAt v'' (v3 s) s) (hv3_cont : ContinuousOn v3 (Ioc 0 T)) :
    v c = v b + v' b * (c - b) + (1 / 2 : ℝ) * v'' b * (c - b) ^ 2 +
      (1 / 2 : ℝ) * ∫ ξ in b..c, (c - ξ) ^ 2 * v3 ξ := by
  rw [taylor2_val_of_pos ⟨hb0.trans_le hbc, hcT⟩ ⟨hb0, hbc.trans hcT⟩ hv1 hv2 hv3 hv3_cont,
    intervalIntegral.integral_symm b c,
    intervalIntegral.integral_congr (g := fun ξ ↦ (c - ξ) ^ 2 * v3 ξ) fun _ _ ↦ by ring]; ring

/-- Triangular Fubini exchange $\int_a^{t^*} g(s) \int_s^b (\xi - s) v'''(\xi)\,d\xi\,ds =
\int_a^b (\int_a^{\min(\xi, t^*)} g(s)(\xi - s)\,ds) v'''(\xi)\,d\xi$. -/
theorem fubini_triangle_integral {a tStar b M : ℝ} {g v3 : ℝ → ℝ}
    (hat : a < tStar) (htb : tStar ≤ b)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo a tStar)))
    (hg_nn : ∀ s ∈ Ioo a tStar, 0 ≤ g s) (hv3_cont : ContinuousOn v3 (Ioc a b))
    (hdom : IntegrableOn (fun ξ ↦ (ξ - a) ^ 2 * |v3 ξ|) (Ioo a b))
    (hK_int : ∀ ξ ∈ Ioo a b, IntegrableOn (fun s ↦ g s * (ξ - s)) (Ioo a (min ξ tStar)))
    (hK_bound : ∀ ξ ∈ Ioo a b, (∫ s in Ioo a (min ξ tStar), g s * (ξ - s)) ≤ M * (ξ - a) ^ 2) :
    IntervalIntegrable (fun s ↦ g s * ∫ ξ in s..b, (ξ - s) * v3 ξ) volume a tStar ∧
      IntervalIntegrable (fun ξ ↦ (∫ s in a..(min ξ tStar), g s * (ξ - s)) * v3 ξ) volume a b ∧
      ∫ s in a..tStar, g s * (∫ ξ in s..b, (ξ - s) * v3 ξ) =
        ∫ ξ in a..b, (∫ s in a..(min ξ tStar), g s * (ξ - s)) * v3 ξ := by
  let μ1 : Measure ℝ := volume.restrict (Ioo a tStar)
  let μ2 : Measure ℝ := volume.restrict (Ioo a b)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  let K : ℝ × ℝ → ℝ := S.indicator fun p ↦ g p.1 * ((p.2 - p.1) * v3 p.2)
  have hK_meas : AEStronglyMeasurable K (μ1.prod μ2) :=
    (hg_meas.comp_fst.mul ((continuous_snd.sub continuous_fst).aestronglyMeasurable.mul
      ((hv3_cont.mono Ioo_subset_Ioc_self).aestronglyMeasurable measurableSet_Ioo).comp_snd))
      |>.indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hK_meas_swap : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.swap) (μ2.prod μ1) :=
    hK_meas.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  have hK_sξ : ∀ ξ ∈ Ioo a b, ∀ s ∈ Ioo a tStar,
      K (s, ξ) = (Ioo a (min ξ tStar)).indicator (fun s ↦ (g s * (ξ - s)) * v3 ξ) s := by
    intro ξ _ s hs; by_cases hsξ : s < ξ
    · simp only [K, indicator_of_mem (show (s, ξ) ∈ S from hsξ),
        indicator_of_mem (show s ∈ Ioo a (min ξ tStar) from ⟨hs.1, lt_min hsξ hs.2⟩)]; ring
    · simp [K, S, hsξ, show s ∉ Ioo a (min ξ tStar) from fun h ↦
        hsξ (lt_of_lt_of_le h.2 (min_le_left _ _))]
  have hK_ss : ∀ s ∈ Ioo a tStar, ∀ ξ ∈ Ioo a b,
      K (s, ξ) = (Ioo s b).indicator (fun ξ ↦ g s * ((ξ - s) * v3 ξ)) ξ := fun s _ ξ hξ ↦ by
    by_cases hsξ : s < ξ
    · simp [K, S, hsξ, indicator_of_mem (show ξ ∈ Ioo s b from ⟨hsξ, hξ.2⟩)]
    · simp [K, S, hsξ, show ξ ∉ Ioo s b from fun h ↦ hsξ h.1]
  have hK_int_swap : Integrable (fun p : ℝ × ℝ ↦ K p.swap) (μ2.prod μ1) := by
    rw [integrable_prod_iff hK_meas_swap]; refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
      have hint : Integrable
          ((Ioo a (min ξ tStar)).indicator (fun s ↦ (g s * (ξ - s)) * v3 ξ)) μ1 := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right (min_le_right _ _))]
        exact (hK_int ξ hξ).mul_const (v3 ξ)
      exact hint.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact (hK_sξ ξ hξ s hs).symm)
    · refine (hdom.const_mul M).mono' hK_meas_swap.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp only [Prod.swap_prod_mk]
      have hnorm : ∫ s, ‖K (s, ξ)‖ ∂μ1 = (∫ s in Ioo a (min ξ tStar), g s * (ξ - s)) * |v3 ξ| := by
        rw [show ∫ s, ‖K (s, ξ)‖ ∂μ1 =
            ∫ s, (Ioo a (min ξ tStar)).indicator (fun s ↦ (g s * (ξ - s)) * |v3 ξ|) s ∂μ1 from
          integral_congr_ae (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            rw [hK_sξ ξ hξ s hs, norm_indicator_eq_indicator_norm]
            by_cases hm : s ∈ Ioo a (min ξ tStar)
            · simp [indicator_of_mem hm, Real.norm_eq_abs, abs_of_nonneg (hg_nn s hs),
                abs_of_pos (sub_pos.mpr (lt_of_lt_of_le hm.2 (min_le_left _ _)))]
            · simp [indicator_of_notMem hm])]
        rw [integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right (min_le_right _ _)),
          integral_mul_const]
      rw [hnorm]
      exact (mul_le_mul_of_nonneg_right (hK_bound ξ hξ) (abs_nonneg _)).trans_eq (by ring)
  have hK_prod : Integrable K (μ1.prod μ2) := hK_int_swap.swap
  have hlhs : ∀ s ∈ Ioo a tStar,
      ∫ ξ, K (s, ξ) ∂μ2 = g s * ∫ ξ in s..b, (ξ - s) * v3 ξ := fun s hs ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioo (hK_ss s hs), integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le), integral_const_mul,
      intervalIntegral.integral_of_le (hs.2.le.trans htb), integral_Ioc_eq_integral_Ioo]
  have hrhs : ∀ ξ ∈ Ioo a b,
      ∫ s, K (s, ξ) ∂μ1 = (∫ s in a..(min ξ tStar), g s * (ξ - s)) * v3 ξ := fun ξ hξ ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioo (hK_sξ ξ hξ), integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right (min_le_right _ _)),
      integral_mul_const, intervalIntegral.integral_of_le (le_min hξ.1.le hat.le),
      integral_Ioc_eq_integral_Ioo]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mpr
    (hK_prod.integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hlhs s hs)),
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hat.le.trans htb)).mpr
    (hK_prod.integral_prod_right.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ; exact hrhs ξ hξ)), ?_⟩
  rw [intervalIntegral.integral_of_le hat.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (hat.le.trans htb), integral_Ioc_eq_integral_Ioo,
    ← setIntegral_congr_fun measurableSet_Ioo hlhs,
    integral_integral_swap (f := fun s ξ ↦ K (s, ξ)) hK_prod]
  exact setIntegral_congr_fun measurableSet_Ioo hrhs

/-- Antiderivative $s \mapsto -(\xi - s)^2 / 2$ of $s \mapsto \xi - s$. -/
theorem hasDerivAt_neg_sub_sq_div_two (ξ s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -((ξ - x) ^ 2) / 2) (ξ - s) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ ξ - x) (-1) s := by simpa using (hasDerivAt_id s).const_sub ξ
  have h2 : HasDerivAt (fun x : ℝ ↦ -((ξ - x) ^ 2) / 2) (-(2 * (ξ - s) ^ 1 * -1) / 2) s :=
    (((hasDerivAt_pow 2 (ξ - s)).comp s h1).neg).div_const 2
  convert h2 using 1; ring

/-- Integrability of $|v'|$ on $[0, T]$ from $\int_0^T s^2 |v'''(s)|\,ds < \infty$. -/
theorem intervalIntegrable_abs_deriv_of_v3 {T : ℝ} {v' v'' v3 : ℝ → ℝ} (hT : 0 < T)
    (hv2 : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s) (hv3 : ∀ s ∈ Ioc 0 T, HasDerivAt v'' (v3 s) s)
    (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_int : IntervalIntegrable (fun s ↦ s ^ 2 * |v3 s|) volume 0 T) :
    IntervalIntegrable (fun s ↦ |v' s|) volume 0 T := by
  have hdom : IntegrableOn (fun ξ ↦ (ξ - 0) ^ 2 * |(|v3 ξ|)|) (Ioo 0 T) := by
    simpa [abs_abs] using integrableOn_sub_sq_mul_abs le_rfl hT.le le_rfl hv3_cont hv3_int
  have hfub := fubini_triangle_integral (a := 0) (tStar := T) (b := T) (M := 1)
    (g := fun _ ↦ (1 : ℝ)) (v3 := fun ξ ↦ |v3 ξ|) hT le_rfl aestronglyMeasurable_const
    (fun _ _ ↦ zero_le_one) hv3_cont.abs hdom
    (fun _ _ ↦
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (fun ξ hξ ↦ by
      rw [min_eq_left hξ.2.le, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hξ.1.le]
      have hF : ∫ s in (0 : ℝ)..ξ, (1 : ℝ) * (ξ - s) = ξ ^ 2 / 2 := by
        simp only [one_mul]; rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hasDerivAt_neg_sub_sq_div_two ξ s)
          (Continuous.continuousOn (by fun_prop)).intervalIntegrable]; ring
      rw [hF, sub_zero]; nlinarith [sq_nonneg ξ])
  have hint_tri : IntegrableOn (fun s ↦ ∫ ξ in s..T, (ξ - s) * |v3 ξ|) (Ioo 0 T) := by
    simpa only [one_mul] using (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hfub.1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
  refine ((integrableOn_const (C := |v' T| + |v'' T| * T) (hs := measure_Ioo_lt_top.ne)).add
    hint_tri).mono' ((show ContinuousOn v' (Ioo 0 T) from fun s hs ↦
      (hv2 s (Ioo_subset_Ioc_self hs)).continuousAt.continuousWithinAt).abs.aestronglyMeasurable
      measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_abs, taylor2_left_deriv hs.1 hs.2.le le_rfl hv2 hv3 hv3_cont]
  have hint_abs : |∫ ξ in s..T, (ξ - s) * v3 ξ| ≤ ∫ ξ in s..T, (ξ - s) * |v3 ξ| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hs.2.le (ae_of_all _ fun ξ hξ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sub_pos.mpr hξ.1)])
      (((Continuous.continuousOn (by fun_prop)).mul (hv3_cont.mono fun ξ (hξ : ξ ∈ Icc s T) ↦
        ⟨hs.1.trans_le hξ.1, hξ.2⟩).abs).intervalIntegrable_of_Icc hs.2.le)
  have hst : |s - T| ≤ T := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs.2)]; linarith [hs.1]
  have hlin : |v' T + v'' T * (s - T)| ≤ |v' T| + |v'' T| * T :=
    (abs_add_le _ _).trans (by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left hst (abs_nonneg (v'' T))])
  exact (abs_add_le _ _).trans (add_le_add hlin hint_abs)

private lemma integral_shiftedKernel_mul_sub_mid_eq_zero {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    ∫ s in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..
        (G.shiftedTimeLevel (offsetParam α) k hk1 hkK),
        shiftedKernel G α k hk1 hkK s *
          (s - (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK) + G.timeLevel k hkK) / 2) = 0 := by
  let a := G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)
  let b := G.timeLevel k hkK
  let tStar := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
  let τ := G.localStep k hk1 hkK
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 - α := by linarith
  have hτ_pos := G.localStep_pos k hk1 hkK
  have hts : tStar - a = (1 - α / 2) * τ := by
    rw [show tStar - a = (1 - offsetParam α) * τ from G.shiftedTimeLevel_sub_eq _ k hk1 hkK,
      offsetParam_def]
  have hts_pos : 0 < tStar - a := by rw [hts]; nlinarith
  have htm : tStar - (a + b) / 2 = ((1 - α) / 2) * τ := by
    have : τ = b - a := G.localStep_def k hk1 hkK; linarith
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ rlKernel (1 - α) u * ((tStar - (a + b) / 2) - u)) tStar (a := a) (b := tStar)
  simp only [sub_self] at hcomp
  have hfold : (∫ s in a..tStar, shiftedKernel G α k hk1 hkK s * (s - (a + b) / 2)) =
      ∫ u in (0 : ℝ)..(tStar - a),
        (((tStar - (a + b) / 2) / Real.Gamma (1 - α)) * u ^ (-α) -
          (1 / Real.Gamma (1 - α)) * u ^ (1 - α)) := by
    rw [intervalIntegral.integral_congr (g := fun s ↦
      rlKernel (1 - α) (tStar - s) * ((tStar - (a + b) / 2) - (tStar - s)))
      (fun _ _ ↦ by rw [shiftedKernel_def]; ring), hcomp]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hts_pos.le] at hu; rw [rlKernel_def, show (1 - α : ℝ) - 1 = -α by ring]
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · simp [Real.zero_rpow h1α.ne', Real.zero_rpow (neg_ne_zero.mpr hα0.ne')]
    · have hp : u ^ (-α) * u = u ^ (1 - α) := by
        rw [← Real.rpow_add_one hu_pos.ne', show -α + 1 = 1 - α by ring]
      rw [← hp]; ring
  rw [hfold, intervalIntegral.integral_sub
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
    show (-α + 1 : ℝ) = 1 - α by ring, show (1 - α + 1 : ℝ) = 2 - α by ring,
    Real.zero_rpow h1α.ne', Real.zero_rpow h2α.ne', sub_zero, sub_zero,
    show (tStar - a) ^ (2 - α) = (tStar - a) ^ (1 - α) * (tStar - a) by
      rw [← Real.rpow_add_one hts_pos.ne', show (1 - α) + 1 = 2 - α by ring], hts, htm]
  field_simp [(Real.Gamma_pos_of_pos h1α).ne', h1α.ne', h2α.ne']; ring

private lemma shiftedKernel_mid_le_two_mul_alikhanovA {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    shiftedKernel G α k hk1 hkK
        ((G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK) + G.timeLevel k hkK) / 2) ≤
      2 * alikhanovA G α k k hk1 hkK hk1 le_rfl := by
  let τ := G.localStep k hk1 hkK
  have hτ_pos := G.localStep_pos k hk1 hkK
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show (2 - α : ℝ) = (1 - α) + 1 by ring, Real.Gamma_add_one h1α.ne']
  have htm : G.shiftedTimeLevel (offsetParam α) k hk1 hkK -
      (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK) + G.timeLevel k hkK) / 2 =
      ((1 - α) / 2) * τ := by
    have hθ := offsetParam_def α
    have h1 := G.shiftedTimeLevel_sub_eq (offsetParam α) k hk1 hkK
    have h1' : G.shiftedTimeLevel (offsetParam α) k hk1 hkK -
        G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK) = (1 - α / 2) * τ := by
      rw [h1, hθ]
    have h2 := G.localStep_def k hk1 hkK; linarith
  rw [shiftedKernel_def, rlKernel_def, htm, show (1 - α : ℝ) - 1 = -α by ring,
    Real.mul_rpow (by positivity) hτ_pos.le, alikhanovA_zero_eq G hα0 hα1 k hk1 hkK, hG]
  have hprod : ((1 - α) / 2) ^ (-α) * (1 - α) ≤ 2 * (1 - α / 2) ^ (1 - α) := by
    rw [Real.div_rpow h1α.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
      mul_comm ((1 - α) ^ (-α)), mul_assoc, ← Real.rpow_add_one h1α.ne',
      show -α + 1 = 1 - α by ring]
    exact mul_le_mul
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1.le)
      (Real.rpow_le_rpow h1α.le (by linarith) h1α.le) (Real.rpow_nonneg h1α.le _) zero_le_two
  have hmul : ((1 - α) / 2) ^ (-α) * τ ^ (-α) / Real.Gamma (1 - α) =
      (((1 - α) / 2) ^ (-α) * (1 - α)) * τ ^ (-α) / ((1 - α) * Real.Gamma (1 - α)) := by
    field_simp [h1α.ne', (Real.Gamma_pos_of_pos h1α).ne']
  rw [hmul, ← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hτ_pos.le _))
    (mul_nonneg h1α.le (Real.Gamma_pos_of_pos h1α).le)

private lemma alikhanovA_diag_le_alikhanovKernel {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    alikhanovA G α k k hk1 hkK hk1 le_rfl ≤ alikhanovKernel G α k k hk1 hkK hk1 le_rfl := by
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · rw [alikhanovKernel_one G α hkK]
  · rw [alikhanovKernel_diag G α k hk2 hkK]
    exact le_add_of_nonneg_right (mul_nonneg (G.stepRatio_pos (k - 1) (by omega) (by omega)).le
      (alikhanovB_pos G hα0 hα1 k (k - 1) hk1 hkK (by omega) (by omega)).le)

/-- Local Peano consistency bound on $[t_{k-1}, t_{k-\theta}]$: for $0 < \alpha < 1$,
$1 \le k \le K$, and $v \in C([0, T]) \cap C^3((0, T])$ with $\int_0^T s^2 |v'''(s)|\,\mathrm{d}s
< \infty$,
$\bigl|\int_{t_{k-1}}^{t_{k-\theta}} \omega_{1-\alpha}(t_{k-\theta} - s)
(v'(s) - \nabla_\tau v^k / \tau_k)\,\mathrm{d}s\bigr| \le
\mathcal{D}^{(0,k)} \mathcal{G}_{\mathrm{loc}}^k[v''']$. -/
theorem peano_local_bound {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {v v' v'' v3 : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv1 : ∀ s ∈ Ioc 0 T, HasDerivAt v (v' s) s) (hv2 : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s)
    (hv3 : ∀ s ∈ Ioc 0 T, HasDerivAt v'' (v3 s) s) (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_int : IntervalIntegrable (fun s ↦ s ^ 2 * |v3 s|) volume 0 T)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    |∫ s in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..
        (G.shiftedTimeLevel (offsetParam α) k hk1 hkK),
        shiftedKernel G α k hk1 hkK s *
          (v' s - (v (G.timeLevel k hkK) -
            v (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))) / G.localStep k hk1 hkK)| ≤
      alikhanovKernel G α k k hk1 hkK hk1 le_rfl * peanoLocBound G v3 k hk1 hkK := by
  let a := G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)
  let b := G.timeLevel k hkK
  let m := (a + b) / 2
  let tStar := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
  let τ := G.localStep k hk1 hkK
  let g := shiftedKernel G α k hk1 hkK
  let A0 := alikhanovA G α k k hk1 hkK hk1 le_rfl
  have ha0 : 0 ≤ a := G.timeLevel_nonneg _ _
  have hab : a < b := G.timeLevel_strictMono _ _ (Nat.sub_lt hk1 Nat.zero_lt_one)
  have hbT : b ≤ T := G.timeLevel_le_T k hkK
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hat : a < tStar :=
    G.timeLevel_pred_lt_shiftedTimeLevel (offsetParam α) k hk1 hkK (offsetParam_lt_one hα1)
  have htb : tStar < b :=
    G.shiftedTimeLevel_lt_timeLevel (offsetParam α) k hk1 hkK (offsetParam_pos hα0)
  have hτ_pos : 0 < τ := G.localStep_pos k hk1 hkK
  have hτ_eq : τ = b - a := G.localStep_def k hk1 hkK
  have hmt : m < tStar := by
    have hθ := offsetParam_def α
    have h1 := G.shiftedTimeLevel_sub_eq (offsetParam α) k hk1 hkK
    have h2 : (1 - offsetParam α) * τ = (1 - α / 2) * τ := by rw [hθ]
    dsimp [m]; nlinarith
  have hA0_pos : 0 < A0 := alikhanovA_pos G hα1 k k hk1 hkK hk1 le_rfl
  have hg_int := intervalIntegrable_shiftedKernel G hα1 k hk1 hkK hat.le le_rfl
  have hA0_int : ∫ s in a..tStar, g s = τ * A0 := by
    have hA0_eq : A0 = (1 / τ) * ∫ s in a..tStar, g s := by
      dsimp only [A0, τ, a, b, tStar, g]; rw [alikhanovA_def, min_eq_right htb.le]
    rw [hA0_eq]; field_simp [hτ_pos.ne']
  have hdom := integrableOn_sub_sq_mul_abs ha0 hab.le hbT hv3_cont hv3_int
  have hgm := shiftedKernel_mid_le_two_mul_alikhanovA G hα0 hα1 k hk1 hkK
  have hg_sub : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ tStar → IntervalIntegrable g volume u v :=
    fun hau huv hvt ↦ hg_int.mono_set (by
      rw [uIcc_of_le huv, uIcc_of_le hat.le]; exact Icc_subset_Icc hau hvt)
  have hK_le_m : ∀ ξ ∈ Icc a m, ∫ s in a..ξ, g s * (ξ - s) ≤ A0 * (ξ - a) ^ 2 := fun ξ hξ ↦ by
    have hle : ∫ s in a..ξ, g s * (ξ - s) ≤ ∫ s in a..ξ, g m * (ξ - s) :=
      intervalIntegral.integral_mono_on hξ.1
        ((hg_sub le_rfl hξ.1 (hξ.2.trans hmt.le)).mul_continuousOn
          (Continuous.continuousOn (by fun_prop)))
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable fun s hs ↦
        mul_le_mul_of_nonneg_right ((shiftedKernel_strictMonoOn_Iio G hα0 hα1 k hk1 hkK).monotoneOn
          ((hs.2.trans hξ.2).trans_lt hmt) hmt (hs.2.trans hξ.2)) (sub_nonneg.mpr hs.2)
    have hlin : ∫ s in a..ξ, g m * (ξ - s) = g m * ((ξ - a) ^ 2 / 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_neg_sub_sq_div_two ξ s)
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable]; ring
    rw [hlin] at hle
    linarith [mul_le_mul_of_nonneg_right hgm (by positivity : 0 ≤ (ξ - a) ^ 2 / 2)]
  have hK_ub : ∀ ξ ∈ Ioo a b, ∫ s in Ioo a (min ξ tStar), g s * (ξ - s) ≤ 4 * A0 * (ξ - a) ^ 2 := by
    intro ξ hξ
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_min hξ.1.le hat.le)]
    rcases le_or_gt ξ m with hξm | hmξ
    · rw [min_eq_left (hξm.trans hmt.le)]
      linarith [hK_le_m ξ ⟨hξ.1.le, hξm⟩, mul_nonneg hA0_pos.le (sq_nonneg (ξ - a))]
    · have hmono : ∫ s in a..(min ξ tStar), g s * (ξ - s) ≤ (∫ s in a..(min ξ tStar), g s) * τ := by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_mono_on (le_min hξ.1.le hat.le)
          ((hg_sub le_rfl (le_min hξ.1.le hat.le) (min_le_right _ _)).mul_continuousOn
            (Continuous.continuousOn (by fun_prop)))
          ((hg_sub le_rfl (le_min hξ.1.le hat.le) (min_le_right _ _)).mul_const τ) fun s hs ↦
          mul_le_mul_of_nonneg_left (by linarith [hs.1, hξ.2, hτ_eq])
            (shiftedKernel_nonneg G hα1 k hk1 hkK (hs.2.trans (min_le_right _ _)))
      have hmono2 : ∫ s in a..(min ξ tStar), g s ≤ ∫ s in a..tStar, g s :=
        intervalIntegral.integral_mono_interval le_rfl (le_min hξ.1.le hat.le) (min_le_right _ _)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              exact shiftedKernel_nonneg G hα1 k hk1 hkK hs.2) hg_int
      have hsq : τ ^ 2 ≤ 4 * (ξ - a) ^ 2 := by dsimp [m] at hmξ; nlinarith [hτ_eq]
      nlinarith [mul_le_mul_of_nonneg_right hmono2 hτ_pos.le, hA0_int]
  have hfub := fubini_triangle_integral (g := g) (v3 := v3) hat htb.le
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mp hg_int).aestronglyMeasurable
    (fun s hs ↦ shiftedKernel_nonneg G hα1 k hk1 hkK hs.2.le)
    (hv3_cont.mono fun s hs ↦ ⟨ha0.trans_lt hs.1, hs.2.trans hbT⟩) hdom
    (fun ξ hξ ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_min hξ.1.le hat.le)).mp
      ((hg_sub le_rfl (le_min hξ.1.le hat.le) (min_le_right _ _)).mul_continuousOn
        (Continuous.continuousOn (by fun_prop)))) hK_ub
  have hdiff_val : (v b - v a) / τ =
      v' b - (1 / 2 : ℝ) * v'' b * τ + (1 / (2 * τ)) * ∫ ξ in a..b, (ξ - a) ^ 2 * v3 ξ := by
    have hnum : v b - v a =
        v' b * τ - (1 / 2 : ℝ) * v'' b * τ ^ 2 + (1 / 2 : ℝ) * ∫ ξ in a..b, (ξ - a) ^ 2 * v3 ξ := by
      rw [taylor2_left_val ha0 hab hbT hv_cont hv1 hv2 hv3 hv3_cont hv3_int, hτ_eq]; ring
    rw [hnum]; field_simp [hτ_pos.ne']
  let Kloc : ℝ → ℝ := fun ξ ↦
    (∫ s in a..(min ξ tStar), g s * (ξ - s)) - (1 / 2 : ℝ) * A0 * (ξ - a) ^ 2
  have hi_K2 : IntervalIntegrable (fun ξ ↦ ((1 / 2 : ℝ) * A0 * (ξ - a) ^ 2) * v3 ξ) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    refine (hdom.const_mul ((1 / 2 : ℝ) * A0)).mono' (((Continuous.continuousOn (by fun_prop)).mul
      (hv3_cont.mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc ha0 hbT)))).aestronglyMeasurable
      measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]; ring_nf; exact le_rfl
  have hi_Kloc : IntervalIntegrable (fun ξ ↦ Kloc ξ * v3 ξ) volume a b := by
    simpa [Kloc, sub_mul] using hfub.2.1.sub hi_K2
  have hEq_int :
      (∫ s in a..tStar, g s * (v' s - (v b - v a) / τ)) = ∫ ξ in a..b, Kloc ξ * v3 ξ := by
    have h1 : (∫ s in a..tStar, g s * (v' s - (v b - v a) / τ)) =
        ∫ s in a..tStar, (v'' b * (g s * (s - m)) + g s * (∫ ξ in s..b, (ξ - s) * v3 ξ) -
          g s * ((1 / (2 * τ)) * ∫ ξ in a..b, (ξ - a) ^ 2 * v3 ξ)) := by
      rw [intervalIntegral.integral_of_le hat.le, intervalIntegral.integral_of_le hat.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [taylor2_left_deriv (ha0.trans_lt hs.1) (hs.2.trans htb).le hbT hv2 hv3 hv3_cont,
        hdiff_val]
      have hsm : s - b + (1 / 2 : ℝ) * τ = s - m := by dsimp [m]; rw [hτ_eq]; ring
      linear_combination g s * v'' b * hsm
    have hi_mid : IntervalIntegrable (fun s ↦ v'' b * (g s * (s - m))) volume a tStar :=
      (hg_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))).const_mul _
    rw [h1, intervalIntegral.integral_sub (hi_mid.add hfub.1) (hg_int.mul_const _),
      intervalIntegral.integral_add hi_mid hfub.1, intervalIntegral.integral_const_mul,
      integral_shiftedKernel_mul_sub_mid_eq_zero G hα0 hα1 k hk1 hkK, mul_zero, zero_add,
      hfub.2.2, intervalIntegral.integral_mul_const, hA0_int]
    have hc : (τ * A0) * ((1 / (2 * τ)) * ∫ ξ in a..b, (ξ - a) ^ 2 * v3 ξ) =
        ∫ ξ in a..b, ((1 / 2 : ℝ) * A0 * (ξ - a) ^ 2) * v3 ξ := by
      rw [← mul_assoc, show (τ * A0) * (1 / (2 * τ)) = (1 / 2 : ℝ) * A0 by field_simp [hτ_pos.ne'],
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hc, ← intervalIntegral.integral_sub hfub.2.1 hi_K2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [Kloc]; ring
  have hKloc_am : ∀ ξ ∈ Ioc a m, |Kloc ξ| ≤ A0 * (ξ - a) ^ 2 := fun ξ hξ ↦ by
    dsimp [Kloc]; rw [min_eq_left (hξ.2.trans hmt.le)]
    have hnn : 0 ≤ ∫ s in a..ξ, g s * (ξ - s) := intervalIntegral.integral_nonneg hξ.1.le fun s hs ↦
      mul_nonneg (shiftedKernel_nonneg G hα1 k hk1 hkK ((hs.2.trans hξ.2).trans hmt.le))
        (sub_nonneg.mpr hs.2)
    have hpos : 0 ≤ (1 / 2 : ℝ) * A0 * (ξ - a) ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith [hK_le_m ξ ⟨hξ.1.le, hξ.2⟩]
  have hKloc_mb : ∀ ξ ∈ Ioc m b, |Kloc ξ| ≤ A0 * τ * (b - ξ) := fun ξ hξ ↦ by
    have hfull : ∫ s in a..tStar, g s * (ξ - s) = A0 * τ * (ξ - m) := by
      rw [show (fun s ↦ g s * (ξ - s)) = fun s ↦ (ξ - m) * g s - g s * (s - m) by ext s; ring,
        intervalIntegral.integral_sub (hg_int.const_mul _)
          (hg_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))),
        intervalIntegral.integral_const_mul, hA0_int,
        integral_shiftedKernel_mul_sub_mid_eq_zero G hα0 hα1 k hk1 hkK, sub_zero]; ring
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (f := fun s ↦ g s * (ξ - s))
      ((hg_sub le_rfl (le_min (ham.trans hξ.1).le hat.le) (min_le_right _ _)).mul_continuousOn
        (Continuous.continuousOn (by fun_prop)))
      ((hg_sub (le_min (ham.trans hξ.1).le hat.le) (min_le_right _ _) le_rfl).mul_continuousOn
        (Continuous.continuousOn (by fun_prop)))
    have hK_eq : Kloc ξ =
        (∫ s in (min ξ tStar)..tStar, g s * (s - ξ)) - (1 / 2 : ℝ) * A0 * (b - ξ) ^ 2 := by
      have hneg : ∫ s in (min ξ tStar)..tStar, g s * (s - ξ) =
          -(∫ s in (min ξ tStar)..tStar, g s * (ξ - s)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      have halg : A0 * τ * (ξ - m) - (1 / 2 : ℝ) * A0 * (ξ - a) ^ 2 =
          -(1 / 2 : ℝ) * A0 * (b - ξ) ^ 2 := by dsimp [m]; rw [hτ_eq]; ring
      dsimp [Kloc]; linarith
    have hP_nn : 0 ≤ ∫ s in (min ξ tStar)..tStar, g s * (s - ξ) := by
      rcases le_or_gt tStar ξ with htξ | hξt
      · rw [min_eq_right htξ, intervalIntegral.integral_same]
      · rw [min_eq_left hξt.le]
        exact intervalIntegral.integral_nonneg hξt.le fun s hs ↦
          mul_nonneg (shiftedKernel_nonneg G hα1 k hk1 hkK hs.2) (sub_nonneg.mpr hs.1)
    have hP_le : ∫ s in (min ξ tStar)..tStar, g s * (s - ξ) ≤ A0 * τ * (b - ξ) := by
      rcases le_or_gt tStar ξ with htξ | hξt
      · rw [min_eq_right htξ, intervalIntegral.integral_same]
        exact mul_nonneg (mul_nonneg hA0_pos.le hτ_pos.le) (sub_nonneg.mpr hξ.2)
      · rw [min_eq_left hξt.le]
        have h1 : ∫ s in ξ..tStar, g s * (s - ξ) ≤ (∫ s in ξ..tStar, g s) * (b - ξ) := by
          rw [← intervalIntegral.integral_mul_const]
          exact intervalIntegral.integral_mono_on hξt.le
            ((hg_sub (ham.trans hξ.1).le hξt.le le_rfl).mul_continuousOn
              (Continuous.continuousOn (by fun_prop)))
            ((hg_sub (ham.trans hξ.1).le hξt.le le_rfl).mul_const _) fun s hs ↦
            mul_le_mul_of_nonneg_left (by linarith [hs.2])
              (shiftedKernel_nonneg G hα1 k hk1 hkK hs.2)
        have h2 : ∫ s in ξ..tStar, g s ≤ ∫ s in a..tStar, g s :=
          intervalIntegral.integral_mono_interval (ham.trans hξ.1).le hξt.le le_rfl
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                exact shiftedKernel_nonneg G hα1 k hk1 hkK hs.2) hg_int
        nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hξ.2), hA0_int]
    have hQ_nn : 0 ≤ (1 / 2 : ℝ) * A0 * (b - ξ) ^ 2 := by positivity
    have hQ_le : (1 / 2 : ℝ) * A0 * (b - ξ) ^ 2 ≤ A0 * τ * (b - ξ) := by
      have : 0 ≤ b - ξ := sub_nonneg.mpr hξ.2
      have : b - ξ ≤ τ := by rw [hτ_eq]; linarith [ham.trans hξ.1]
      nlinarith
    rw [hK_eq, abs_le]; constructor <;> linarith
  have hi_am : IntervalIntegrable (fun ξ ↦ (ξ - a) ^ 2 * |v3 ξ|) volume a m :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ham.le).mpr
      (hdom.mono_set (Ioo_subset_Ioo_right hmb.le))
  have hi_mb : IntervalIntegrable (fun ξ ↦ (b - ξ) * |v3 ξ|) volume m b :=
    ((Continuous.continuousOn (by fun_prop)).mul (hv3_cont.mono fun s (hs : s ∈ Icc m b) ↦
      ⟨(ha0.trans_lt ham).trans_le hs.1, hs.2.trans hbT⟩).abs).intervalIntegrable_of_Icc hmb.le
  have hbound_am : |∫ ξ in a..m, Kloc ξ * v3 ξ| ≤ A0 * ∫ ξ in a..m, (ξ - a) ^ 2 * |v3 ξ| := by
    rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le ham.le
      (ae_of_all _ fun ξ hξ ↦ ?_) (hi_am.const_mul A0)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hKloc_am ξ hξ) (abs_nonneg _)).trans_eq (by ring)
  have hbound_mb : |∫ ξ in m..b, Kloc ξ * v3 ξ| ≤ A0 * τ * ∫ ξ in m..b, (b - ξ) * |v3 ξ| := by
    rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hmb.le (ae_of_all _ fun ξ hξ ↦ ?_)
      (hi_mb.const_mul (A0 * τ))
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hKloc_mb ξ hξ) (abs_nonneg _)).trans_eq (by ring)
  have hsplit_ab := (intervalIntegral.integral_add_adjacent_intervals
    (hi_Kloc.mono_set (by
      rw [uIcc_of_le ham.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_right hmb.le))
    (hi_Kloc.mono_set (by
      rw [uIcc_of_le hmb.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_left ham.le))).symm
  have hI1_nn : 0 ≤ ∫ ξ in a..m, (ξ - a) ^ 2 * |v3 ξ| :=
    intervalIntegral.integral_nonneg ham.le fun _ _ ↦ by positivity
  have hI2_nn : 0 ≤ ∫ ξ in m..b, (b - ξ) * |v3 ξ| :=
    intervalIntegral.integral_nonneg hmb.le fun s hs ↦
      mul_nonneg (sub_nonneg.mpr hs.2) (abs_nonneg _)
  have hsum_nn : 0 ≤ (∫ ξ in a..m, (ξ - a) ^ 2 * |v3 ξ|) + τ * ∫ ξ in m..b, (b - ξ) * |v3 ξ| := by
    positivity
  have hA_le_D := alikhanovA_diag_le_alikhanovKernel G hα0 hα1 k hk1 hkK
  rw [hEq_int, hsplit_ab, peanoLocBound_def]
  calc |(∫ ξ in a..m, Kloc ξ * v3 ξ) + ∫ ξ in m..b, Kloc ξ * v3 ξ|
      ≤ |∫ ξ in a..m, Kloc ξ * v3 ξ| + |∫ ξ in m..b, Kloc ξ * v3 ξ| := abs_add_le _ _
    _ ≤ A0 * ((∫ ξ in a..m, (ξ - a) ^ 2 * |v3 ξ|) + τ * ∫ ξ in m..b, (b - ξ) * |v3 ξ|) := by
        linarith [hbound_am, hbound_mb]
    _ ≤ alikhanovKernel G α k k hk1 hkK hk1 le_rfl *
        ((3 / 2 : ℝ) * ((∫ ξ in a..m, (ξ - a) ^ 2 * |v3 ξ|) +
          τ * ∫ ξ in m..b, (b - ξ) * |v3 ξ|)) := by nlinarith

end PeanoAndLemma23

end

end Papers.arxiv_2605_01305

