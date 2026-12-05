module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.ErrorDecompConcrete
public import Papers.arxiv_2608_23554.DiscretizationDTC
public import Papers.arxiv_2608_23554.ApproximationBounds
public import Papers.arxiv_2608_23554.ForwardMixing
public import Papers.arxiv_2608_23554.EffectiveTC

/-!
# Main Theorems for Uniform and $0 < p_M < 1$ Remasking Discrete Diffusion Sampling

This module assembles Theorem 1 (`\label{thm:main}`, `results.tex`,
lines 7–25; proved in `appendix/proofs_main.tex`, lines 4–67) of `arXiv:2608.23554v1` for the
uniform process and the remasking process with $0 < p_M < 1$, together with reusable adaptive-grid
complexity bounds:

1. **Telescoping dual total correlation helper**: `sum_fin_succ_sub_castSucc`, bounding
   $\sum_{k=0}^{N-1} (\mathrm{DTC}(X_{T - t_{k+1}}) - \mathrm{DTC}(X_{T - t_k})) \le
   \mathrm{DTC}(X_0)$.
2. **Main KL decomposition**:
   - Uniform process: `thm_main_uniform`, `thm_main_uniform_of_scoreEntropyBound`.
   - Remasking process ($0 < p_M < 1$): `thm_main_remask_lt_one`,
     `thm_main_remask_lt_one_of_scoreEntropyBound`.
3. **Reusable adaptive-grid complexity parameter bounds**:
   `adaptiveGrid_horizon_bound`, `adaptiveGrid_stepCount_bound`,
   `exp_neg_mul_d_log_le_half_eps`, and `adaptiveGrid_dtc_term_le_half_eps`.
4. **End-to-end adaptive sampling complexity guarantees (Theorem 1, second part)**:
   `thm_main_complexity_uniform` and `thm_main_complexity_remask_lt_one`.

## Main declarations

- `Papers.arxiv_2608_23554.sum_fin_succ_sub_castSucc`.
- `Papers.arxiv_2608_23554.thm_main_uniform`,
  `Papers.arxiv_2608_23554.thm_main_uniform_of_scoreEntropyBound`.
- `Papers.arxiv_2608_23554.thm_main_remask_lt_one`,
  `Papers.arxiv_2608_23554.thm_main_remask_lt_one_of_scoreEntropyBound`.
- `Papers.arxiv_2608_23554.adaptiveGrid_horizon_bound`,
  `Papers.arxiv_2608_23554.adaptiveGrid_stepCount_bound`,
  `Papers.arxiv_2608_23554.exp_neg_mul_d_log_le_half_eps`,
  `Papers.arxiv_2608_23554.adaptiveGrid_dtc_term_le_half_eps`.
- `Papers.arxiv_2608_23554.thm_main_complexity_uniform`,
  `Papers.arxiv_2608_23554.thm_main_complexity_remask_lt_one`.

## Source correspondence

- `results.tex`:
  - Theorem 1 (`\label{thm:main}`, lines 7–25).
- `appendix/proofs_main.tex`:
  - Section C.1 (lines 4–67).

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset InformationTheory Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_23554

/-! ### 1. Telescoping Sum Helper -/

section Telescoping

/-- Telescoping sum identity on `Fin (N + 1)`:
$\sum_{k=0}^{N-1} (f(k + 1) - f(k)) = f(N) - f(0)$. -/
theorem sum_fin_succ_sub_castSucc (N : ℕ) (f : Fin (N + 1) → ℝ) :
    ∑ k : Fin N, (f k.succ - f k.castSucc) = f (Fin.last N) - f 0 := by
  induction N with
  | zero =>
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    simp [h0]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (fun i : Fin (n + 1) ↦ f i.castSucc)
    have hcast : ∀ k : Fin n, f k.castSucc.succ - f k.castSucc.castSucc =
        f k.succ.castSucc - f k.castSucc.castSucc := fun _ ↦ rfl
    have hsum_eq : (∑ k : Fin n, (f k.castSucc.succ - f k.castSucc.castSucc)) =
        f (Fin.last n).castSucc - f 0 := by
      simpa only [hcast, Fin.castSucc_zero] using ih'
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [hsum_eq, hlast]
    linarith

end Telescoping

/-! ### 2. Main KL Decomposition -/

section MainKLDecomposition

variable {d : ℕ}

private lemma grid_sub_pos_step {N : ℕ} {T : ℝ} {t : Fin (N + 1) → ℝ}
    (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T) (k : Fin N) :
    0 < T - t k.succ := by
  have hk_le : t k.succ ≤ t (Fin.last N) :=
    (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.succ)
  linarith

private lemma grid_last_nonneg {N : ℕ} {t : Fin (N + 1) → ℝ}
    (ht0 : t 0 = 0) (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ) :
    0 ≤ t (Fin.last N) := by
  have h0_le : t 0 ≤ t (Fin.last N) :=
    (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.zero_le (Fin.last N))
  linarith

/-- **Theorem 1 for the uniform process**:
along any non-decreasing time grid $0 = t_0 \le t_1 \le \dots \le t_N < T$ satisfying
$t_{k+1} - t_k \le \kappa \min(1, T - t_{k+1})$ ($0 \le \kappa \le 1$) and cumulative score
entropy bound $\le \varepsilon_{\mathrm{score}}$,
$$\mathrm{KL}(q_{T - t_N} \| p_{t_N}) \le
  \mathrm{KL}(q_T \| p_{\mathrm{init}}) + 25\,\varepsilon_{\mathrm{score}} +
  14\,\kappa\,\mathrm{DTC}(q_0).$$ -/
theorem thm_main_uniform (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (pInit : (Fin d → Fin S) → ℝ) (hpInit_pos : ∀ x, 0 < pInit x)
    (N : ℕ) (T κ escore : ℝ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = 0)
    (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ k i xMinus c, 0 ≤ p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1)
    (hse : ∑ k : Fin N, (t k.succ - t k.castSucc) *
      scoreEntropyLoss (productRateMatrix d (uniformQtok S))
        (forwardMarginal q0 (fun _ ↦ uniformTransition S (T - t k.castSucc)))
        (estScore (fun i xMinus ↦
          estTimeCondProb (p0Hat k i xMinus) (uniformNu S (T - t k.castSucc)) (T - t k.castSucc)))
        (concreteScore (forwardMarginal q0 (fun _ ↦ uniformTransition S (T - t k.castSucc)))) ≤
      escore) :
    let q := fun r ↦ forwardMarginal q0 (fun _ ↦ uniformTransition S r)
    let μ : ℕ → Fin d → (Fin d → Fin S) → Fin S → ℝ := fun k ↦
      uniformSamplerKernel S (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    InformationTheory.discreteKLDiv (q (T - t (Fin.last N))) (samplerMultiStepDist pInit μ N) ≤
      InformationTheory.discreteKLDiv (q T) pInit +
        25 * escore + 14 * κ * dualTotalCorrelation q0 := by
  intro q μ
  have hdecomp := thm_main_err_decomp_uniform S q0 hq0_nn hq0_sum pInit hpInit_pos
    N T t ht0 ht_mono hTN p0Hat hp0Hat_nn hp0Hat_sum
  dsimp only at hdecomp
  have happrox :
      (∑ k : Fin N,
        approxErrStep (fun _ ↦ uniformQtok S)
          (fun r ↦ twoTimeJoint (q r) (fun _ ↦ uniformTransition S (T - t k.castSucc - r)))
          (fun r xEll y x ↦ bayesOptScore q0 (fun _ ↦ uniformTransition S r)
            (fun _ ↦ uniformTransition S (T - t k.castSucc - r)) xEll y x)
          (fun r xEll ↦ estScore (fun i _ ↦
            estTimeCondProb (p0Hat k i (eraseCoord xEll i)) (uniformNu S r) r))
          (T - t k.succ) (T - t k.castSucc)) ≤ 25 * escore := by
    have hpt : ∀ k : Fin N,
        approxErrStep (fun _ ↦ uniformQtok S)
          (fun r ↦ twoTimeJoint (q r) (fun _ ↦ uniformTransition S (T - t k.castSucc - r)))
          (fun r xEll y x ↦ bayesOptScore q0 (fun _ ↦ uniformTransition S r)
            (fun _ ↦ uniformTransition S (T - t k.castSucc - r)) xEll y x)
          (fun r xEll ↦ estScore (fun i _ ↦
            estTimeCondProb (p0Hat k i (eraseCoord xEll i)) (uniformNu S r) r))
          (T - t k.succ) (T - t k.castSucc) ≤
        25 * (t k.succ - t k.castSucc) *
          scoreEntropyLoss (productRateMatrix d (uniformQtok S))
            (q (T - t k.castSucc))
            (estScore (fun i xMinus ↦
              estTimeCondProb (p0Hat k i xMinus)
                (uniformNu S (T - t k.castSucc)) (T - t k.castSucc)))
            (concreteScore (q (T - t k.castSucc))) := by
      intro k
      have hu_pos := grid_sub_pos_step ht_mono hTN k
      have huℓ : T - t k.succ ≤ T - t k.castSucc := by linarith [ht_mono k]
      have hstep_k : (T - t k.castSucc) - (T - t k.succ) ≤ κ * min 1 (T - t k.succ) := by
        linarith [hstep k]
      have hlem := lem_approx_to_se_uniform S q0 hq0_nn hq0_sum hu_pos huℓ hκ0 hκ1 hstep_k
        (p0Hat k) (hp0Hat_nn k) (hp0Hat_sum k)
      dsimp only at hlem
      rwa [show (T - t k.castSucc) - (T - t k.succ) = t k.succ - t k.castSucc by ring] at hlem
    calc ∑ k : Fin N, _
        ≤ ∑ k : Fin N, 25 * (t k.succ - t k.castSucc) *
            scoreEntropyLoss (productRateMatrix d (uniformQtok S))
              (q (T - t k.castSucc))
              (estScore (fun i xMinus ↦
                estTimeCondProb (p0Hat k i xMinus)
                  (uniformNu S (T - t k.castSucc)) (T - t k.castSucc)))
              (concreteScore (q (T - t k.castSucc))) :=
          sum_le_sum fun k _ ↦ hpt k
      _ = 25 * ∑ k : Fin N, (t k.succ - t k.castSucc) *
            scoreEntropyLoss (productRateMatrix d (uniformQtok S))
              (q (T - t k.castSucc))
              (estScore (fun i xMinus ↦
                estTimeCondProb (p0Hat k i xMinus)
                  (uniformNu S (T - t k.castSucc)) (T - t k.castSucc)))
              (concreteScore (q (T - t k.castSucc))) := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [mul_assoc]
      _ ≤ 25 * escore := mul_le_mul_of_nonneg_left hse (by norm_num)
  have hdiscr :
      (∑ k : Fin N,
        discrErrStep (fun _ ↦ uniformQtok S)
          (fun r ↦ twoTimeJoint (q r) (fun _ ↦ uniformTransition S (T - t k.castSucc - r)))
          (fun r ↦ concreteScore (q r))
          (fun r xEll y x ↦ bayesOptScore q0 (fun _ ↦ uniformTransition S r)
            (fun _ ↦ uniformTransition S (T - t k.castSucc - r)) xEll y x)
          (T - t k.succ) (T - t k.castSucc)) ≤
        14 * κ * dualTotalCorrelation q0 := by
    have hpt : ∀ k : Fin N,
        discrErrStep (fun _ ↦ uniformQtok S)
          (fun r ↦ twoTimeJoint (q r) (fun _ ↦ uniformTransition S (T - t k.castSucc - r)))
          (fun r ↦ concreteScore (q r))
          (fun r xEll y x ↦ bayesOptScore q0 (fun _ ↦ uniformTransition S r)
            (fun _ ↦ uniformTransition S (T - t k.castSucc - r)) xEll y x)
          (T - t k.succ) (T - t k.castSucc) ≤
        14 * κ * (dualTotalCorrelation (q (T - t k.succ)) -
          dualTotalCorrelation (q (T - t k.castSucc))) := by
      intro k
      have hu_pos := grid_sub_pos_step ht_mono hTN k
      have huℓ : T - t k.succ ≤ T - t k.castSucc := by linarith [ht_mono k]
      have hstep_k : (T - t k.castSucc) - (T - t k.succ) ≤ κ * min 1 (T - t k.succ) := by
        linarith [hstep k]
      exact prop_main_discr_uniform S q0 hq0_nn hq0_sum hu_pos huℓ hκ0 hκ1 hstep_k
    have htel :
        (∑ k : Fin N,
          (dualTotalCorrelation (q (T - t k.succ)) -
            dualTotalCorrelation (q (T - t k.castSucc)))) =
          dualTotalCorrelation (q (T - t (Fin.last N))) - dualTotalCorrelation (q T) := by
      have hsum := sum_fin_succ_sub_castSucc N (fun k ↦ dualTotalCorrelation (q (T - t k)))
      simpa [ht0] using hsum
    have hqT_nn : ∀ x, 0 ≤ q T x :=
      forwardMarginal_nonneg hq0_nn
        (fun _ a b ↦ uniformTransition_nonneg S (by linarith [grid_last_nonneg ht0 ht_mono]) a b)
    have hqT_sum : ∑ x, q T x = 1 :=
      sum_forwardMarginal hq0_sum (fun _ a ↦ sum_uniformTransition_row S T a)
    have hdtc_qT_nn : 0 ≤ dualTotalCorrelation (q T) :=
      dualTotalCorrelation_nonneg hqT_nn hqT_sum
    have hdtc_last_le : dualTotalCorrelation (q (T - t (Fin.last N))) ≤ dualTotalCorrelation q0 :=
      dualTotalCorrelation_uniform_le S hq0_nn hq0_sum (sub_nonneg.mpr hTN.le)
    calc ∑ k : Fin N, _
        ≤ ∑ k : Fin N, 14 * κ *
            (dualTotalCorrelation (q (T - t k.succ)) -
              dualTotalCorrelation (q (T - t k.castSucc))) :=
          sum_le_sum fun k _ ↦ hpt k
      _ = 14 * κ * ∑ k : Fin N,
            (dualTotalCorrelation (q (T - t k.succ)) -
              dualTotalCorrelation (q (T - t k.castSucc))) :=
          (mul_sum _ _ _).symm
      _ = 14 * κ * (dualTotalCorrelation (q (T - t (Fin.last N))) -
        dualTotalCorrelation (q T)) := by
          rw [htel]
      _ ≤ 14 * κ * dualTotalCorrelation q0 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- Corollary of `thm_main_uniform` stated directly in terms of `ScoreEntropyBound`. -/
theorem thm_main_uniform_of_scoreEntropyBound (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (pInit : (Fin d → Fin S) → ℝ) (hpInit_pos : ∀ x, 0 < pInit x)
    (N : ℕ) (T κ escore : ℝ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = 0)
    (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ k i xMinus c, 0 ≤ p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1)
    (sHat : ℝ → (Fin d → Fin S) → (Fin d → Fin S) → ℝ)
    (hsHat_eq : ∀ k : Fin N,
      sHat (T - t k.castSucc) =
        estScore (fun i xMinus ↦
          estTimeCondProb (p0Hat k i xMinus) (uniformNu S (T - t k.castSucc)) (T - t k.castSucc)))
    (hse : ScoreEntropyBound N T t (fun _ ↦ productRateMatrix d (uniformQtok S))
      (fun r ↦ forwardMarginal q0 (fun _ ↦ uniformTransition S r))
      sHat (fun r ↦ concreteScore (forwardMarginal q0 (fun _ ↦ uniformTransition S r))) escore) :
    let q := fun r ↦ forwardMarginal q0 (fun _ ↦ uniformTransition S r)
    let μ : ℕ → Fin d → (Fin d → Fin S) → Fin S → ℝ := fun k ↦
      uniformSamplerKernel S (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    InformationTheory.discreteKLDiv (q (T - t (Fin.last N))) (samplerMultiStepDist pInit μ N) ≤
      InformationTheory.discreteKLDiv (q T) pInit +
        25 * escore + 14 * κ * dualTotalCorrelation q0 := by
  rw [scoreEntropyBound_def] at hse
  have hse' : ∑ k : Fin N, (t k.succ - t k.castSucc) *
      scoreEntropyLoss (productRateMatrix d (uniformQtok S))
        (forwardMarginal q0 (fun _ ↦ uniformTransition S (T - t k.castSucc)))
        (estScore (fun i xMinus ↦
          estTimeCondProb (p0Hat k i xMinus) (uniformNu S (T - t k.castSucc)) (T - t k.castSucc)))
        (concreteScore (forwardMarginal q0 (fun _ ↦ uniformTransition S (T - t k.castSucc)))) ≤
      escore := by
    refine le_trans (le_of_eq (sum_congr rfl fun k _ ↦ ?_)) hse
    rw [hsHat_eq k]
  exact thm_main_uniform S q0 hq0_nn hq0_sum pInit hpInit_pos N T κ escore t
    ht0 ht_mono hTN hκ0 hκ1 hstep p0Hat hp0Hat_nn hp0Hat_sum hse'

/-- **Theorem 1 for the remasking process
($0 < p_M < 1$)**:
along any non-decreasing time grid $0 = t_0 \le t_1 \le \dots \le t_N < T$ satisfying
$t_{k+1} - t_k \le \kappa \min(1, T - t_{k+1})$ ($0 \le \kappa \le 1$) and cumulative score
entropy bound $\le \varepsilon_{\mathrm{score}}$,
$$\mathrm{KL}(q_{T - t_N} \| p_{t_N}) \le
  \mathrm{KL}(q_T \| p_{\mathrm{init}}) + 625\,\varepsilon_{\mathrm{score}} +
  74\,\kappa\,\mathrm{DTC}(q_0).$$ -/
theorem thm_main_remask_lt_one (S : ℕ) [NeZero S] {pM : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1)
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (pInit : (Fin d → RemaskState S) → ℝ) (hpInit_pos : ∀ x, 0 < pInit x)
    (N : ℕ) (T κ escore : ℝ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = 0)
    (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ k i xMinus c, 0 ≤ p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1)
    (hse : ∑ k : Fin N, (t k.succ - t k.castSucc) *
      scoreEntropyLoss (productRateMatrix d (remaskQtok S pM))
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM (T - t k.castSucc)))
        (estScore (fun i xMinus ↦
          estTimeCondProb (remaskTokenLift (p0Hat k i xMinus))
            (remaskNu S pM (T - t k.castSucc)) (T - t k.castSucc)))
        (concreteScore (forwardMarginal (remaskLiftDist q0)
          (fun _ ↦ remaskTransition S pM (T - t k.castSucc)))) ≤
      escore) :
    let qLift := remaskLiftDist q0
    let q := fun r ↦ forwardMarginal qLift (fun _ ↦ remaskTransition S pM r)
    let μ : ℕ → Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ := fun k ↦
      remaskSamplerKernel S pM (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    InformationTheory.discreteKLDiv (q (T - t (Fin.last N))) (samplerMultiStepDist pInit μ N) ≤
      InformationTheory.discreteKLDiv (q T) pInit +
        625 * escore + 74 * κ * dualTotalCorrelation q0 := by
  intro qLift q μ
  have hdecomp := thm_main_err_decomp_remask S hp0 hp1 q0 hq0_nn hq0_sum pInit hpInit_pos
    N T t ht0 ht_mono hTN p0Hat hp0Hat_nn hp0Hat_sum
  dsimp only at hdecomp
  have happrox :
      (∑ k : Fin N,
        approxErrStep (fun _ ↦ remaskQtok S pM)
          (fun r ↦ twoTimeJoint (q r) (fun _ ↦ remaskTransition S pM (T - t k.castSucc - r)))
          (fun r xEll y x ↦ bayesOptScore qLift (fun _ ↦ remaskTransition S pM r)
            (fun _ ↦ remaskTransition S pM (T - t k.castSucc - r)) xEll y x)
          (fun r xEll ↦ estScore (fun i _ ↦
            estTimeCondProb (remaskTokenLift (p0Hat k i (eraseCoord xEll i)))
              (remaskNu S pM r) r))
          (T - t k.succ) (T - t k.castSucc)) ≤ 625 * escore := by
    have hpt : ∀ k : Fin N,
        approxErrStep (fun _ ↦ remaskQtok S pM)
          (fun r ↦ twoTimeJoint (q r) (fun _ ↦ remaskTransition S pM (T - t k.castSucc - r)))
          (fun r xEll y x ↦ bayesOptScore qLift (fun _ ↦ remaskTransition S pM r)
            (fun _ ↦ remaskTransition S pM (T - t k.castSucc - r)) xEll y x)
          (fun r xEll ↦ estScore (fun i _ ↦
            estTimeCondProb (remaskTokenLift (p0Hat k i (eraseCoord xEll i)))
              (remaskNu S pM r) r))
          (T - t k.succ) (T - t k.castSucc) ≤
        625 * (t k.succ - t k.castSucc) *
          scoreEntropyLoss (productRateMatrix d (remaskQtok S pM))
            (q (T - t k.castSucc))
            (estScore (fun i xMinus ↦
              estTimeCondProb (remaskTokenLift (p0Hat k i xMinus))
                (remaskNu S pM (T - t k.castSucc)) (T - t k.castSucc)))
            (concreteScore (q (T - t k.castSucc))) := by
      intro k
      have hu_pos := grid_sub_pos_step ht_mono hTN k
      have huℓ : T - t k.succ ≤ T - t k.castSucc := by linarith [ht_mono k]
      have hstep_k : (T - t k.castSucc) - (T - t k.succ) ≤ κ * min 1 (T - t k.succ) := by
        linarith [hstep k]
      have hlem := lem_approx_to_se_remask S hp0 hp1 q0 hq0_nn hq0_sum hu_pos huℓ hκ0 hκ1 hstep_k
        (p0Hat k) (hp0Hat_nn k) (hp0Hat_sum k)
      dsimp only at hlem
      rwa [show (T - t k.castSucc) - (T - t k.succ) = t k.succ - t k.castSucc by ring] at hlem
    calc ∑ k : Fin N, _
        ≤ ∑ k : Fin N, 625 * (t k.succ - t k.castSucc) *
            scoreEntropyLoss (productRateMatrix d (remaskQtok S pM))
              (q (T - t k.castSucc))
              (estScore (fun i xMinus ↦
                estTimeCondProb (remaskTokenLift (p0Hat k i xMinus))
                  (remaskNu S pM (T - t k.castSucc)) (T - t k.castSucc)))
              (concreteScore (q (T - t k.castSucc))) :=
          sum_le_sum fun k _ ↦ hpt k
      _ = 625 * ∑ k : Fin N, (t k.succ - t k.castSucc) *
            scoreEntropyLoss (productRateMatrix d (remaskQtok S pM))
              (q (T - t k.castSucc))
              (estScore (fun i xMinus ↦
                estTimeCondProb (remaskTokenLift (p0Hat k i xMinus))
                  (remaskNu S pM (T - t k.castSucc)) (T - t k.castSucc)))
              (concreteScore (q (T - t k.castSucc))) := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [mul_assoc]
      _ ≤ 625 * escore := mul_le_mul_of_nonneg_left hse (by norm_num)
  have hdiscr :
      (∑ k : Fin N,
        discrErrStep (fun _ ↦ remaskQtok S pM)
          (fun r ↦ twoTimeJoint (q r) (fun _ ↦ remaskTransition S pM (T - t k.castSucc - r)))
          (fun r ↦ concreteScore (q r))
          (fun r xEll y x ↦ bayesOptScore qLift (fun _ ↦ remaskTransition S pM r)
            (fun _ ↦ remaskTransition S pM (T - t k.castSucc - r)) xEll y x)
          (T - t k.succ) (T - t k.castSucc)) ≤
        74 * κ * dualTotalCorrelation q0 := by
    have hpt : ∀ k : Fin N,
        discrErrStep (fun _ ↦ remaskQtok S pM)
          (fun r ↦ twoTimeJoint (q r) (fun _ ↦ remaskTransition S pM (T - t k.castSucc - r)))
          (fun r ↦ concreteScore (q r))
          (fun r xEll y x ↦ bayesOptScore qLift (fun _ ↦ remaskTransition S pM r)
            (fun _ ↦ remaskTransition S pM (T - t k.castSucc - r)) xEll y x)
          (T - t k.succ) (T - t k.castSucc) ≤
        74 * κ * (dualTotalCorrelation (q (T - t k.succ)) -
          dualTotalCorrelation (q (T - t k.castSucc))) := by
      intro k
      have hu_pos := grid_sub_pos_step ht_mono hTN k
      have huℓ : T - t k.succ ≤ T - t k.castSucc := by linarith [ht_mono k]
      have hstep_k : (T - t k.castSucc) - (T - t k.succ) ≤ κ * min 1 (T - t k.succ) := by
        linarith [hstep k]
      exact prop_main_discr_remask S q0 hq0_nn hq0_sum hp0 hp1 hu_pos huℓ hκ0 hκ1 hstep_k
    have htel :
        (∑ k : Fin N,
          (dualTotalCorrelation (q (T - t k.succ)) -
            dualTotalCorrelation (q (T - t k.castSucc)))) =
          dualTotalCorrelation (q (T - t (Fin.last N))) - dualTotalCorrelation (q T) := by
      have hsum := sum_fin_succ_sub_castSucc N (fun k ↦ dualTotalCorrelation (q (T - t k)))
      simpa [ht0] using hsum
    have hT_nn : 0 ≤ T := by linarith [grid_last_nonneg ht0 ht_mono]
    have hqT_nn : ∀ x, 0 ≤ q T x :=
      forwardMarginal_nonneg (remaskLiftDist_nonneg hq0_nn)
        (fun _ a b ↦ remaskTransition_nonneg_of_pos S hp0.le hp1.le hT_nn a b)
    have hqT_sum : ∑ x, q T x = 1 :=
      sum_forwardMarginal (by rw [sum_remaskLiftDist]; exact hq0_sum)
        (fun _ a ↦ sum_remaskTransition_row S pM T a)
    have hdtc_qT_nn : 0 ≤ dualTotalCorrelation (q T) :=
      dualTotalCorrelation_nonneg hqT_nn hqT_sum
    have hdtc_last_le : dualTotalCorrelation (q (T - t (Fin.last N))) ≤ dualTotalCorrelation q0 :=
      dualTotalCorrelation_remask_le S hq0_nn hq0_sum hp0 hp1 (sub_nonneg.mpr hTN.le)
    calc ∑ k : Fin N, _
        ≤ ∑ k : Fin N, 74 * κ *
            (dualTotalCorrelation (q (T - t k.succ)) -
              dualTotalCorrelation (q (T - t k.castSucc))) :=
          sum_le_sum fun k _ ↦ hpt k
      _ = 74 * κ * ∑ k : Fin N,
            (dualTotalCorrelation (q (T - t k.succ)) -
              dualTotalCorrelation (q (T - t k.castSucc))) :=
          (mul_sum _ _ _).symm
      _ = 74 * κ * (dualTotalCorrelation (q (T - t (Fin.last N))) -
        dualTotalCorrelation (q T)) := by
          rw [htel]
      _ ≤ 74 * κ * dualTotalCorrelation q0 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- Corollary of `thm_main_remask_lt_one` stated directly in terms of `ScoreEntropyBound`. -/
theorem thm_main_remask_lt_one_of_scoreEntropyBound (S : ℕ) [NeZero S] {pM : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1)
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (pInit : (Fin d → RemaskState S) → ℝ) (hpInit_pos : ∀ x, 0 < pInit x)
    (N : ℕ) (T κ escore : ℝ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = 0)
    (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ k i xMinus c, 0 ≤ p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1)
    (sHat : ℝ → (Fin d → RemaskState S) → (Fin d → RemaskState S) → ℝ)
    (hsHat_eq : ∀ k : Fin N,
      sHat (T - t k.castSucc) =
        estScore (fun i xMinus ↦
          estTimeCondProb (remaskTokenLift (p0Hat k i xMinus))
            (remaskNu S pM (T - t k.castSucc)) (T - t k.castSucc)))
    (hse : ScoreEntropyBound N T t (fun _ ↦ productRateMatrix d (remaskQtok S pM))
      (fun r ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM r))
      sHat
      (fun r ↦ concreteScore
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM r)))
      escore) :
    let qLift := remaskLiftDist q0
    let q := fun r ↦ forwardMarginal qLift (fun _ ↦ remaskTransition S pM r)
    let μ : ℕ → Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ := fun k ↦
      remaskSamplerKernel S pM (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    InformationTheory.discreteKLDiv (q (T - t (Fin.last N))) (samplerMultiStepDist pInit μ N) ≤
      InformationTheory.discreteKLDiv (q T) pInit +
        625 * escore + 74 * κ * dualTotalCorrelation q0 := by
  rw [scoreEntropyBound_def] at hse
  have hse' : ∑ k : Fin N, (t k.succ - t k.castSucc) *
      scoreEntropyLoss (productRateMatrix d (remaskQtok S pM))
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM (T - t k.castSucc)))
        (estScore (fun i xMinus ↦
          estTimeCondProb (remaskTokenLift (p0Hat k i xMinus))
            (remaskNu S pM (T - t k.castSucc)) (T - t k.castSucc)))
        (concreteScore (forwardMarginal (remaskLiftDist q0)
          (fun _ ↦ remaskTransition S pM (T - t k.castSucc)))) ≤
      escore := by
    refine le_trans (le_of_eq (sum_congr rfl fun k _ ↦ ?_)) hse
    rw [hsHat_eq k]
  exact thm_main_remask_lt_one S hp0 hp1 q0 hq0_nn hq0_sum pInit hpInit_pos N T κ escore t
    ht0 ht_mono hTN hκ0 hκ1 hstep p0Hat hp0Hat_nn hp0Hat_sum hse'

end MainKLDecomposition

/-! ### 3. Adaptive-Grid Parameter & Complexity Bounds (Theorem 1, Second Part) -/

section ComplexityBounds

/-- Mixing horizon bound $e^{-T} d \log S \le \varepsilon / 2$ whenever
$T \ge \max\bigl(1, \log(2 d \log S / \varepsilon)\bigr)$, $S \ge 1$, and $\varepsilon > 0$. -/
theorem exp_neg_mul_d_log_le_half_eps (S d : ℕ) [NeZero S] {T ε : ℝ}
    (hε : 0 < ε) (hT : max 1 (Real.log (2 * (d : ℝ) * Real.log (S : ℝ) / ε)) ≤ T) :
    Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) ≤ ε / 2 := by
  have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S))
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (NeZero.pos S)
  have hlogS_nn : 0 ≤ Real.log (S : ℝ) := Real.log_nonneg hS_ge1
  have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hprod_nn : 0 ≤ (d : ℝ) * Real.log (S : ℝ) := mul_nonneg hd_nn hlogS_nn
  rcases eq_or_lt_of_le hprod_nn with hzero | hpos
  · have hmul0 : Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) = 0 := by
      rw [mul_assoc, ← hzero, mul_zero]
    linarith
  · have harg_pos : 0 < 2 * (d : ℝ) * Real.log (S : ℝ) / ε := by
      rw [mul_assoc]
      exact div_pos (mul_pos (by norm_num) hpos) hε
    have hlog_le : Real.log (2 * (d : ℝ) * Real.log (S : ℝ) / ε) ≤ T :=
      le_trans (le_max_right _ _) hT
    have hle_exp : 2 * (d : ℝ) * Real.log (S : ℝ) / ε ≤ Real.exp T := by
      rw [← Real.exp_log harg_pos]
      exact Real.exp_le_exp.mpr hlog_le
    have hexp_pos : 0 < Real.exp T := Real.exp_pos T
    rw [Real.exp_neg]
    have h1 : 2 * (d : ℝ) * Real.log (S : ℝ) ≤ Real.exp T * ε :=
      (div_le_iff₀ hε).mp hle_exp
    have h2 : (d : ℝ) * Real.log (S : ℝ) ≤ (ε / 2) * Real.exp T := by linarith
    calc (Real.exp T)⁻¹ * (d : ℝ) * Real.log (S : ℝ)
        = ((d : ℝ) * Real.log (S : ℝ)) / Real.exp T := by ring
      _ ≤ ε / 2 := (div_le_iff₀ hexp_pos).mpr h2

/-- Discretization error budget on `adaptiveGrid T δ N`: for any constant $C > 0$,
$1 \le T$, $0 < \delta < 1$, $\varepsilon > 0$, $\mathrm{DTC}(q_0) \ge 0$, and
$N \ge 6 C (T - 1 - \log \delta) \mathrm{DTC}(q_0) / \varepsilon$, setting
$\kappa = 3 (T - 1 -
  \log \delta) / N$ yields $C \kappa \, \mathrm{DTC}(q_0) \le \varepsilon / 2$. -/
theorem adaptiveGrid_dtc_term_le_half_eps {C T δ ε dtc : ℝ} {N : ℕ}
    (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε)
    (hN_step : 3 * (T - 1 - Real.log δ) < (N : ℝ))
    (hN_dtc : 6 * C * (T - 1 - Real.log δ) * dtc / ε ≤ (N : ℝ)) :
    let κ := 3 * (T - 1 - Real.log δ) / (N : ℝ)
    C * κ * dtc ≤ ε / 2 := by
  intro κ
  have hlog : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have hL_pos : 0 < T - 1 - Real.log δ := by linarith
  have hN_pos : 0 < (N : ℝ) := by linarith
  have h1 : 6 * C * (T - 1 - Real.log δ) * dtc ≤ (N : ℝ) * ε :=
    (div_le_iff₀ hε).mp hN_dtc
  have h2 : C * (3 * (T - 1 - Real.log δ)) * dtc ≤ (ε / 2) * (N : ℝ) := by linarith
  calc C * κ * dtc
      = (C * (3 * (T - 1 - Real.log δ)) * dtc) / (N : ℝ) := by
          dsimp [κ]; ring
    _ ≤ ε / 2 := (div_le_iff₀ hN_pos).mpr h2

/-- Reusable horizon condition wrapper for `adaptiveGrid`. -/
theorem adaptiveGrid_horizon_bound (S d : ℕ) [NeZero S] {T ε : ℝ}
    (hε : 0 < ε) (hT : max 1 (Real.log (2 * (d : ℝ) * Real.log (S : ℝ) / ε)) ≤ T) :
    1 ≤ T ∧ Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) ≤ ε / 2 :=
  ⟨le_trans (le_max_left _ _) hT, exp_neg_mul_d_log_le_half_eps S d hε hT⟩

/-- Reusable step-count wrapper for `adaptiveGrid`: combines `adaptiveGrid_zero`,
`adaptiveGrid_last`, `adaptiveGrid_step_le`, and `adaptiveGrid_dtc_term_le_half_eps`. -/
theorem adaptiveGrid_stepCount_bound {C T δ ε dtc : ℝ} {N : ℕ}
    (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε)
    (hN_step : 3 * (T - 1 - Real.log δ) < (N : ℝ))
    (hN_dtc : 6 * C * (T - 1 - Real.log δ) * dtc / ε ≤ (N : ℝ)) :
    let t := adaptiveGrid T δ N
    let κ := 3 * (T - 1 - Real.log δ) / (N : ℝ)
    t 0 = 0 ∧ t (Fin.last N) = T - δ ∧
      (∀ k : Fin N, t k.castSucc ≤ t k.succ) ∧ t (Fin.last N) < T ∧
      0 ≤ κ ∧ κ ≤ 1 ∧
      (∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ)) ∧
      C * κ * dtc ≤ ε / 2 := by
  intro t κ
  have hlog : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have hL_pos : 0 < T - 1 - Real.log δ := by linarith
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hN_ge1 : 1 ≤ N := by
    by_contra! hN0
    have hN_eq : N = 0 := by omega
    rw [hN_eq, Nat.cast_zero] at hN_pos
    linarith
  have hzero : t 0 = 0 := adaptiveGrid_zero hT hδ0 hN_ge1
  have hlast : t (Fin.last N) = T - δ := adaptiveGrid_last T N hδ0 hδ1
  have hstrict : StrictMono t := strictMono_adaptiveGrid hT hδ0 hδ1
  have hmono : ∀ k : Fin N, t k.castSucc ≤ t k.succ := fun k ↦
    (hstrict (Fin.castSucc_lt_succ (i := k))).le
  have hTN : t (Fin.last N) < T := by linarith
  obtain ⟨hκ_pos, hκ_lt, hstep⟩ := adaptiveGrid_step_le hT hδ0 hδ1 hN_step
  have hdtc_le := adaptiveGrid_dtc_term_le_half_eps hT hδ0 hδ1 hε hN_step hN_dtc
  exact ⟨hzero, hlast, hmono, hTN, hκ_pos.le, hκ_lt.le, hstep, hdtc_le⟩

/-- **Theorem 1 (`\label{thm:main}`, second part) for the uniform process**:
for any target accuracy $\varepsilon > 0$, early stopping $\delta \in (0, 1)$, horizon
$T \ge \max\bigl(1, \log(2 d \log S / \varepsilon)\bigr)$, and step count
$N > 3 (T - 1 - \log \delta)$ with
$N \ge \frac{84 (T - 1 - \log \delta) \, \mathrm{DTC}(q_0)}{\varepsilon}$,
running Algorithm 1 along `adaptiveGrid T δ N` initialized at `uniformNoiseDist d S` satisfies
$$\mathrm{KL}(q_\delta \| p_{t_N}) \le 25\,\varepsilon_{\mathrm{score}} + \varepsilon.$$ -/
theorem thm_main_complexity_uniform (S d : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {ε δ T escore : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT : max 1 (Real.log (2 * (d : ℝ) * Real.log (S : ℝ) / ε)) ≤ T)
    {N : ℕ}
    (hN_step : 3 * (T - 1 - Real.log δ) < (N : ℝ))
    (hN_dtc : 84 * (T - 1 - Real.log δ) * dualTotalCorrelation q0 / ε ≤ (N : ℝ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ k i xMinus c, 0 ≤ p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1)
    (hse : ∑ k : Fin N,
      (adaptiveGrid T δ N k.succ - adaptiveGrid T δ N k.castSucc) *
        scoreEntropyLoss (productRateMatrix d (uniformQtok S))
          (forwardMarginal q0
            (fun _ ↦ uniformTransition S (T - adaptiveGrid T δ N k.castSucc)))
          (estScore (fun i xMinus ↦
            estTimeCondProb (p0Hat k i xMinus)
              (uniformNu S (T - adaptiveGrid T δ N k.castSucc))
              (T - adaptiveGrid T δ N k.castSucc)))
          (concreteScore (forwardMarginal q0
            (fun _ ↦ uniformTransition S (T - adaptiveGrid T δ N k.castSucc)))) ≤
      escore) :
    let t := adaptiveGrid T δ N
    let q := fun r ↦ forwardMarginal q0 (fun _ ↦ uniformTransition S r)
    let μ : ℕ → Fin d → (Fin d → Fin S) → Fin S → ℝ := fun k ↦
      uniformSamplerKernel S (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    InformationTheory.discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (uniformNoiseDist d S) μ N) ≤
      25 * escore + ε := by
  intro t q μ
  obtain ⟨hT1, hmix_eps⟩ := adaptiveGrid_horizon_bound S d hε hT
  have hN_dtc' : 6 * 14 * (T - 1 - Real.log δ) * dualTotalCorrelation q0 / ε ≤ (N : ℝ) := by
    linarith
  obtain ⟨ht0, _, ht_mono, hTN, hκ0, hκ1, hstep, hdtc_eps⟩ :=
    adaptiveGrid_stepCount_bound hT1 hδ0 hδ1 hε hN_step hN_dtc'
  have hmain := thm_main_uniform S q0 hq0_nn hq0_sum (uniformNoiseDist d S)
    (uniformNoiseDist_pos d S) N T (3 * (T - 1 - Real.log δ) / (N : ℝ)) escore t
    ht0 ht_mono hTN hκ0 hκ1 hstep p0Hat hp0Hat_nn hp0Hat_sum hse
  have hmix := kl_uniform_forwardMarginal_le S hq0_nn hq0_sum (by linarith : 0 ≤ T)
  dsimp only at hmain hmix
  linarith

/-- **Theorem 1 (`\label{thm:main}`, second part) for the remasking process ($0 < p_M < 1$)**:
for any target accuracy $\varepsilon > 0$, early stopping $\delta \in (0, 1)$, horizon
$T \ge \max\bigl(1, \log(2 d \log S / \varepsilon)\bigr)$, and step count
$N > 3 (T - 1 - \log \delta)$ with
$N \ge \frac{444 (T - 1 - \log \delta) \, \mathrm{DTC}(q_0)}{\varepsilon}$,
running Algorithm 1 along `adaptiveGrid T δ N` initialized at `remaskNoiseDist d S pM T` satisfies
$$\mathrm{KL}(q_\delta \| p_{t_N}) \le 625\,\varepsilon_{\mathrm{score}} + \varepsilon.$$ -/
theorem thm_main_complexity_remask_lt_one (S d : ℕ) [NeZero S] {pM : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1)
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {ε δ T escore : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT : max 1 (Real.log (2 * (d : ℝ) * Real.log (S : ℝ) / ε)) ≤ T)
    {N : ℕ}
    (hN_step : 3 * (T - 1 - Real.log δ) < (N : ℝ))
    (hN_dtc : 444 * (T - 1 - Real.log δ) * dualTotalCorrelation q0 / ε ≤ (N : ℝ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ k i xMinus c, 0 ≤ p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1)
    (hse : ∑ k : Fin N,
      (adaptiveGrid T δ N k.succ - adaptiveGrid T δ N k.castSucc) *
        scoreEntropyLoss (productRateMatrix d (remaskQtok S pM))
          (forwardMarginal (remaskLiftDist q0)
            (fun _ ↦ remaskTransition S pM (T - adaptiveGrid T δ N k.castSucc)))
          (estScore (fun i xMinus ↦
            estTimeCondProb (remaskTokenLift (p0Hat k i xMinus))
              (remaskNu S pM (T - adaptiveGrid T δ N k.castSucc))
              (T - adaptiveGrid T δ N k.castSucc)))
          (concreteScore (forwardMarginal (remaskLiftDist q0)
            (fun _ ↦ remaskTransition S pM (T - adaptiveGrid T δ N k.castSucc)))) ≤
      escore) :
    let t := adaptiveGrid T δ N
    let qLift := remaskLiftDist q0
    let q := fun r ↦ forwardMarginal qLift (fun _ ↦ remaskTransition S pM r)
    let μ : ℕ → Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ := fun k ↦
      remaskSamplerKernel S pM (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    InformationTheory.discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (remaskNoiseDist d S pM T) μ N) ≤
      625 * escore + ε := by
  intro t qLift q μ
  obtain ⟨hT1, hmix_eps⟩ := adaptiveGrid_horizon_bound S d hε hT
  have hT_pos : 0 < T := by linarith
  have hN_dtc' : 6 * 74 * (T - 1 - Real.log δ) * dualTotalCorrelation q0 / ε ≤ (N : ℝ) := by
    linarith
  obtain ⟨ht0, _, ht_mono, hTN, hκ0, hκ1, hstep, hdtc_eps⟩ :=
    adaptiveGrid_stepCount_bound hT1 hδ0 hδ1 hε hN_step hN_dtc'
  have hmain := thm_main_remask_lt_one S hp0 hp1 q0 hq0_nn hq0_sum (remaskNoiseDist d S pM T)
    (remaskNoiseDist_pos d S hp0 hp1 hT_pos) N T (3 * (T - 1 - Real.log δ) / (N : ℝ)) escore t
    ht0 ht_mono hTN hκ0 hκ1 hstep p0Hat hp0Hat_nn hp0Hat_sum hse
  have hmix := kl_remask_forwardMarginal_le S hq0_nn hq0_sum hp0.le hp1.le hT_pos
  dsimp only at hmain hmix
  linarith

end ComplexityBounds

end Papers.arxiv_2608_23554
