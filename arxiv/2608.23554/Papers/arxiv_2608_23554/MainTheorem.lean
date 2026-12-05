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

public import Papers.arxiv_2608_23554.MainTheoremUniform
public import Papers.arxiv_2608_23554.MaskingNonneg

/-!
# Main Theorems: Unified Uniform, Remasking ($0 < p_M \le 1$), and Pure Masking Complexity Bounds

This module assembles the headline results of `arXiv:2608.23554v1` across all regimes, together
with unconditional non-degenerate non-vacuity witnesses:

1. **Unified Theorem 1 for Remasking ($0 < p_M \le 1$)**:
   - `thm_main_remask` and `thm_main_remask_of_scoreEntropyBound`: end-to-end KL guarantee across
     the entire closed-right interval $0 < p_M \le 1$ (for $q_0 > 0$ and $\widehat{p}_0 > 0$),
     joining `thm_main_remask_lt_one` ($0 < p_M < 1$) and `thm_main_mask_of_pos` ($p_M = 1$).
   - `thm_main_complexity_remask`: adaptive-grid complexity bound across all $0 < p_M \le 1$ with
     $T \ge \max(1, \log(2 d \log S / \varepsilon))$ and
     $N > 3(T - 1 - \log \delta)$, $N \ge 444 (T - 1 - \log \delta) \mathrm{DTC}(q_0) /
     \varepsilon$,
     yielding $\mathrm{KL}(q_\delta \,\|\, p_{t_N}) \le 625\,\varepsilon_{\mathrm{score}} +
     \varepsilon$.
2. **Pure Masking ($p_M = 1$) Complexity Bounds for Arbitrary $q_0 \ge 0$ (Theorem 1 & Appendix
D)**:
   - `thm_main_complexity_mask_etc`: sharp adaptive-grid complexity bound in terms of the effective
     total correlation $\mathcal{D}(q_0)$ (`effectiveTotalCorrelation S q0`), holding for any
     probability distribution $q_0 \ge 0$ with $\sum q_0 = 1$ (including `repetitionCodeDist d`),
     yielding $\mathrm{KL}(q_\delta \,\|\, p_{t_N}) \le 2\,\varepsilon_{\mathrm{score}} +
     \varepsilon$
     with $N \ge 12 (T - 1 - \log \delta) \mathcal{D}(q_0) / \varepsilon$.
   - `thm_main_complexity_mask`: corresponding DTC complexity bound for arbitrary $q_0 \ge 0$.
3. **Unconditional Non-Degenerate Non-Vacuity Witnesses**:
   - `nonvacuous_thm_main_complexity_uniform`,
     `nonvacuous_thm_main_complexity_remask_lt_one`,
     `nonvacuous_thm_main_complexity_remask_one`,
     `nonvacuous_thm_main_complexity_mask`: concrete non-product witnesses on $S = 2, d = 2$
     (built from `repetitionCodeDist 2`, with $\mathrm{DTC} > 0$) verifying joint satisfiability of
     all hypotheses of the headline theorems.

## Main declarations

- `Papers.arxiv_2608_23554.thm_main_remask`,
  `Papers.arxiv_2608_23554.thm_main_remask_of_scoreEntropyBound`,
  `Papers.arxiv_2608_23554.thm_main_complexity_remask`,
  `Papers.arxiv_2608_23554.thm_main_complexity_mask_etc`,
  `Papers.arxiv_2608_23554.thm_main_complexity_mask`.
- `Papers.arxiv_2608_23554.nonvacuous_thm_main_complexity_uniform`,
  `Papers.arxiv_2608_23554.nonvacuous_thm_main_complexity_remask_lt_one`,
  `Papers.arxiv_2608_23554.nonvacuous_thm_main_complexity_remask_one`,
  `Papers.arxiv_2608_23554.nonvacuous_thm_main_complexity_mask`.

## Source correspondence

- `results.tex`:
  `thm_main_remask`, `thm_main_remask_of_scoreEntropyBound`, `thm_main_complexity_remask`,
  `thm_main_complexity_mask`.
- `appendix/etc.tex` (lines 43–51):
  `thm_main_complexity_mask_etc`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_23554

open Finset InformationTheory Matrix

public section

variable {d : ℕ}

/-! ### 1. Unified Remasking Main Theorem ($0 < p_M \le 1$) -/

private lemma scoreEntropyLoss_remask_one_nonneg (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ i xM c, 0 < p0Hat i xM c) (hp0Hat_sum : ∀ i xM, ∑ c, p0Hat i xM c = 1) :
    0 ≤ scoreEntropyLoss (productRateMatrix d (remaskQtok S 1))
      (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 ℓ))
      (estScore (fun i xM ↦
        estTimeCondProb (remaskTokenLift (p0Hat i xM)) (remaskNu S 1 ℓ) ℓ))
      (concreteScore (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 ℓ))) := by
  rw [scoreEntropyLoss_remask_one_eq_opt S q0 hℓ p0Hat hp0Hat_sum,
    scoreEntropyLoss_optMask_eq S q0 hq0_pos hℓ (fun i zM ↦ p0Hat i (optEmb ∘ zM))
      (fun i zM c ↦ hp0Hat_pos i _ c) (fun i zM ↦ hp0Hat_sum i _)]
  exact mul_nonneg (Real.exp_pos (-ℓ)).le
    (condLooKLDivOptMask_nonneg S hq0_pos hℓ _ (fun i zM c ↦ hp0Hat_pos i _ c)
      (fun i zM ↦ hp0Hat_sum i _))

/-- **Theorem 1 (`\label{thm:main}`, unified for all $0 < p_M \le 1$, $q_0 > 0$)**:
for any $p_M \in (0, 1]$, strictly positive target $q_0 > 0$, strictly positive denoiser
$\widehat{p}_0 > 0$, and non-decreasing grid $0 = t_0 \le \dots \le t_N < T$ with
$t_{k+1} - t_k \le \kappa \min(1, T - t_{k+1})$ ($0 \le \kappa \le 1$), initializing Algorithm 1 at
`remaskNoiseDist d S pM T` satisfies
$$\mathrm{KL}(q_{T - t_N} \,\|\, p_{t_N}) \le e^{-T} d \log S +
  625\,\varepsilon_{\mathrm{score}} + 74\,\kappa\,\mathrm{DTC}(q_0).$$ -/
theorem thm_main_remask (S : ℕ) [NeZero S] {pM : ℝ} (hp0 : 0 < pM) (hp1 : pM ≤ 1)
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (N : ℕ) (T κ escore : ℝ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = 0) (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ k i xMinus c, 0 < p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1)
    (hse : ∑ k : Fin N, (t k.succ - t k.castSucc) *
      scoreEntropyLoss (productRateMatrix d (remaskQtok S pM))
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM (T - t k.castSucc)))
        (estScore (fun i xMinus ↦
          estTimeCondProb (remaskTokenLift (p0Hat k i xMinus))
            (remaskNu S pM (T - t k.castSucc)) (T - t k.castSucc)))
        (concreteScore (forwardMarginal (remaskLiftDist q0)
          (fun _ ↦ remaskTransition S pM (T - t k.castSucc)))) ≤ escore) :
    let q := fun r ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM r)
    let μ : ℕ → Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ := fun k ↦
      remaskSamplerKernel S pM (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (remaskNoiseDist d S pM T) μ N) ≤
      Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) + 625 * escore +
        74 * κ * dualTotalCorrelation q0 := by
  intro q μ
  have hT_pos : 0 < T := by
    have h0_le : t 0 ≤ t (Fin.last N) :=
      (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.zero_le (Fin.last N))
    linarith
  rcases lt_or_eq_of_le hp1 with hp_lt | rfl
  · have hmain := thm_main_remask_lt_one S hp0 hp_lt q0 (fun x0 ↦ (hq0_pos x0).le) hq0_sum
      (remaskNoiseDist d S pM T) (remaskNoiseDist_pos d S hp0 hp_lt hT_pos) N T κ escore t
      ht0 ht_mono hTN hκ0 hκ1 hstep p0Hat (fun k i xM c ↦ (hp0Hat_pos k i xM c).le) hp0Hat_sum hse
    have hmix := kl_remask_forwardMarginal_le S (fun x0 ↦ (hq0_pos x0).le) hq0_sum
      hp0.le hp_lt.le hT_pos
    dsimp only at hmain hmix
    linarith
  · have hmain := thm_main_mask_of_pos S q0 hq0_pos hq0_sum N T κ escore t
      ht0 ht_mono hTN hκ0 hκ1 hstep p0Hat hp0Hat_pos hp0Hat_sum hse
    have he_nn : 0 ≤ escore := le_trans (sum_nonneg fun k _ ↦ mul_nonneg
      (sub_nonneg.mpr (ht_mono k))
      (scoreEntropyLoss_remask_one_nonneg S q0 hq0_pos (by
        have hle : t k.castSucc ≤ t (Fin.last N) :=
          (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.castSucc)
        linarith) (p0Hat k) (hp0Hat_pos k) (hp0Hat_sum k))) hse
    have hdtc_nn : 0 ≤ dualTotalCorrelation q0 :=
      dualTotalCorrelation_nonneg (fun x0 ↦ (hq0_pos x0).le) hq0_sum
    have hκdtc_nn : 0 ≤ κ * dualTotalCorrelation q0 := mul_nonneg hκ0 hdtc_nn
    dsimp only at hmain
    linarith

/-- **Theorem 1 (`\label{thm:main}`, unified $0 < p_M \le 1$, via `ScoreEntropyBound`)**:
convenience wrapper accepting Assumption 1 as `ScoreEntropyBound`. -/
theorem thm_main_remask_of_scoreEntropyBound (S : ℕ) [NeZero S] {pM : ℝ}
    (hp0 : 0 < pM) (hp1 : pM ≤ 1)
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (N : ℕ) (T κ escore : ℝ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = 0) (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ k i xMinus c, 0 < p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1)
    (sHat : ℝ → (Fin d → RemaskState S) → (Fin d → RemaskState S) → ℝ)
    (hsHat_eq : ∀ k : Fin N,
      sHat (T - t k.castSucc) =
        estScore (fun i xMinus ↦
          estTimeCondProb (remaskTokenLift (p0Hat k i xMinus))
            (remaskNu S pM (T - t k.castSucc)) (T - t k.castSucc)))
    (hse : ScoreEntropyBound N T t
      (fun _ ↦ productRateMatrix d (remaskQtok S pM))
      (fun r ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM r))
      sHat
      (fun r ↦ concreteScore (forwardMarginal (remaskLiftDist q0)
        (fun _ ↦ remaskTransition S pM r)))
      escore) :
    let q := fun r ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM r)
    let μ : ℕ → Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ := fun k ↦
      remaskSamplerKernel S pM (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (remaskNoiseDist d S pM T) μ N) ≤
      Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) + 625 * escore +
        74 * κ * dualTotalCorrelation q0 := by
  rw [scoreEntropyBound_def] at hse
  have hse' : ∑ k : Fin N, (t k.succ - t k.castSucc) *
      scoreEntropyLoss (productRateMatrix d (remaskQtok S pM))
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM (T - t k.castSucc)))
        (estScore (fun i xMinus ↦
          estTimeCondProb (remaskTokenLift (p0Hat k i xMinus))
            (remaskNu S pM (T - t k.castSucc)) (T - t k.castSucc)))
        (concreteScore (forwardMarginal (remaskLiftDist q0)
          (fun _ ↦ remaskTransition S pM (T - t k.castSucc)))) ≤ escore := by
    refine le_trans (le_of_eq (sum_congr rfl fun k _ ↦ ?_)) hse
    rw [hsHat_eq k]
  exact thm_main_remask S hp0 hp1 q0 hq0_pos hq0_sum N T κ escore t ht0 ht_mono hTN hκ0 hκ1 hstep
    p0Hat hp0Hat_pos hp0Hat_sum hse'

/-- **Theorem 1 (`\label{thm:main}`, unified complexity bound for ALL $0 < p_M \le 1$, $q_0 > 0$)**:
for any $p_M \in (0, 1]$, target accuracy $\varepsilon > 0$, early stopping $\delta \in (0, 1)$,
horizon $T \ge \max(1, \log(2 d \log S / \varepsilon))$, and step count
$N > 3 (T - 1 - \log \delta)$ with
$N \ge \frac{444 (T - 1 - \log \delta)\,\mathrm{DTC}(q_0)}{\varepsilon}$,
running Algorithm 1 along `adaptiveGrid T δ N` initialized at `remaskNoiseDist d S pM T` satisfies
$$\mathrm{KL}(q_\delta \,\|\, p_{t_N}) \le 625\,\varepsilon_{\mathrm{score}} + \varepsilon.$$ -/
theorem thm_main_complexity_remask (S d : ℕ) [NeZero S] {pM : ℝ}
    (hp0 : 0 < pM) (hp1 : pM ≤ 1)
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {ε δ T escore : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT : max 1 (Real.log (2 * (d : ℝ) * Real.log (S : ℝ) / ε)) ≤ T)
    {N : ℕ}
    (hN_step : 3 * (T - 1 - Real.log δ) < (N : ℝ))
    (hN_dtc : 444 * (T - 1 - Real.log δ) * dualTotalCorrelation q0 / ε ≤ (N : ℝ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ k i xMinus c, 0 < p0Hat k i xMinus c)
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
    let q := fun r ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM r)
    let μ : ℕ → Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ := fun k ↦
      remaskSamplerKernel S pM (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (remaskNoiseDist d S pM T) μ N) ≤
      625 * escore + ε := by
  intro t q μ
  obtain ⟨hT1, hmix_eps⟩ := adaptiveGrid_horizon_bound S d hε hT
  have hN_dtc' : 6 * 74 * (T - 1 - Real.log δ) * dualTotalCorrelation q0 / ε ≤ (N : ℝ) := by
    linarith
  obtain ⟨ht0, _, ht_mono, hTN, hκ0, hκ1, hstep, hdtc_eps⟩ :=
    adaptiveGrid_stepCount_bound hT1 hδ0 hδ1 hε hN_step hN_dtc'
  have hmain := thm_main_remask S hp0 hp1 q0 hq0_pos hq0_sum N T
    (3 * (T - 1 - Real.log δ) / (N : ℝ)) escore t ht0 ht_mono hTN hκ0 hκ1 hstep
    p0Hat hp0Hat_pos hp0Hat_sum hse
  dsimp only at hmain
  linarith

/-! ### 2. Pure Masking ($p_M = 1$) Complexity Bounds for Arbitrary $q_0 \ge 0$ -/

/-- **Theorem 1 / Appendix D complexity bound at $p_M = 1$ (arbitrary
$q_0 \ge 0$, effective total correlation $\mathcal{D}(q_0)$)**: for any probability distribution
$q_0 \ge 0$ with $\sum q_0 = 1$ (including distributions with zero-probability states such as
`repetitionCodeDist d`), target accuracy $\varepsilon > 0$, early stopping $\delta \in (0, 1)$,
horizon $T \ge \max(1, \log(2 d \log S / \varepsilon))$, and step count
$N > 3 (T - 1 - \log \delta)$ with
$N \ge \frac{12 (T - 1 - \log \delta)\,\mathcal{D}(q_0)}{\varepsilon}$,
running Algorithm 1 along `adaptiveGrid T δ N` initialized at `remaskNoiseDist d S 1 T` satisfies
$$\mathrm{KL}(q_\delta \,\|\, p_{t_N}) \le 2\,\varepsilon_{\mathrm{score}} + \varepsilon.$$ -/
theorem thm_main_complexity_mask_etc (S d : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {ε δ T escore : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT : max 1 (Real.log (2 * (d : ℝ) * Real.log (S : ℝ) / ε)) ≤ T)
    {N : ℕ}
    (hN_step : 3 * (T - 1 - Real.log δ) < (N : ℝ))
    (hN_etc : 12 * (T - 1 - Real.log δ) * effectiveTotalCorrelation S q0 / ε ≤ (N : ℝ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ k i xMinus c, 0 < p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1)
    (hse : ∑ k : Fin N,
      (adaptiveGrid T δ N k.succ - adaptiveGrid T δ N k.castSucc) *
        maskScoreEntropyLoss S q0 (T - adaptiveGrid T δ N k.castSucc) (p0Hat k) ≤ escore) :
    let t := adaptiveGrid T δ N
    let q := fun r ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 r)
    let μ : ℕ → Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ := fun k ↦
      remaskSamplerKernel S 1 (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (remaskNoiseDist d S 1 T) μ N) ≤
      2 * escore + ε := by
  intro t q μ
  obtain ⟨hT1, hmix_eps⟩ := adaptiveGrid_horizon_bound S d hε hT
  have hN_etc' : 6 * 2 * (T - 1 - Real.log δ) * effectiveTotalCorrelation S q0 / ε ≤ (N : ℝ) := by
    linarith
  obtain ⟨ht0, _, ht_mono, hTN, hκ0, hκ1, hstep, hetc_eps⟩ :=
    adaptiveGrid_stepCount_bound hT1 hδ0 hδ1 hε hN_step hN_etc'
  have hmain := thm_main_mask_etc_of_nonneg S q0 hq0_nn hq0_sum N T
    (3 * (T - 1 - Real.log δ) / (N : ℝ)) escore t ht0 ht_mono hTN hκ0 hκ1 hstep
    p0Hat hp0Hat_pos hp0Hat_sum hse
  dsimp only at hmain
  linarith

/-- **Theorem 1 complexity bound at $p_M = 1$ (arbitrary $q_0 \ge 0$, DTC
bound)**: same adaptive-grid guarantee stated directly in terms of $\mathrm{DTC}(q_0)$ with
$N \ge \frac{12 (T - 1 - \log \delta)\,\mathrm{DTC}(q_0)}{\varepsilon}$. -/
theorem thm_main_complexity_mask (S d : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {ε δ T escore : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT : max 1 (Real.log (2 * (d : ℝ) * Real.log (S : ℝ) / ε)) ≤ T)
    {N : ℕ}
    (hN_step : 3 * (T - 1 - Real.log δ) < (N : ℝ))
    (hN_dtc : 12 * (T - 1 - Real.log δ) * dualTotalCorrelation q0 / ε ≤ (N : ℝ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ k i xMinus c, 0 < p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1)
    (hse : ∑ k : Fin N,
      (adaptiveGrid T δ N k.succ - adaptiveGrid T δ N k.castSucc) *
        maskScoreEntropyLoss S q0 (T - adaptiveGrid T δ N k.castSucc) (p0Hat k) ≤ escore) :
    let t := adaptiveGrid T δ N
    let q := fun r ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 r)
    let μ : ℕ → Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ := fun k ↦
      remaskSamplerKernel S 1 (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (remaskNoiseDist d S 1 T) μ N) ≤
      2 * escore + ε := by
  intro t q μ
  obtain ⟨hT1, hmix_eps⟩ := adaptiveGrid_horizon_bound S d hε hT
  have hN_dtc' : 6 * 2 * (T - 1 - Real.log δ) * dualTotalCorrelation q0 / ε ≤ (N : ℝ) := by
    linarith
  obtain ⟨ht0, _, ht_mono, hTN, hκ0, hκ1, hstep, hdtc_eps⟩ :=
    adaptiveGrid_stepCount_bound hT1 hδ0 hδ1 hε hN_step hN_dtc'
  have hmain := thm_main_mask_of_nonneg S q0 hq0_nn hq0_sum N T
    (3 * (T - 1 - Real.log δ) / (N : ℝ)) escore t ht0 ht_mono hTN hκ0 hκ1 hstep
    p0Hat hp0Hat_pos hp0Hat_sum hse
  dsimp only at hmain
  linarith

/-! ### 3. Unconditional Non-Degenerate Non-Vacuity Witnesses -/

private lemma log_two_lt_one : Real.log (2 : ℝ) < 1 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have h2 := Real.log_lt_log (by norm_num) h1
  rwa [Real.log_exp] at h2

private lemma horizon_three_ge_max :
    max 1 (Real.log (2 * (2 : ℝ) * Real.log (2 : ℝ) / 1)) ≤ (3 : ℝ) := by
  refine max_le (by norm_num) ?_
  have hpos : 0 < 2 * (2 : ℝ) * Real.log (2 : ℝ) / 1 := by
    have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hle := Real.log_le_sub_one_of_pos hpos
  have hlt := log_two_lt_one
  linarith

private lemma step_term_three_half_lt_three :
    (3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹) < 3 := by
  rw [Real.log_inv]
  linarith [log_two_lt_one]

/-- Unconditional non-degenerate non-vacuity witness for `thm_main_complexity_uniform`:
instantiated on $S = 2, d = 2$ with the correlated binary repetition code `repetitionCodeDist 2`
($\mathrm{DTC}(q_0) = \log 2 > 0$). -/
theorem nonvacuous_thm_main_complexity_uniform :
    ∃ (q0 : (Fin 2 → Fin 2) → ℝ) (ε δ T escore : ℝ) (N : ℕ)
      (p0Hat : ℕ → (i : Fin 2) → ({j : Fin 2 // j ≠ i} → Fin 2) → Fin 2 → ℝ),
      (∀ x0, 0 ≤ q0 x0) ∧
      (∑ x0 : Fin 2 → Fin 2, q0 x0 = 1) ∧
      0 < dualTotalCorrelation q0 ∧
      0 < ε ∧ 0 < δ ∧ δ < 1 ∧
      max 1 (Real.log (2 * (2 : ℝ) * Real.log (2 : ℝ) / ε)) ≤ T ∧
      3 * (T - 1 - Real.log δ) < (N : ℝ) ∧
      84 * (T - 1 - Real.log δ) * dualTotalCorrelation q0 / ε ≤ (N : ℝ) ∧
      (∀ k i xMinus c, 0 ≤ p0Hat k i xMinus c) ∧
      (∀ k i xMinus, ∑ c : Fin 2, p0Hat k i xMinus c = 1) ∧
      (∑ k : Fin N,
        (adaptiveGrid T δ N k.succ - adaptiveGrid T δ N k.castSucc) *
          scoreEntropyLoss (productRateMatrix 2 (uniformQtok 2))
            (forwardMarginal q0
              (fun _ ↦ uniformTransition 2 (T - adaptiveGrid T δ N k.castSucc)))
            (estScore (fun i xMinus ↦
              estTimeCondProb (p0Hat k i xMinus)
                (uniformNu 2 (T - adaptiveGrid T δ N k.castSucc))
                (T - adaptiveGrid T δ N k.castSucc)))
            (concreteScore (forwardMarginal q0
              (fun _ ↦ uniformTransition 2 (T - adaptiveGrid T δ N k.castSucc)))) =
        escore) ∧
      let t := adaptiveGrid T δ N
      let q := fun r ↦ forwardMarginal q0 (fun _ ↦ uniformTransition 2 r)
      let μ : ℕ → Fin 2 → (Fin 2 → Fin 2) → Fin 2 → ℝ := fun k ↦
        uniformSamplerKernel 2 (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
      discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (uniformNoiseDist 2 2) μ N) ≤ 25 * escore + ε := by
  let q0 := repetitionCodeDist 2
  let p0Hat : ℕ → (i : Fin 2) → ({j : Fin 2 // j ≠ i} → Fin 2) → Fin 2 → ℝ :=
    fun _ _ _ _ ↦ (2 : ℝ)⁻¹
  let N : ℕ := 300
  let escore : ℝ := ∑ k : Fin N,
    (adaptiveGrid 3 (2 : ℝ)⁻¹ N k.succ - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc) *
      scoreEntropyLoss (productRateMatrix 2 (uniformQtok 2))
        (forwardMarginal q0
          (fun _ ↦ uniformTransition 2 (3 - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc)))
        (estScore (fun i xMinus ↦
          estTimeCondProb (p0Hat k i xMinus)
            (uniformNu 2 (3 - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc))
            (3 - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc)))
        (concreteScore (forwardMarginal q0
          (fun _ ↦ uniformTransition 2 (3 - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc))))
  have hdtc : dualTotalCorrelation q0 = Real.log 2 := dualTotalCorrelation_repetitionCodeDist le_rfl
  have hstep_lt : (3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹) < 3 := step_term_three_half_lt_three
  have hN_step : 3 * ((3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹)) < (N : ℝ) := by
    have : (N : ℝ) = 300 := by norm_num [N]
    linarith
  have hN_dtc : 84 * ((3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹)) * dualTotalCorrelation q0 / 1 ≤
    (N : ℝ) := by
    rw [hdtc, div_one]
    have hpos : 0 < (3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹) := by
      rw [Real.log_inv]; linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have h1 : 84 * ((3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹)) * Real.log 2 ≤ 84 * 3 * 1 := by
      nlinarith [log_two_lt_one, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have : (N : ℝ) = 300 := by norm_num [N]
    linarith
  refine ⟨q0, 1, (2 : ℝ)⁻¹, 3, escore, N, p0Hat, repetitionCodeDist_nonneg 2,
    sum_repetitionCodeDist (by norm_num), ?_, by norm_num, by norm_num, by norm_num,
    horizon_three_ge_max, hN_step, hN_dtc, (fun _ _ _ _ ↦ by norm_num),
    (fun _ _ _ ↦ by simp [p0Hat]), rfl, ?_⟩
  · rw [hdtc]; exact Real.log_pos (by norm_num)
  · exact thm_main_complexity_uniform 2 2 q0 (repetitionCodeDist_nonneg 2)
      (sum_repetitionCodeDist (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      horizon_three_ge_max hN_step hN_dtc p0Hat (fun _ _ _ _ ↦ by norm_num)
      (fun _ _ _ ↦ by simp [p0Hat]) le_rfl

/-- Unconditional non-degenerate non-vacuity witness for `thm_main_complexity_remask_lt_one`:
instantiated at $p_M = 1/2$, $S = 2, d = 2$ on `repetitionCodeDist 2`
($\mathrm{DTC}(q_0) = \log 2 > 0$). -/
theorem nonvacuous_thm_main_complexity_remask_lt_one :
    ∃ (q0 : (Fin 2 → Fin 2) → ℝ) (ε δ T escore : ℝ) (N : ℕ)
      (p0Hat : ℕ → (i : Fin 2) → ({j : Fin 2 // j ≠ i} → RemaskState 2) → Fin 2 → ℝ),
      (∀ x0, 0 ≤ q0 x0) ∧
      (∑ x0 : Fin 2 → Fin 2, q0 x0 = 1) ∧
      0 < dualTotalCorrelation q0 ∧
      0 < ε ∧ 0 < δ ∧ δ < 1 ∧
      max 1 (Real.log (2 * (2 : ℝ) * Real.log (2 : ℝ) / ε)) ≤ T ∧
      3 * (T - 1 - Real.log δ) < (N : ℝ) ∧
      444 * (T - 1 - Real.log δ) * dualTotalCorrelation q0 / ε ≤ (N : ℝ) ∧
      (∀ k i xMinus c, 0 ≤ p0Hat k i xMinus c) ∧
      (∀ k i xMinus, ∑ c : Fin 2, p0Hat k i xMinus c = 1) ∧
      (∑ k : Fin N,
        (adaptiveGrid T δ N k.succ - adaptiveGrid T δ N k.castSucc) *
          scoreEntropyLoss (productRateMatrix 2 (remaskQtok 2 (2 : ℝ)⁻¹))
            (forwardMarginal (remaskLiftDist q0)
              (fun _ ↦ remaskTransition 2 (2 : ℝ)⁻¹ (T - adaptiveGrid T δ N k.castSucc)))
            (estScore (fun i xMinus ↦
              estTimeCondProb (remaskTokenLift (p0Hat k i xMinus))
                (remaskNu 2 (2 : ℝ)⁻¹ (T - adaptiveGrid T δ N k.castSucc))
                (T - adaptiveGrid T δ N k.castSucc)))
            (concreteScore (forwardMarginal (remaskLiftDist q0)
              (fun _ ↦ remaskTransition 2 (2 : ℝ)⁻¹ (T - adaptiveGrid T δ N k.castSucc)))) =
        escore) ∧
      let t := adaptiveGrid T δ N
      let q := fun r ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition 2 (2 : ℝ)⁻¹ r)
      let μ : ℕ → Fin 2 → (Fin 2 → RemaskState 2) → RemaskState 2 → ℝ := fun k ↦
        remaskSamplerKernel 2 (2 : ℝ)⁻¹ (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
      discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (remaskNoiseDist 2 2 (2 : ℝ)⁻¹ T) μ N) ≤ 625 * escore + ε := by
  let q0 := repetitionCodeDist 2
  let p0Hat : ℕ → (i : Fin 2) → ({j : Fin 2 // j ≠ i} → RemaskState 2) → Fin 2 → ℝ :=
    fun _ _ _ _ ↦ (2 : ℝ)⁻¹
  let N : ℕ := 1500
  let escore : ℝ := ∑ k : Fin N,
    (adaptiveGrid 3 (2 : ℝ)⁻¹ N k.succ - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc) *
      scoreEntropyLoss (productRateMatrix 2 (remaskQtok 2 (2 : ℝ)⁻¹))
        (forwardMarginal (remaskLiftDist q0)
          (fun _ ↦ remaskTransition 2 (2 : ℝ)⁻¹ (3 - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc)))
        (estScore (fun i xMinus ↦
          estTimeCondProb (remaskTokenLift (p0Hat k i xMinus))
            (remaskNu 2 (2 : ℝ)⁻¹ (3 - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc))
            (3 - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc)))
        (concreteScore (forwardMarginal (remaskLiftDist q0)
          (fun _ ↦ remaskTransition 2 (2 : ℝ)⁻¹ (3 - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc))))
  have hdtc : dualTotalCorrelation q0 = Real.log 2 := dualTotalCorrelation_repetitionCodeDist le_rfl
  have hstep_lt : (3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹) < 3 := step_term_three_half_lt_three
  have hN_step : 3 * ((3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹)) < (N : ℝ) := by
    have : (N : ℝ) = 1500 := by norm_num [N]
    linarith
  have hN_dtc : 444 * ((3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹)) * dualTotalCorrelation q0 / 1 ≤
    (N : ℝ) := by
    rw [hdtc, div_one]
    have hpos : 0 < (3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹) := by
      rw [Real.log_inv]; linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have h1 : 444 * ((3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹)) * Real.log 2 ≤ 444 * 3 * 1 := by
      nlinarith [log_two_lt_one, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have : (N : ℝ) = 1500 := by norm_num [N]
    linarith
  refine ⟨q0, 1, (2 : ℝ)⁻¹, 3, escore, N, p0Hat, repetitionCodeDist_nonneg 2,
    sum_repetitionCodeDist (by norm_num), ?_, by norm_num, by norm_num, by norm_num,
    horizon_three_ge_max, hN_step, hN_dtc, (fun _ _ _ _ ↦ by norm_num),
    (fun _ _ _ ↦ by simp [p0Hat]), rfl, ?_⟩
  · rw [hdtc]; exact Real.log_pos (by norm_num)
  · exact thm_main_complexity_remask_lt_one 2 2 (by norm_num) (by norm_num) q0
      (repetitionCodeDist_nonneg 2) (sum_repetitionCodeDist (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) horizon_three_ge_max hN_step hN_dtc p0Hat
      (fun _ _ _ _ ↦ by norm_num) (fun _ _ _ ↦ by simp [p0Hat]) le_rfl

/-- Unconditional non-degenerate non-vacuity witness for `thm_main_complexity_remask` at the
boundary $p_M = 1$ ($q_0 > 0$): instantiated on $S = 2, d = 2$ with the strictly positive
correlated mixture $q_0 = \frac{1}{2}\,\mathrm{Rep}_2 + \frac{1}{2}\,\mathrm{Unif}$. -/
theorem nonvacuous_thm_main_complexity_remask_one :
    ∃ (q0 : (Fin 2 → Fin 2) → ℝ) (ε δ T escore : ℝ) (N : ℕ)
      (p0Hat : ℕ → (i : Fin 2) → ({j : Fin 2 // j ≠ i} → RemaskState 2) → Fin 2 → ℝ),
      (∀ x0, 0 < q0 x0) ∧
      (∑ x0 : Fin 2 → Fin 2, q0 x0 = 1) ∧
      0 < ε ∧ 0 < δ ∧ δ < 1 ∧
      max 1 (Real.log (2 * (2 : ℝ) * Real.log (2 : ℝ) / ε)) ≤ T ∧
      3 * (T - 1 - Real.log δ) < (N : ℝ) ∧
      444 * (T - 1 - Real.log δ) * dualTotalCorrelation q0 / ε ≤ (N : ℝ) ∧
      (∀ k i xMinus c, 0 < p0Hat k i xMinus c) ∧
      (∀ k i xMinus, ∑ c : Fin 2, p0Hat k i xMinus c = 1) ∧
      (∑ k : Fin N,
        (adaptiveGrid T δ N k.succ - adaptiveGrid T δ N k.castSucc) *
          scoreEntropyLoss (productRateMatrix 2 (remaskQtok 2 1))
            (forwardMarginal (remaskLiftDist q0)
              (fun _ ↦ remaskTransition 2 1 (T - adaptiveGrid T δ N k.castSucc)))
            (estScore (fun i xMinus ↦
              estTimeCondProb (remaskTokenLift (p0Hat k i xMinus))
                (remaskNu 2 1 (T - adaptiveGrid T δ N k.castSucc))
                (T - adaptiveGrid T δ N k.castSucc)))
            (concreteScore (forwardMarginal (remaskLiftDist q0)
              (fun _ ↦ remaskTransition 2 1 (T - adaptiveGrid T δ N k.castSucc)))) =
        escore) ∧
      let t := adaptiveGrid T δ N
      let q := fun r ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition 2 1 r)
      let μ : ℕ → Fin 2 → (Fin 2 → RemaskState 2) → RemaskState 2 → ℝ := fun k ↦
        remaskSamplerKernel 2 1 (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
      discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (remaskNoiseDist 2 2 1 T) μ N) ≤ 625 * escore + ε := by
  let q0 : (Fin 2 → Fin 2) → ℝ := fun x ↦
    (2 : ℝ)⁻¹ * repetitionCodeDist 2 x + (2 : ℝ)⁻¹ * uniformNoiseDist 2 2 x
  have hq0_pos : ∀ x, 0 < q0 x := fun x ↦ by
    have h1 : 0 ≤ (2 : ℝ)⁻¹ * repetitionCodeDist 2 x :=
      mul_nonneg (by norm_num) (repetitionCodeDist_nonneg 2 x)
    have h2 : 0 < (2 : ℝ)⁻¹ * uniformNoiseDist 2 2 x :=
      mul_pos (by norm_num) (uniformNoiseDist_pos 2 2 x)
    dsimp only [q0]; linarith
  have hq0_sum : ∑ x : Fin 2 → Fin 2, q0 x = 1 := by
    simp_rw [q0, sum_add_distrib, ← mul_sum, sum_repetitionCodeDist (by norm_num : 1 ≤ 2),
      sum_uniformNoiseDist]
    norm_num
  have hdtc_le : dualTotalCorrelation q0 ≤ 2 := by
    have hdtc_le_H : dualTotalCorrelation q0 ≤ shannonEntropy q0 := by
      rw [dualTotalCorrelation_def]
      have hcc : 0 ≤ ∑ i : Fin 2, condCoordEntropy q0 i :=
        sum_nonneg fun i _ ↦ condCoordEntropy_nonneg (fun x ↦ (hq0_pos x).le) i
      linarith
    have hkl := discreteKLDiv_nonneg (fun x ↦ (hq0_pos x).le)
      (fun x ↦ (uniformNoiseDist_pos 2 2 x).le) hq0_sum (sum_uniformNoiseDist 2 2)
      (fun x h0 ↦ absurd h0 (uniformNoiseDist_pos 2 2 x).ne')
    rw [discreteKLDiv_eq_sum] at hkl
    have hH_le : shannonEntropy q0 ≤ 2 * Real.log 2 := by
      have heq : ∑ x : Fin 2 → Fin 2, q0 x * Real.log (q0 x / uniformNoiseDist 2 2 x) =
          -shannonEntropy q0 + 2 * Real.log 2 := by
        rw [shannonEntropy_def, neg_neg]
        have h1 : ∀ x : Fin 2 → Fin 2, q0 x * Real.log (q0 x / uniformNoiseDist 2 2 x) =
            q0 x * Real.log (q0 x) + q0 x * (2 * Real.log 2) := fun x ↦ by
          rw [uniformNoiseDist_apply, inv_pow, div_eq_mul_inv, inv_inv,
            Real.log_mul (hq0_pos x).ne' (by norm_num), Real.log_pow]
          push_cast; ring
        simp_rw [h1, sum_add_distrib, ← sum_mul, hq0_sum, one_mul]
      linarith
    linarith [log_two_lt_one]
  let p0Hat : ℕ → (i : Fin 2) → ({j : Fin 2 // j ≠ i} → RemaskState 2) → Fin 2 → ℝ :=
    fun _ _ _ _ ↦ (2 : ℝ)⁻¹
  let N : ℕ := 3000
  let escore : ℝ := ∑ k : Fin N,
    (adaptiveGrid 3 (2 : ℝ)⁻¹ N k.succ - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc) *
      scoreEntropyLoss (productRateMatrix 2 (remaskQtok 2 1))
        (forwardMarginal (remaskLiftDist q0)
          (fun _ ↦ remaskTransition 2 1 (3 - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc)))
        (estScore (fun i xMinus ↦
          estTimeCondProb (remaskTokenLift (p0Hat k i xMinus))
            (remaskNu 2 1 (3 - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc))
            (3 - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc)))
        (concreteScore (forwardMarginal (remaskLiftDist q0)
          (fun _ ↦ remaskTransition 2 1 (3 - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc))))
  have hstep_lt : (3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹) < 3 := step_term_three_half_lt_three
  have hN_step : 3 * ((3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹)) < (N : ℝ) := by
    have : (N : ℝ) = 3000 := by norm_num [N]
    linarith
  have hN_dtc : 444 * ((3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹)) * dualTotalCorrelation q0 / 1 ≤
      (N : ℝ) := by
    rw [div_one]
    have hpos : 0 < (3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹) := by
      rw [Real.log_inv]; linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have hdtc_nn : 0 ≤ dualTotalCorrelation q0 :=
      dualTotalCorrelation_nonneg (fun x ↦ (hq0_pos x).le) hq0_sum
    have h1 : 444 * ((3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹)) * dualTotalCorrelation q0 ≤
        444 * 3 * 2 := by nlinarith
    have : (N : ℝ) = 3000 := by norm_num [N]
    linarith
  refine ⟨q0, 1, (2 : ℝ)⁻¹, 3, escore, N, p0Hat, hq0_pos, hq0_sum, by norm_num, by norm_num,
    by norm_num, horizon_three_ge_max, hN_step, hN_dtc, (fun _ _ _ _ ↦ by norm_num),
    (fun _ _ _ ↦ by simp [p0Hat]), rfl, ?_⟩
  exact thm_main_complexity_remask 2 2 zero_lt_one le_rfl q0 hq0_pos hq0_sum
    (by norm_num) (by norm_num) (by norm_num) horizon_three_ge_max hN_step hN_dtc p0Hat
    (fun _ _ _ _ ↦ by norm_num) (fun _ _ _ ↦ by simp [p0Hat]) le_rfl

/-- Unconditional non-degenerate non-vacuity witness for `thm_main_complexity_mask`:
instantiated on $S = 2, d = 2$ with `repetitionCodeDist 2` ($\mathrm{DTC}(q_0) = \log 2 > 0$,
zero-probability states present). -/
theorem nonvacuous_thm_main_complexity_mask :
    ∃ (q0 : (Fin 2 → Fin 2) → ℝ) (ε δ T escore : ℝ) (N : ℕ)
      (p0Hat : ℕ → (i : Fin 2) → ({j : Fin 2 // j ≠ i} → RemaskState 2) → Fin 2 → ℝ),
      (∀ x0, 0 ≤ q0 x0) ∧
      (∑ x0 : Fin 2 → Fin 2, q0 x0 = 1) ∧
      0 < dualTotalCorrelation q0 ∧
      0 < ε ∧ 0 < δ ∧ δ < 1 ∧
      max 1 (Real.log (2 * (2 : ℝ) * Real.log (2 : ℝ) / ε)) ≤ T ∧
      3 * (T - 1 - Real.log δ) < (N : ℝ) ∧
      12 * (T - 1 - Real.log δ) * dualTotalCorrelation q0 / ε ≤ (N : ℝ) ∧
      (∀ k i xMinus c, 0 < p0Hat k i xMinus c) ∧
      (∀ k i xMinus, ∑ c : Fin 2, p0Hat k i xMinus c = 1) ∧
      (∑ k : Fin N,
        (adaptiveGrid T δ N k.succ - adaptiveGrid T δ N k.castSucc) *
          maskScoreEntropyLoss 2 q0 (T - adaptiveGrid T δ N k.castSucc) (p0Hat k) = escore) ∧
      let t := adaptiveGrid T δ N
      let q := fun r ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition 2 1 r)
      let μ : ℕ → Fin 2 → (Fin 2 → RemaskState 2) → RemaskState 2 → ℝ := fun k ↦
        remaskSamplerKernel 2 1 (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
      discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (remaskNoiseDist 2 2 1 T) μ N) ≤ 2 * escore + ε := by
  let q0 := repetitionCodeDist 2
  let p0Hat : ℕ → (i : Fin 2) → ({j : Fin 2 // j ≠ i} → RemaskState 2) → Fin 2 → ℝ :=
    fun _ _ _ _ ↦ (2 : ℝ)⁻¹
  let N : ℕ := 100
  let escore : ℝ := ∑ k : Fin N,
    (adaptiveGrid 3 (2 : ℝ)⁻¹ N k.succ - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc) *
      maskScoreEntropyLoss 2 q0 (3 - adaptiveGrid 3 (2 : ℝ)⁻¹ N k.castSucc) (p0Hat k)
  have hdtc : dualTotalCorrelation q0 = Real.log 2 := dualTotalCorrelation_repetitionCodeDist le_rfl
  have hstep_lt : (3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹) < 3 := step_term_three_half_lt_three
  have hN_step : 3 * ((3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹)) < (N : ℝ) := by
    have : (N : ℝ) = 100 := by norm_num [N]
    linarith
  have hN_dtc : 12 * ((3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹)) * dualTotalCorrelation q0 / 1 ≤
      (N : ℝ) := by
    rw [hdtc, div_one]
    have hpos : 0 < (3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹) := by
      rw [Real.log_inv]; linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have h1 : 12 * ((3 : ℝ) - 1 - Real.log ((2 : ℝ)⁻¹)) * Real.log 2 ≤ 12 * 3 * 1 := by
      nlinarith [log_two_lt_one, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have : (N : ℝ) = 100 := by norm_num [N]
    linarith
  refine ⟨q0, 1, (2 : ℝ)⁻¹, 3, escore, N, p0Hat, repetitionCodeDist_nonneg 2,
    sum_repetitionCodeDist (by norm_num), ?_, by norm_num, by norm_num, by norm_num,
    horizon_three_ge_max, hN_step, hN_dtc, (fun _ _ _ _ ↦ by norm_num),
    (fun _ _ _ ↦ by simp [p0Hat]), rfl, ?_⟩
  · rw [hdtc]; exact Real.log_pos (by norm_num)
  · exact thm_main_complexity_mask 2 2 q0 (repetitionCodeDist_nonneg 2)
      (sum_repetitionCodeDist (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
      horizon_three_ge_max hN_step hN_dtc p0Hat (fun _ _ _ _ ↦ by norm_num)
      (fun _ _ _ ↦ by simp [p0Hat]) le_rfl

end

end Papers.arxiv_2608_23554
