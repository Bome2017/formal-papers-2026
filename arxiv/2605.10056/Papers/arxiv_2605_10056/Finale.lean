module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divesh Aggarwal, Rishav Gupta, Li Zeyong,
   "Hardness Amplification for (Sparse) LPN", arXiv:2605.10056,
   https://arxiv.org/abs/2605.10056. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10056.ApproxToExact

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.Basic

/-!
# Combined Exact-to-Approximate Sparse LPN Hardness Amplification

This module formalizes Section 5.3 (`finale.tex:1-55`) of
"Hardness Amplification for (Sparse) LPN" (`arXiv:2605.10056`).

## Main results

* `Papers.arxiv_2605_10056.finale_small_M_filter_failure`,
  `finale_small_M_filter_failure_witness`: counterexample demonstrating that setting
  $M = \lceil 3\sqrt{\sigma}\, m \rceil$ in `finale.tex:4-6, 31-33` causes the filtering step at
  sparsity $k\sigma$ to output $\perp$ with probability at least $9/10$.
* `Papers.arxiv_2605_10056.finale_sparse_lpn_field`: repaired Theorem 5.3.2
  (`finale.tex:31-33`) with $M = \lceil 3\sqrt{k\sigma}\, m \rceil$.
* `Papers.arxiv_2605_10056.finale_sparse_lpn_binary`: repaired Theorem 5.3.1
  (`finale.tex:4-6`) with $M = \lceil 3\sqrt{k\sigma}\, m \rceil$.
-/

public section

namespace Papers.arxiv_2605_10056

open Real Matrix Cslib Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal BigOperators Cslib.Probability.PMF

/-! ### Counterexample for $M = \lceil 3\sqrt{\sigma}\, m \rceil$ (`finale.tex:4-6, 31-33`) -/

private lemma markov_exactWeight_count {F : Type} [Finite F] [Zero F] [DecidableEq F]
    {d s m M : ℕ} (hm : 0 < m) (rowDist : PMF (Fin d → F)) :
    ((lpnMatrixPMF rowDist M).toOuterMeasure {A | m ≤ (exactWeightRows s A).card}).toReal ≤
      (M : ℝ) * (rowDist.toOuterMeasure {v | hammingNorm v = s}).toReal / (m : ℝ) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [le_div_iff₀ hm0]
  have hstep1 :
      ((lpnMatrixPMF rowDist M).toOuterMeasure {A | m ≤ (exactWeightRows s A).card}).toReal *
          (m : ℝ) ≤
        ∑ A : Matrix (Fin M) (Fin d) F,
          (lpnMatrixPMF rowDist M A).toReal * ((exactWeightRows s A).card : ℝ) := by
    rw [PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
    refine Finset.sum_le_sum fun A _ ↦ ?_
    by_cases hA : m ≤ (exactWeightRows s A).card
    · simp only [Set.mem_ofPred_eq, hA, ↓reduceIte]
      have hle : (m : ℝ) ≤ ((exactWeightRows s A).card : ℝ) := by exact_mod_cast hA
      exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
    · simp only [Set.mem_ofPred_eq, hA, ↓reduceIte, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hstep2 :
      (∑ A : Matrix (Fin M) (Fin d) F,
          (lpnMatrixPMF rowDist M A).toReal * ((exactWeightRows s A).card : ℝ)) =
        (M : ℝ) * (rowDist.toOuterMeasure {v | hammingNorm v = s}).toReal := by
    have hcard : ∀ A : Matrix (Fin M) (Fin d) F,
        ((exactWeightRows s A).card : ℝ) =
          ∑ i : Fin M, if hammingNorm (A i) = s then (1 : ℝ) else 0 :=
      card_exactWeightRows_eq_sum s
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpi : lpnMatrixPMF rowDist M = PMF.piFin (fun _ : Fin M ↦ rowDist) := by
      ext A
      rw [lpnMatrixPMF_apply]
      change ∏ i : Fin M, rowDist (A i) = PMF.piFin (fun _ : Fin M ↦ rowDist) (fun i ↦ A i)
      rw [PMF.piFin_apply]
    have heach : ∀ i : Fin M,
        (∑ A : Matrix (Fin M) (Fin d) F,
            (lpnMatrixPMF rowDist M A).toReal * (if hammingNorm (A i) = s then (1 : ℝ) else 0)) =
          (rowDist.toOuterMeasure {v | hammingNorm v = s}).toReal := by
      intro i
      have hmarg : (lpnMatrixPMF rowDist M).map (fun A : Matrix (Fin M) (Fin d) F ↦ A i) =
          rowDist := by
        rw [hpi]
        exact PMF.piFin_map_eval (fun _ : Fin M ↦ rowDist) i
      have hpre : ((lpnMatrixPMF rowDist M).toOuterMeasure
            {A : Matrix (Fin M) (Fin d) F | hammingNorm (A i) = s}).toReal =
          (rowDist.toOuterMeasure {v | hammingNorm v = s}).toReal := by
        have hset : {A : Matrix (Fin M) (Fin d) F | hammingNorm (A i) = s} =
            (fun A : Matrix (Fin M) (Fin d) F ↦ A i) ⁻¹' {v | hammingNorm v = s} := rfl
        rw [hset, ← PMF.toOuterMeasure_map_apply, hmarg]
      rw [← hpre, PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      by_cases hAi : hammingNorm (A i) = s <;> simp [hAi]
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Public counterexample to the sample count $M = \lceil 3\sqrt{\sigma}\, m \rceil$ stated in
`finale.tex:4-6, 31-33`: when filtering rows of `approxSparseRowDistField F (k * n) (k * σ)`
to extract `m` rows of exact weight `k * σ`, taking `M = ⌈3√σ · m⌉` (missing the factor $\sqrt{k}$)
causes `filterExactWeightRows` to output `none` ($\perp$) with probability at least `9 / 10`
whenever `550 ≤ k`, `2 * σ ≤ n`, `1 ≤ σ`, and `1 ≤ m`. -/
theorem finale_small_M_filter_failure {F : Type} [Fintype F] [Zero F] [DecidableEq F]
    {n k σ m : ℕ} (hq : 2 ≤ Fintype.card F) (hn : 0 < n) (hσ0 : 1 ≤ σ)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n) (h2σ : 2 * σ ≤ n)
    (hk : 550 ≤ k) (hm : 1 ≤ m) :
    let M : ℕ := ⌈3 * Real.sqrt (σ : ℝ) * (m : ℝ)⌉₊
    have hkn : 0 < k * n := Nat.mul_pos (by omega) hn
    have hkσ : Fintype.card F * (k * σ) ≤ (Fintype.card F - 1) * (k * n) := by
      calc Fintype.card F * (k * σ) = k * (Fintype.card F * σ) := by ring
        _ ≤ k * ((Fintype.card F - 1) * n) := Nat.mul_le_mul_left k hσ
        _ = (Fintype.card F - 1) * (k * n) := by ring
    (9 : ℝ) / 10 ≤
      ((lpnMatrixPMF (approxSparseRowDistField F (k * n) (k * σ) hq hkn hkσ) M).toOuterMeasure
        {A | (exactWeightRows (k * σ) A).card < m}).toReal := by
  intro M hkn hkσ
  have hσ_pos : (0 : ℝ) < σ := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hks_pos : 1 ≤ k * σ := Nat.mul_pos (by omega) (by omega)
  have hks_lt : k * σ < k * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hp_hi :
      ((approxSparseRowDistField F (k * n) (k * σ) hq hkn hkσ).toOuterMeasure
        {v | hammingNorm v = k * σ}).toReal ≤ 1 / (40 * Real.sqrt (σ : ℝ)) := by
    rw [approxSparseRowDistField_prob_exactWeight hq hkn hkσ]
    refine (binom_mode_bounds hks_pos hks_lt).2.trans ?_
    have hratio : ((k * σ : ℕ) : ℝ) / ((k * n : ℕ) : ℝ) ≤ 1 / 2 := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have h2σ' : (2 : ℝ) * σ ≤ n := by exact_mod_cast h2σ
      nlinarith
    have h1sub : (1 : ℝ) / 2 ≤ 1 - ((k * σ : ℕ) : ℝ) / ((k * n : ℕ) : ℝ) := by linarith
    have hrad : (40 * Real.sqrt (σ : ℝ)) ^ 2 ≤
        2 * Real.pi * ((k * σ : ℕ) : ℝ) * (1 - ((k * σ : ℕ) : ℝ) / ((k * n : ℕ) : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt hσ_pos.le]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hk550 : (550 : ℝ) ≤ k := by exact_mod_cast hk
      have hks_cast : ((k * σ : ℕ) : ℝ) = (k : ℝ) * (σ : ℝ) := by push_cast; ring
      calc (40 : ℝ) ^ 2 * (σ : ℝ)
          ≤ 2 * Real.pi * ((k : ℝ) * (σ : ℝ)) * (1 / 2) := by nlinarith
        _ = 2 * Real.pi * ((k * σ : ℕ) : ℝ) * (1 / 2) := by rw [← hks_cast]
        _ ≤ 2 * Real.pi * ((k * σ : ℕ) : ℝ) * (1 - ((k * σ : ℕ) : ℝ) / ((k * n : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1sub (by positivity)
    have hsqrt_le : 40 * Real.sqrt (σ : ℝ) ≤
        Real.sqrt (2 * Real.pi * ((k * σ : ℕ) : ℝ) *
          (1 - ((k * σ : ℕ) : ℝ) / ((k * n : ℕ) : ℝ))) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 40 * Real.sqrt (σ : ℝ))]
      exact Real.sqrt_le_sqrt hrad
    exact one_div_le_one_div_of_le (by positivity) hsqrt_le
  have hM_le : (M : ℝ) ≤ 4 * Real.sqrt (σ : ℝ) * (m : ℝ) := by
    have hlt : (M : ℝ) < 3 * Real.sqrt (σ : ℝ) * (m : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1le : (1 : ℝ) ≤ Real.sqrt (σ : ℝ) * (m : ℝ) := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (σ : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hσ0)
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    linarith
  have hmarkov := markov_exactWeight_count (s := k * σ) (M := M) (by omega : 0 < m)
    (approxSparseRowDistField F (k * n) (k * σ) hq hkn hkσ)
  have hgood_le :
      ((lpnMatrixPMF (approxSparseRowDistField F (k * n) (k * σ) hq hkn hkσ) M).toOuterMeasure
        {A | m ≤ (exactWeightRows (k * σ) A).card}).toReal ≤ 1 / 10 := by
    have hmul : (M : ℝ) *
        ((approxSparseRowDistField F (k * n) (k * σ) hq hkn hkσ).toOuterMeasure
          {v | hammingNorm v = k * σ}).toReal ≤
        (4 * Real.sqrt (σ : ℝ) * (m : ℝ)) * (1 / (40 * Real.sqrt (σ : ℝ))) :=
      mul_le_mul hM_le hp_hi ENNReal.toReal_nonneg (by positivity)
    have hsimp : (4 * Real.sqrt (σ : ℝ) * (m : ℝ)) * (1 / (40 * Real.sqrt (σ : ℝ))) / (m : ℝ) =
        1 / 10 := by
      field_simp [(Real.sqrt_pos.mpr hσ_pos).ne', hm_pos.ne']
      ring
    calc ((lpnMatrixPMF (approxSparseRowDistField F (k * n) (k * σ) hq hkn hkσ) M).toOuterMeasure
            {A | m ≤ (exactWeightRows (k * σ) A).card}).toReal
        ≤ (M : ℝ) *
            ((approxSparseRowDistField F (k * n) (k * σ) hq hkn hkσ).toOuterMeasure
              {v | hammingNorm v = k * σ}).toReal / (m : ℝ) := hmarkov
      _ ≤ (4 * Real.sqrt (σ : ℝ) * (m : ℝ)) * (1 / (40 * Real.sqrt (σ : ℝ))) / (m : ℝ) :=
          div_le_div_of_nonneg_right hmul hm_pos.le
      _ = 1 / 10 := hsimp
  have hcompl :
      ((lpnMatrixPMF (approxSparseRowDistField F (k * n) (k * σ) hq hkn hkσ) M).toOuterMeasure
          {A | m ≤ (exactWeightRows (k * σ) A).card}).toReal +
        ((lpnMatrixPMF (approxSparseRowDistField F (k * n) (k * σ) hq hkn hkσ) M).toOuterMeasure
          {A | (exactWeightRows (k * σ) A).card < m}).toReal = 1 := by
    have hset : {A : Matrix (Fin M) (Fin (k * n)) F | (exactWeightRows (k * σ) A).card < m} =
        {A : Matrix (Fin M) (Fin (k * n)) F | m ≤ (exactWeightRows (k * σ) A).card}ᶜ := by
      ext A; simp [not_le]
    rw [hset]
    exact PMF.toOuterMeasure_toReal_add_compl _ _
  linarith

/-- Concrete non-vacuity witness for `finale_small_M_filter_failure` over `ZMod 2`: at
`n = 10, σ = 1, m = 48000, k = 2000, η = 1/16, ε = 1/2, δ = 1/2`, ALL parameter hypotheses of
`finale.tex:4-6` hold simultaneously while taking `M = ⌈3√σ · m⌉` causes the row filter at
sparsity `k * σ` to fail (output `⊥`) with probability at least `9 / 10`. -/
theorem finale_small_M_filter_failure_witness :
    let n : ℕ := 10
    let σ : ℕ := 1
    let m : ℕ := 48000
    let k : ℕ := 2000
    let M : ℕ := ⌈3 * Real.sqrt (σ : ℝ) * (m : ℝ)⌉₊
    let η : ℝ := 1 / 16
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    (48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2) ≤ m) ∧
    (1200 * n ≤ m) ∧
    (0 < η ∧ η < 1 / 8) ∧
    (6 * ((2 : ℝ) ^ (2 * n - 1))⁻¹ < δ) ∧
    (192 / δ * Real.log (16 / ε) < k) ∧
    ((k : ℝ) < (2 : ℝ) ^ (2 * n - 2) * ε) ∧
    (9 : ℝ) / 10 ≤
      ((lpnMatrixPMF (approxSparseRowDistBinary (k * n) (k * σ) (by decide) (by decide)) M
        ).toOuterMeasure {A | (exactWeightRows (k * σ) A).card < m}).toReal := by
  refine ⟨by norm_num, by omega, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, by norm_num, ?_⟩
  · have h32 : (16 : ℝ) / (1 / 2) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [h32, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  · have hfield := finale_small_M_filter_failure (F := ZMod 2)
      (n := 10) (k := 2000) (σ := 1) (m := 48000) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have hrow : approxSparseRowDistField (ZMod 2) (2000 * 10) (2000 * 1) (by decide)
        (by decide) (by decide) = approxSparseRowDistBinary (2000 * 10) (2000 * 1)
        (by decide) (by decide) :=
      approxSparseRowDistField_zmod2_eq_binary (by omega) (by omega)
    simpa only [hrow] using hfield

/-! ### Repaired Theorems 5.3.1 & 5.3.2 (`finale.tex:4-6, 31-33`) -/

/-- Repaired Theorem 5.3.2 (`finale.tex:31-33`) for general finite fields `F` ($q = |F|$):
setting $M = \lceil 3\sqrt{k\sigma}\, m \rceil$ (correcting $3\sqrt{\sigma}\, m$ in
`finale.tex:32`), given positive integers `m, n, k, σ` with $q\sigma \le (q - 1)n$,
$m \ge \max(48 n^3 \ln q / \sigma^2, 1200 n)$, $\eta \in (0, 1/8)$, $\varepsilon > 0$,
$\delta > 6 \cdot 2^{-(2n - 1)}$, and $\frac{192}{\delta} \ln(16 / \varepsilon) < k <
2^{2n - 2} \varepsilon$, any solver `alg` for
$\mathrm{LPN}_{q, 1 - (1 - \eta)^k, kn, m}^{= k\sigma}$ succeeding with probability at least
$\varepsilon$ yields via `approxToExactSolver` + `lpnProductSolver` + `iteratedDirectProductProg`
(using at most $\ell = \lceil 8 \ln(3 / \delta) / \varepsilon \rceil$ queries to `alg`, $\ell$
verifier calls, and $\ell k$ base samples) a solver for
$\mathrm{LPN}_{q, \eta, n, M}^{\approx \sigma}$ succeeding with probability at least
$1 - \delta$. -/
theorem finale_sparse_lpn_field {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m n k σ : ℕ} (hn : 0 < n) (hk : 0 < k) (hσ0 : 0 < σ)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n)
    {η ε δ : ℝ} (hη0 : 0 < η) (hη8 : η < 1 / 8)
    (hm_dec : 48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2) * Real.log (Fintype.card F) ≤ m)
    (hm_filt : 1200 * n ≤ m)
    (hε : 0 < ε) (hδ : 6 * ((2 : ℝ) ^ (2 * n - 1))⁻¹ < δ)
    (hk_lo : 192 / δ * Real.log (16 / ε) < k)
    (hk_hi : (k : ℝ) < (2 : ℝ) ^ (2 * n - 2) * ε)
    (alg : (Matrix (Fin m) (Fin (k * n)) F × (Fin m → F)) → PMF (Fin (k * n) → F))
    (halg : ε ≤ successProb
      (lpnFieldExactSparse F m (k * n) (k * σ) (phi k η)
        (Nat.mul_le_mul_left k (lt_of_card_mul_le Fintype.one_lt_card hn hσ).le)
        Fintype.one_lt_card
        (phi_mem_Icc k hη0.le (by linarith)).1 (phi_mem_Icc k hη0.le (by linarith)).2) alg) :
    let M : ℕ := ⌈3 * Real.sqrt ((k * σ : ℕ) : ℝ) * (m : ℝ)⌉₊
    let X := Matrix (Fin M) (Fin n) F × (Fin M → F)
    let Z := Option (Fin n → F)
    let τ : ℝ := ((1 - 1 / (Fintype.card F : ℝ)) * η + (1 / 4 - η) * ((σ : ℝ) / n)) * M
    let ℓ : ℕ := ⌈8 * Real.log (3 / δ) / ε⌉₊
    DirectProductQueryBounds X Z k ℓ (none : Z) ∧
    1 - δ ≤ successProb
      (lpnFieldApproxSparse F M n σ η Fintype.one_lt_card hn hσ hη0.le (by linarith))
      (lpnAmplifiedSolver (approxSparseRowDistField F n σ Fintype.one_lt_card hn hσ)
        (bernoulliField F η hη0.le (by linarith)) hk
        (lpnProductSolver (approxToExactSolver (k * σ) alg)) τ ℓ) := by
  intro M X Z τ ℓ
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨⟨fun x ↦ iteratedDirectProductProg_solver_queries k (none : Z) x ℓ,
      fun x ↦ iteratedDirectProductProg_verify_queries k (none : Z) x ℓ,
      fun x ↦ iteratedDirectProductProg_sample_queries k (none : Z) x ℓ⟩, ?_⟩
    have hnn : 0 ≤ successProb
        (lpnFieldApproxSparse F M n σ η Fintype.one_lt_card hn hσ hη0.le (by linarith))
        (lpnAmplifiedSolver (approxSparseRowDistField F n σ Fintype.one_lt_card hn hσ)
          (bernoulliField F η hη0.le (by linarith)) hk
          (lpnProductSolver (approxToExactSolver (k * σ) alg)) τ ℓ) := ENNReal.toReal_nonneg
    linarith
  push Not at hδ1
  have hδ0 : 0 < δ := lt_of_le_of_lt (by positivity) hδ
  have hε1 : ε ≤ 1 := by
    have hle : successProb
        (lpnFieldExactSparse F m (k * n) (k * σ) (phi k η)
          (Nat.mul_le_mul_left k (lt_of_card_mul_le Fintype.one_lt_card hn hσ).le)
          Fintype.one_lt_card
          (phi_mem_Icc k hη0.le (by linarith)).1
          (phi_mem_Icc k hη0.le (by linarith)).2) alg ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
    exact halg.trans hle
  have hkn : 0 < k * n := Nat.mul_pos hk hn
  have hkσ0 : 0 < k * σ := Nat.mul_pos hk hσ0
  have hkσ : Fintype.card F * (k * σ) ≤ (Fintype.card F - 1) * (k * n) := by
    calc Fintype.card F * (k * σ) = k * (Fintype.card F * σ) := by ring
      _ ≤ k * ((Fintype.card F - 1) * n) := Nat.mul_le_mul_left k hσ
      _ = (Fintype.card F - 1) * (k * n) := by ring
  have happrox := (approx_exact_q_strong (F := F) Fintype.one_lt_card hkn hkσ0 hkσ hm_filt
    (phi_mem_Icc k hη0.le (by linarith)).1 (phi_mem_Icc k hη0.le (by linarith)).2 alg halg).2
  set ε' : ℝ := ε - ((2 : ℝ) ^ (3 * n))⁻¹
  have hlog_ge2 : (2 : ℝ) < Real.log (16 / ε) := by
    have h16 : (16 : ℝ) ≤ 16 / ε := by rw [le_div_iff₀ hε]; nlinarith
    have hlog16 : Real.log 16 = 4 * Real.log 2 := by
      have h24 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h24, Real.log_pow]; norm_num
    have hlog_le : Real.log 16 ≤ Real.log (16 / ε) := Real.log_le_log (by norm_num) h16
    linarith [Real.log_two_gt_d9]
  have hk_gt384 : (384 : ℝ) < (k : ℝ) := by
    have h192 : (192 : ℝ) < 192 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    nlinarith
  have h2_3n_le : ((2 : ℝ) ^ (3 * n))⁻¹ ≤ ε / 4 := by
    have hpow_le : (2 : ℝ) ^ (2 * n - 2) ≤ (2 : ℝ) ^ (3 * n) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hmul : (4 : ℝ) ≤ (2 : ℝ) ^ (3 * n) * ε := by nlinarith
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have hO : ε' ≤ successProb
      (lpnProductProblem M n k (approxSparseRowDistField F n σ Fintype.one_lt_card hn hσ)
        (bernoulliField F η hη0.le (by linarith)))
      (lpnProductSolver (approxToExactSolver (k * σ) alg)) := by
    rw [sparse_lpn_lemma Fintype.one_lt_card hn hk hσ hη0.le (by linarith)]
    exact happrox
  have hm_le_M : (m : ℝ) ≤ (M : ℝ) := by
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((k * σ : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hkσ0)
    have hle : (m : ℝ) ≤ 3 * Real.sqrt ((k * σ : ℕ) : ℝ) * (m : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact hle.trans (Nat.le_ceil _)
  have hM_dec : 48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2) * Real.log (Fintype.card F) ≤ M :=
    hm_dec.trans hm_le_M
  set ϑ : ℝ := ((2 : ℝ) ^ (2 * n - 1))⁻¹
  have hdecode_strict := decode_sparse_field (F := F) (m := M) hn hσ0 hσ hη0.le hη8 hM_dec
  have hdecode : 1 - ϑ ≤
      ((lpnSampleDist M n (approxSparseRowDistField F n σ Fintype.one_lt_card hn hσ)
          (bernoulliField F η hη0.le (by linarith))).toOuterMeasure
        {t | ∀ v : Fin n → F,
          (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ) ≤ τ ↔ v = t.2.1}).toReal := by
    refine hdecode_strict.trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono ?_))
    rintro t ⟨hs, hother⟩ v
    constructor
    · intro hv
      dsimp [τ] at hv
      by_contra hne
      linarith [hother v hne]
    · rintro rfl
      exact hs.le
  have hk_lo' : 96 / δ * Real.log (4 / (ε / 4)) ≤ k := by
    have h4 : 4 / (ε / 4) = 16 / ε := by field_simp [hε.ne']; ring
    rw [h4]
    have : 96 / δ * Real.log (16 / ε) ≤ 192 / δ * Real.log (16 / ε) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hδ0.le) (by linarith)
    linarith
  have hk_hi' : (k : ℝ) * ϑ ≤ ε' - ε / 4 := by
    have hpow : (2 : ℝ) ^ (2 * n - 1) = 2 * (2 : ℝ) ^ (2 * n - 2) := by
      have hsub : 2 * n - 1 = (2 * n - 2) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hkϑ : (k : ℝ) * ϑ ≤ ε / 2 := by
      dsimp [ϑ]
      rw [hpow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    dsimp [ε']
    linarith
  have hℓ_eq : ⌈2 * Real.log (3 / δ) / (ε / 4)⌉₊ = ℓ := by
    dsimp only [ℓ]
    congr 1
    ring
  have hamp := lpn_amplification_of_unique_decode_eff hk
    (approxSparseRowDistField F n σ Fintype.one_lt_card hn hσ)
    (bernoulliField F η hη0.le (by linarith))
    (lpnProductSolver (approxToExactSolver (k * σ) alg))
    (ε_eff := ε / 4) (by positivity) hδ0 hdecode hk_lo' hk_hi' hδ.le hO
  simpa only [hℓ_eq, successProb_lpnFieldApproxSparse] using hamp

/-- Repaired Theorem 5.3.1 (`finale.tex:4-6`) for the binary field `ZMod 2`:
setting $M = \lceil 3\sqrt{k\sigma}\, m \rceil$ (correcting $3\sqrt{\sigma}\, m$ in
`finale.tex:5`) and under the standing sparsity condition $2\sigma \le n$, given positive integers
`m, n, k, σ` with $m \ge \max(48 n^3 / \sigma^2, 1200 n)$, $\eta \in (0, 1/8)$, $\varepsilon > 0$,
$\delta > 6 \cdot 2^{-(2n - 1)}$, and $\frac{192}{\delta} \ln(16 / \varepsilon) < k <
2^{2n - 2} \varepsilon$, any solver `alg` for
$\mathrm{LPN}_{(1 - (1 - 2\eta)^k)/2, kn, m}^{= k\sigma}$ succeeding with probability at least
$\varepsilon$ yields a solver for $\mathrm{LPN}_{\eta, n, M}^{\approx \sigma}$ succeeding with
probability at least $1 - \delta$ using at most
$\ell = \lceil 8 \ln(3 / \delta) / \varepsilon \rceil$ oracle queries, $\ell$ verifier calls, and
$\ell k$ base samples. -/
theorem finale_sparse_lpn_binary {m n k σ : ℕ} (hn : 0 < n) (hk : 0 < k) (hσ0 : 0 < σ)
    (h2σ : 2 * σ ≤ n) {η ε δ : ℝ} (hη0 : 0 < η) (hη8 : η < 1 / 8)
    (hm_dec : 48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2) ≤ m) (hm_filt : 1200 * n ≤ m)
    (hε : 0 < ε) (hδ : 6 * ((2 : ℝ) ^ (2 * n - 1))⁻¹ < δ)
    (hk_lo : 192 / δ * Real.log (16 / ε) < k)
    (hk_hi : (k : ℝ) < (2 : ℝ) ^ (2 * n - 2) * ε)
    (alg : (Matrix (Fin m) (Fin (k * n)) (ZMod 2) × (Fin m → ZMod 2)) →
      PMF (Fin (k * n) → ZMod 2))
    (halg : ε ≤ successProb
      (lpnBinaryExactSparse m (k * n) (k * σ) (theta k η) (Nat.mul_le_mul_left k (by omega))
        (theta_mem_Icc k hη0.le (by linarith)).1 (theta_mem_Icc k hη0.le (by linarith)).2) alg) :
    let M : ℕ := ⌈3 * Real.sqrt ((k * σ : ℕ) : ℝ) * (m : ℝ)⌉₊
    let X := Matrix (Fin M) (Fin n) (ZMod 2) × (Fin M → ZMod 2)
    let Z := Option (Fin n → ZMod 2)
    let τ : ℝ := (η + (1 / 4 - η) * ((σ : ℝ) / n)) * M
    let ℓ : ℕ := ⌈8 * Real.log (3 / δ) / ε⌉₊
    DirectProductQueryBounds X Z k ℓ (none : Z) ∧
    1 - δ ≤ successProb
      (lpnBinaryApproxSparse M n σ η hn (by omega) hη0.le (by linarith))
      (lpnAmplifiedSolver (approxSparseRowDistBinary n σ hn (by omega))
        (bernoulliZMod2 η hη0.le (by linarith)) hk
        (lpnProductSolver (approxToExactSolver (k * σ) alg)) τ ℓ) := by
  intro M X Z τ ℓ
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨⟨fun x ↦ iteratedDirectProductProg_solver_queries k (none : Z) x ℓ,
      fun x ↦ iteratedDirectProductProg_verify_queries k (none : Z) x ℓ,
      fun x ↦ iteratedDirectProductProg_sample_queries k (none : Z) x ℓ⟩, ?_⟩
    have hnn : 0 ≤ successProb
        (lpnBinaryApproxSparse M n σ η hn (by omega) hη0.le (by linarith))
        (lpnAmplifiedSolver (approxSparseRowDistBinary n σ hn (by omega))
          (bernoulliZMod2 η hη0.le (by linarith)) hk
          (lpnProductSolver (approxToExactSolver (k * σ) alg)) τ ℓ) := ENNReal.toReal_nonneg
    linarith
  push Not at hδ1
  have hδ0 : 0 < δ := lt_of_le_of_lt (by positivity) hδ
  have hε1 : ε ≤ 1 := by
    have hle : successProb
        (lpnBinaryExactSparse m (k * n) (k * σ) (theta k η) (Nat.mul_le_mul_left k (by omega))
          (theta_mem_Icc k hη0.le (by linarith)).1
          (theta_mem_Icc k hη0.le (by linarith)).2) alg ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
    exact halg.trans hle
  have hkσ0 : 0 < k * σ := Nat.mul_pos hk hσ0
  have hkσ_lt : k * σ < k * n := Nat.mul_lt_mul_of_pos_left (by omega) hk
  have happrox := (approx_exact_binary_strong hkσ0 hkσ_lt hm_filt
    (theta_mem_Icc k hη0.le (by linarith)).1 (theta_mem_Icc k hη0.le (by linarith)).2 alg halg).2
  set ε' : ℝ := ε - ((2 : ℝ) ^ (3 * n))⁻¹
  have hlog_ge2 : (2 : ℝ) < Real.log (16 / ε) := by
    have h16 : (16 : ℝ) ≤ 16 / ε := by rw [le_div_iff₀ hε]; nlinarith
    have hlog16 : Real.log 16 = 4 * Real.log 2 := by
      have h24 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h24, Real.log_pow]; norm_num
    have hlog_le : Real.log 16 ≤ Real.log (16 / ε) := Real.log_le_log (by norm_num) h16
    linarith [Real.log_two_gt_d9]
  have hk_gt384 : (384 : ℝ) < (k : ℝ) := by
    have h192 : (192 : ℝ) < 192 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    nlinarith
  have h2_3n_le : ((2 : ℝ) ^ (3 * n))⁻¹ ≤ ε / 4 := by
    have hpow_le : (2 : ℝ) ^ (2 * n - 2) ≤ (2 : ℝ) ^ (3 * n) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hmul : (4 : ℝ) ≤ (2 : ℝ) ^ (3 * n) * ε := by nlinarith
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have hO : ε' ≤ successProb
      (lpnProductProblem M n k (approxSparseRowDistBinary n σ hn (by omega))
        (bernoulliZMod2 η hη0.le (by linarith)))
      (lpnProductSolver (approxToExactSolver (k * σ) alg)) := by
    rw [sparse_lpn_lemma_binary hn hk (by omega) hη0.le (by linarith)]
    exact happrox
  have hm_le_M : (m : ℝ) ≤ (M : ℝ) := by
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((k * σ : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hkσ0)
    have hle : (m : ℝ) ≤ 3 * Real.sqrt ((k * σ : ℕ) : ℝ) * (m : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact hle.trans (Nat.le_ceil _)
  have hM_dec : 48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2) ≤ M := hm_dec.trans hm_le_M
  set ϑ : ℝ := ((2 : ℝ) ^ (2 * n - 1))⁻¹
  have hdecode_strict := decode_sparse_binary (m := M) hn hσ0 h2σ hη0.le hη8 hM_dec
  have hdecode : 1 - ϑ ≤
      ((lpnSampleDist M n (approxSparseRowDistBinary n σ hn (by omega))
          (bernoulliZMod2 η hη0.le (by linarith))).toOuterMeasure
        {t | ∀ v : Fin n → ZMod 2,
          (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ) ≤ τ ↔ v = t.2.1}).toReal := by
    refine hdecode_strict.trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono ?_))
    rintro t ⟨hs, hother⟩ v
    constructor
    · intro hv
      dsimp [τ] at hv
      by_contra hne
      linarith [hother v hne]
    · rintro rfl
      exact hs.le
  have hk_lo' : 96 / δ * Real.log (4 / (ε / 4)) ≤ k := by
    have h4 : 4 / (ε / 4) = 16 / ε := by field_simp [hε.ne']; ring
    rw [h4]
    have : 96 / δ * Real.log (16 / ε) ≤ 192 / δ * Real.log (16 / ε) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hδ0.le) (by linarith)
    linarith
  have hk_hi' : (k : ℝ) * ϑ ≤ ε' - ε / 4 := by
    have hpow : (2 : ℝ) ^ (2 * n - 1) = 2 * (2 : ℝ) ^ (2 * n - 2) := by
      have hsub : 2 * n - 1 = (2 * n - 2) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hkϑ : (k : ℝ) * ϑ ≤ ε / 2 := by
      dsimp [ϑ]
      rw [hpow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    dsimp [ε']
    linarith
  have hℓ_eq : ⌈2 * Real.log (3 / δ) / (ε / 4)⌉₊ = ℓ := by
    dsimp only [ℓ]
    congr 1
    ring
  have hamp := lpn_amplification_of_unique_decode_eff hk
    (approxSparseRowDistBinary n σ hn (by omega))
    (bernoulliZMod2 η hη0.le (by linarith))
    (lpnProductSolver (approxToExactSolver (k * σ) alg))
    (ε_eff := ε / 4) (by positivity) hδ0 hdecode hk_lo' hk_hi' hδ.le hO
  simpa only [hℓ_eq, successProb_lpnBinaryApproxSparse] using hamp

end Papers.arxiv_2605_10056
