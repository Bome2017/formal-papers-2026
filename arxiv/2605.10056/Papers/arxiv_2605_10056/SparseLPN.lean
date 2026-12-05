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

public import Papers.arxiv_2605_10056.GeneralLPN
public import Papers.arxiv_2605_10056.SparseDecode

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic

/-!
# Hardness Self-Amplification for Approximate-Sparse LPN

This module formalizes Section 5.1 (`sparse.tex:1-86`) of
"Hardness Amplification for (Sparse) LPN" (`arXiv:2605.10056`).

## Main results

* `Papers.arxiv_2605_10056.sparse_lpn_lemma`: Lemma `sparse_lpn_lemma` (`sparse.tex:23-44`).
* `Papers.arxiv_2605_10056.sparse_lpn_lemma_binary`: binary counterpart of `sparse_lpn_lemma`.
* `Papers.arxiv_2605_10056.main_sparse_lpn_q`: Theorem `thm: main_sparse_lpn_q`
  (`sparse.tex:4-7`).
* `Papers.arxiv_2605_10056.main_sparse_lpn`: Corollary `thm: main_sparse_lpn`
  (`sparse.tex:81-86`).
-/

public section

namespace Papers.arxiv_2605_10056

open Real Matrix Cslib Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal BigOperators Cslib.Probability.PMF

/-! ### Section 5.1: $k$-Fold Product Reduction for Approximate-Sparse LPN -/

/-- Lemma `sparse_lpn_lemma` (`sparse.tex:23-44`): any solver `alg` for
$\mathrm{LPN}_{q, \phi_k(\eta), kn, m}^{\approx k\sigma}$ yields a 1-query solver
`lpnProductSolver alg` for $(\mathrm{Search\text{-}LPN}_{q, \eta, n, m}^{\approx \sigma})^k$ with
the exact same success probability. -/
theorem sparse_lpn_lemma {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    {m n k σ : ℕ} (hq : 2 ≤ Fintype.card F) (hn : 0 < n) (hk : 0 < k)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n)
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (alg : (Matrix (Fin m) (Fin (k * n)) F × (Fin m → F)) → PMF (Fin (k * n) → F)) :
    have hkn : 0 < k * n := Nat.mul_pos hk hn
    have hkσ : Fintype.card F * (k * σ) ≤ (Fintype.card F - 1) * (k * n) := by
      calc Fintype.card F * (k * σ) = k * (Fintype.card F * σ) := by ring
        _ ≤ k * ((Fintype.card F - 1) * n) := Nat.mul_le_mul_left k hσ
        _ = (Fintype.card F - 1) * (k * n) := by ring
    successProb (lpnProductProblem m n k (approxSparseRowDistField F n σ hq hn hσ)
        (bernoulliField F η h0 h1)) (lpnProductSolver alg) =
      successProb (lpnFieldApproxSparse F m (k * n) (k * σ) (phi k η) hq hkn hkσ
        (phi_mem_Icc k h0 h1).1 (phi_mem_Icc k h0 h1).2) alg := by
  intro hkn hkσ
  have hcoord := approxSparseRowDistField_mul hq hn hk hσ
  rw [successProb_lpnFieldApproxSparse, hcoord]
  exact lpn_product_reduction_of_iid m n k _ (bernoulliField F η h0 h1)
    (bernoulliField F (phi k η) (phi_mem_Icc k h0 h1).1 (phi_mem_Icc k h0 h1).2)
    (sum_bernoulliField_eq k h0 h1) alg

/-- Binary counterpart of `sparse_lpn_lemma` (`sparse.tex:23-44`, `81-86`). -/
theorem sparse_lpn_lemma_binary {m n k σ : ℕ} (hn : 0 < n) (hk : 0 < k) (hσ : σ ≤ n)
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (alg : (Matrix (Fin m) (Fin (k * n)) (ZMod 2) × (Fin m → ZMod 2)) →
      PMF (Fin (k * n) → ZMod 2)) :
    have hkn : 0 < k * n := Nat.mul_pos hk hn
    have hkσ : k * σ ≤ k * n := Nat.mul_le_mul_left k hσ
    successProb (lpnProductProblem m n k (approxSparseRowDistBinary n σ hn hσ)
        (bernoulliZMod2 η h0 h1)) (lpnProductSolver alg) =
      successProb (lpnBinaryApproxSparse m (k * n) (k * σ) (theta k η) hkn hkσ
        (theta_mem_Icc k h0 h1).1 (theta_mem_Icc k h0 h1).2) alg := by
  intro hkn hkσ
  have hcoord := approxSparseRowDistBinary_mul hn hk hσ
  rw [successProb_lpnBinaryApproxSparse, hcoord]
  exact lpn_product_reduction_of_iid m n k _ (bernoulliZMod2 η h0 h1)
    (bernoulliZMod2 (theta k η) (theta_mem_Icc k h0 h1).1 (theta_mem_Icc k h0 h1).2)
    (sum_bernoulliZMod2_eq k h0 h1) alg

/-! ### Section 5.1: Main Hardness Self-Amplification Theorems for Approximate-Sparse LPN -/

/-- Theorem `thm: main_sparse_lpn_q` (`sparse.tex:4-7`):
for a finite field `F` ($q = |F|$), positive integers `m, n, k, σ` with $q\sigma \le (q - 1)n$ and
$m \ge 48 (n^3 \ln q / \sigma^2)$, $\eta \in (0, 1/8)$, $\varepsilon > 0$,
$\delta > 6 \cdot 2^{-(2n - 1)}$, and $\frac{192}{\delta} \ln(8 / \varepsilon) < k <
2^{2n - 2} \varepsilon$, any solver `alg` for
$\mathrm{LPN}_{q, 1 - (1 - \eta)^k, kn, m}^{\approx k\sigma}$ with success probability at least
$\varepsilon$ converts via `iteratedDirectProductProg` (using at most
$\ell = \lceil 4 \ln(3 / \delta) / \varepsilon \rceil$ queries to `alg`, $\ell$ verifier calls,
and $\ell k$ base samples) into a solver for $\mathrm{LPN}_{q, \eta, n, m}^{\approx \sigma}$
succeeding with probability at least $1 - \delta$. -/
theorem main_sparse_lpn_q {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m n k σ : ℕ} (hn : 0 < n) (hk : 0 < k) (hσ0 : 0 < σ)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n)
    {η ε δ : ℝ} (hη0 : 0 < η) (hη8 : η < 1 / 8)
    (hm : 48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2) * Real.log (Fintype.card F) ≤ m)
    (hε : 0 < ε) (hδ : 6 * ((2 : ℝ) ^ (2 * n - 1))⁻¹ < δ)
    (hk_lo : 192 / δ * Real.log (8 / ε) < k)
    (hk_hi : (k : ℝ) < (2 : ℝ) ^ (2 * n - 2) * ε)
    (alg : (Matrix (Fin m) (Fin (k * n)) F × (Fin m → F)) → PMF (Fin (k * n) → F))
    (halg : ε ≤ successProb
      (lpnFieldApproxSparse F m (k * n) (k * σ) (phi k η) Fintype.one_lt_card (Nat.mul_pos hk hn)
        (by
          calc Fintype.card F * (k * σ) = k * (Fintype.card F * σ) := by ring
            _ ≤ k * ((Fintype.card F - 1) * n) := Nat.mul_le_mul_left k hσ
            _ = (Fintype.card F - 1) * (k * n) := by ring)
        (phi_mem_Icc k hη0.le (by linarith)).1 (phi_mem_Icc k hη0.le (by linarith)).2) alg) :
    let X := Matrix (Fin m) (Fin n) F × (Fin m → F)
    let Z := Option (Fin n → F)
    let τ : ℝ := ((1 - 1 / (Fintype.card F : ℝ)) * η + (1 / 4 - η) * ((σ : ℝ) / n)) * m
    let ℓ : ℕ := ⌈4 * Real.log (3 / δ) / ε⌉₊
    DirectProductQueryBounds X Z k ℓ (none : Z) ∧
    1 - δ ≤ successProb
      (lpnFieldApproxSparse F m n σ η Fintype.one_lt_card hn hσ hη0.le (by linarith))
      (lpnAmplifiedSolver (approxSparseRowDistField F n σ Fintype.one_lt_card hn hσ)
        (bernoulliField F η hη0.le (by linarith)) hk (lpnProductSolver alg) τ ℓ) := by
  intro X Z τ ℓ
  set ϑ : ℝ := ((2 : ℝ) ^ (2 * n - 1))⁻¹
  have hδ0 : 0 < δ := lt_of_le_of_lt (by positivity) hδ
  have hε1 : ε ≤ 1 := by
    have hle : successProb
        (lpnFieldApproxSparse F m (k * n) (k * σ) (phi k η) Fintype.one_lt_card (Nat.mul_pos hk hn)
          (by
            calc Fintype.card F * (k * σ) = k * (Fintype.card F * σ) := by ring
              _ ≤ k * ((Fintype.card F - 1) * n) := Nat.mul_le_mul_left k hσ
              _ = (Fintype.card F - 1) * (k * n) := by ring)
          (phi_mem_Icc k hη0.le (by linarith)).1 (phi_mem_Icc k hη0.le (by linarith)).2) alg ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
    exact halg.trans hle
  have hlog_pos : 0 < Real.log (8 / ε) := Real.log_pos (by rw [one_lt_div hε]; linarith)
  have hk_lo' : 96 / δ * Real.log (8 / ε) ≤ k := by
    have : 96 / δ * Real.log (8 / ε) ≤ 192 / δ * Real.log (8 / ε) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hδ0.le) hlog_pos.le
    linarith
  have hk_hi' : (k : ℝ) * ϑ ≤ ε / 2 := by
    have hpow : (2 : ℝ) ^ (2 * n - 1) = 2 * (2 : ℝ) ^ (2 * n - 2) := by
      have hsub : 2 * n - 1 = (2 * n - 2) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * n - 2) := by positivity
    dsimp [ϑ]
    rw [hpow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hdecode_strict := decode_sparse_field (F := F) hn hσ0 hσ hη0.le hη8 hm
  have hdecode : 1 - ϑ ≤
      ((lpnSampleDist m n (approxSparseRowDistField F n σ Fintype.one_lt_card hn hσ)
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
  have hO : ε ≤ successProb
      (lpnProductProblem m n k (approxSparseRowDistField F n σ Fintype.one_lt_card hn hσ)
        (bernoulliField F η hη0.le (by linarith))) (lpnProductSolver alg) := by
    rw [sparse_lpn_lemma Fintype.one_lt_card hn hk hσ hη0.le (by linarith)]
    exact halg
  exact lpn_amplification_of_unique_decode hk
    (approxSparseRowDistField F n σ Fintype.one_lt_card hn hσ)
    (bernoulliField F η hη0.le (by linarith)) (lpnProductSolver alg)
    hε hδ0 hdecode hk_lo' hk_hi' hδ.le hO

/-- Corollary `thm: main_sparse_lpn` (`sparse.tex:81-86`): binary approximate-sparse LPN hardness
self-amplification for all $\eta \in (0, 1/8)$, $2\sigma \le n$, and $m \ge 48 n^3 / \sigma^2$,
reducing $\mathrm{LPN}_{\eta, n, m}^{\approx \sigma}$ with success $1 - \delta$ to
$\mathrm{LPN}_{(1 - (1 - 2\eta)^k)/2, kn, m}^{\approx k\sigma}$ with success $\varepsilon$. -/
theorem main_sparse_lpn {m n k σ : ℕ} (hn : 0 < n) (hk : 0 < k) (hσ0 : 0 < σ) (h2σ : 2 * σ ≤ n)
    {η ε δ : ℝ} (hη0 : 0 < η) (hη8 : η < 1 / 8)
    (hm : 48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2) ≤ m)
    (hε : 0 < ε) (hδ : 6 * ((2 : ℝ) ^ (2 * n - 1))⁻¹ < δ)
    (hk_lo : 192 / δ * Real.log (8 / ε) < k)
    (hk_hi : (k : ℝ) < (2 : ℝ) ^ (2 * n - 2) * ε)
    (alg : (Matrix (Fin m) (Fin (k * n)) (ZMod 2) × (Fin m → ZMod 2)) →
      PMF (Fin (k * n) → ZMod 2))
    (halg : ε ≤ successProb
      (lpnBinaryApproxSparse m (k * n) (k * σ) (theta k η) (Nat.mul_pos hk hn)
        (Nat.mul_le_mul_left k (by omega))
        (theta_mem_Icc k hη0.le (by linarith)).1 (theta_mem_Icc k hη0.le (by linarith)).2) alg) :
    let X := Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)
    let Z := Option (Fin n → ZMod 2)
    let τ : ℝ := (η + (1 / 4 - η) * ((σ : ℝ) / n)) * m
    let ℓ : ℕ := ⌈4 * Real.log (3 / δ) / ε⌉₊
    DirectProductQueryBounds X Z k ℓ (none : Z) ∧
    1 - δ ≤ successProb
      (lpnBinaryApproxSparse m n σ η hn (by omega) hη0.le (by linarith))
      (lpnAmplifiedSolver (approxSparseRowDistBinary n σ hn (by omega))
        (bernoulliZMod2 η hη0.le (by linarith)) hk (lpnProductSolver alg) τ ℓ) := by
  intro X Z τ ℓ
  set ϑ : ℝ := ((2 : ℝ) ^ (2 * n - 1))⁻¹
  have hδ0 : 0 < δ := lt_of_le_of_lt (by positivity) hδ
  have hε1 : ε ≤ 1 := by
    have hle : successProb
        (lpnBinaryApproxSparse m (k * n) (k * σ) (theta k η) (Nat.mul_pos hk hn)
          (Nat.mul_le_mul_left k (by omega))
          (theta_mem_Icc k hη0.le (by linarith)).1
          (theta_mem_Icc k hη0.le (by linarith)).2) alg ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
    exact halg.trans hle
  have hlog_pos : 0 < Real.log (8 / ε) := Real.log_pos (by rw [one_lt_div hε]; linarith)
  have hk_lo' : 96 / δ * Real.log (8 / ε) ≤ k := by
    have : 96 / δ * Real.log (8 / ε) ≤ 192 / δ * Real.log (8 / ε) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hδ0.le) hlog_pos.le
    linarith
  have hk_hi' : (k : ℝ) * ϑ ≤ ε / 2 := by
    have hpow : (2 : ℝ) ^ (2 * n - 1) = 2 * (2 : ℝ) ^ (2 * n - 2) := by
      have hsub : 2 * n - 1 = (2 * n - 2) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * n - 2) := by positivity
    dsimp [ϑ]
    rw [hpow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hdecode_strict := decode_sparse_binary hn hσ0 h2σ hη0.le hη8 hm
  have hdecode : 1 - ϑ ≤
      ((lpnSampleDist m n (approxSparseRowDistBinary n σ hn (by omega))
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
  have hO : ε ≤ successProb
      (lpnProductProblem m n k (approxSparseRowDistBinary n σ hn (by omega))
        (bernoulliZMod2 η hη0.le (by linarith))) (lpnProductSolver alg) := by
    rw [sparse_lpn_lemma_binary hn hk (by omega) hη0.le (by linarith)]
    exact halg
  exact lpn_amplification_of_unique_decode hk
    (approxSparseRowDistBinary n σ hn (by omega))
    (bernoulliZMod2 η hη0.le (by linarith)) (lpnProductSolver alg)
    hε hδ0 hdecode hk_lo' hk_hi' hδ.le hO

end Papers.arxiv_2605_10056
