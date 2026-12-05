module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Andrea Zecchi, Claudio Sanavio,
   Luca Cappelli, Simona Perotto, Alessandro Roggero, Sauro Succi, "Block encoding of sparse
   matrices with a periodic diagonal structure", arXiv:2602.10589 (v1),
   https://arxiv.org/abs/2602.10589v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10589.SinusoidalDiagonal

/-!
# Multi-Frequency Fourier Diagonal and Two-Frequency Banded Block Encodings

This module formalizes Section 3.1 (`eq:368`–`eq:387`, Figure `fig:lc_additional`, and the
GQSP non-root-of-unity degree lower bound at `main.tex` lines 127, 370, 379) together with the
Section 5 concrete periodic reaction profiles (`main.tex` line 521) of Zecchi et al.,
*Block encoding of sparse matrices with a periodic diagonal structure* (`arXiv:2602.10589v1`).

## Main declarations

- `Papers.arxiv_2602_10589.multiFreqCosLcuCircuit_isBlockEncoding`,
  `Papers.arxiv_2602_10589.exists_multiFreqCosLcuCircuit_isBlockEncoding`,
  `Papers.arxiv_2602_10589.multiFreqCosLcuCircuitFin`,
  `Papers.arxiv_2602_10589.exists_multiFreqCosLcuCircuitFin_isBlockEncoding`: multi-frequency
  cosine LCU block encodings (`eq:368`) for $2^a$ and arbitrary $p \ge 1$ frequencies.
- `Papers.arxiv_2602_10589.rootOfUnityFreq`,
  `Papers.arxiv_2602_10589.gqspCounterexampleFreq`,
  `Papers.arxiv_2602_10589.gqspCounterexampleFreq_not_int_mul_rootOfUnity`,
  `Papers.arxiv_2602_10589.diagPhaseUnitMat_gqspCounterexampleFreq_pow_ne_one`,
  `Papers.arxiv_2602_10589.cosDiagMatC_gqspCounterexampleFreq_isBlockEncoding`,
  `Papers.arxiv_2602_10589.sum_neg_one_pow_mul_cos_gqspCounterexampleFreq`,
  `Papers.arxiv_2602_10589.sum_neg_one_pow_mul_rootOfUnity_pow_eq_zero`,
  `Papers.arxiv_2602_10589.gqsp_laurent_degree_lower_bound`,
  `Papers.arxiv_2602_10589.gqsp_poly_natDegree_ge`: GQSP non-root-of-unity separation and
  Laurent/polynomial degree lower bound $2^{n-1}$ for $\omega = \pi N / (N + 1)$.
- `Papers.arxiv_2602_10589.fourierTruncSum`, `Papers.arxiv_2602_10589.fourierTruncDiag`,
  `Papers.arxiv_2602_10589.fourierTruncDiag_eq_lcu`,
  `Papers.arxiv_2602_10589.fourierTruncWeights`,
  `Papers.arxiv_2602_10589.fourierTruncBranches`,
  `Papers.arxiv_2602_10589.fourierTruncCircuit`,
  `Papers.arxiv_2602_10589.fourierTruncCircuit_isBlockEncoding`,
  `Papers.arxiv_2602_10589.exists_fourierTruncCircuit_isBlockEncoding`: signed LCU circuit for
  truncated $T$-periodic Fourier series (`eq:372`–`eq:376`).
- `Papers.arxiv_2602_10589.fourierSeriesSum`, `Papers.arxiv_2602_10589.fourierSeriesDiag`,
  `Papers.arxiv_2602_10589.abs_fourierSeriesSum_sub_trunc_le`,
  `Papers.arxiv_2602_10589.l2_opNorm_fourierSeriesDiag_sub_trunc_le`,
  `Papers.arxiv_2602_10589.exists_fourierSeries_approxBlockEncoding`: uniform and $\ell^2$
  operator-norm truncation bounds and $\varepsilon$-approximate block encoding of infinite
  trigonometric series.
- `Papers.arxiv_2602_10589.twoFreqBandedMat`,
  `Papers.arxiv_2602_10589.twoFreqBandedCircuit`,
  `Papers.arxiv_2602_10589.twoFreqBandedCircuit_isBlockEncoding`,
  `Papers.arxiv_2602_10589.exists_twoFreqBandedCircuit_isBlockEncoding`,
  `Papers.arxiv_2602_10589.signedTwoFreqBandedCircuit`,
  `Papers.arxiv_2602_10589.exists_signedTwoFreqBandedCircuit_isBlockEncoding`: two-frequency
  banded LCU block encodings (`eq:383`, `eq:387`, `fig:lc_additional`).
- `Papers.arxiv_2602_10589.reactionSineProfile`,
  `Papers.arxiv_2602_10589.reactionCosineProfile`,
  `Papers.arxiv_2602_10589.reactionSquareWaveProfile`,
  `Papers.arxiv_2602_10589.reactionTriangleWaveProfile`: Section 5 reaction-diffusion profiles
  and block-encoding existence theorems (`main.tex` line 521).
-/

@[expose] public section

namespace Papers.arxiv_2602_10589

open scoped Matrix Kronecker Matrix.Norms.L2Operator

private theorem isBlockEncoding_one_one (n : ℕ) :
    IsBlockEncoding 1 n 1 (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (1 : Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ) := by
  rw [isBlockEncoding_iff]
  refine ⟨zero_lt_one, Submonoid.one_mem _, ?_⟩
  ext i j
  simp only [topLeftBlock_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
    true_and, one_div, inv_one, Complex.ofReal_one, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem isBlockEncoding_neg {m n : ℕ} {α : ℝ}
    {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {U : Matrix (Fin (2 ^ (m + n))) (Fin (2 ^ (m + n))) ℂ}
    (h : IsBlockEncoding m n α A U) :
    IsBlockEncoding m n α (-A) (-U) := by
  rw [isBlockEncoding_iff] at h ⊢
  refine ⟨h.1, ?_, ?_⟩
  · have hu := h.2.1
    rw [Matrix.mem_unitaryGroup_iff] at hu ⊢
    simpa [star_neg, neg_mul, mul_neg, neg_neg] using hu
  · ext i j
    have hij := congr_fun (congr_fun h.2.2 i) j
    simp only [topLeftBlock_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    rw [hij]
    ring

private theorem abs_smul_sign_ite {ι : Type*} (r : ℝ) (M : Matrix ι ι ℂ) :
    ((|r| : ℝ) : ℂ) • (if 0 ≤ r then M else -M) = (r : ℂ) • M := by
  split_ifs with hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_neg (lt_of_not_ge hr), Complex.ofReal_neg, neg_smul, smul_neg, neg_neg]

private theorem sum_range_eq_of_zero {M : Type*} [AddCommMonoid M]
    {a b : ℕ} (hab : a ≤ b) (F : ℕ → M) (hzero : ∀ k, a ≤ k → F k = 0) :
    (∑ k ∈ Finset.range b, F k) = ∑ k ∈ Finset.range a, F k := by
  rw [← Finset.sum_range_add_sum_Ico F hab,
    Finset.sum_eq_zero (fun k hk ↦ hzero k (Finset.mem_Ico.mp hk).1), add_zero]

/-! ### 1. Multi-frequency cosine LCU (`eq:368`) -/

/-- Multi-frequency cosine LCU (`eq:368`): any non-negative linear combination
$\sum_{j = 0}^{2^a - 1} w_j C(\omega_j)$ is $(\alpha, a + 1)$-block-encoded via the reindexed
LCU of `cosBlockEncodingCircuit n (ω j) 0`. -/
theorem multiFreqCosLcuCircuit_isBlockEncoding (a n : ℕ)
    (ω : Fin (2 ^ a) → ℝ) (w : Fin (2 ^ a) → ℝ) (α : ℝ)
    (PREP : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ)
    (hPREP : IsLcuPrep a w α PREP) :
    IsBlockEncoding (a + 1) n α
      (∑ j : Fin (2 ^ a), (w j : ℂ) • cosDiagMatC n (ω j) 0)
      (Matrix.reindex (finCongr (by rw [add_assoc])).symm (finCongr (by rw [add_assoc])).symm
        (lcuOperator a (1 + n) PREP (fun j ↦ cosBlockEncodingCircuit n (ω j) 0))) :=
  isBlockEncoding_lcuBlockEncodings a 1 n hPREP
    (fun j ↦ cosBlockEncodingCircuit_isBlockEncoding n (ω j))

/-- Existence of a state-preparation unitary `PREP` realizing the multi-frequency cosine LCU
(`eq:368`) for any non-negative weights `w` summing to $\alpha > 0$. -/
theorem exists_multiFreqCosLcuCircuit_isBlockEncoding (a n : ℕ)
    (ω : Fin (2 ^ a) → ℝ) (w : Fin (2 ^ a) → ℝ) (α : ℝ)
    (hα : 0 < α) (hw : ∀ j, 0 ≤ w j) (hsum : (∑ j : Fin (2 ^ a), w j) = α) :
    ∃ PREP : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ,
      IsBlockEncoding (a + 1) n α
        (∑ j : Fin (2 ^ a), (w j : ℂ) • cosDiagMatC n (ω j) 0)
        (Matrix.reindex (finCongr (by rw [add_assoc])).symm (finCongr (by rw [add_assoc])).symm
          (lcuOperator a (1 + n) PREP (fun j ↦ cosBlockEncodingCircuit n (ω j) 0))) := by
  obtain ⟨PREP, hPREP⟩ := exists_lcuPrepUnitary a hα hw hsum
  exact ⟨PREP, multiFreqCosLcuCircuit_isBlockEncoding a n ω w α PREP hPREP⟩

/-- Multi-frequency cosine LCU circuit (`eq:368`) for an arbitrary number $p$ of frequencies,
padding `Fin p` to `Fin (2 ^ Nat.clog 2 p)`. -/
noncomputable def multiFreqCosLcuCircuitFin (p n : ℕ) (ω : Fin p → ℝ)
    (PREP : Matrix (Fin (2 ^ Nat.clog 2 p)) (Fin (2 ^ Nat.clog 2 p)) ℂ) :
    Matrix (Fin (2 ^ ((Nat.clog 2 p + 1) + n))) (Fin (2 ^ ((Nat.clog 2 p + 1) + n))) ℂ :=
  Matrix.reindex (finCongr (by rw [add_assoc])).symm (finCongr (by rw [add_assoc])).symm
    (lcuOperator (Nat.clog 2 p) (1 + n) PREP
      (fun j ↦ cosBlockEncodingCircuit n (if h : j.val < p then ω ⟨j.val, h⟩ else 0) 0))

private theorem sum_fin_clog_pad {M : Type*} [AddCommMonoid M] (p : ℕ) (f : Fin p → M) :
    (∑ j : Fin (2 ^ Nat.clog 2 p), if h : j.val < p then f ⟨j.val, h⟩ else 0) =
      ∑ j : Fin p, f j := by
  let F : ℕ → M := fun k ↦ if h : k < p then f ⟨k, h⟩ else 0
  have hle : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by decide : 1 < 2) p
  calc
    (∑ j : Fin (2 ^ Nat.clog 2 p), F j.val)
      = ∑ k ∈ Finset.range (2 ^ Nat.clog 2 p), F k := Fin.sum_univ_eq_sum_range F _
    _ = ∑ k ∈ Finset.range p, F k :=
        sum_range_eq_of_zero hle F fun k hk ↦ dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk)
    _ = ∑ j : Fin p, F j.val := (Fin.sum_univ_eq_sum_range F p).symm
    _ = ∑ j : Fin p, f j :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp only [F]; simp [j.isLt]

/-- Exact $(\sum_{j=0}^{p-1} w_j, \lceil \log_2 p \rceil + 1)$-block encoding of an arbitrary
$p$-term non-negative cosine combination $\sum_{j=0}^{p-1} w_j C(\omega_j)$ (`eq:368`). -/
theorem exists_multiFreqCosLcuCircuitFin_isBlockEncoding (p n : ℕ)
    (ω w : Fin p → ℝ) (hw : ∀ j, 0 ≤ w j) (hα : 0 < ∑ j : Fin p, w j) :
    ∃ PREP : Matrix (Fin (2 ^ Nat.clog 2 p)) (Fin (2 ^ Nat.clog 2 p)) ℂ,
      IsBlockEncoding (Nat.clog 2 p + 1) n (∑ j : Fin p, w j)
        (∑ j : Fin p, (w j : ℂ) • cosDiagMatC n (ω j) 0)
        (multiFreqCosLcuCircuitFin p n ω PREP) := by
  let ω' : Fin (2 ^ Nat.clog 2 p) → ℝ := fun j ↦ if h : j.val < p then ω ⟨j.val, h⟩ else 0
  let w' : Fin (2 ^ Nat.clog 2 p) → ℝ := fun j ↦ if h : j.val < p then w ⟨j.val, h⟩ else 0
  have hw' : ∀ j, 0 ≤ w' j := fun j ↦ by
    dsimp only [w']
    split_ifs with hj
    · exact hw ⟨j.val, hj⟩
    · exact le_rfl
  obtain ⟨PREP, hPREP⟩ := exists_lcuPrepUnitary (Nat.clog 2 p) hα hw' (sum_fin_clog_pad p w)
  refine ⟨PREP, ?_⟩
  have hbe := multiFreqCosLcuCircuit_isBlockEncoding (Nat.clog 2 p) n ω' w'
    (∑ j : Fin p, w j) PREP hPREP
  have hsum_mat :
      (∑ j : Fin (2 ^ Nat.clog 2 p), (w' j : ℂ) • cosDiagMatC n (ω' j) 0) =
        ∑ j : Fin p, (w j : ℂ) • cosDiagMatC n (ω j) 0 := by
    have hterm :
        (fun j : Fin (2 ^ Nat.clog 2 p) ↦ (w' j : ℂ) • cosDiagMatC n (ω' j) 0) =
          fun j : Fin (2 ^ Nat.clog 2 p) ↦
            if h : j.val < p then (w ⟨j.val, h⟩ : ℂ) • cosDiagMatC n (ω ⟨j.val, h⟩) 0 else 0 := by
      ext j
      dsimp only [w', ω']
      split_ifs <;> simp
    rw [hterm]
    exact sum_fin_clog_pad p (fun j : Fin p ↦ (w j : ℂ) • cosDiagMatC n (ω j) 0)
  rwa [hsum_mat] at hbe

/-! ### 2. GQSP non-root-of-unity separation and degree lower bound (`main.tex` lines 127, 370,
  379) -/

/-- Fundamental $2^n$-th root-of-unity frequency $\omega_0 = 2\pi / 2^n$ (`main.tex` line 370). -/
noncomputable def rootOfUnityFreq (n : ℕ) : ℝ :=
  2 * Real.pi / (2 ^ n : ℝ)

/-- Non-root-of-unity frequency $\omega = \pi N / (N + 1)$ with $N = 2^n$ (`main.tex` line 379). -/
noncomputable def gqspCounterexampleFreq (n : ℕ) : ℝ :=
  Real.pi * (2 ^ n : ℝ) / ((2 ^ n : ℝ) + 1)

/-- For $n \ge 1$ ($N = 2^n \ge 2$), $\omega = \pi N / (N + 1)$ is not an integer multiple of
$2\pi / N$ (`main.tex` line 379). -/
theorem gqspCounterexampleFreq_not_int_mul_rootOfUnity (n : ℕ) (hn : 1 ≤ n) :
    ∀ m : ℤ, gqspCounterexampleFreq n ≠ (m : ℝ) * rootOfUnityFreq n := by
  intro m hm
  unfold gqspCounterexampleFreq rootOfUnityFreq at hm
  have hpow_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
  have hadd_ne : (2 ^ n : ℝ) + 1 ≠ 0 := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hreal : (2 ^ n : ℝ) ^ 2 = 2 * ((2 ^ n : ℝ) + 1) * (m : ℝ) := by
    field_simp at hm
    linarith
  have hint : ((2 ^ n : ℕ) : ℤ) ^ 2 = 2 * (((2 ^ n : ℕ) : ℤ) + 1) * m := by
    exact_mod_cast hreal
  set N : ℤ := ((2 ^ n : ℕ) : ℤ)
  have hN : (2 : ℤ) ≤ N := by
    have hpow2 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    dsimp only [N]
    exact_mod_cast hpow2
  have hdvd1 : N + 1 ∣ N ^ 2 := ⟨2 * m, by linarith⟩
  have hdvd2 : N + 1 ∣ N ^ 2 - 1 := ⟨N - 1, by ring⟩
  have hdvd_one : N + 1 ∣ 1 := by simpa using dvd_sub hdvd1 hdvd2
  have hle : N + 1 ≤ 1 := Int.le_of_dvd zero_lt_one hdvd_one
  omega

private theorem diagPhaseUnitMat_pow (n k : ℕ) (ω φ : ℝ) :
    diagPhaseUnitMat n ω φ ^ k = diagPhaseUnitMat n (k * ω) (k * φ) := by
  induction k with
  | zero =>
    ext i j
    simp [diagPhaseUnitMat_apply, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, ih, diagPhaseUnitMat_mul]
    congr 1 <;> push_cast <;> ring

/-- Consequently, $V(\pi N / (N + 1))^N \neq I$ for $N = 2^n$ ($n \ge 1$). -/
theorem diagPhaseUnitMat_gqspCounterexampleFreq_pow_ne_one (n : ℕ) (hn : 1 ≤ n) :
    diagPhaseUnitMat n (gqspCounterexampleFreq n) 0 ^ (2 ^ n) ≠ 1 := by
  intro h
  have h2 : 1 < 2 ^ n :=
    lt_of_lt_of_le (by decide : 1 < 2) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn)
  let idx1 : Fin (2 ^ n) := ⟨1, h2⟩
  have hentry := congr_fun (congr_fun h idx1) idx1
  rw [diagPhaseUnitMat_pow] at hentry
  simp only [diagPhaseUnitMat_apply, ↓reduceIte, mul_zero,
    add_zero, Matrix.one_apply_eq] at hentry
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hentry
  have him := congr_arg Complex.im hm
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, add_zero, Complex.intCast_im, Complex.intCast_re, mul_zero,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero, zero_add] at him
  have hidx1 : (idx1.val : ℝ) = 1 := by simp [idx1]
  rw [hidx1, one_mul] at him
  push_cast at him
  have hpow_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
  have hfreq : gqspCounterexampleFreq n = (m : ℝ) * rootOfUnityFreq n := by
    unfold rootOfUnityFreq
    field_simp
    linarith
  exact gqspCounterexampleFreq_not_int_mul_rootOfUnity n hn m hfreq

/-- Even for $\omega = \pi N / (N + 1)$, `cosBlockEncodingCircuit` yields an exact $(1, 1)$-block
encoding of $C(\pi N / (N + 1))$ using $p = 1$ cosine term (`main.tex` line 379). -/
theorem cosDiagMatC_gqspCounterexampleFreq_isBlockEncoding (n : ℕ) :
    IsBlockEncoding 1 n 1 (cosDiagMatC n (gqspCounterexampleFreq n) 0)
      (cosBlockEncodingCircuit n (gqspCounterexampleFreq n) 0) :=
  cosBlockEncodingCircuit_isBlockEncoding n (gqspCounterexampleFreq n)

/-- Alternating cosine identity for $\omega = \pi N / (N + 1)$ (`main.tex` line 379):
$\sum_{k = 0}^{2^n - 1} (-1)^k \cos\!\left(\frac{k \pi 2^n}{2^n + 1}\right) =
1 + \cos\!\left(\frac{\pi}{2^n + 1}\right)$. -/
theorem sum_neg_one_pow_mul_cos_gqspCounterexampleFreq (n : ℕ) (hn : 1 ≤ n) :
    (∑ k : Fin (2 ^ n), (-1 : ℝ) ^ k.val * Real.cos ((k.val : ℝ) * gqspCounterexampleFreq n)) =
      1 + Real.cos (Real.pi / ((2 ^ n : ℝ) + 1)) := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ n := ⟨2 ^ n, rfl⟩
  have hN2 : 2 ≤ N := by
    rw [hN]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hN_cast : (2 ^ n : ℝ) = (N : ℝ) := by exact_mod_cast hN.symm
  have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  have hterm : ∀ k : ℕ,
      (-1 : ℝ) ^ k * Real.cos ((k : ℝ) * gqspCounterexampleFreq n) =
        Real.cos ((k : ℝ) * (Real.pi / ((N : ℝ) + 1))) := by
    intro k
    have harg : (k : ℝ) * gqspCounterexampleFreq n =
        (k : ℝ) * Real.pi - (k : ℝ) * (Real.pi / ((N : ℝ) + 1)) := by
      unfold gqspCounterexampleFreq
      rw [hN_cast]
      field_simp
      ring
    rw [harg, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero,
      ← mul_assoc, ← mul_pow]
    simp
  have hsum_range :
      (∑ k : Fin (2 ^ n), (-1 : ℝ) ^ k.val * Real.cos ((k.val : ℝ) * gqspCounterexampleFreq n)) =
        ∑ k ∈ Finset.range N, Real.cos ((k : ℝ) * (Real.pi / ((N : ℝ) + 1))) := by
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Real.cos ((k : ℝ) * (Real.pi / ((N : ℝ) + 1)))) (2 ^ n),
      ← hN]
  let g : ℕ → ℝ := fun k ↦ Real.cos ((k : ℝ) * (Real.pi / ((N : ℝ) + 1)))
  have hneg_term : ∀ k ∈ Finset.Ico 2 N, g (N + 1 - k) = -g k := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hle : k ≤ N + 1 := by omega
    dsimp only [g]
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    have harg : ((N : ℝ) + 1 - (k : ℝ)) * (Real.pi / ((N : ℝ) + 1)) =
        Real.pi - (k : ℝ) * (Real.pi / ((N : ℝ) + 1)) := by
      field_simp
    rw [harg, Real.cos_pi_sub]
  have hpair : (∑ k ∈ Finset.Ico 2 N, g k) = 0 := by
    have hbij : (∑ k ∈ Finset.Ico 2 N, g (N + 1 - k)) = ∑ k ∈ Finset.Ico 2 N, g k := by
      refine Finset.sum_bij (fun k _ ↦ N + 1 - k)
        (fun k hk ↦ by
          have hk' := Finset.mem_Ico.mp hk
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have h1 := Finset.mem_Ico.mp hk₁
          have h2 := Finset.mem_Ico.mp hk₂
          omega)
        (fun k hk ↦ by
          have hk' := Finset.mem_Ico.mp hk
          exact ⟨N + 1 - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    have hneg : (∑ k ∈ Finset.Ico 2 N, g (N + 1 - k)) = -∑ k ∈ Finset.Ico 2 N, g k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hneg_term
    linarith
  rw [hsum_range, ← Finset.sum_range_add_sum_Ico g hN2, hpair, add_zero,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [g, hN_cast]

/-- Positivity of $1 + \cos(\pi / (2^n + 1))$ for all $n \in \mathbb{N}$. -/
theorem one_add_cos_pi_div_two_pow_add_one_pos (n : ℕ) :
    0 < 1 + Real.cos (Real.pi / ((2 ^ n : ℝ) + 1)) := by
  have h1 : (1 : ℝ) < (2 ^ n : ℝ) + 1 := by
    have hle : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    linarith
  have hpos : 0 < Real.pi / ((2 ^ n : ℝ) + 1) := div_pos Real.pi_pos (by positivity)
  have hlt : Real.pi / ((2 ^ n : ℝ) + 1) < Real.pi := div_lt_self Real.pi_pos h1
  have hcos : Real.cos Real.pi < Real.cos (Real.pi / ((2 ^ n : ℝ) + 1)) :=
    Real.strictAntiOn_cos ⟨hpos.le, hlt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt
  rw [Real.cos_pi] at hcos
  linarith

/-- Orthogonality of $(-1)^k$ against low-degree Laurent powers of the primitive $2^n$-th root of
unity: $\sum_{k = 0}^{2^n - 1} (-1)^k (e^{\mathrm{i} k \cdot 2\pi / 2^n})^j = 0$ for all
$-2^{n-1} < j < 2^{n-1}$ (`main.tex` line 379). -/
theorem sum_neg_one_pow_mul_rootOfUnity_pow_eq_zero (n : ℕ) (hn : 1 ≤ n) (j : ℤ)
    (hj1 : -(2 ^ (n - 1) : ℤ) < j) (hj2 : j < (2 ^ (n - 1) : ℤ)) :
    (∑ k : Fin (2 ^ n), (-1 : ℂ) ^ k.val *
      (Complex.exp (Complex.I * (((k.val : ℝ) * rootOfUnityFreq n : ℝ) : ℂ))) ^ j) = 0 := by
  let m : ℤ := (2 ^ (n - 1) : ℤ) + j
  let r : ℂ := Complex.exp (Complex.I * (((m : ℝ) * rootOfUnityFreq n : ℝ) : ℂ))
  have hpow_two : (2 ^ n : ℝ) = 2 * ((2 ^ (n - 1) : ℕ) : ℝ) := by
    have hn_eq : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    exact_mod_cast hn_eq
  have hpi_eq : ((2 ^ (n - 1) : ℕ) : ℝ) * rootOfUnityFreq n = Real.pi := by
    unfold rootOfUnityFreq
    rw [hpow_two]
    have hpos : ((2 ^ (n - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hterm : ∀ k : Fin (2 ^ n),
      (-1 : ℂ) ^ k.val *
        (Complex.exp (Complex.I * (((k.val : ℝ) * rootOfUnityFreq n : ℝ) : ℂ))) ^ j =
      r ^ k.val := by
    intro k
    have hneg1 : (-1 : ℂ) = Complex.exp (Complex.I * (Real.pi : ℂ)) := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    rw [hneg1, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
    dsimp only [r]
    rw [← Complex.exp_nat_mul]
    congr 1
    have hpi_c : (Real.pi : ℂ) = ((2 ^ (n - 1) : ℕ) : ℂ) * (rootOfUnityFreq n : ℂ) := by
      exact_mod_cast hpi_eq.symm
    have hm_c : (m : ℂ) = (2 : ℂ) ^ (n - 1) + (j : ℂ) := by
      dsimp only [m]
      push_cast
      rfl
    rw [hpi_c]
    push_cast
    rw [hm_c]
    ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k ↦ r ^ k) (2 ^ n)]
  have hr_pow : r ^ (2 ^ n) = 1 := by
    dsimp only [r]
    rw [← Complex.exp_nat_mul]
    have hpow_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
    have hreal : ((2 ^ n : ℕ) : ℝ) * ((m : ℝ) * rootOfUnityFreq n) =
        (m : ℝ) * (2 * Real.pi) := by
      unfold rootOfUnityFreq
      push_cast
      field_simp
    have hc : ((((2 ^ n : ℕ) : ℝ) * ((m : ℝ) * rootOfUnityFreq n) : ℝ) : ℂ) =
        (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := congr_arg Complex.ofReal hreal
    have hexp :
        ((2 ^ n : ℕ) : ℂ) * (Complex.I * (((m : ℝ) * rootOfUnityFreq n : ℝ) : ℂ)) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast at hc ⊢
      linear_combination Complex.I * hc
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hr_ne : r ≠ 1 := by
    intro hr1
    obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hr1
    have him := congr_arg Complex.im hq
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, add_zero, Complex.intCast_im, Complex.intCast_re, mul_zero,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at him
    have hpow_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hreal : (m : ℝ) = (q : ℝ) * ((2 ^ n : ℕ) : ℝ) := by
      unfold rootOfUnityFreq at him
      field_simp at him
      simp only [zero_mul, zero_add] at him
      have hmul : (m : ℝ) * (2 * Real.pi) = (q : ℝ) * ((2 ^ n : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast
        linarith
      exact mul_right_cancel₀ (mul_ne_zero two_ne_zero hpi_ne) hmul
    have hint : m = q * (2 ^ n : ℤ) := by exact_mod_cast hreal
    have hpow_int : (2 ^ n : ℤ) = 2 * (2 ^ (n - 1) : ℤ) := by
      have hn_eq : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
      exact_mod_cast hn_eq
    have hm_pos : 0 < m := by omega
    have hm_lt : m < (2 ^ n : ℤ) := by omega
    have hpow_pos : (0 : ℤ) < (2 ^ n : ℤ) := by positivity
    rcases le_or_gt q 0 with hq0 | hq1
    · have : q * (2 ^ n : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq0 hpow_pos.le
      omega
    · have : (2 ^ n : ℤ) ≤ q * (2 ^ n : ℤ) := le_mul_of_one_le_left hpow_pos.le hq1
      omega
  have hgeom := geom_sum_mul r (2 ^ n)
  rw [hr_pow, sub_self] at hgeom
  rcases mul_eq_zero.mp hgeom with hsum | hsub
  · exact hsum
  · exact absurd (sub_eq_zero.mp hsub) hr_ne

/-- **GQSP Laurent Degree Lower Bound** (`main.tex` line 379): no Laurent polynomial of degree
$d < 2^{n-1}$ in the primitive $2^n$-th root-of-unity phase operator reproduces
$C(\pi N / (N + 1))$ on the $N = 2^n$ grid points. -/
theorem gqsp_laurent_degree_lower_bound (n d : ℕ) (hn : 1 ≤ n) (hd : d < 2 ^ (n - 1))
    (c : ℤ → ℂ) :
    ¬ (∀ k : Fin (2 ^ n),
      (∑ j ∈ Finset.Icc (-(d : ℤ)) d,
        c j * (Complex.exp (Complex.I * (((k.val : ℝ) * rootOfUnityFreq n : ℝ) : ℂ))) ^ j) =
      (Real.cos ((k.val : ℝ) * gqspCounterexampleFreq n) : ℂ)) := by
  intro hc
  have hsum :
      (∑ k : Fin (2 ^ n), (-1 : ℂ) ^ k.val *
        (∑ j ∈ Finset.Icc (-(d : ℤ)) d,
          c j * (Complex.exp (Complex.I * (((k.val : ℝ) * rootOfUnityFreq n : ℝ) : ℂ))) ^ j)) =
      ∑ k : Fin (2 ^ n),
        (-1 : ℂ) ^ k.val * (Real.cos ((k.val : ℝ) * gqspCounterexampleFreq n) : ℂ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hc k]
  have hlhs :
      (∑ k : Fin (2 ^ n), (-1 : ℂ) ^ k.val *
        (∑ j ∈ Finset.Icc (-(d : ℤ)) d,
          c j * (Complex.exp (Complex.I * (((k.val : ℝ) * rootOfUnityFreq n : ℝ) : ℂ))) ^ j)) =
      0 := by
    have hswap :
        (∑ k : Fin (2 ^ n), (-1 : ℂ) ^ k.val *
          (∑ j ∈ Finset.Icc (-(d : ℤ)) d,
            c j * (Complex.exp (Complex.I * (((k.val : ℝ) * rootOfUnityFreq n : ℝ) : ℂ))) ^ j)) =
        ∑ j ∈ Finset.Icc (-(d : ℤ)) d, c j *
          ∑ k : Fin (2 ^ n), (-1 : ℂ) ^ k.val *
            (Complex.exp (Complex.I * (((k.val : ℝ) * rootOfUnityFreq n : ℝ) : ℂ))) ^ j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hswap]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.mp hj
    have hd_int : (d : ℤ) < (2 ^ (n - 1) : ℤ) := by exact_mod_cast hd
    have hj1 : -(2 ^ (n - 1) : ℤ) < j := by omega
    have hj2 : j < (2 ^ (n - 1) : ℤ) := by omega
    rw [sum_neg_one_pow_mul_rootOfUnity_pow_eq_zero n hn j hj1 hj2, mul_zero]
  have hrhs :
      (∑ k : Fin (2 ^ n),
        (-1 : ℂ) ^ k.val * (Real.cos ((k.val : ℝ) * gqspCounterexampleFreq n) : ℂ)) =
      ((1 + Real.cos (Real.pi / ((2 ^ n : ℝ) + 1)) : ℝ) : ℂ) := by
    rw [← sum_neg_one_pow_mul_cos_gqspCounterexampleFreq n hn]
    push_cast
    rfl
  rw [hlhs, hrhs] at hsum
  have hreal : (0 : ℝ) = 1 + Real.cos (Real.pi / ((2 ^ n : ℝ) + 1)) := by
    exact_mod_cast hsum
  linarith [one_add_cos_pi_div_two_pow_add_one_pos n]

private theorem aeval_diagonal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (P : Polynomial ℂ) (k : ι) :
    Polynomial.aeval (Matrix.diagonal d) P k k = Polynomial.eval (d k) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_apply, Polynomial.eval_add, hp, hq]
  | monomial m a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    induction m with
    | zero =>
      simp [Matrix.algebraMap_eq_diagonal]
    | succ m ihm =>
      rw [pow_succ, ← mul_assoc, Matrix.mul_apply,
        Finset.sum_eq_single k
          (fun j _ hj ↦ by simp [hj])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp only [Matrix.diagonal_apply_eq, ihm, pow_succ]
      ring

/-- **GQSP Polynomial Degree Lower Bound** (`main.tex` line 379): any complex polynomial $P$
satisfying $P(V(2\pi / 2^n)) = C(\pi N / (N + 1))$ must have degree $\deg P \ge 2^{n-1}$. -/
theorem gqsp_poly_natDegree_ge (n : ℕ) (hn : 1 ≤ n) (P : Polynomial ℂ)
    (hP : Polynomial.aeval (diagPhaseUnitMat n (rootOfUnityFreq n) 0) P =
      cosDiagMatC n (gqspCounterexampleFreq n) 0) :
    2 ^ (n - 1) ≤ P.natDegree := by
  by_contra hlt
  have hd : P.natDegree < 2 ^ (n - 1) := not_le.mp hlt
  set d : ℕ := P.natDegree
  let c : ℤ → ℂ := fun j ↦ if 0 ≤ j then P.coeff j.toNat else 0
  refine gqsp_laurent_degree_lower_bound n d hn hd c fun k ↦ ?_
  let z : ℂ := Complex.exp (Complex.I * (((k.val : ℝ) * rootOfUnityFreq n : ℝ) : ℂ))
  have hdiag : diagPhaseUnitMat n (rootOfUnityFreq n) 0 =
      Matrix.diagonal (fun i : Fin (2 ^ n) ↦
        Complex.exp (Complex.I * (((i.val : ℝ) * rootOfUnityFreq n : ℝ) : ℂ))) := by
    ext i j
    simp [diagPhaseUnitMat_apply, Matrix.diagonal_apply]
  have hk_entry := congr_fun (congr_fun hP k) k
  rw [hdiag, aeval_diagonal_apply] at hk_entry
  simp only [cosDiagMatC_apply, ↓reduceIte, add_zero] at hk_entry
  rw [Polynomial.eval_eq_sum_range] at hk_entry
  have hsum_eq :
      (∑ j ∈ Finset.Icc (-(d : ℤ)) d, c j * z ^ j) =
        ∑ m ∈ Finset.range (d + 1), P.coeff m * z ^ m := by
    have hsplit :
        (∑ j ∈ Finset.Icc (-(d : ℤ)) d, c j * z ^ j) =
          ∑ j ∈ Finset.Icc (0 : ℤ) d, c j * z ^ j := by
      have hsub : Finset.Icc (0 : ℤ) d ⊆ Finset.Icc (-(d : ℤ)) d := by
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩
      rw [← Finset.sum_sdiff hsub]
      have hsdiff :
          (∑ j ∈ Finset.Icc (-(d : ℤ)) d \ Finset.Icc (0 : ℤ) d, c j * z ^ j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_mem := Finset.mem_sdiff.mp hj
        have h1 := Finset.mem_Icc.mp hj_mem.1
        have hneg : ¬(0 ≤ j) := fun h0 ↦ hj_mem.2 (Finset.mem_Icc.mpr ⟨h0, h1.2⟩)
        simp [c, hneg]
      rw [hsdiff, zero_add]
    rw [hsplit]
    refine Finset.sum_bij (fun (j : ℤ) _ ↦ j.toNat)
      (fun j hj ↦ by have hj' := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have h1 := (Finset.mem_Icc.mp hj₁).1
        have h2 := (Finset.mem_Icc.mp hj₂).1
        omega)
      (fun m hm ↦ by
        have hm' := Finset.mem_range.mp hm
        exact ⟨(m : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast m⟩)
      (fun j hj ↦ by
        have hj' := (Finset.mem_Icc.mp hj).1
        simp only [c, hj', ↓reduceIte]
        conv_lhs => rw [← Int.toNat_of_nonneg hj', zpow_natCast]
        rfl)
  exact hsum_eq.trans hk_entry

/-! ### 3. Truncated Fourier circuit and exact block encoding (`eq:372`–`eq:376`) -/

/-- Truncated $T$-periodic Fourier trigonometric sum (`eq:372`):
$f_K(x) = \frac{a_0}{2} + \sum_{m = 1}^K \left[a_m \cos\left(\frac{2\pi m x}{T}\right) +
b_m \sin\left(\frac{2\pi m x}{T}\right)\right]$. -/
noncomputable def fourierTruncSum (T a₀ : ℝ) (a b : ℕ → ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  a₀ / 2 +
    ∑ m ∈ Finset.range K,
      (a (m + 1) * Real.cos (2 * Real.pi / T * ((m + 1 : ℕ) : ℝ) * x) +
        b (m + 1) * Real.sin (2 * Real.pi / T * ((m + 1 : ℕ) : ℝ) * x))

/-- Diagonal operator $\mathcal{A}_K |k\rangle = f_K(k \Delta x) |k\rangle$ on $n$ qubits
(`eq:374`–`eq:376`). -/
noncomputable def fourierTruncDiag (n : ℕ) (T Δx a₀ : ℝ) (a b : ℕ → ℝ) (K : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun k : Fin (2 ^ n) ↦
    (fourierTruncSum T a₀ a b K ((k.val : ℝ) * Δx) : ℂ)

@[simp, grind =]
theorem fourierTruncDiag_apply (n : ℕ) (T Δx a₀ : ℝ) (a b : ℕ → ℝ) (K : ℕ)
    (i j : Fin (2 ^ n)) :
    fourierTruncDiag n T Δx a₀ a b K i j =
      if i = j then (fourierTruncSum T a₀ a b K ((i.val : ℝ) * Δx) : ℂ) else 0 := by
  simp [fourierTruncDiag, Matrix.diagonal_apply]

/-- LCU decomposition of `fourierTruncDiag` (`eq:374`–`eq:376`) into $I$, $C(\omega_m)$, and
$S(\omega_m)$ with $\omega_m = \frac{2\pi m}{T} \Delta x$. -/
theorem fourierTruncDiag_eq_lcu (n : ℕ) (T Δx a₀ : ℝ) (a b : ℕ → ℝ) (K : ℕ) :
    fourierTruncDiag n T Δx a₀ a b K =
    ((a₀ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) +
      ∑ m ∈ Finset.range K,
        ((a (m + 1) : ℂ) • cosDiagMatC n (2 * Real.pi / T * ((m + 1 : ℕ) : ℝ) * Δx) 0 +
          (b (m + 1) : ℂ) • sinDiagMatC n (2 * Real.pi / T * ((m + 1 : ℕ) : ℝ) * Δx) 0) := by
  ext i j
  simp only [fourierTruncDiag_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.one_apply, cosDiagMatC_apply, sinDiagMatC_apply, fourierTruncSum, smul_eq_mul, add_zero]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have harg : (i.val : ℝ) * (2 * Real.pi / T * ((m + 1 : ℕ) : ℝ) * Δx) =
        2 * Real.pi / T * ((m + 1 : ℕ) : ℝ) * ((i.val : ℝ) * Δx) := by ring
    rw [harg]
  · simp [hij]

/-- Non-negative LCU weights for the $2K + 1$ terms of `fourierTruncDiag`, padded to
`Fin (2 ^ Nat.clog 2 (2 * K + 1))`. -/
noncomputable def fourierTruncWeights (a₀ : ℝ) (a b : ℕ → ℝ) (K : ℕ) :
    Fin (2 ^ Nat.clog 2 (2 * K + 1)) → ℝ :=
  fun j ↦
    if j.val = 0 then |a₀ / 2|
    else if j.val < 2 * K + 1 then
      if (j.val - 1) % 2 = 0 then |a ((j.val - 1) / 2 + 1)|
      else |b ((j.val - 1) / 2 + 1)|
    else 0

/-- Signed $(1 + n)$-qubit LCU unitary branches for `fourierTruncDiag`: $\pm I$ for the constant
term, $\pm U_{C(\omega_m)}$ for cosine terms, and $\pm U_{S(\omega_m)}$ for sine terms. -/
noncomputable def fourierTruncBranches (n : ℕ) (T Δx a₀ : ℝ) (a b : ℕ → ℝ) (K : ℕ) :
    Fin (2 ^ Nat.clog 2 (2 * K + 1)) → Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ :=
  fun j ↦
    if j.val = 0 then
      if 0 ≤ a₀ / 2 then 1 else -1
    else if j.val < 2 * K + 1 then
      let m := (j.val - 1) / 2
      let ω := 2 * Real.pi / T * ((m + 1 : ℕ) : ℝ) * Δx
      if (j.val - 1) % 2 = 0 then
        if 0 ≤ a (m + 1) then cosBlockEncodingCircuit n ω 0
        else -(cosBlockEncodingCircuit n ω 0)
      else
        if 0 ≤ b (m + 1) then sinBlockEncodingCircuit n ω 0
        else -(sinBlockEncodingCircuit n ω 0)
    else 1

/-- Full LCU block-encoding circuit for `fourierTruncDiag` on
`(Nat.clog 2 (2 * K + 1) + 1) + n` qubits (`eq:372`–`eq:376`). -/
noncomputable def fourierTruncCircuit (n : ℕ) (T Δx a₀ : ℝ) (a b : ℕ → ℝ) (K : ℕ)
    (PREP : Matrix (Fin (2 ^ Nat.clog 2 (2 * K + 1)))
      (Fin (2 ^ Nat.clog 2 (2 * K + 1))) ℂ) :
    Matrix (Fin (2 ^ ((Nat.clog 2 (2 * K + 1) + 1) + n)))
      (Fin (2 ^ ((Nat.clog 2 (2 * K + 1) + 1) + n))) ℂ :=
  Matrix.reindex (finCongr (by rw [add_assoc])).symm (finCongr (by rw [add_assoc])).symm
    (lcuOperator (Nat.clog 2 (2 * K + 1)) (1 + n) PREP
      (fourierTruncBranches n T Δx a₀ a b K))

private theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (K : ℕ) (G : ℕ → M) :
    (∑ k ∈ Finset.range (2 * K), G k) = ∑ m ∈ Finset.range K, (G (2 * m) + G (2 * m + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hmul : 2 * (K + 1) = (2 * K + 1) + 1 := by ring
    rw [hmul, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private theorem sum_fin_clog_two_mul_add_one {M : Type*} [AddCommMonoid M]
    (K : ℕ) (F : ℕ → M) (hzero : ∀ k, 2 * K + 1 ≤ k → F k = 0) :
    (∑ j : Fin (2 ^ Nat.clog 2 (2 * K + 1)), F j.val) =
      F 0 + ∑ m ∈ Finset.range K, (F (2 * m + 1) + F (2 * m + 2)) := by
  have hle : 2 * K + 1 ≤ 2 ^ Nat.clog 2 (2 * K + 1) :=
    Nat.le_pow_clog (by decide : 1 < 2) (2 * K + 1)
  rw [Fin.sum_univ_eq_sum_range F _, sum_range_eq_of_zero hle F hzero,
    Finset.sum_range_succ', add_comm, sum_range_two_mul]

private theorem sum_fourierTruncWeights (a₀ : ℝ) (a b : ℕ → ℝ) (K : ℕ) :
    (∑ j : Fin (2 ^ Nat.clog 2 (2 * K + 1)), fourierTruncWeights a₀ a b K j) =
      |a₀ / 2| + ∑ m ∈ Finset.range K, (|a (m + 1)| + |b (m + 1)|) := by
  let F : ℕ → ℝ := fun k ↦
    if k = 0 then |a₀ / 2|
    else if k < 2 * K + 1 then
      if (k - 1) % 2 = 0 then |a ((k - 1) / 2 + 1)| else |b ((k - 1) / 2 + 1)|
    else 0
  have hzero : ∀ k, 2 * K + 1 ≤ k → F k = 0 := fun k hk ↦ by
    dsimp only [F]
    have h1 : k ≠ 0 := by omega
    have h2 : ¬(k < 2 * K + 1) := by omega
    simp only [h1, h2, ↓reduceIte]
  change (∑ j : Fin (2 ^ Nat.clog 2 (2 * K + 1)), F j.val) = _
  rw [sum_fin_clog_two_mul_add_one K F hzero]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.mp hm
  have h1 : F (2 * m + 1) = |a (m + 1)| := by
    dsimp only [F]
    have hne : 2 * m + 1 ≠ 0 := by omega
    have hlt : 2 * m + 1 < 2 * K + 1 := by omega
    have hmod : (2 * m + 1 - 1) % 2 = 0 := by omega
    simp only [hne, hlt, hmod, ↓reduceIte]
    congr 2
    omega
  have h2 : F (2 * m + 2) = |b (m + 1)| := by
    dsimp only [F]
    have hne : 2 * m + 2 ≠ 0 := by omega
    have hlt : 2 * m + 2 < 2 * K + 1 := by omega
    have hmod : (2 * m + 2 - 1) % 2 ≠ 0 := by omega
    simp only [hne, hlt, hmod, ↓reduceIte]
    congr 2
    omega
  rw [h1, h2]

/-- Exact $(\alpha, \lceil \log_2(2K + 1) \rceil + 1)$-block encoding of `fourierTruncDiag`
via `fourierTruncCircuit` (`eq:372`–`eq:376`). -/
theorem fourierTruncCircuit_isBlockEncoding (n : ℕ) (T Δx a₀ : ℝ) (a b : ℕ → ℝ) (K : ℕ)
    (PREP : Matrix (Fin (2 ^ Nat.clog 2 (2 * K + 1)))
      (Fin (2 ^ Nat.clog 2 (2 * K + 1))) ℂ)
    (hPREP : IsLcuPrep (Nat.clog 2 (2 * K + 1)) (fourierTruncWeights a₀ a b K)
      (|a₀ / 2| + ∑ m ∈ Finset.range K, (|a (m + 1)| + |b (m + 1)|)) PREP) :
    IsBlockEncoding (Nat.clog 2 (2 * K + 1) + 1) n
      (|a₀ / 2| + ∑ m ∈ Finset.range K, (|a (m + 1)| + |b (m + 1)|))
      (fourierTruncDiag n T Δx a₀ a b K)
      (fourierTruncCircuit n T Δx a₀ a b K PREP) := by
  let target : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := fun k ↦
    if k = 0 then
      if 0 ≤ a₀ / 2 then 1 else -1
    else if k < 2 * K + 1 then
      let m := (k - 1) / 2
      let ω := 2 * Real.pi / T * ((m + 1 : ℕ) : ℝ) * Δx
      if (k - 1) % 2 = 0 then
        if 0 ≤ a (m + 1) then cosDiagMatC n ω 0 else -(cosDiagMatC n ω 0)
      else
        if 0 ≤ b (m + 1) then sinDiagMatC n ω 0 else -(sinDiagMatC n ω 0)
    else 1
  have hW : ∀ j : Fin (2 ^ Nat.clog 2 (2 * K + 1)),
      IsBlockEncoding 1 n 1 (target j.val) (fourierTruncBranches n T Δx a₀ a b K j) := by
    intro j
    dsimp only [target, fourierTruncBranches]
    split_ifs
    · exact isBlockEncoding_one_one n
    · exact isBlockEncoding_neg (isBlockEncoding_one_one n)
    · exact cosBlockEncodingCircuit_isBlockEncoding n _
    · exact isBlockEncoding_neg (cosBlockEncodingCircuit_isBlockEncoding n _)
    · exact sinBlockEncodingCircuit_isBlockEncoding n _
    · exact isBlockEncoding_neg (sinBlockEncodingCircuit_isBlockEncoding n _)
    · exact isBlockEncoding_one_one n
  have hlcu := isBlockEncoding_lcuBlockEncodings (Nat.clog 2 (2 * K + 1)) 1 n hPREP hW
  let F : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := fun k ↦
    if k = 0 then ((a₀ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    else if k < 2 * K + 1 then
      let m := (k - 1) / 2
      let ω := 2 * Real.pi / T * ((m + 1 : ℕ) : ℝ) * Δx
      if (k - 1) % 2 = 0 then (a (m + 1) : ℂ) • cosDiagMatC n ω 0
      else (b (m + 1) : ℂ) • sinDiagMatC n ω 0
    else 0
  have hterm :
      (fun j : Fin (2 ^ Nat.clog 2 (2 * K + 1)) ↦
        (fourierTruncWeights a₀ a b K j : ℂ) • target j.val) =
      fun j : Fin (2 ^ Nat.clog 2 (2 * K + 1)) ↦ F j.val := by
    ext j
    dsimp only [fourierTruncWeights, target, F]
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte]
      exact congr_fun (congr_fun (abs_smul_sign_ite (a₀ / 2)
        (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) _) _
    · simp only [h0, ↓reduceIte]
      by_cases hlt : j.val < 2 * K + 1
      · simp only [hlt, ↓reduceIte]
        by_cases hmod : (j.val - 1) % 2 = 0
        · simp only [hmod, ↓reduceIte]
          exact congr_fun (congr_fun (abs_smul_sign_ite (a ((j.val - 1) / 2 + 1)) _) _) _
        · simp only [hmod, ↓reduceIte]
          exact congr_fun (congr_fun (abs_smul_sign_ite (b ((j.val - 1) / 2 + 1)) _) _) _
      · simp only [hlt, ↓reduceIte]
        simp
  have hzero : ∀ k, 2 * K + 1 ≤ k → F k = 0 := fun k hk ↦ by
    dsimp only [F]
    have h1 : k ≠ 0 := by omega
    have h2 : ¬(k < 2 * K + 1) := by omega
    simp only [h1, h2, ↓reduceIte]
  have hsum :
      (∑ j : Fin (2 ^ Nat.clog 2 (2 * K + 1)),
        (fourierTruncWeights a₀ a b K j : ℂ) • target j.val) =
      fourierTruncDiag n T Δx a₀ a b K := by
    rw [hterm, sum_fin_clog_two_mul_add_one K F hzero, fourierTruncDiag_eq_lcu]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_range.mp hm
    have h1 : F (2 * m + 1) =
        (a (m + 1) : ℂ) • cosDiagMatC n (2 * Real.pi / T * ((m + 1 : ℕ) : ℝ) * Δx) 0 := by
      dsimp only [F]
      have hne : 2 * m + 1 ≠ 0 := by omega
      have hlt : 2 * m + 1 < 2 * K + 1 := by omega
      have hmod : (2 * m + 1 - 1) % 2 = 0 := by omega
      simp only [hne, hlt, hmod, ↓reduceIte, show (2 * m + 1 - 1) / 2 = m by omega]
    have h2 : F (2 * m + 2) =
        (b (m + 1) : ℂ) • sinDiagMatC n (2 * Real.pi / T * ((m + 1 : ℕ) : ℝ) * Δx) 0 := by
      dsimp only [F]
      have hne : 2 * m + 2 ≠ 0 := by omega
      have hlt : 2 * m + 2 < 2 * K + 1 := by omega
      have hmod : (2 * m + 2 - 1) % 2 ≠ 0 := by omega
      simp only [hne, hlt, hmod, ↓reduceIte, show (2 * m + 2 - 1) / 2 = m by omega]
    rw [h1, h2]
  rwa [hsum] at hlcu

/-- Constructive existence of `PREP` for `fourierTruncCircuit` whenever the $\ell^1$ Fourier
weight sum is strictly positive. -/
theorem exists_fourierTruncCircuit_isBlockEncoding (n : ℕ) (T Δx a₀ : ℝ) (a b : ℕ → ℝ) (K : ℕ)
    (hα : 0 < |a₀ / 2| + ∑ m ∈ Finset.range K, (|a (m + 1)| + |b (m + 1)|)) :
    ∃ PREP : Matrix (Fin (2 ^ Nat.clog 2 (2 * K + 1)))
      (Fin (2 ^ Nat.clog 2 (2 * K + 1))) ℂ,
      IsBlockEncoding (Nat.clog 2 (2 * K + 1) + 1) n
        (|a₀ / 2| + ∑ m ∈ Finset.range K, (|a (m + 1)| + |b (m + 1)|))
        (fourierTruncDiag n T Δx a₀ a b K)
        (fourierTruncCircuit n T Δx a₀ a b K PREP) := by
  have hw : ∀ j, 0 ≤ fourierTruncWeights a₀ a b K j := fun j ↦ by
    dsimp only [fourierTruncWeights]
    split_ifs <;> positivity
  obtain ⟨PREP, hPREP⟩ := exists_lcuPrepUnitary (Nat.clog 2 (2 * K + 1)) hα hw
    (sum_fourierTruncWeights a₀ a b K)
  exact ⟨PREP, fourierTruncCircuit_isBlockEncoding n T Δx a₀ a b K PREP hPREP⟩

/-! ### 4. Infinite Fourier series and $\varepsilon$-approximate block encoding
(`eq:372`–`eq:376`) -/

/-- Infinite $T$-periodic Fourier trigonometric series (`eq:372`):
$f(x) = \frac{a_0}{2} + \sum_{m = 1}^\infty \left[a_m \cos\left(\frac{2\pi m x}{T}\right) +
b_m \sin\left(\frac{2\pi m x}{T}\right)\right]$. -/
noncomputable def fourierSeriesSum (T a₀ : ℝ) (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  a₀ / 2 + ∑' m : ℕ,
    (a (m + 1) * Real.cos (2 * Real.pi / T * ((m + 1 : ℕ) : ℝ) * x) +
      b (m + 1) * Real.sin (2 * Real.pi / T * ((m + 1 : ℕ) : ℝ) * x))

/-- Diagonal operator $\mathcal{A}|k\rangle = f(k \Delta x)|k\rangle$ on $n$ qubits for an
infinite $T$-periodic trigonometric series (`eq:374`–`eq:376`). -/
noncomputable def fourierSeriesDiag (n : ℕ) (T Δx a₀ : ℝ) (a b : ℕ → ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun k : Fin (2 ^ n) ↦
    (fourierSeriesSum T a₀ a b ((k.val : ℝ) * Δx) : ℂ)

@[simp, grind =]
theorem fourierSeriesDiag_apply (n : ℕ) (T Δx a₀ : ℝ) (a b : ℕ → ℝ) (i j : Fin (2 ^ n)) :
    fourierSeriesDiag n T Δx a₀ a b i j =
      if i = j then (fourierSeriesSum T a₀ a b ((i.val : ℝ) * Δx) : ℂ) else 0 := by
  simp [fourierSeriesDiag, Matrix.diagonal_apply]

/-- Uniform pointwise truncation error bound for `fourierSeriesSum`:
$|f(x) - f_K(x)| \le \sum_{m = 0}^\infty (|a_{m + K + 1}| + |b_{m + K + 1}|)$. -/
theorem abs_fourierSeriesSum_sub_trunc_le (T a₀ : ℝ) (a b : ℕ → ℝ) (K : ℕ) (x : ℝ)
    (hs : Summable fun m : ℕ ↦ |a (m + 1)| + |b (m + 1)|) :
    |fourierSeriesSum T a₀ a b x - fourierTruncSum T a₀ a b K x| ≤
      ∑' m : ℕ, (|a (m + K + 1)| + |b (m + K + 1)|) := by
  let f : ℕ → ℝ := fun m ↦
    a (m + 1) * Real.cos (2 * Real.pi / T * ((m + 1 : ℕ) : ℝ) * x) +
      b (m + 1) * Real.sin (2 * Real.pi / T * ((m + 1 : ℕ) : ℝ) * x)
  have hbound : ∀ m : ℕ, ‖f m‖ ≤ |a (m + 1)| + |b (m + 1)| := by
    intro m
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hf : Summable f := Summable.of_norm_bounded hs hbound
  have hsplit := Summable.sum_add_tsum_nat_add K hf
  have hdiff : fourierSeriesSum T a₀ a b x - fourierTruncSum T a₀ a b K x =
      ∑' m : ℕ, f (m + K) := by
    dsimp only [fourierSeriesSum, fourierTruncSum]
    linarith
  rw [hdiff, ← Real.norm_eq_abs]
  have hs_shift : Summable fun m : ℕ ↦ |a (m + K + 1)| + |b (m + K + 1)| :=
    (summable_nat_add_iff K).mpr hs
  have hf_norm_shift : Summable fun m : ℕ ↦ ‖f (m + K)‖ :=
    ((summable_nat_add_iff K).mpr hf).norm
  refine (norm_tsum_le_tsum_norm hf_norm_shift).trans ?_
  refine Summable.tsum_le_tsum (fun m ↦ ?_) hf_norm_shift hs_shift
  simpa [add_assoc, add_comm, add_left_comm] using hbound (m + K)

/-- Spectral ($\ell^2$ operator-norm) truncation bound for `fourierSeriesDiag`:
$\|\mathcal{A} - \mathcal{A}_K\|_{\mathrm{op}} \le
\sum_{m = 0}^\infty (|a_{m + K + 1}| + |b_{m + K + 1}|)$. -/
theorem l2_opNorm_fourierSeriesDiag_sub_trunc_le (n : ℕ) (T Δx a₀ : ℝ) (a b : ℕ → ℝ) (K : ℕ)
    (hs : Summable fun m : ℕ ↦ |a (m + 1)| + |b (m + 1)|) :
    ‖fourierSeriesDiag n T Δx a₀ a b - fourierTruncDiag n T Δx a₀ a b K‖ ≤
      ∑' m : ℕ, (|a (m + K + 1)| + |b (m + K + 1)|) := by
  have hdiag :
      fourierSeriesDiag n T Δx a₀ a b - fourierTruncDiag n T Δx a₀ a b K =
        Matrix.diagonal fun k : Fin (2 ^ n) ↦
          ((fourierSeriesSum T a₀ a b ((k.val : ℝ) * Δx) -
            fourierTruncSum T a₀ a b K ((k.val : ℝ) * Δx) : ℝ) : ℂ) := by
    ext i j
    simp only [Matrix.sub_apply, fourierSeriesDiag_apply, fourierTruncDiag_apply,
      Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  have hnonneg : 0 ≤ ∑' m : ℕ, (|a (m + K + 1)| + |b (m + K + 1)|) :=
    tsum_nonneg fun m ↦ by positivity
  refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun k ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_fourierSeriesSum_sub_trunc_le T a₀ a b K ((k.val : ℝ) * Δx) hs

/-- Existence of an $(\alpha_K, \lceil \log_2(2K + 1) \rceil + 1, \varepsilon)$-approximate
block encoding of `fourierSeriesDiag` for any summable trigonometric series with non-trivial
$\ell^1$ coefficient mass and any $\varepsilon > 0$. -/
theorem exists_fourierSeries_approxBlockEncoding (n : ℕ) (T Δx a₀ : ℝ) (a b : ℕ → ℝ) (ε : ℝ)
    (hs : Summable fun m : ℕ ↦ |a (m + 1)| + |b (m + 1)|)
    (hpos : 0 < |a₀ / 2| + ∑' m : ℕ, (|a (m + 1)| + |b (m + 1)|))
    (hε : 0 < ε) :
    ∃ K PREP,
      IsApproxBlockEncoding (Nat.clog 2 (2 * K + 1) + 1) n
        (|a₀ / 2| + ∑ m ∈ Finset.range K, (|a (m + 1)| + |b (m + 1)|)) ε
        (fourierSeriesDiag n T Δx a₀ a b)
        (fourierTruncCircuit n T Δx a₀ a b K PREP) := by
  have htend : Filter.Tendsto
      (fun K : ℕ ↦ ∑' m : ℕ, (|a (m + K + 1)| + |b (m + K + 1)|))
      Filter.atTop (nhds 0) := by
    simpa [add_assoc, add_comm, add_left_comm] using
      tendsto_sum_nat_add (fun m : ℕ ↦ |a (m + 1)| + |b (m + 1)|)
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  have hK₀ : ∃ K₀ : ℕ,
      0 < |a₀ / 2| + ∑ m ∈ Finset.range K₀, (|a (m + 1)| + |b (m + 1)|) := by
    by_cases ha₀ : 0 < |a₀ / 2|
    · exact ⟨0, by simpa using ha₀⟩
    · have ha₀_zero : |a₀ / 2| = 0 := le_antisymm (not_lt.mp ha₀) (abs_nonneg _)
      have htsum_pos : 0 < ∑' m : ℕ, (|a (m + 1)| + |b (m + 1)|) := by linarith
      have hex : ∃ m₀ : ℕ, |a (m₀ + 1)| + |b (m₀ + 1)| ≠ 0 := by
        by_contra hall
        push Not at hall
        simp [hall] at htsum_pos
      obtain ⟨m₀, hm₀⟩ := hex
      have hm₀_pos : 0 < |a (m₀ + 1)| + |b (m₀ + 1)| :=
        lt_of_le_of_ne (by positivity) hm₀.symm
      refine ⟨m₀ + 1, ?_⟩
      have hmem : m₀ ∈ Finset.range (m₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m₀)
      have hle_sum : |a (m₀ + 1)| + |b (m₀ + 1)| ≤
          ∑ m ∈ Finset.range (m₀ + 1), (|a (m + 1)| + |b (m + 1)|) :=
        Finset.single_le_sum (f := fun m ↦ |a (m + 1)| + |b (m + 1)|)
          (fun m _ ↦ by positivity) hmem
      linarith [abs_nonneg (a₀ / 2)]
  obtain ⟨K₀, hK₀_pos⟩ := hK₀
  let K : ℕ := max K₁ K₀
  have hmono :
      |a₀ / 2| + ∑ m ∈ Finset.range K₀, (|a (m + 1)| + |b (m + 1)|) ≤
        |a₀ / 2| + ∑ m ∈ Finset.range K, (|a (m + 1)| + |b (m + 1)|) :=
    add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (le_max_right K₁ K₀)) (fun _ _ _ ↦ by positivity)) _
  obtain ⟨PREP, hbe⟩ := exists_fourierTruncCircuit_isBlockEncoding n T Δx a₀ a b K
    (lt_of_lt_of_le hK₀_pos hmono)
  refine ⟨K, PREP, ?_⟩
  rw [isBlockEncoding_iff] at hbe
  rw [isApproxBlockEncoding_iff]
  refine ⟨hbe.1.le, hε.le, hbe.2.1, ?_⟩
  set αK : ℝ := |a₀ / 2| + ∑ m ∈ Finset.range K, (|a (m + 1)| + |b (m + 1)|)
  have htop :
      (αK : ℂ) • topLeftBlock (Nat.clog 2 (2 * K + 1) + 1) n
          (fourierTruncCircuit n T Δx a₀ a b K PREP) =
        fourierTruncDiag n T Δx a₀ a b K := by
    rw [hbe.2.2, smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel hbe.1.ne',
      Complex.ofReal_one, one_smul]
  rw [htop]
  exact (l2_opNorm_fourierSeriesDiag_sub_trunc_le n T Δx a₀ a b K hs).trans
    (hK₁ K (le_max_left K₁ K₀)).le

/-! ### 5. Two-frequency banded LCU (`eq:383`, `eq:387`, `fig:lc_additional`) -/

private theorem leftShiftMatC_mem_unitaryGroup' (n : ℕ) :
    leftShiftMatC n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (j - 1)
    (fun k _ hk ↦ by
      have hne : j ≠ k + 1 := fun h ↦ hk (eq_sub_of_add_eq h.symm)
      simp [Matrix.conjTranspose_apply, leftShiftMatC_apply, hne])
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  simp only [Matrix.conjTranspose_apply, leftShiftMatC_apply, sub_add_cancel, ↓reduceIte,
    star_one, mul_one]

private theorem rightShiftMatC_mem_unitaryGroup' (n : ℕ) :
    rightShiftMatC n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (j + 1)
    (fun k _ hk ↦ by simp [Matrix.conjTranspose_apply, rightShiftMatC_apply, hk])
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  simp only [Matrix.conjTranspose_apply, rightShiftMatC_apply, ↓reduceIte, star_one, mul_one,
    add_left_inj, eq_comm]

private theorem leftShiftMatC_isBlockEncoding (n : ℕ) :
    IsBlockEncoding 1 n 1 (leftShiftMatC n)
      (qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (leftShiftMatC n)) := by
  rw [isBlockEncoding_iff]
  refine ⟨zero_lt_one, qubitKron_mem_unitaryGroup (Submonoid.one_mem _)
    (leftShiftMatC_mem_unitaryGroup' n), ?_⟩
  ext i j
  simp only [topLeftBlock_apply]
  rw [qubitKron_apply_symm]
  simp

private theorem rightShiftMatC_isBlockEncoding (n : ℕ) :
    IsBlockEncoding 1 n 1 (rightShiftMatC n)
      (qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (rightShiftMatC n)) := by
  rw [isBlockEncoding_iff]
  refine ⟨zero_lt_one, qubitKron_mem_unitaryGroup (Submonoid.one_mem _)
    (rightShiftMatC_mem_unitaryGroup' n), ?_⟩
  ext i j
  simp only [topLeftBlock_apply]
  rw [qubitKron_apply_symm]
  simp

private theorem sum_fin_two_pow_two {M : Type*} [AddCommMonoid M] (f : Fin (2 ^ 2) → M) :
    (∑ k : Fin (2 ^ 2), f k) =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  let e4 : Fin 4 ≃ Fin (2 ^ 2) := finCongr (by decide)
  rw [← Fintype.sum_equiv e4 (fun i ↦ f (e4 i)) f (fun _ ↦ rfl), Fin.sum_univ_four]
  rfl

/-- Two-frequency banded periodic matrix (`eq:383`):
$M = \alpha_0 C(\omega_1) + \alpha_1 L + \alpha_2 R + \alpha_3 C(\omega_2)$. -/
noncomputable def twoFreqBandedMat (n : ℕ) (ω₁ ω₂ α₀ α₁ α₂ α₃ : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  α₀ • cosDiagMat n ω₁ 0 + α₁ • leftShiftMat n + α₂ • rightShiftMat n + α₃ • cosDiagMat n ω₂ 0

/-- Diagonal entries of `twoFreqBandedMat` (`eq:387`):
$m_{ii} = \alpha_0 \cos(i\omega_1) + \alpha_3 \cos(i\omega_2)$ for $n \ge 1$. -/
theorem twoFreqBandedMat_diag_apply (n : ℕ) (ω₁ ω₂ α₀ α₁ α₂ α₃ : ℝ) (hn : 1 ≤ n)
    (i : Fin (2 ^ n)) :
    twoFreqBandedMat n ω₁ ω₂ α₀ α₁ α₂ α₃ i i =
      α₀ * Real.cos ((i.val : ℝ) * ω₁) + α₃ * Real.cos ((i.val : ℝ) * ω₂) := by
  have h2 : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hne : i ≠ i + 1 := by
    intro h
    have hv := congr_arg Fin.val h
    simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 ^ n by omega)] at hv
    have hi := i.isLt
    by_cases hwrap : i.val + 1 = 2 ^ n
    · rw [hwrap, Nat.mod_self] at hv
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega
  simp only [twoFreqBandedMat, Matrix.add_apply, Matrix.smul_apply, cosDiagMat_apply,
    leftShiftMat_apply, rightShiftMat_apply, smul_eq_mul, add_zero, hne, ↓reduceIte, mul_zero]

/-- Off-diagonal and zero-sparsity entries of `twoFreqBandedMat` (`eq:383`) for $n \ge 2$
($N = 2^n \ge 4$). -/
theorem twoFreqBandedMat_offDiag_apply (n : ℕ) (ω₁ ω₂ α₀ α₁ α₂ α₃ : ℝ) (hn : 2 ≤ n)
    {i j : Fin (2 ^ n)} (hij : i ≠ j) :
    twoFreqBandedMat n ω₁ ω₂ α₀ α₁ α₂ α₃ i j =
      if i = j + 1 then α₁ else if j = i + 1 then α₂ else 0 := by
  have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have h1lt : 1 < 2 ^ n := by omega
  have hdisj : ¬(i = j + 1 ∧ j = i + 1) := by
    rintro ⟨h1, h2⟩
    have hv1 := congr_arg Fin.val h1
    have hv2 := congr_arg Fin.val h2
    simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt] at hv1 hv2
    have hi := i.isLt
    have hj := j.isLt
    by_cases hw1 : j.val + 1 = 2 ^ n <;> by_cases hw2 : i.val + 1 = 2 ^ n
    · rw [hw1, Nat.mod_self] at hv1; rw [hw2, Nat.mod_self] at hv2; omega
    · rw [hw1, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv1; rw [hw2, Nat.mod_self] at hv2; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv1; rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
  simp only [twoFreqBandedMat, Matrix.add_apply, Matrix.smul_apply, cosDiagMat_apply,
    leftShiftMat_apply, rightShiftMat_apply, hij, ↓reduceIte, smul_eq_mul, mul_zero, zero_add,
    add_zero]
  by_cases h1 : i = j + 1
  · have h2 : j ≠ j + 1 + 1 := by
      have : j ≠ i + 1 := fun h ↦ hdisj ⟨h1, h⟩
      rwa [h1] at this
    simp [h1, h2]
  · simp [h1]

/-- The four LCU unitaries for `twoFreqBandedMat` (`fig:lc_additional`). -/
noncomputable def twoFreqBandedBranches (n : ℕ) (ω₁ ω₂ : ℝ) :
    Fin (2 ^ 2) → Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ
  | ⟨0, _⟩ => cosBlockEncodingCircuit n ω₁ 0
  | ⟨1, _⟩ => qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (leftShiftMatC n)
  | ⟨2, _⟩ => qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (rightShiftMatC n)
  | ⟨3, _⟩ => cosBlockEncodingCircuit n ω₂ 0

/-- 3-ancilla LCU circuit for `twoFreqBandedMat` (`eq:383`, `fig:lc_additional`). -/
noncomputable def twoFreqBandedCircuit (n : ℕ) (ω₁ ω₂ : ℝ)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    Matrix (Fin (2 ^ ((2 + 1) + n))) (Fin (2 ^ ((2 + 1) + n))) ℂ :=
  Matrix.reindex (finCongr (by rw [add_assoc])).symm (finCongr (by rw [add_assoc])).symm
    (lcuOperator 2 (1 + n) PREP (twoFreqBandedBranches n ω₁ ω₂))

/-- Exact $(\alpha, 3)$-block encoding of $M = \alpha_0 C(\omega_1) + \alpha_1 L + \alpha_2 R +
\alpha_3 C(\omega_2)$ (`eq:383`, `fig:lc_additional`). -/
theorem twoFreqBandedCircuit_isBlockEncoding (n : ℕ) (ω₁ ω₂ α₀ α₁ α₂ α₃ : ℝ)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (hPREP : IsLcuPrep 2 ![α₀, α₁, α₂, α₃] (α₀ + α₁ + α₂ + α₃) PREP) :
    IsBlockEncoding (2 + 1) n (α₀ + α₁ + α₂ + α₃)
      ((twoFreqBandedMat n ω₁ ω₂ α₀ α₁ α₂ α₃).map Complex.ofReal)
      (twoFreqBandedCircuit n ω₁ ω₂ PREP) := by
  let A : Fin (2 ^ 2) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
    | ⟨0, _⟩ => cosDiagMatC n ω₁ 0
    | ⟨1, _⟩ => leftShiftMatC n
    | ⟨2, _⟩ => rightShiftMatC n
    | ⟨3, _⟩ => cosDiagMatC n ω₂ 0
  have hW : ∀ k : Fin (2 ^ 2), IsBlockEncoding 1 n 1 (A k) (twoFreqBandedBranches n ω₁ ω₂ k) := by
    intro k
    rcases k with ⟨_ | _ | _ | _ | k, hk⟩
    · exact cosBlockEncodingCircuit_isBlockEncoding n ω₁
    · exact leftShiftMatC_isBlockEncoding n
    · exact rightShiftMatC_isBlockEncoding n
    · exact cosBlockEncodingCircuit_isBlockEncoding n ω₂
    · omega
  have hlcu := isBlockEncoding_lcuBlockEncodings 2 1 n hPREP hW
  have hsum :
      (∑ k : Fin (2 ^ 2), ((![α₀, α₁, α₂, α₃] k : ℝ) : ℂ) • A k) =
        (twoFreqBandedMat n ω₁ ω₂ α₀ α₁ α₂ α₃).map Complex.ofReal := by
    rw [sum_fin_two_pow_two]
    ext i j
    simp only [A, twoFreqBandedMat, cosDiagMatC_def,
      Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, cosDiagMat_apply, leftShiftMat_apply,
      rightShiftMat_apply, leftShiftMatC_apply, rightShiftMatC_apply, smul_eq_mul, add_zero]
    split_ifs <;> simp
  rwa [hsum] at hlcu

/-- Existence of `PREP` for `twoFreqBandedCircuit` when
$\alpha_0, \alpha_1, \alpha_2, \alpha_3 \ge 0$ and $\alpha_0 + \alpha_1 + \alpha_2 +
  \alpha_3 > 0$. -/
theorem exists_twoFreqBandedCircuit_isBlockEncoding (n : ℕ) (ω₁ ω₂ α₀ α₁ α₂ α₃ : ℝ)
    (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (h₃ : 0 ≤ α₃)
    (hα : 0 < α₀ + α₁ + α₂ + α₃) :
    ∃ PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ,
      IsBlockEncoding (2 + 1) n (α₀ + α₁ + α₂ + α₃)
        ((twoFreqBandedMat n ω₁ ω₂ α₀ α₁ α₂ α₃).map Complex.ofReal)
        (twoFreqBandedCircuit n ω₁ ω₂ PREP) := by
  have hw : ∀ j : Fin (2 ^ 2), 0 ≤ (![α₀, α₁, α₂, α₃] : Fin (2 ^ 2) → ℝ) j := by
    intro j
    rcases j with ⟨_ | _ | _ | _ | j, hj⟩
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · omega
  have hsum : (∑ j : Fin (2 ^ 2), (![α₀, α₁, α₂, α₃] : Fin (2 ^ 2) → ℝ) j) =
      α₀ + α₁ + α₂ + α₃ := by
    rw [sum_fin_two_pow_two]
    rfl
  obtain ⟨PREP, hPREP⟩ := exists_lcuPrepUnitary 2 hα hw hsum
  exact ⟨PREP, twoFreqBandedCircuit_isBlockEncoding n ω₁ ω₂ α₀ α₁ α₂ α₃ PREP hPREP⟩

/-- Signed LCU branches for `twoFreqBandedMat` supporting arbitrary real coefficients
$\alpha_0, \alpha_1, \alpha_2, \alpha_3 \in \mathbb{R}$. -/
noncomputable def signedTwoFreqBandedBranches (n : ℕ) (ω₁ ω₂ α₀ α₁ α₂ α₃ : ℝ) :
    Fin (2 ^ 2) → Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ
  | ⟨0, _⟩ => if 0 ≤ α₀ then cosBlockEncodingCircuit n ω₁ 0
              else -(cosBlockEncodingCircuit n ω₁ 0)
  | ⟨1, _⟩ => if 0 ≤ α₁ then qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (leftShiftMatC n)
              else -(qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (leftShiftMatC n))
  | ⟨2, _⟩ => if 0 ≤ α₂ then qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (rightShiftMatC n)
              else -(qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (rightShiftMatC n))
  | ⟨3, _⟩ => if 0 ≤ α₃ then cosBlockEncodingCircuit n ω₂ 0
              else -(cosBlockEncodingCircuit n ω₂ 0)

/-- Signed 3-ancilla LCU circuit for `twoFreqBandedMat` with arbitrary real coefficients
$\alpha_0, \alpha_1, \alpha_2, \alpha_3 \in \mathbb{R}$. -/
noncomputable def signedTwoFreqBandedCircuit (n : ℕ) (ω₁ ω₂ α₀ α₁ α₂ α₃ : ℝ)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    Matrix (Fin (2 ^ ((2 + 1) + n))) (Fin (2 ^ ((2 + 1) + n))) ℂ :=
  Matrix.reindex (finCongr (by rw [add_assoc])).symm (finCongr (by rw [add_assoc])).symm
    (lcuOperator 2 (1 + n) PREP (signedTwoFreqBandedBranches n ω₁ ω₂ α₀ α₁ α₂ α₃))

/-- Exact $(|\alpha_0| + |\alpha_1| + |\alpha_2| + |\alpha_3|, 3)$-block encoding of
`twoFreqBandedMat` for arbitrary real coefficients $\alpha_0, \alpha_1, \alpha_2, \alpha_3$. -/
theorem signedTwoFreqBandedCircuit_isBlockEncoding (n : ℕ) (ω₁ ω₂ α₀ α₁ α₂ α₃ : ℝ)
    (PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (hPREP : IsLcuPrep 2 ![|α₀|, |α₁|, |α₂|, |α₃|] (|α₀| + |α₁| + |α₂| + |α₃|) PREP) :
    IsBlockEncoding (2 + 1) n (|α₀| + |α₁| + |α₂| + |α₃|)
      ((twoFreqBandedMat n ω₁ ω₂ α₀ α₁ α₂ α₃).map Complex.ofReal)
      (signedTwoFreqBandedCircuit n ω₁ ω₂ α₀ α₁ α₂ α₃ PREP) := by
  let A : Fin (2 ^ 2) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
    | ⟨0, _⟩ => if 0 ≤ α₀ then cosDiagMatC n ω₁ 0 else -(cosDiagMatC n ω₁ 0)
    | ⟨1, _⟩ => if 0 ≤ α₁ then leftShiftMatC n else -(leftShiftMatC n)
    | ⟨2, _⟩ => if 0 ≤ α₂ then rightShiftMatC n else -(rightShiftMatC n)
    | ⟨3, _⟩ => if 0 ≤ α₃ then cosDiagMatC n ω₂ 0 else -(cosDiagMatC n ω₂ 0)
  have hW : ∀ k : Fin (2 ^ 2),
      IsBlockEncoding 1 n 1 (A k) (signedTwoFreqBandedBranches n ω₁ ω₂ α₀ α₁ α₂ α₃ k) := by
    intro k
    rcases k with ⟨_ | _ | _ | _ | k, hk⟩
    · dsimp only [A, signedTwoFreqBandedBranches]
      split_ifs
      · exact cosBlockEncodingCircuit_isBlockEncoding n ω₁
      · exact isBlockEncoding_neg (cosBlockEncodingCircuit_isBlockEncoding n ω₁)
    · dsimp only [A, signedTwoFreqBandedBranches]
      split_ifs
      · exact leftShiftMatC_isBlockEncoding n
      · exact isBlockEncoding_neg (leftShiftMatC_isBlockEncoding n)
    · dsimp only [A, signedTwoFreqBandedBranches]
      split_ifs
      · exact rightShiftMatC_isBlockEncoding n
      · exact isBlockEncoding_neg (rightShiftMatC_isBlockEncoding n)
    · dsimp only [A, signedTwoFreqBandedBranches]
      split_ifs
      · exact cosBlockEncodingCircuit_isBlockEncoding n ω₂
      · exact isBlockEncoding_neg (cosBlockEncodingCircuit_isBlockEncoding n ω₂)
    · omega
  have hlcu := isBlockEncoding_lcuBlockEncodings 2 1 n hPREP hW
  have hsum :
      (∑ k : Fin (2 ^ 2), ((![|α₀|, |α₁|, |α₂|, |α₃|] k : ℝ) : ℂ) • A k) =
        (twoFreqBandedMat n ω₁ ω₂ α₀ α₁ α₂ α₃).map Complex.ofReal := by
    rw [sum_fin_two_pow_two]
    have h0 : ((|α₀| : ℝ) : ℂ) • A ⟨0, by decide⟩ = (α₀ : ℂ) • cosDiagMatC n ω₁ 0 :=
      abs_smul_sign_ite α₀ _
    have h1 : ((|α₁| : ℝ) : ℂ) • A ⟨1, by decide⟩ = (α₁ : ℂ) • leftShiftMatC n :=
      abs_smul_sign_ite α₁ _
    have h2 : ((|α₂| : ℝ) : ℂ) • A ⟨2, by decide⟩ = (α₂ : ℂ) • rightShiftMatC n :=
      abs_smul_sign_ite α₂ _
    have h3 : ((|α₃| : ℝ) : ℂ) • A ⟨3, by decide⟩ = (α₃ : ℂ) • cosDiagMatC n ω₂ 0 :=
      abs_smul_sign_ite α₃ _
    change ((|α₀| : ℝ) : ℂ) • A ⟨0, by decide⟩ + ((|α₁| : ℝ) : ℂ) • A ⟨1, by decide⟩ +
        ((|α₂| : ℝ) : ℂ) • A ⟨2, by decide⟩ + ((|α₃| : ℝ) : ℂ) • A ⟨3, by decide⟩ =
      (twoFreqBandedMat n ω₁ ω₂ α₀ α₁ α₂ α₃).map Complex.ofReal
    rw [h0, h1, h2, h3]
    ext i j
    simp only [twoFreqBandedMat, cosDiagMatC_def,
      Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, cosDiagMat_apply, leftShiftMat_apply,
      rightShiftMat_apply, leftShiftMatC_apply, rightShiftMatC_apply, smul_eq_mul, add_zero]
    split_ifs <;> simp
  rwa [hsum] at hlcu

/-- Constructive existence of `PREP` for `signedTwoFreqBandedCircuit` for any real coefficients
$\alpha_0, \alpha_1, \alpha_2, \alpha_3 \in \mathbb{R}$ not all zero. -/
theorem exists_signedTwoFreqBandedCircuit_isBlockEncoding (n : ℕ) (ω₁ ω₂ α₀ α₁ α₂ α₃ : ℝ)
    (hα : 0 < |α₀| + |α₁| + |α₂| + |α₃|) :
    ∃ PREP : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ,
      IsBlockEncoding (2 + 1) n (|α₀| + |α₁| + |α₂| + |α₃|)
        ((twoFreqBandedMat n ω₁ ω₂ α₀ α₁ α₂ α₃).map Complex.ofReal)
        (signedTwoFreqBandedCircuit n ω₁ ω₂ α₀ α₁ α₂ α₃ PREP) := by
  have hw : ∀ j : Fin (2 ^ 2), 0 ≤ (![|α₀|, |α₁|, |α₂|, |α₃|] : Fin (2 ^ 2) → ℝ) j := by
    intro j
    rcases j with ⟨_ | _ | _ | _ | j, hj⟩
    · exact abs_nonneg α₀
    · exact abs_nonneg α₁
    · exact abs_nonneg α₂
    · exact abs_nonneg α₃
    · omega
  have hsum : (∑ j : Fin (2 ^ 2), (![|α₀|, |α₁|, |α₂|, |α₃|] : Fin (2 ^ 2) → ℝ) j) =
      |α₀| + |α₁| + |α₂| + |α₃| := by
    rw [sum_fin_two_pow_two]
    rfl
  obtain ⟨PREP, hPREP⟩ := exists_lcuPrepUnitary 2 hα hw hsum
  exact ⟨PREP, signedTwoFreqBandedCircuit_isBlockEncoding n ω₁ ω₂ α₀ α₁ α₂ α₃ PREP hPREP⟩

/-! ### 6. Section 5 concrete periodic reaction profiles (`main.tex` line 521) -/

/-- Section 5(a) sinusoidal reaction profile $a(x) = 0.1 + 0.01 \sin(2\pi x / 16)$
(`main.tex` line 521). -/
noncomputable def reactionSineProfile (x : ℝ) : ℝ :=
  0.1 + 0.01 * Real.sin (2 * Real.pi / 16 * x)

/-- Section 5(b) cosine reaction profile $a(x) = 0.1 + 0.01 \cos(2\pi x / 16)$
(`main.tex` line 521). -/
noncomputable def reactionCosineProfile (x : ℝ) : ℝ :=
  0.1 + 0.01 * Real.cos (2 * Real.pi / 16 * x)

/-- Section 5(c) two-harmonic square-wave reaction profile
$a(x) = 0.1 + 0.01 \sin(2\pi x / 16) + \frac{0.01}{3} \sin(6\pi x / 16)$ (`main.tex` line 521). -/
noncomputable def reactionSquareWaveProfile (x : ℝ) : ℝ :=
  0.1 + 0.01 * Real.sin (2 * Real.pi / 16 * x) + (0.01 / 3) * Real.sin (6 * Real.pi / 16 * x)

/-- Section 5(d) two-harmonic triangular-wave reaction profile
$a(x) = 0.1 - 0.01 \sin(2\pi x / 16) + \frac{0.01}{9} \sin(6\pi x / 16)$ (`main.tex` line 521). -/
noncomputable def reactionTriangleWaveProfile (x : ℝ) : ℝ :=
  0.1 - 0.01 * Real.sin (2 * Real.pi / 16 * x) + (0.01 / 9) * Real.sin (6 * Real.pi / 16 * x)

theorem reactionSineProfile_eq_fourierTruncSum (x : ℝ) :
    reactionSineProfile x =
      fourierTruncSum 16 0.2 (fun _ ↦ 0) (fun m ↦ if m = 1 then 0.01 else 0) 1 x := by
  simp only [reactionSineProfile, fourierTruncSum, Finset.sum_range_one]
  norm_num

theorem reactionCosineProfile_eq_fourierTruncSum (x : ℝ) :
    reactionCosineProfile x =
      fourierTruncSum 16 0.2 (fun m ↦ if m = 1 then 0.01 else 0) (fun _ ↦ 0) 1 x := by
  simp only [reactionCosineProfile, fourierTruncSum, Finset.sum_range_one]
  norm_num

theorem reactionSquareWaveProfile_eq_fourierTruncSum (x : ℝ) :
    reactionSquareWaveProfile x =
      fourierTruncSum 16 0.2 (fun _ ↦ 0)
        (fun m ↦ if m = 1 then 0.01 else if m = 3 then 0.01 / 3 else 0) 3 x := by
  simp only [reactionSquareWaveProfile, fourierTruncSum, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  have harg : 2 * Real.pi / 16 * ((2 + 1 : ℕ) : ℝ) * x = 6 * Real.pi / 16 * x := by ring
  rw [harg]
  norm_num
  ring

theorem reactionTriangleWaveProfile_eq_fourierTruncSum (x : ℝ) :
    reactionTriangleWaveProfile x =
      fourierTruncSum 16 0.2 (fun _ ↦ 0)
        (fun m ↦ if m = 1 then -0.01 else if m = 3 then 0.01 / 9 else 0) 3 x := by
  simp only [reactionTriangleWaveProfile, fourierTruncSum, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  have harg : 2 * Real.pi / 16 * ((2 + 1 : ℕ) : ℝ) * x = 6 * Real.pi / 16 * x := by ring
  rw [harg]
  norm_num
  ring

private theorem exists_profile_diag_isBlockEncoding (n : ℕ) (T Δx a₀ α : ℝ)
    (a b : ℕ → ℝ) (K : ℕ) (prof : ℝ → ℝ)
    (hprof : ∀ x, prof x = fourierTruncSum T a₀ a b K x)
    (hsum_val : |a₀ / 2| + ∑ m ∈ Finset.range K, (|a (m + 1)| + |b (m + 1)|) = α)
    (hα : 0 < α) :
    ∃ PREP,
      IsBlockEncoding (Nat.clog 2 (2 * K + 1) + 1) n α
        (Matrix.diagonal fun k : Fin (2 ^ n) ↦ (prof ((k.val : ℝ) * Δx) : ℂ))
        (fourierTruncCircuit n T Δx a₀ a b K PREP) := by
  obtain ⟨PREP, hbe⟩ := exists_fourierTruncCircuit_isBlockEncoding n T Δx a₀ a b K
    (hsum_val ▸ hα)
  have hdiag :
      fourierTruncDiag n T Δx a₀ a b K =
        Matrix.diagonal fun k : Fin (2 ^ n) ↦ (prof ((k.val : ℝ) * Δx) : ℂ) := by
    ext i j
    simp only [fourierTruncDiag_apply, Matrix.diagonal_apply, hprof]
  rw [hsum_val, hdiag] at hbe
  exact ⟨PREP, hbe⟩

/-- Block-encoding existence for the Section 5(a) sinusoidal reaction profile. -/
theorem exists_reactionSineProfile_isBlockEncoding (n : ℕ) (Δx : ℝ) :
    let b : ℕ → ℝ := fun m ↦ if m = 1 then 0.01 else 0
    ∃ PREP,
      IsBlockEncoding (Nat.clog 2 3 + 1) n 0.11
        (Matrix.diagonal fun k : Fin (2 ^ n) ↦
          (reactionSineProfile ((k.val : ℝ) * Δx) : ℂ))
        (fourierTruncCircuit n 16 Δx 0.2 (fun _ ↦ 0) b 1 PREP) := by
  intro b
  refine exists_profile_diag_isBlockEncoding n 16 Δx 0.2 0.11 (fun _ ↦ 0) b 1
    reactionSineProfile reactionSineProfile_eq_fourierTruncSum ?_ (by norm_num)
  simp only [b, Finset.sum_range_one]
  norm_num

/-- Block-encoding existence for the Section 5(b) cosine reaction profile. -/
theorem exists_reactionCosineProfile_isBlockEncoding (n : ℕ) (Δx : ℝ) :
    let a : ℕ → ℝ := fun m ↦ if m = 1 then 0.01 else 0
    ∃ PREP,
      IsBlockEncoding (Nat.clog 2 3 + 1) n 0.11
        (Matrix.diagonal fun k : Fin (2 ^ n) ↦
          (reactionCosineProfile ((k.val : ℝ) * Δx) : ℂ))
        (fourierTruncCircuit n 16 Δx 0.2 a (fun _ ↦ 0) 1 PREP) := by
  intro a
  refine exists_profile_diag_isBlockEncoding n 16 Δx 0.2 0.11 a (fun _ ↦ 0) 1
    reactionCosineProfile reactionCosineProfile_eq_fourierTruncSum ?_ (by norm_num)
  simp only [a, Finset.sum_range_one]
  norm_num

/-- Block-encoding existence for the Section 5(c) square-wave reaction profile. -/
theorem exists_reactionSquareWaveProfile_isBlockEncoding (n : ℕ) (Δx : ℝ) :
    let b : ℕ → ℝ := fun m ↦ if m = 1 then 0.01 else if m = 3 then 0.01 / 3 else 0
    ∃ PREP,
      IsBlockEncoding (Nat.clog 2 7 + 1) n (0.1 + 0.01 + 0.01 / 3)
        (Matrix.diagonal fun k : Fin (2 ^ n) ↦
          (reactionSquareWaveProfile ((k.val : ℝ) * Δx) : ℂ))
        (fourierTruncCircuit n 16 Δx 0.2 (fun _ ↦ 0) b 3 PREP) := by
  intro b
  refine exists_profile_diag_isBlockEncoding n 16 Δx 0.2 (0.1 + 0.01 + 0.01 / 3) (fun _ ↦ 0) b 3
    reactionSquareWaveProfile reactionSquareWaveProfile_eq_fourierTruncSum ?_ (by norm_num)
  simp only [b, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num

/-- Block-encoding existence for the Section 5(d) triangular-wave reaction profile. -/
theorem exists_reactionTriangleWaveProfile_isBlockEncoding (n : ℕ) (Δx : ℝ) :
    let b : ℕ → ℝ := fun m ↦ if m = 1 then -0.01 else if m = 3 then 0.01 / 9 else 0
    ∃ PREP,
      IsBlockEncoding (Nat.clog 2 7 + 1) n (0.1 + 0.01 + 0.01 / 9)
        (Matrix.diagonal fun k : Fin (2 ^ n) ↦
          (reactionTriangleWaveProfile ((k.val : ℝ) * Δx) : ℂ))
        (fourierTruncCircuit n 16 Δx 0.2 (fun _ ↦ 0) b 3 PREP) := by
  intro b
  refine exists_profile_diag_isBlockEncoding n 16 Δx 0.2 (0.1 + 0.01 + 0.01 / 9) (fun _ ↦ 0) b 3
    reactionTriangleWaveProfile reactionTriangleWaveProfile_eq_fourierTruncSum ?_ (by norm_num)
  simp only [b, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num

end Papers.arxiv_2602_10589
