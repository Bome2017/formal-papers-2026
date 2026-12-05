module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Bingli Jiao, Rui
   Zhang, "Two-Timescale Antenna Positioning for Pinching-Antenna System Based on Statistical
   Channel Information", arXiv:2610.30670 (v1), https://arxiv.org/abs/2610.30670, DOI:
   https://doi.org/10.1109/TCOMM.2026.3745140. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30670.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-User Max-Min Rate Upper Bound and Single-Path Orthogonality Analysis

Formalizes the multi-user performance upper bound and single-path channel orthogonality
characterization for two-timescale pinching-antenna systems (PASS) under standard Lean axioms.

## Main declarations

- `allocatedPower`, `sum_allocatedPower_eq_frobeniusNormSq`: per-user transmit power and total
  Frobenius power decomposition.
- `sinr_le_no_interference`, `sinr_eq_no_interference_iff`, `sinr_le_mrt_bound`,
  `sinr_eq_mrt_bound_iff`, `sinr_eq_mrt_bound_of_orthogonal_mrt`: per-user SINR upper bound and
  its equality conditions (interference nulling and maximum ratio transmission).
- `l1PathBound`, `userChannel_normSq_le`, `userChannel_normSq_eq_l1PathBound_of_phaseAligned`,
  `sinr_le_ideal_ub`: multi-path `L^1` channel gain bound and ideal SINR bound.
- `rateUpperBound`, `sinr_min_le_of_power_budget`, `minAchievableRate_le_rateUpperBound`,
  `rateUpperBound_attained_by_equalizing_power`: max-min achievable rate upper bound `R_ub` and
  power-equalizing attainment.
- `singlePathExactChannel`, `singlePathExactChannel_normSq`, `singlePathExactChannel_inner`,
  `singlePath_orthogonal_iff`, `singlePath_eq41_unsat_of_one_pa`, `sampleSinglePath_eq41_empty`:
  single-path channel inner product, fractional-wavelength orthogonality characterization, and a
  non-degenerate `N = 1, K = 2` witness demonstrating emptiness of the orthogonality locus.
- `sampleUpperBoundGeom`, `sampleUpperBoundParams`, `sampleUpperBoundX0`, `sampleUpperBoundX`,
  `sampleUpperBoundRealization`, `sampleUpperBoundP`, `sampleUpperBoundSigmaSq`,
  `sampleUpperBoundW`, `sampleUpperBound_joint_witness`: non-degenerate `N = 2, K = 2`
  intended-domain joint witness verifying all hypotheses of `minAchievableRate_le_rateUpperBound`
  and `rateUpperBound_attained_by_equalizing_power` together with strict rate-bound separation.

## Source correspondence

Corresponds to `PASS_two_timescale.tex` (`arXiv:2610.30670v1`),
Section IV-A, Eqs. (35)--(41), and Appendix A (`\label{appendixA}`), Eqs. (55)--(56).

## Formalization notes

None for the upper-bound derivation; note that in Eq. (41) the text writes
`\forall z_{k,k',n} \in \mathbb{Z}, \forall 0 \le \phi_{k,k',n} < 1` as shorthand for existential
decomposition of the normalized path-difference into integer and fractional parts, as used in
Appendix A.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_30670

open Real Complex Matrix

/-! ### 1. Per-User SINR Upper Bound and Equality Conditions (Eqs. 35--36) -/

/-- Transmit power `p_k = ‖w_k‖₂² = ∑_n |W_{n,k}|²` allocated to user `k`. -/
def allocatedPower {N K : ℕ} (W : Matrix (Fin N) (Fin K) ℂ) (k : Fin K) : ℝ :=
  ∑ n : Fin N, ‖W n k‖ ^ 2

theorem allocatedPower_def {N K : ℕ} (W : Matrix (Fin N) (Fin K) ℂ) (k : Fin K) :
    allocatedPower W k = ∑ n : Fin N, ‖W n k‖ ^ 2 := by
  rw [allocatedPower]

theorem allocatedPower_nonneg {N K : ℕ} (W : Matrix (Fin N) (Fin K) ℂ) (k : Fin K) :
    0 ≤ allocatedPower W k := by
  rw [allocatedPower_def]
  positivity

/-- The sum of per-user allocated powers equals `‖W‖_F²`. -/
theorem sum_allocatedPower_eq_frobeniusNormSq {N K : ℕ} (W : Matrix (Fin N) (Fin K) ℂ) :
    ∑ k : Fin K, allocatedPower W k = frobeniusNormSq W := by
  rw [frobeniusNormSq_eq_sum_col]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [allocatedPower_def]

private theorem complex_inner_gram_entry {N K : ℕ} (H W : Matrix (Fin N) (Fin K) ℂ)
    (k k' : Fin K) :
    (Hᴴ * W) k k' = ∑ n : Fin N, star (H n k) * W n k' := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]

private theorem sum_normSq_sub_proj {N : ℕ} (u v : Fin N → ℂ)
    (hU0 : (∑ n : Fin N, ‖u n‖ ^ 2) ≠ 0) :
    ∑ n : Fin N, ‖v n - ((∑ m : Fin N, star (u m) * v m) /
        ((∑ m : Fin N, ‖u m‖ ^ 2 : ℝ) : ℂ)) * u n‖ ^ 2 =
      (∑ n : Fin N, ‖v n‖ ^ 2) -
        ‖∑ n : Fin N, star (u n) * v n‖ ^ 2 / ∑ n : Fin N, ‖u n‖ ^ 2 := by
  set U : ℝ := ∑ n : Fin N, ‖u n‖ ^ 2
  set V : ℝ := ∑ n : Fin N, ‖v n‖ ^ 2
  set S : ℂ := ∑ n : Fin N, star (u n) * v n
  set c : ℂ := S / (U : ℂ)
  have hterm (n : Fin N) :
      ((‖v n - c * u n‖ ^ 2 : ℝ) : ℂ) =
        ((‖v n‖ ^ 2 : ℝ) : ℂ) - c * star (star (u n) * v n) -
          star c * (star (u n) * v n) + c * star c * ((‖u n‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm (v n - c * u n), hnorm (v n), hnorm (u n)]
    simp only [star_sub, star_mul, star_star]
    ring
  have hsum :
      ((∑ n : Fin N, ‖v n - c * u n‖ ^ 2 : ℝ) : ℂ) =
        ((V : ℝ) : ℂ) - c * star S - star c * S + c * star c * ((U : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← star_sum]
    simp only [← Complex.ofReal_sum, U, V, S]
  have hU_ne : (U : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU0
  have hSS : S * star S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconjU : star (U : ℂ) = (U : ℂ) := Complex.conj_ofReal U
  have hsimp :
      ((V : ℝ) : ℂ) - c * star S - star c * S + c * star c * ((U : ℝ) : ℂ) =
        ((V - ‖S‖ ^ 2 / U : ℝ) : ℂ) := by
    simp only [c, star_div₀, hconjU, Complex.ofReal_sub, Complex.ofReal_div]
    field_simp [hU_ne]
    rw [← hSS]
    ring
  rw [hsimp, Complex.ofReal_inj] at hsum
  exact hsum

private theorem complex_cauchy_schwarz_sq {N : ℕ} (u v : Fin N → ℂ) :
    ‖∑ n : Fin N, star (u n) * v n‖ ^ 2 ≤
      (∑ n : Fin N, ‖u n‖ ^ 2) * (∑ n : Fin N, ‖v n‖ ^ 2) := by
  set U : ℝ := ∑ n : Fin N, ‖u n‖ ^ 2
  set V : ℝ := ∑ n : Fin N, ‖v n‖ ^ 2
  set S : ℂ := ∑ n : Fin N, star (u n) * v n
  have hU : 0 ≤ U := by positivity
  rcases hU.eq_or_lt with hU0 | hUpos
  · have hu : ∀ n, u n = 0 := fun n ↦
      norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sq_nonneg _)).mp hU0.symm n
          (Finset.mem_univ n)))
    have hS : S = 0 := by simp [S, hu]
    rw [hS, norm_zero, sq, mul_zero, ← hU0, zero_mul]
  · have hnonneg : 0 ≤ ∑ n : Fin N, ‖v n - (S / (U : ℂ)) * u n‖ ^ 2 := by positivity
    rw [sum_normSq_sub_proj u v hUpos.ne'] at hnonneg
    have hle : ‖S‖ ^ 2 / U ≤ V := sub_nonneg.mp hnonneg
    calc
      ‖S‖ ^ 2 = (‖S‖ ^ 2 / U) * U := by field_simp [hUpos.ne']
      _ ≤ V * U := mul_le_mul_of_nonneg_right hle hU
      _ = U * V := mul_comm V U

private theorem complex_cauchy_schwarz_sq_eq_iff {N : ℕ} (u v : Fin N → ℂ) :
    ‖∑ n : Fin N, star (u n) * v n‖ ^ 2 =
        (∑ n : Fin N, ‖u n‖ ^ 2) * (∑ n : Fin N, ‖v n‖ ^ 2) ↔
      (∀ n : Fin N, u n = 0) ∨ ∃ c : ℂ, ∀ n : Fin N, v n = c * u n := by
  set U : ℝ := ∑ n : Fin N, ‖u n‖ ^ 2
  set V : ℝ := ∑ n : Fin N, ‖v n‖ ^ 2
  set S : ℂ := ∑ n : Fin N, star (u n) * v n
  constructor
  · intro heq
    by_cases hU0 : U = 0
    · exact Or.inl fun n ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sq_nonneg _)).mp hU0 n
          (Finset.mem_univ n)))
    · refine Or.inr ⟨S / (U : ℂ), fun n ↦ ?_⟩
      have hzero : ∑ m : Fin N, ‖v m - (S / (U : ℂ)) * u m‖ ^ 2 = 0 := by
        rw [sum_normSq_sub_proj u v hU0, heq, mul_div_cancel_left₀ _ hU0, sub_self]
      have hterm : ‖v n - (S / (U : ℂ)) * u n‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sq_nonneg _)).mp hzero n (Finset.mem_univ n)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hterm))
  · rintro (hu | ⟨c, hv⟩)
    · have hS : S = 0 := by simp [S, hu]
      have hU : U = 0 := by simp [U, hu]
      rw [hS, hU, norm_zero, sq, mul_zero, zero_mul]
    · have hS : S = c * (U : ℂ) := by
        have hterm (n : Fin N) : star (u n) * v n = c * ((‖u n‖ ^ 2 : ℝ) : ℂ) := by
          rw [hv n, Complex.star_def]
          calc
            starRingEnd ℂ (u n) * (c * u n) = c * (u n * starRingEnd ℂ (u n)) := by ring
            _ = c * ((‖u n‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [S, hterm, ← Finset.mul_sum, Complex.ofReal_sum, U]
      have hV : V = ‖c‖ ^ 2 * U := by
        simp only [V, hv, norm_mul, mul_pow, ← Finset.mul_sum, U]
      rw [hS, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ U),
        mul_pow, hV]
      ring

/-- Step `(b₁)` of Eq. (35): dropping multi-user interference cannot decrease receive SINR. -/
theorem sinr_le_no_interference {N K : ℕ} (H W : Matrix (Fin N) (Fin K) ℂ) {σsq : ℝ}
    (hσ : 0 < σsq) (k : Fin K) :
    sinr H W σsq k ≤ ‖(Hᴴ * W) k k‖ ^ 2 / σsq := by
  rw [sinr_def]
  have hI : 0 ≤ ∑ k' : Fin K with k' ≠ k, ‖(Hᴴ * W) k k'‖ ^ 2 := by positivity
  exact div_le_div_of_nonneg_left (sq_nonneg _) hσ (le_add_of_nonneg_left hI)

/-- Equality condition in `(b₁)` of Eq. (35): either desired signal vanishes or interference is
zero across all other users. -/
theorem sinr_eq_no_interference_iff {N K : ℕ} (H W : Matrix (Fin N) (Fin K) ℂ) {σsq : ℝ}
    (hσ : 0 < σsq) (k : Fin K) :
    sinr H W σsq k = ‖(Hᴴ * W) k k‖ ^ 2 / σsq ↔
      ‖(Hᴴ * W) k k‖ = 0 ∨ ∀ k' : Fin K, k' ≠ k → (Hᴴ * W) k k' = 0 := by
  rw [sinr_def]
  set I : ℝ := ∑ k' : Fin K with k' ≠ k, ‖(Hᴴ * W) k k'‖ ^ 2
  have hI_nonneg : 0 ≤ I := by positivity
  have hden : 0 < I + σsq := by linarith
  have hI_iff : I = 0 ↔ ∀ k' : Fin K, k' ≠ k → (Hᴴ * W) k k' = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    simp [Finset.mem_filter]
  rw [← hI_iff]
  constructor
  · intro heq
    by_cases hs : ‖(Hᴴ * W) k k‖ = 0
    · exact Or.inl hs
    · right
      have hs2 : ‖(Hᴴ * W) k k‖ ^ 2 ≠ 0 := pow_ne_zero 2 hs
      field_simp [hden.ne', hσ.ne', hs2] at heq
      linarith
  · rintro (hs | hI0)
    · simp [hs]
    · rw [hI0, zero_add]

/-- Cauchy-Schwarz numerator bound for step `(b₂)` of Eq. (35). -/
theorem signal_normSq_le {N K : ℕ} (H W : Matrix (Fin N) (Fin K) ℂ) (k : Fin K) :
    ‖(Hᴴ * W) k k‖ ^ 2 ≤ (∑ n : Fin N, ‖H n k‖ ^ 2) * allocatedPower W k := by
  rw [complex_inner_gram_entry, allocatedPower_def]
  exact complex_cauchy_schwarz_sq (fun n ↦ H n k) (fun n ↦ W n k)

/-- Equality characterization in Cauchy-Schwarz (`(b₂)` of Eq. (35)): either `h_k = 0` or `w_k`
is a complex scalar multiple of `h_k` (MRT direction). -/
theorem signal_normSq_eq_iff {N K : ℕ} (H W : Matrix (Fin N) (Fin K) ℂ) (k : Fin K) :
    ‖(Hᴴ * W) k k‖ ^ 2 = (∑ n : Fin N, ‖H n k‖ ^ 2) * allocatedPower W k ↔
      (∀ n : Fin N, H n k = 0) ∨ ∃ c : ℂ, ∀ n : Fin N, W n k = c * H n k := by
  rw [complex_inner_gram_entry, allocatedPower_def]
  exact complex_cauchy_schwarz_sq_eq_iff (fun n ↦ H n k) (fun n ↦ W n k)

/-- Per-user SINR upper bound from Eq. (35):
`Γ_k ≤ (p_k / σ²) ‖h_k‖₂²`, where `p_k = allocatedPower W k`. -/
theorem sinr_le_mrt_bound {N K : ℕ} (H W : Matrix (Fin N) (Fin K) ℂ) {σsq : ℝ}
    (hσ : 0 < σsq) (k : Fin K) :
    sinr H W σsq k ≤ allocatedPower W k / σsq * ∑ n : Fin N, ‖H n k‖ ^ 2 := by
  have hb1 := sinr_le_no_interference H W hσ k
  have hb2 := div_le_div_of_nonneg_right (signal_normSq_le H W k) hσ.le
  calc
    sinr H W σsq k ≤ ‖(Hᴴ * W) k k‖ ^ 2 / σsq := hb1
    _ ≤ ((∑ n : Fin N, ‖H n k‖ ^ 2) * allocatedPower W k) / σsq := hb2
    _ = allocatedPower W k / σsq * ∑ n : Fin N, ‖H n k‖ ^ 2 := by ring

/-- Exact equality characterization for the SINR upper bound (Eq. 35), decomposing into `(b₁)`
(interference nulling when signal is nonzero) and `(b₂)` (MRT alignment). -/
theorem sinr_eq_mrt_bound_iff {N K : ℕ} (H W : Matrix (Fin N) (Fin K) ℂ) {σsq : ℝ}
    (hσ : 0 < σsq) (k : Fin K) :
    sinr H W σsq k = allocatedPower W k / σsq * ∑ n : Fin N, ‖H n k‖ ^ 2 ↔
      (‖(Hᴴ * W) k k‖ = 0 ∨ ∀ k' : Fin K, k' ≠ k → (Hᴴ * W) k k' = 0) ∧
      ‖(Hᴴ * W) k k‖ ^ 2 = (∑ n : Fin N, ‖H n k‖ ^ 2) * allocatedPower W k := by
  have hb1 := sinr_le_no_interference H W hσ k
  have hb2 : ‖(Hᴴ * W) k k‖ ^ 2 / σsq ≤
      allocatedPower W k / σsq * ∑ n : Fin N, ‖H n k‖ ^ 2 := by
    have hmul := div_le_div_of_nonneg_right (signal_normSq_le H W k) hσ.le
    linarith [show ((∑ n : Fin N, ‖H n k‖ ^ 2) * allocatedPower W k) / σsq =
        allocatedPower W k / σsq * ∑ n : Fin N, ‖H n k‖ ^ 2 by ring]
  constructor
  · intro heq
    have hmid1 : sinr H W σsq k = ‖(Hᴴ * W) k k‖ ^ 2 / σsq := by linarith
    have hmid2 : ‖(Hᴴ * W) k k‖ ^ 2 / σsq =
        ((∑ n : Fin N, ‖H n k‖ ^ 2) * allocatedPower W k) / σsq := by
      have hring : allocatedPower W k / σsq * ∑ n : Fin N, ‖H n k‖ ^ 2 =
          ((∑ n : Fin N, ‖H n k‖ ^ 2) * allocatedPower W k) / σsq := by ring
      linarith
    refine ⟨(sinr_eq_no_interference_iff H W hσ k).mp hmid1, ?_⟩
    exact (div_left_inj₀ hσ.ne').mp hmid2
  · rintro ⟨h1, h2⟩
    have hmid1 := (sinr_eq_no_interference_iff H W hσ k).mpr h1
    rw [hmid1, h2]
    ring

/-- Under nonzero channel gain and nonzero allocated power, equality in Eq. (35) holds if and
only if inter-user interference vanishes and `w_k` is proportional to `h_k`. -/
theorem sinr_eq_mrt_bound_iff_of_pos {N K : ℕ} (H W : Matrix (Fin N) (Fin K) ℂ) {σsq : ℝ}
    (hσ : 0 < σsq) (k : Fin K) (hH : 0 < ∑ n : Fin N, ‖H n k‖ ^ 2)
    (hP : 0 < allocatedPower W k) :
    sinr H W σsq k = allocatedPower W k / σsq * ∑ n : Fin N, ‖H n k‖ ^ 2 ↔
      (∀ k' : Fin K, k' ≠ k → (Hᴴ * W) k k' = 0) ∧
      ‖(Hᴴ * W) k k‖ ^ 2 = (∑ n : Fin N, ‖H n k‖ ^ 2) * allocatedPower W k := by
  rw [sinr_eq_mrt_bound_iff H W hσ k]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · have hpos : 0 < ‖(Hᴴ * W) k k‖ ^ 2 := by rw [h2]; exact mul_pos hH hP
      simp [h1] at hpos
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inr h1, h2⟩

/-- Explicit sufficiency of Eq. (36) orthogonality and MRT beamforming for achieving equality in
both `(b₁)` and `(b₂)` of Eq. (35). -/
theorem sinr_eq_mrt_bound_of_orthogonal_mrt {N K : ℕ} (H W : Matrix (Fin N) (Fin K) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) (p : Fin K → ℝ) (k : Fin K) (hp : 0 ≤ p k)
    (hHk : (fun n ↦ H n k) ≠ 0)
    (hOrth : ∀ k' : Fin K, k' ≠ k → dotProduct (star (fun n ↦ H n k)) (fun n ↦ H n k') = 0)
    (hW : ∀ n j, W n j = ((Real.sqrt (p j) : ℝ) : ℂ) *
      (H n j / ((Real.sqrt (∑ m : Fin N, ‖H m j‖ ^ 2) : ℝ) : ℂ))) :
    allocatedPower W k = p k ∧
      (∀ k' : Fin K, k' ≠ k → (Hᴴ * W) k k' = 0) ∧
      ‖(Hᴴ * W) k k‖ ^ 2 = (∑ n : Fin N, ‖H n k‖ ^ 2) * allocatedPower W k ∧
      sinr H W σsq k = allocatedPower W k / σsq * ∑ n : Fin N, ‖H n k‖ ^ 2 := by
  have hG_pos : 0 < ∑ m : Fin N, ‖H m k‖ ^ 2 := by
    have hne : ∑ m : Fin N, ‖H m k‖ ^ 2 ≠ 0 := by
      intro hzero
      apply hHk
      funext n
      have hterm : ‖H n k‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sq_nonneg _)).mp hzero n (Finset.mem_univ n)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm)
    exact lt_of_le_of_ne (by positivity) (Ne.symm hne)
  have hsqrtG_pos : 0 < Real.sqrt (∑ m : Fin N, ‖H m k‖ ^ 2) := Real.sqrt_pos.mpr hG_pos
  have halloc : allocatedPower W k = p k := by
    rw [allocatedPower_def]
    have hterm (n : Fin N) :
        ‖W n k‖ ^ 2 = p k / (∑ m : Fin N, ‖H m k‖ ^ 2) * ‖H n k‖ ^ 2 := by
      rw [hW n k, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hsqrtG_pos.le,
        mul_pow, div_pow, Real.sq_sqrt hp, Real.sq_sqrt hG_pos.le]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    field_simp [hG_pos.ne']
  have hno_interf : ∀ k' : Fin K, k' ≠ k → (Hᴴ * W) k k' = 0 := by
    intro k' hk'
    rw [complex_inner_gram_entry]
    have hterm (n : Fin N) :
        star (H n k) * W n k' =
          (((Real.sqrt (p k') : ℝ) : ℂ) /
            ((Real.sqrt (∑ m : Fin N, ‖H m k'‖ ^ 2) : ℝ) : ℂ)) * (star (H n k) * H n k') := by
      rw [hW n k']
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hdot := hOrth k' hk'
    simp only [dotProduct, Pi.star_apply] at hdot
    rw [hdot, mul_zero]
  have hb2 : ‖(Hᴴ * W) k k‖ ^ 2 = (∑ n : Fin N, ‖H n k‖ ^ 2) * allocatedPower W k := by
    rw [signal_normSq_eq_iff]
    right
    refine ⟨((Real.sqrt (p k) : ℝ) : ℂ) /
      ((Real.sqrt (∑ m : Fin N, ‖H m k‖ ^ 2) : ℝ) : ℂ), fun n ↦ ?_⟩
    rw [hW n k]
    ring
  have hsinr := (sinr_eq_mrt_bound_iff H W hσ k).mpr ⟨Or.inr hno_interf, hb2⟩
  exact ⟨halloc, hno_interf, hb2, hsinr⟩

/-! ### 2. Multi-Path `L^1` Channel Gain Bound (Eq. 37) -/

/-- Ideal multi-path `L^1` channel gain bound `∑_n ‖ρ_n b_{k,n}‖₁²` for user `k` in Eq. (37). -/
def l1PathBound {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (k : Fin K) : ℝ :=
  ∑ n : Fin N, (∑ l : Fin (p.numPaths k n), |p.powerScale n| * ‖r.pathResp k n l‖) ^ 2

theorem l1PathBound_def {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (k : Fin K) :
    l1PathBound p r k =
      ∑ n : Fin N, (∑ l : Fin (p.numPaths k n), |p.powerScale n| * ‖r.pathResp k n l‖) ^ 2 := by
  rw [l1PathBound]

theorem l1PathBound_nonneg {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (k : Fin K) : 0 ≤ l1PathBound p r k := by
  rw [l1PathBound_def]
  positivity

/-- Triangle inequality bound for channel gain (Eq. 37): `‖h_k(x)‖₂² ≤ l1PathBound p r k`. -/
theorem userChannel_normSq_le {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (k : Fin K) :
    ∑ n : Fin N, ‖userChannel p r x₀ x k n‖ ^ 2 ≤ l1PathBound p r k := by
  rw [l1PathBound_def]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hnorm :
      ‖userChannel p r x₀ x k n‖ ≤
        ∑ l : Fin (p.numPaths k n), |p.powerScale n| * ‖r.pathResp k n l‖ := by
    rw [userChannel_apply, norm_mul, norm_waveguideResp]
    calc
      |p.powerScale n| * ‖∑ l : Fin (p.numPaths k n),
          star (r.pathResp k n l) * phaseVec p r x₀ k n (x n) l‖
        ≤ |p.powerScale n| * ∑ l : Fin (p.numPaths k n),
            ‖star (r.pathResp k n l) * phaseVec p r x₀ k n (x n) l‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
      _ = ∑ l : Fin (p.numPaths k n), |p.powerScale n| * ‖r.pathResp k n l‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [norm_mul, norm_star, norm_phaseVec_apply, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Equality in Eq. (37) holds whenever every path phase product aligns with
`r.pathResp k n l`. -/
theorem userChannel_normSq_eq_l1PathBound_of_phaseAligned {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (k : Fin K)
    (hAlign : ∀ n : Fin N, ∀ l : Fin (p.numPaths k n),
      r.pathResp k n l = 0 ∨
      waveguideResp p n (x n) * phaseVec p r x₀ k n (x n) l =
        ((|p.powerScale n| : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Complex.arg (r.pathResp k n l) : ℂ))) :
    ∑ n : Fin N, ‖userChannel p r x₀ x k n‖ ^ 2 = l1PathBound p r k := by
  rw [l1PathBound_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [userChannel_apply, Finset.mul_sum]
  have hterm (l : Fin (p.numPaths k n)) :
      waveguideResp p n (x n) * (star (r.pathResp k n l) * phaseVec p r x₀ k n (x n) l) =
        ((|p.powerScale n| * ‖r.pathResp k n l‖ : ℝ) : ℂ) := by
    rcases hAlign n l with h0 | hal
    · simp [h0]
    · have hprod :
          waveguideResp p n (x n) * (star (r.pathResp k n l) * phaseVec p r x₀ k n (x n) l) =
            star (r.pathResp k n l) *
              (waveguideResp p n (x n) * phaseVec p r x₀ k n (x n) l) := by
        ring
      rw [hprod, hal]
      set b : ℂ := r.pathResp k n l
      have hpolar : b = (‖b‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg b : ℂ)) := by
        simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I b).symm
      have hstar : star b =
          (‖b‖ : ℂ) * Complex.exp (-(Complex.I * (Complex.arg b : ℂ))) := by
        conv_lhs => rw [hpolar]
        rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
          Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          neg_mul]
      rw [hstar]
      calc
        (‖b‖ : ℂ) * Complex.exp (-(Complex.I * (Complex.arg b : ℂ))) *
            (((|p.powerScale n| : ℝ) : ℂ) * Complex.exp (Complex.I * (Complex.arg b : ℂ)))
          = ((|p.powerScale n| * ‖b‖ : ℝ) : ℂ) *
              (Complex.exp (-(Complex.I * (Complex.arg b : ℂ))) *
                Complex.exp (Complex.I * (Complex.arg b : ℂ))) := by
            push_cast; ring
        _ = ((|p.powerScale n| * ‖b‖ : ℝ) : ℂ) := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  simp_rw [hterm, ← Complex.ofReal_sum]
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Nonnegative-`powerScale` variant of `userChannel_normSq_eq_l1PathBound_of_phaseAligned`
matching `ρ_n e^{j ∠ b_{k,n}}` in Eq. (37). -/
theorem userChannel_normSq_eq_l1PathBound_of_phaseAligned_nonneg {N K : ℕ}
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ)
    (k : Fin K) (hρ : ∀ n : Fin N, 0 ≤ p.powerScale n)
    (hAlign : ∀ n : Fin N, ∀ l : Fin (p.numPaths k n),
      r.pathResp k n l = 0 ∨
      waveguideResp p n (x n) * phaseVec p r x₀ k n (x n) l =
        (p.powerScale n : ℂ) * Complex.exp (Complex.I * (Complex.arg (r.pathResp k n l) : ℂ))) :
    ∑ n : Fin N, ‖userChannel p r x₀ x k n‖ ^ 2 = l1PathBound p r k := by
  refine userChannel_normSq_eq_l1PathBound_of_phaseAligned p r x₀ x k fun n l ↦ ?_
  simpa [abs_of_nonneg (hρ n)] using hAlign n l

/-- Combined SINR upper bound `Γ_k ≤ (p_k / σ²) ∑_n ‖ρ_n b_{k,n}‖₁²` (Eq. 38). -/
theorem sinr_le_ideal_ub {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x : Fin N → ℝ) (W : Matrix (Fin N) (Fin K) ℂ) {σsq : ℝ} (hσ : 0 < σsq) (k : Fin K) :
    sinr (channelMatrix p r x₀ x) W σsq k ≤ allocatedPower W k / σsq * l1PathBound p r k := by
  have hsinr := sinr_le_mrt_bound (channelMatrix p r x₀ x) W hσ k
  have hgain : ∑ n : Fin N, ‖channelMatrix p r x₀ x n k‖ ^ 2 ≤ l1PathBound p r k := by
    simp_rw [channelMatrix_apply]
    exact userChannel_normSq_le p r x₀ x k
  exact le_trans hsinr (mul_le_mul_of_nonneg_left hgain
    (div_nonneg (allocatedPower_nonneg W k) hσ.le))

/-! ### 3. Max-Min Achievable Rate Upper Bound (Eqs. 39--40) -/

/-- Max-min instantaneous rate upper bound `R_ub = log₂(1 + P / (σ² ∑_k B_k⁻¹))` from Eq. (40). -/
def rateUpperBound {K : ℕ} (P σsq : ℝ) (B : Fin K → ℝ) : ℝ :=
  Real.logb 2 (1 + P / (σsq * ∑ k : Fin K, (B k)⁻¹))

theorem rateUpperBound_def {K : ℕ} (P σsq : ℝ) (B : Fin K → ℝ) :
    rateUpperBound P σsq B = Real.logb 2 (1 + P / (σsq * ∑ k : Fin K, (B k)⁻¹)) := by
  rw [rateUpperBound]

theorem rateUpperBound_nonneg {K : ℕ} {P σsq : ℝ} {B : Fin K → ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σsq)
    (hB : ∀ k, 0 ≤ B k) : 0 ≤ rateUpperBound P σsq B := by
  rw [rateUpperBound_def]
  have hsum : 0 ≤ ∑ k : Fin K, (B k)⁻¹ := Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hB k)
  exact Real.logb_nonneg (by norm_num)
    (le_add_of_nonneg_right (div_nonneg hP (mul_nonneg hσ hsum)))

/-- Water-filling / max-min SINR bound: under total power budget `∑_k p_k ≤ P` and
`Γ_k ≤ (p_k / σ²) B_k`, at least one user satisfies `Γ_k ≤ P / (σ² ∑_j B_j⁻¹)`. -/
theorem sinr_min_le_of_power_budget {K : ℕ} [NeZero K] {P σsq : ℝ} {B pk Γ : Fin K → ℝ}
    (hσ : 0 < σsq) (hB : ∀ k, 0 < B k) (hSum : ∑ k : Fin K, pk k ≤ P)
    (hΓ : ∀ k, Γ k ≤ pk k / σsq * B k) :
    ∃ k : Fin K, Γ k ≤ P / (σsq * ∑ j : Fin K, (B j)⁻¹) := by
  by_contra hcontra
  push Not at hcontra
  set S : ℝ := ∑ j : Fin K, (B j)⁻¹
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hB j)) Finset.univ_nonempty
  have hlt (k : Fin K) : P * (B k)⁻¹ / S < pk k := by
    have hk : P / (σsq * S) < pk k / σsq * B k := lt_of_lt_of_le (hcontra k) (hΓ k)
    have hmul := mul_lt_mul_of_pos_right hk (mul_pos hσ (inv_pos.mpr (hB k)))
    have hL : P / (σsq * S) * (σsq * (B k)⁻¹) = P * (B k)⁻¹ / S := by
      field_simp [hσ.ne', hS_pos.ne', (hB k).ne']
    have hR : pk k / σsq * B k * (σsq * (B k)⁻¹) = pk k := by
      field_simp [hσ.ne', (hB k).ne']
    rwa [hL, hR] at hmul
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hlt k
  have hsum_eq : ∑ k : Fin K, P * (B k)⁻¹ / S = P := by
    simp only [div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [mul_assoc, mul_inv_cancel₀ hS_pos.ne', mul_one]
  rw [hsum_eq] at hsum_lt
  linarith

/-- Upper bound on the minimum instantaneous achievable rate (Eq. 40):
`min_{1 ≤ k ≤ K} R_k ≤ R_ub`. -/
theorem minAchievableRate_le_rateUpperBound {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (W : Matrix (Fin N) (Fin K) ℂ)
    {P σsq : ℝ} (hσ : 0 < σsq) (hW : frobeniusNormSq W ≤ P)
    (hB : ∀ k, 0 < l1PathBound p r k) :
    minAchievableRate (channelMatrix p r x₀ x) W σsq ≤
      rateUpperBound P σsq (l1PathBound p r) := by
  have hPsum : ∑ k : Fin K, allocatedPower W k ≤ P := by
    rwa [sum_allocatedPower_eq_frobeniusNormSq]
  obtain ⟨k, hk⟩ := sinr_min_le_of_power_budget hσ hB hPsum
    (fun k ↦ sinr_le_ideal_ub p r x₀ x W hσ k)
  calc
    minAchievableRate (channelMatrix p r x₀ x) W σsq
      ≤ achievableRate (channelMatrix p r x₀ x) W σsq k :=
        minAchievableRate_le (channelMatrix p r x₀ x) W σsq k
    _ = Real.logb 2 (1 + sinr (channelMatrix p r x₀ x) W σsq k) := achievableRate_def _ _ _ k
    _ ≤ Real.logb 2 (1 + P / (σsq * ∑ j : Fin K, (l1PathBound p r j)⁻¹)) := by
        refine Real.logb_le_logb_of_le (by norm_num) ?_ (by linarith)
        linarith [sinr_nonneg (channelMatrix p r x₀ x) W hσ.le k]
    _ = rateUpperBound P σsq (l1PathBound p r) := (rateUpperBound_def _ _ _).symm

/-- Equalizing power allocation `p_k = P B_k⁻¹ / ∑_j B_j⁻¹` (Eq. 39) meets the total power
budget with equality and makes every user attain `R_ub`. -/
theorem rateUpperBound_attained_by_equalizing_power {K : ℕ} [NeZero K] {P σsq : ℝ}
    {B : Fin K → ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) (hB : ∀ k, 0 < B k) :
    let pk : Fin K → ℝ := fun k ↦ P * (B k)⁻¹ / ∑ j : Fin K, (B j)⁻¹
    (∀ k, 0 ≤ pk k) ∧ ∑ k : Fin K, pk k = P ∧
      ∀ k, Real.logb 2 (1 + pk k / σsq * B k) = rateUpperBound P σsq B := by
  intro pk
  set S : ℝ := ∑ j : Fin K, (B j)⁻¹
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hB j)) Finset.univ_nonempty
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact div_nonneg (mul_nonneg hP (inv_pos.mpr (hB k)).le) hS_pos.le
  · simp only [pk, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
    change P * S * S⁻¹ = P
    rw [mul_assoc, mul_inv_cancel₀ hS_pos.ne', mul_one]
  · intro k
    rw [rateUpperBound_def]
    have hval : pk k / σsq * B k = P / (σsq * S) := by
      change P * (B k)⁻¹ / S / σsq * B k = P / (σsq * S)
      field_simp [hσ.ne', hS_pos.ne', (hB k).ne']
    rw [hval]

/-! ### 4. Single-Path Orthogonality Characterization and Empty Witness (Eq. 41, App. A) -/

/-- Single-path PASS channel vector `h_k(x)` using exact PA-to-user distance `‖p_n - u_k‖₂`
from Eq. (55) in Appendix A. -/
def singlePathExactChannel {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ x : Fin N → ℝ) (k : Fin K) (n : Fin N) : ℂ :=
  ((Real.sqrt (p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp)) *
      p.powerScale n : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength *
      ‖paPos g.yCoord g.height x n - g.userPos k‖ +
      2 * Real.pi / p.waveguideWavelength * x n : ℝ) : ℂ))

theorem singlePathExactChannel_def {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ x : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    singlePathExactChannel g p x₀ x k n =
      ((Real.sqrt (p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp)) *
          p.powerScale n : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength *
          ‖paPos g.yCoord g.height x n - g.userPos k‖ +
          2 * Real.pi / p.waveguideWavelength * x n : ℝ) : ℂ)) := by
  rw [singlePathExactChannel]

/-- Each entry's squared gain `|h_k(x)_n|²` is independent of the small-scale position `x`. -/
theorem singlePathExactChannel_normSq {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ x : Fin N → ℝ) (k : Fin K) (n : Fin N) (hβ : 0 ≤ p.refGain) :
    ‖singlePathExactChannel g p x₀ x k n‖ ^ 2 =
      p.powerScale n ^ 2 * (p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp)) := by
  rw [singlePathExactChannel_def, norm_mul, Complex.norm_real]
  have hexp :
      ‖Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength *
        ‖paPos g.yCoord g.height x n - g.userPos k‖ +
        2 * Real.pi / p.waveguideWavelength * x n : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one, Real.norm_eq_abs, sq_abs, mul_pow]
  have hrad : 0 ≤ p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp) :=
    mul_nonneg hβ (Real.rpow_nonneg (distToUser_nonneg g x₀ k n) _)
  rw [Real.sq_sqrt hrad, mul_comm]

/-- In the pure-LoS single-path regime (`L_{k,n} = 1` with `|b_{k,n}^1| = √(β₀ d_{k,n}^{-α})`),
`∑_n |h_k(x)_n|²` equals the Eq. (37) upper bound `l1PathBound`. -/
theorem sum_singlePathExactChannel_normSq_eq_l1PathBound {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ)
    (k : Fin K) (hβ : 0 ≤ p.refGain) (hL : ∀ n : Fin N, p.numPaths k n = 1)
    (hb : ∀ n : Fin N, (hl : 0 < p.numPaths k n) →
      ‖r.pathResp k n ⟨0, hl⟩‖ =
        Real.sqrt (p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp))) :
    ∑ n : Fin N, ‖singlePathExactChannel g p x₀ x k n‖ ^ 2 = l1PathBound p r k := by
  rw [l1PathBound_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [singlePathExactChannel_normSq g p x₀ x k n hβ]
  have hn1 := hL n
  have hl0 : 0 < p.numPaths k n := by omega
  have hsum :
      ∑ l : Fin (p.numPaths k n), |p.powerScale n| * ‖r.pathResp k n l‖ =
        |p.powerScale n| * Real.sqrt (p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp)) := by
    rw [Finset.sum_eq_single ⟨0, hl0⟩]
    · rw [hb n hl0]
    · intro l _ hne
      exfalso
      apply hne
      ext
      omega
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hsum, mul_pow, sq_abs]
  have hrad : 0 ≤ p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp) :=
    mul_nonneg hβ (Real.rpow_nonneg (distToUser_nonneg g x₀ k n) _)
  rw [Real.sq_sqrt hrad]

/-- Inner product formula Eq. (56) in Appendix A: the waveguide phase `2π x_n / λ_W` cancels in
`h_k(x)^H h_{k'}(x)`. -/
theorem singlePathExactChannel_inner {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ x : Fin N → ℝ) (k k' : Fin K) (hβ : 0 ≤ p.refGain) :
    ∑ n : Fin N,
        star (singlePathExactChannel g p x₀ x k n) * singlePathExactChannel g p x₀ x k' n =
      ∑ n : Fin N,
        ((p.refGain * p.powerScale n ^ 2 *
          Real.sqrt ((distToUser g x₀ k n * distToUser g x₀ k' n) ^ (-p.pathLossExp)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength *
            (‖paPos g.yCoord g.height x n - g.userPos k'‖ -
              ‖paPos g.yCoord g.height x n - g.userPos k‖) : ℝ) : ℂ)) := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [singlePathExactChannel_def, singlePathExactChannel_def]
  set A₁ : ℝ := Real.sqrt (p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp)) * p.powerScale n
  set A₂ : ℝ := Real.sqrt (p.refGain * distToUser g x₀ k' n ^ (-p.pathLossExp)) * p.powerScale n
  set R₁ : ℝ := ‖paPos g.yCoord g.height x n - g.userPos k‖
  set R₂ : ℝ := ‖paPos g.yCoord g.height x n - g.userPos k'‖
  have hstar_exp :
      star (Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength * R₁ +
          2 * Real.pi / p.waveguideWavelength * x n : ℝ) : ℂ))) =
        Complex.exp (-(Complex.I * ((2 * Real.pi / p.wavelength * R₁ +
          2 * Real.pi / p.waveguideWavelength * x n : ℝ) : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      neg_mul]
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hstar_exp]
  have hA :
      A₁ * A₂ = p.refGain * p.powerScale n ^ 2 *
        Real.sqrt ((distToUser g x₀ k n * distToUser g x₀ k' n) ^ (-p.pathLossExp)) := by
    have h1 : 0 ≤ p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp) :=
      mul_nonneg hβ (Real.rpow_nonneg (distToUser_nonneg g x₀ k n) _)
    calc
      A₁ * A₂
        = p.powerScale n ^ 2 *
            (Real.sqrt (p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp)) *
              Real.sqrt (p.refGain * distToUser g x₀ k' n ^ (-p.pathLossExp))) := by
          dsimp only [A₁, A₂]; ring
      _ = p.powerScale n ^ 2 *
            Real.sqrt (p.refGain ^ 2 *
              (distToUser g x₀ k n ^ (-p.pathLossExp) *
                distToUser g x₀ k' n ^ (-p.pathLossExp))) := by
          rw [← Real.sqrt_mul h1]
          ring_nf
      _ = p.powerScale n ^ 2 *
            Real.sqrt (p.refGain ^ 2 *
              (distToUser g x₀ k n * distToUser g x₀ k' n) ^ (-p.pathLossExp)) := by
          rw [Real.mul_rpow (distToUser_nonneg g x₀ k n) (distToUser_nonneg g x₀ k' n)]
      _ = p.powerScale n ^ 2 *
            (p.refGain * Real.sqrt
              ((distToUser g x₀ k n * distToUser g x₀ k' n) ^ (-p.pathLossExp))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ]
      _ = p.refGain * p.powerScale n ^ 2 *
            Real.sqrt ((distToUser g x₀ k n * distToUser g x₀ k' n) ^ (-p.pathLossExp)) := by
          ring
  have hexp :
      Complex.exp (-(Complex.I * ((2 * Real.pi / p.wavelength * R₁ +
          2 * Real.pi / p.waveguideWavelength * x n : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength * R₂ +
          2 * Real.pi / p.waveguideWavelength * x n : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength * (R₂ - R₁) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    Complex.exp (-(Complex.I * ((2 * Real.pi / p.wavelength * R₁ +
        2 * Real.pi / p.waveguideWavelength * x n : ℝ) : ℂ))) * (A₁ : ℂ) *
        ((A₂ : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength * R₂ +
          2 * Real.pi / p.waveguideWavelength * x n : ℝ) : ℂ)))
      = ((A₁ * A₂ : ℝ) : ℂ) *
          (Complex.exp (-(Complex.I * ((2 * Real.pi / p.wavelength * R₁ +
              2 * Real.pi / p.waveguideWavelength * x n : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength * R₂ +
              2 * Real.pi / p.waveguideWavelength * x n : ℝ) : ℂ))) := by
          push_cast; ring
    _ = ((p.refGain * p.powerScale n ^ 2 *
          Real.sqrt ((distToUser g x₀ k n * distToUser g x₀ k' n) ^ (-p.pathLossExp)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength * (R₂ - R₁) : ℝ) : ℂ)) := by
          rw [hA, hexp]

private theorem exp_two_pi_int_add_eq {z : ℤ} {φ : ℝ} :
    Complex.exp (Complex.I * ((2 * Real.pi * ((z : ℝ) + φ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * φ : ℝ) : ℂ)) := by
  have harg :
      Complex.I * ((2 * Real.pi * ((z : ℝ) + φ) : ℝ) : ℂ) =
        (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
          Complex.I * ((2 * Real.pi * φ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Appendix A / Eq. (41): single-path channel orthogonality holds iff path-length differences
decompose into integer multiples of `λ` plus fractional remainders `φ_{k,k',n} ∈ [0, 1)`
canceling the weighted phase sum. -/
theorem singlePath_orthogonal_iff {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ x : Fin N → ℝ) (hwl : 0 < p.wavelength) (hβ : 0 ≤ p.refGain) :
    (∀ k k' : Fin K, k ≠ k' →
      ∑ n : Fin N,
        star (singlePathExactChannel g p x₀ x k n) * singlePathExactChannel g p x₀ x k' n = 0) ↔
    ∃ z : Fin K → Fin K → Fin N → ℤ, ∃ φ : Fin K → Fin K → Fin N → ℝ,
      (∀ k k' n, k ≠ k' →
        0 ≤ φ k k' n ∧ φ k k' n < 1 ∧
        ‖paPos g.yCoord g.height x n - g.userPos k'‖ -
          ‖paPos g.yCoord g.height x n - g.userPos k‖ =
          p.wavelength * ((z k k' n : ℝ) + φ k k' n)) ∧
      (∀ k k', k ≠ k' →
        ∑ n : Fin N,
          ((p.refGain * p.powerScale n ^ 2 *
            Real.sqrt ((distToUser g x₀ k n * distToUser g x₀ k' n) ^ (-p.pathLossExp)) : ℝ) :
              ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * φ k k' n : ℝ) : ℂ)) = 0) := by
  constructor
  · intro horth
    let q : Fin K → Fin K → Fin N → ℝ := fun k k' n ↦
      (‖paPos g.yCoord g.height x n - g.userPos k'‖ -
        ‖paPos g.yCoord g.height x n - g.userPos k‖) / p.wavelength
    refine ⟨fun k k' n ↦ ⌊q k k' n⌋, fun k k' n ↦ Int.fract (q k k' n), ?_, ?_⟩
    · intro k k' n _
      refine ⟨Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
      rw [Int.floor_add_fract]
      dsimp only [q]
      field_simp [hwl.ne']
    · intro k k' hne
      have h0 := horth k k' hne
      rw [singlePathExactChannel_inner g p x₀ x k k' hβ] at h0
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 1
      have hdecomp :
          ‖paPos g.yCoord g.height x n - g.userPos k'‖ -
            ‖paPos g.yCoord g.height x n - g.userPos k‖ =
            p.wavelength * ((⌊q k k' n⌋ : ℝ) + Int.fract (q k k' n)) := by
        rw [Int.floor_add_fract]
        dsimp only [q]
        field_simp [hwl.ne']
      rw [hdecomp]
      have hphase :
          2 * Real.pi / p.wavelength *
              (p.wavelength * ((⌊q k k' n⌋ : ℝ) + Int.fract (q k k' n))) =
            2 * Real.pi * ((⌊q k k' n⌋ : ℝ) + Int.fract (q k k' n)) := by
        field_simp [hwl.ne']
      rw [hphase, exp_two_pi_int_add_eq]
  · rintro ⟨z, φ, hdecomp, hsum⟩ k k' hne
    rw [singlePathExactChannel_inner g p x₀ x k k' hβ]
    have hsum0 := hsum k k' hne
    refine Eq.trans ?_ hsum0
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    rcases hdecomp k k' n hne with ⟨_, _, heq⟩
    rw [heq]
    have hphase :
        2 * Real.pi / p.wavelength * (p.wavelength * ((z k k' n : ℝ) + φ k k' n)) =
          2 * Real.pi * ((z k k' n : ℝ) + φ k k' n) := by
      field_simp [hwl.ne']
    rw [hphase, exp_two_pi_int_add_eq]

/-- With a single pinching antenna (`N = 1`), any two users at positive distances receive nonzero
inner product in the pure-LoS single-path channel. -/
theorem singlePathExactChannel_inner_ne_zero_of_one_pa {K : ℕ} (g : PassGeometry 1 K)
    (p : ChannelParams 1 K) (x₀ x : Fin 1 → ℝ) (k k' : Fin K)
    (hβ : 0 < p.refGain) (hρ : p.powerScale 0 ≠ 0)
    (hdk : 0 < distToUser g x₀ k 0) (hdk' : 0 < distToUser g x₀ k' 0) :
    ∑ n : Fin 1,
      star (singlePathExactChannel g p x₀ x k n) * singlePathExactChannel g p x₀ x k' n ≠ 0 := by
  rw [Finset.sum_eq_single 0]
  · intro hzero
    have hnorm :
        ‖star (singlePathExactChannel g p x₀ x k 0) *
            singlePathExactChannel g p x₀ x k' 0‖ = 0 := by
      rw [hzero, norm_zero]
    rw [norm_mul, norm_star] at hnorm
    have hsq :
        ‖singlePathExactChannel g p x₀ x k 0‖ ^ 2 *
          ‖singlePathExactChannel g p x₀ x k' 0‖ ^ 2 = 0 := by
      calc
        ‖singlePathExactChannel g p x₀ x k 0‖ ^ 2 *
            ‖singlePathExactChannel g p x₀ x k' 0‖ ^ 2
          = (‖singlePathExactChannel g p x₀ x k 0‖ *
              ‖singlePathExactChannel g p x₀ x k' 0‖) ^ 2 := by ring
        _ = 0 := by rw [hnorm, sq, mul_zero]
    rw [singlePathExactChannel_normSq g p x₀ x k 0 hβ.le,
      singlePathExactChannel_normSq g p x₀ x k' 0 hβ.le] at hsq
    have hk_pos : 0 < p.powerScale 0 ^ 2 *
        (p.refGain * distToUser g x₀ k 0 ^ (-p.pathLossExp)) :=
      mul_pos (sq_pos_of_ne_zero hρ) (mul_pos hβ (Real.rpow_pos_of_pos hdk _))
    have hk'_pos : 0 < p.powerScale 0 ^ 2 *
        (p.refGain * distToUser g x₀ k' 0 ^ (-p.pathLossExp)) :=
      mul_pos (sq_pos_of_ne_zero hρ) (mul_pos hβ (Real.rpow_pos_of_pos hdk' _))
    linarith [mul_pos hk_pos hk'_pos]
  · intro n _ hn
    exfalso
    exact hn (Fin.eq_zero n)
  · intro hn
    exact (hn (Finset.mem_univ 0)).elim

/-- Unsatisfiability of the Eq. (41) orthogonality set when `N = 1` and `2 ≤ K`. -/
theorem singlePath_eq41_unsat_of_one_pa {K : ℕ} (hK : 2 ≤ K) (g : PassGeometry 1 K)
    (p : ChannelParams 1 K) (x₀ : Fin 1 → ℝ) (hwl : 0 < p.wavelength) (hβ : 0 < p.refGain)
    (hρ : p.powerScale 0 ≠ 0) (hd : ∀ k : Fin K, 0 < distToUser g x₀ k 0) :
    ¬ ∃ x : Fin 1 → ℝ, ∃ z : Fin K → Fin K → Fin 1 → ℤ, ∃ φ : Fin K → Fin K → Fin 1 → ℝ,
      (∀ k k' n, k ≠ k' →
        0 ≤ φ k k' n ∧ φ k k' n < 1 ∧
        ‖paPos g.yCoord g.height x n - g.userPos k'‖ -
          ‖paPos g.yCoord g.height x n - g.userPos k‖ =
          p.wavelength * ((z k k' n : ℝ) + φ k k' n)) ∧
      (∀ k k', k ≠ k' →
        ∑ n : Fin 1,
          ((p.refGain * p.powerScale n ^ 2 *
            Real.sqrt ((distToUser g x₀ k n * distToUser g x₀ k' n) ^ (-p.pathLossExp)) : ℝ) :
              ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * φ k k' n : ℝ) : ℂ)) = 0) := by
  rintro ⟨x, z, φ, hdecomp, hsum⟩
  have horth := (singlePath_orthogonal_iff g p x₀ x hwl hβ.le).mpr ⟨z, φ, hdecomp, hsum⟩
  let k₀ : Fin K := ⟨0, by omega⟩
  let k₁ : Fin K := ⟨1, by omega⟩
  have hne : k₀ ≠ k₁ := by
    intro heq
    simp [k₀, k₁] at heq
  exact singlePathExactChannel_inner_ne_zero_of_one_pa g p x₀ x k₀ k₁ hβ hρ (hd k₀) (hd k₁)
    (horth k₀ k₁ hne)

/-- Valid `N = 1, K = 2` geometry witnessing that Eq. (41) can be empty. -/
def sampleSinglePathGeom : PassGeometry 1 2 where
  sx := 100
  sy := 100
  height := 10
  yCoord := ![50]
  smallLength := ![1]
  userPos := ![WithLp.toLp 2 ![25, 25, 0], WithLp.toLp 2 ![75, 75, 0]]

theorem sampleSinglePathGeom_isValid : sampleSinglePathGeom.IsValid := by
  rw [PassGeometry.isValid_def, sampleSinglePathGeom]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro n; fin_cases n; norm_num
  · intro n; fin_cases n; norm_num
  · intro k; fin_cases k <;> simp <;> norm_num

/-- Valid single-path channel parameters (`L_{k,0} = 1`) for the `N = 1, K = 2` witness. -/
def sampleSinglePathParams : ChannelParams 1 2 where
  wavelength := 1 / 100
  waveIndex := 7 / 5
  refGain := 1 / 10000
  pathLossExp := 14 / 5
  powerScale := ![1]
  ricianFactor := fun _ _ ↦ 10
  numPaths := fun _ _ ↦ 1

theorem sampleSinglePathParams_isValid : sampleSinglePathParams.IsValid := by
  rw [ChannelParams.isValid_def, sampleSinglePathParams]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro n; fin_cases n; norm_num
  · intro k n; norm_num
  · intro k n; norm_num

/-- Large-timescale midpoint `x₀ = [50]` inside `largeRegion sampleSinglePathGeom 0`. -/
def sampleSinglePathX0 : Fin 1 → ℝ := fun _ ↦ 50

theorem sampleSinglePathX0_mem : sampleSinglePathX0 0 ∈ largeRegion sampleSinglePathGeom 0 := by
  rw [mem_largeRegion_iff, sampleSinglePathX0, sampleSinglePathGeom]
  norm_num

theorem sampleSinglePath_dist_pos (k : Fin 2) :
    0 < distToUser sampleSinglePathGeom sampleSinglePathX0 k 0 := by
  rw [distToUser_def]
  refine norm_pos_iff.mpr ?_
  intro hzero
  have h2 := congrFun (congrArg WithLp.ofLp hzero) 2
  fin_cases k <;> simp [sampleSinglePathGeom, paPos_def] at h2

/-- Concrete `N = 1, K = 2` witness proving the Eq. (41) orthogonality locus is literally empty:
a single nonzero complex scalar inner product cannot vanish. -/
theorem sampleSinglePath_eq41_empty :
    {x : Fin 1 → ℝ |
      ∃ z : Fin 2 → Fin 2 → Fin 1 → ℤ, ∃ φ : Fin 2 → Fin 2 → Fin 1 → ℝ,
        (∀ k k' n, k ≠ k' →
          0 ≤ φ k k' n ∧ φ k k' n < 1 ∧
          ‖paPos sampleSinglePathGeom.yCoord sampleSinglePathGeom.height x n -
              sampleSinglePathGeom.userPos k'‖ -
            ‖paPos sampleSinglePathGeom.yCoord sampleSinglePathGeom.height x n -
              sampleSinglePathGeom.userPos k‖ =
            sampleSinglePathParams.wavelength * ((z k k' n : ℝ) + φ k k' n)) ∧
        (∀ k k', k ≠ k' →
          ∑ n : Fin 1,
            ((sampleSinglePathParams.refGain * sampleSinglePathParams.powerScale n ^ 2 *
              Real.sqrt ((distToUser sampleSinglePathGeom sampleSinglePathX0 k n *
                distToUser sampleSinglePathGeom sampleSinglePathX0 k' n) ^
                (-sampleSinglePathParams.pathLossExp)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((2 * Real.pi * φ k k' n : ℝ) : ℂ)) = 0)} = ∅ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hmem
  apply singlePath_eq41_unsat_of_one_pa (by omega : 2 ≤ 2)
    sampleSinglePathGeom sampleSinglePathParams sampleSinglePathX0
    (by rw [sampleSinglePathParams]; norm_num)
    (by rw [sampleSinglePathParams]; norm_num)
    (by rw [sampleSinglePathParams]; norm_num)
    sampleSinglePath_dist_pos
  exact ⟨x, hmem⟩

/-! ### 5. Non-Degenerate Multi-User Upper-Bound Joint Witness -/

/-- Valid `N = 2, K = 2` geometry for the multi-user rate upper-bound joint witness. -/
def sampleUpperBoundGeom : PassGeometry 2 2 where
  sx := 100
  sy := 100
  height := 10
  yCoord := ![0, 100]
  smallLength := ![1, 1]
  userPos := ![WithLp.toLp 2 ![25, 25, 0], WithLp.toLp 2 ![75, 75, 0]]

/-- Proof that `sampleUpperBoundGeom` satisfies all geometric validity constraints. -/
theorem sampleUpperBoundGeom_isValid : sampleUpperBoundGeom.IsValid := by
  rw [PassGeometry.isValid_def, sampleUpperBoundGeom]
  exact ⟨by norm_num, by norm_num, fun n ↦ by fin_cases n <;> norm_num,
    fun n ↦ by fin_cases n <;> norm_num, fun k ↦ by fin_cases k <;> simp <;> norm_num⟩

/-- Valid `N = 2, K = 2` multi-path channel parameters (`L = 4`) for the upper-bound witness. -/
def sampleUpperBoundParams : ChannelParams 2 2 where
  wavelength := 1 / 100
  waveIndex := 7 / 5
  refGain := 1 / 10000
  pathLossExp := 14 / 5
  powerScale := ![1, 1]
  ricianFactor := fun _ _ ↦ 10
  numPaths := fun _ _ ↦ 4

/-- Proof that `sampleUpperBoundParams` satisfies all channel parameter validity constraints. -/
theorem sampleUpperBoundParams_isValid : sampleUpperBoundParams.IsValid := by
  rw [ChannelParams.isValid_def, sampleUpperBoundParams]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun n ↦ by fin_cases n <;> norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩

/-- Large-timescale PA positions `x₀ = [25, 75]` for the `N = 2, K = 2` upper-bound witness. -/
def sampleUpperBoundX0 : Fin 2 → ℝ := ![25, 75]

/-- Small-timescale PA positions `x = [25 + 1/4, 75 - 1/4]` inside `smallRegion`. -/
def sampleUpperBoundX : Fin 2 → ℝ := ![25 + 1 / 4, 75 - 1 / 4]

/-- LoS-consistent multi-path channel realization for the `N = 2, K = 2` upper-bound witness. -/
def sampleUpperBoundRealization : PathRealization 2 2 sampleUpperBoundParams.numPaths where
  pathResp k n l :=
    if l.val = 0 then
      losPathResp sampleUpperBoundGeom sampleUpperBoundParams sampleUpperBoundX0 k n
    else ((1 / 1000 : ℝ) : ℂ) * Complex.exp (((l.val : ℝ) : ℂ) * Complex.I)
  aod k n l :=
    if l.val = 0 then losAoD sampleUpperBoundGeom sampleUpperBoundX0 k n
    else (l.val : ℝ) / 4 * Real.pi

/-- Total transmit power `P = 0.01 W` for the upper-bound witness. -/
def sampleUpperBoundP : ℝ := 1 / 100

/-- Receiver noise variance `σ² = 10⁻¹² W` for the upper-bound witness. -/
def sampleUpperBoundSigmaSq : ℝ := 1 / 10 ^ 12

/-- Non-degenerate transmit beamformer using total power `P / 2 ≤ P`. -/
def sampleUpperBoundW : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun n k ↦
    if n = 1 ∧ k = 1 then -((Real.sqrt (sampleUpperBoundP / 8) : ℝ) : ℂ)
    else ((Real.sqrt (sampleUpperBoundP / 8) : ℝ) : ℂ)

/-- Non-degenerate `N = 2, K = 2` intended-domain witness jointly satisfying all hypotheses of
`minAchievableRate_le_rateUpperBound` and `rateUpperBound_attained_by_equalizing_power` (together
with `largeRegion`/`smallRegion` feasibility and LoS path consistency), strict upper-bound
separation, and equalizing power attainment. -/
theorem sampleUpperBound_joint_witness :
    sampleUpperBoundGeom.IsValid ∧
    sampleUpperBoundParams.IsValid ∧
    (∀ n : Fin 2, sampleUpperBoundX0 n ∈ largeRegion sampleUpperBoundGeom n) ∧
    (∀ n : Fin 2,
      sampleUpperBoundX n ∈ smallRegion sampleUpperBoundGeom sampleUpperBoundX0 n) ∧
    (∀ k n (hl : 0 < sampleUpperBoundParams.numPaths k n),
      sampleUpperBoundRealization.aod k n ⟨0, hl⟩ =
        losAoD sampleUpperBoundGeom sampleUpperBoundX0 k n ∧
      sampleUpperBoundRealization.pathResp k n ⟨0, hl⟩ =
        losPathResp sampleUpperBoundGeom sampleUpperBoundParams sampleUpperBoundX0 k n) ∧
    (∀ k n l, sampleUpperBoundRealization.aod k n l ∈ Set.Icc 0 Real.pi) ∧
    0 < sampleUpperBoundP ∧
    0 < sampleUpperBoundSigmaSq ∧
    frobeniusNormSq sampleUpperBoundW ≤ sampleUpperBoundP ∧
    (∀ k : Fin 2, 0 < l1PathBound sampleUpperBoundParams sampleUpperBoundRealization k) ∧
    minAchievableRate
      (channelMatrix sampleUpperBoundParams sampleUpperBoundRealization
        sampleUpperBoundX0 sampleUpperBoundX)
      sampleUpperBoundW sampleUpperBoundSigmaSq <
        rateUpperBound sampleUpperBoundP sampleUpperBoundSigmaSq
          (l1PathBound sampleUpperBoundParams sampleUpperBoundRealization) ∧
    minAchievableRate
      (channelMatrix sampleUpperBoundParams sampleUpperBoundRealization
        sampleUpperBoundX0 sampleUpperBoundX)
      sampleUpperBoundW sampleUpperBoundSigmaSq ≤
        rateUpperBound sampleUpperBoundP sampleUpperBoundSigmaSq
          (l1PathBound sampleUpperBoundParams sampleUpperBoundRealization) ∧
    (let pk : Fin 2 → ℝ := fun k ↦
      sampleUpperBoundP *
        (l1PathBound sampleUpperBoundParams sampleUpperBoundRealization k)⁻¹ /
        ∑ j : Fin 2, (l1PathBound sampleUpperBoundParams sampleUpperBoundRealization j)⁻¹
    (∀ k, 0 ≤ pk k) ∧ ∑ k : Fin 2, pk k = sampleUpperBoundP ∧
    ∀ k, Real.logb 2 (1 + pk k / sampleUpperBoundSigmaSq *
        l1PathBound sampleUpperBoundParams sampleUpperBoundRealization k) =
      rateUpperBound sampleUpperBoundP sampleUpperBoundSigmaSq
        (l1PathBound sampleUpperBoundParams sampleUpperBoundRealization)) := by
  have hx0 : ∀ n : Fin 2, sampleUpperBoundX0 n ∈ largeRegion sampleUpperBoundGeom n := fun n ↦ by
    rw [mem_largeRegion_iff, sampleUpperBoundGeom, sampleUpperBoundX0]; fin_cases n <;> norm_num
  have hx : ∀ n : Fin 2,
      sampleUpperBoundX n ∈ smallRegion sampleUpperBoundGeom sampleUpperBoundX0 n := fun n ↦ by
    rw [mem_smallRegion_iff, sampleUpperBoundGeom, sampleUpperBoundX, sampleUpperBoundX0]
    fin_cases n <;> norm_num
  have hlos0 : ∀ k n (hl : 0 < sampleUpperBoundParams.numPaths k n),
      sampleUpperBoundRealization.aod k n ⟨0, hl⟩ =
        losAoD sampleUpperBoundGeom sampleUpperBoundX0 k n ∧
      sampleUpperBoundRealization.pathResp k n ⟨0, hl⟩ =
        losPathResp sampleUpperBoundGeom sampleUpperBoundParams sampleUpperBoundX0 k n :=
    fun _ _ _ ↦ by simp [sampleUpperBoundRealization]
  have hlos_aod : ∀ k n l, sampleUpperBoundRealization.aod k n l ∈ Set.Icc 0 Real.pi := by
    intro k n l; dsimp [sampleUpperBoundRealization]; split_ifs
    · rw [losAoD_def]; exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    · have : (l.val : ℝ) ≤ 4 := by exact_mod_cast l.isLt.le
      exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have hP : 0 < sampleUpperBoundP := by norm_num [sampleUpperBoundP]
  have hσ : 0 < sampleUpperBoundSigmaSq := by norm_num [sampleUpperBoundSigmaSq]
  have hfn : frobeniusNormSq sampleUpperBoundW = sampleUpperBoundP / 2 := by
    have hsq : 0 ≤ sampleUpperBoundP / 8 := by norm_num [sampleUpperBoundP]
    have hcell (n k : Fin 2) : ‖sampleUpperBoundW n k‖ ^ 2 = sampleUpperBoundP / 8 := by
      rw [sampleUpperBoundW, Matrix.of_apply]
      split_ifs <;> simp only [norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hsq]
    rw [frobeniusNormSq_def]; simp_rw [hcell]; norm_num; ring
  have hW : frobeniusNormSq sampleUpperBoundW ≤ sampleUpperBoundP := by rw [hfn]; linarith
  have hB : ∀ k : Fin 2,
      0 < l1PathBound sampleUpperBoundParams sampleUpperBoundRealization k := fun k ↦ by
    rw [l1PathBound_def, Fin.sum_univ_two]
    let l1 : Fin (sampleUpperBoundParams.numPaths k 0) :=
      ⟨1, by dsimp [sampleUpperBoundParams]; omega⟩
    have hterm1 : 0 < |sampleUpperBoundParams.powerScale 0| *
        ‖sampleUpperBoundRealization.pathResp k 0 l1‖ := by
      simp [l1, sampleUpperBoundRealization, sampleUpperBoundParams]
    have hsum_pos := lt_of_lt_of_le hterm1 (Finset.single_le_sum (f := fun l ↦
      |sampleUpperBoundParams.powerScale 0| * ‖sampleUpperBoundRealization.pathResp k 0 l‖)
      (fun _ _ ↦ by positivity) (Finset.mem_univ l1))
    exact lt_of_lt_of_le (sq_pos_of_pos hsum_pos) (le_add_of_nonneg_right (sq_nonneg _))
  set H := channelMatrix sampleUpperBoundParams sampleUpperBoundRealization
    sampleUpperBoundX0 sampleUpperBoundX
  set B := l1PathBound sampleUpperBoundParams sampleUpperBoundRealization
  have hlt_rate : minAchievableRate H sampleUpperBoundW sampleUpperBoundSigmaSq <
      rateUpperBound sampleUpperBoundP sampleUpperBoundSigmaSq B := by
    have hPsum : ∑ k : Fin 2, allocatedPower sampleUpperBoundW k ≤ sampleUpperBoundP / 2 := by
      rw [sum_allocatedPower_eq_frobeniusNormSq, hfn]
    obtain ⟨k, hk⟩ := sinr_min_le_of_power_budget hσ hB hPsum (fun k ↦ sinr_le_ideal_ub
      sampleUpperBoundParams sampleUpperBoundRealization sampleUpperBoundX0 sampleUpperBoundX
      sampleUpperBoundW hσ k)
    set S : ℝ := ∑ j : Fin 2, (B j)⁻¹
    have hS : 0 < S := Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hB j)) Finset.univ_nonempty
    have hdiv_lt : (sampleUpperBoundP / 2) / (sampleUpperBoundSigmaSq * S) <
        sampleUpperBoundP / (sampleUpperBoundSigmaSq * S) :=
      div_lt_div_of_pos_right (by linarith) (mul_pos hσ hS)
    have hsinr0 := sinr_nonneg H sampleUpperBoundW hσ.le k
    calc minAchievableRate H sampleUpperBoundW sampleUpperBoundSigmaSq
        ≤ Real.logb 2 (1 + sinr H sampleUpperBoundW sampleUpperBoundSigmaSq k) := by
          rw [← achievableRate_def]; exact minAchievableRate_le _ _ _ k
      _ ≤ Real.logb 2 (1 + (sampleUpperBoundP / 2) / (sampleUpperBoundSigmaSq * S)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      _ < Real.logb 2 (1 + sampleUpperBoundP / (sampleUpperBoundSigmaSq * S)) :=
          Real.logb_lt_logb (by norm_num) (by positivity) (by linarith)
      _ = rateUpperBound sampleUpperBoundP sampleUpperBoundSigmaSq B :=
          (rateUpperBound_def _ _ _).symm
  exact ⟨sampleUpperBoundGeom_isValid, sampleUpperBoundParams_isValid, hx0, hx, hlos0,
    hlos_aod, hP, hσ, hW, hB, hlt_rate,
    minAchievableRate_le_rateUpperBound sampleUpperBoundParams sampleUpperBoundRealization
      sampleUpperBoundX0 sampleUpperBoundX sampleUpperBoundW hσ hW hB,
    rateUpperBound_attained_by_equalizing_power hP.le hσ hB⟩

end Papers.arxiv_2610_30670

end
