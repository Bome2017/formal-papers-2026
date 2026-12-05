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
# Single-User Two-Timescale PASS Analysis and Algorithm 1

Formalizes the single-user (`K = 1`) two-timescale pinching-antenna system (PASS) analysis and
parallel search algorithm under standard Lean axioms:

1. Optimality of maximum-ratio transmission (MRT) beamforming (Eq. 13) and pointwise user rate
   expression motivating Eq. (14).
2. Closed-form large-timescale PA positions `singleUserLargeOpt` maximizing path-loss gain and
   expected base-channel power (Eq. 15).
3. Instantaneous per-PA channel gain expansion as a cosine-sum over path pairs (Eqs. 16--17f).
4. One-path degeneracy (Eq. 18) showing small-scale invariance and optimality of `x_n^∘`.
5. Parallel grid search over discretized small-scale movement regions and Alg. 1 (Eqs. 33--34).

(Two-path, multi-path, and ergodic single-user analyses appear in `SingleUserTwoPath`,
`SingleUserMultiPath`, `StatisticalChannel`, and `SingleUserErgodic`.)

## Source correspondence

Corresponds to `PASS_two_timescale.tex` (`arXiv:2610.30670v1`),
Section III (`\label{3}`), Eqs. (13)--(18), (33)--(34), and Algorithm 1 (`\label{alg1}`).

## Formalization notes

Eqs. (14)--(15) fail in general outside the `L_n = 1` / `D_n = 0` regimes (see
`StatisticalChannel` and `SingleUserErgodic`), and Eq. (26) fails in general (see
`SingleUserTwoPath`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_30670

open Real Complex Matrix

/-! ### 1. Single-User MRT Beamforming and Problem Reformulation (Eqs. 13--14) -/

/-- Maximum-ratio transmission (MRT) beamforming matrix `w = √P h / ‖h‖₂` for `K = 1` (Eq. 13).
Returns `0` when `h = 0`. -/
def singleUserMRT {N : ℕ} (P : ℝ) (h : Fin N → ℂ) : Matrix (Fin N) (Fin 1) ℂ :=
  Matrix.of fun n _ ↦
    ((Real.sqrt P : ℝ) : ℂ) *
      (h n / ((‖(WithLp.toLp 2 h : EuclideanSpace ℂ (Fin N))‖ : ℝ) : ℂ))

theorem singleUserMRT_def {N : ℕ} (P : ℝ) (h : Fin N → ℂ) :
    singleUserMRT P h = Matrix.of fun n _ ↦
      ((Real.sqrt P : ℝ) : ℂ) *
        (h n / ((‖(WithLp.toLp 2 h : EuclideanSpace ℂ (Fin N))‖ : ℝ) : ℂ)) := by
  rw [singleUserMRT]

@[simp]
theorem singleUserMRT_apply {N : ℕ} (P : ℝ) (h : Fin N → ℂ) (n : Fin N) (k : Fin 1) :
    singleUserMRT P h n k =
      ((Real.sqrt P : ℝ) : ℂ) *
        (h n / ((‖(WithLp.toLp 2 h : EuclideanSpace ℂ (Fin N))‖ : ℝ) : ℂ)) := by
  rw [singleUserMRT_def]; rfl

private theorem euclidean_toLp_norm_sq {N : ℕ} (h : Fin N → ℂ) :
    ‖(WithLp.toLp 2 h : EuclideanSpace ℂ (Fin N))‖ ^ 2 = ∑ n : Fin N, ‖h n‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

private theorem euclidean_toLp_norm_ne_zero {N : ℕ} {h : Fin N → ℂ} (hh : h ≠ 0) :
    ‖(WithLp.toLp 2 h : EuclideanSpace ℂ (Fin N))‖ ≠ 0 := fun hnorm ↦
  hh (funext fun n ↦ congrArg (fun v : EuclideanSpace ℂ (Fin N) ↦ v n) (norm_eq_zero.mp hnorm))

/-- When `h ≠ 0` and `0 ≤ P`, MRT exhausts the full transmit power budget `P`. -/
theorem frobeniusNormSq_singleUserMRT_eq {N : ℕ} {P : ℝ} (hP : 0 ≤ P) {h : Fin N → ℂ}
    (hh : h ≠ 0) : frobeniusNormSq (singleUserMRT P h) = P := by
  rw [frobeniusNormSq_def]
  simp only [Fin.sum_univ_one, singleUserMRT_apply, norm_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg P), abs_of_nonneg (norm_nonneg _),
    mul_pow, div_pow, Real.sq_sqrt hP]
  rw [← Finset.mul_sum, ← Finset.sum_div, ← euclidean_toLp_norm_sq,
    div_self (pow_ne_zero 2 (euclidean_toLp_norm_ne_zero hh)), mul_one]

/-- MRT transmit power is at most `P` whenever `0 ≤ P`. -/
theorem frobeniusNormSq_singleUserMRT_le {N : ℕ} {P : ℝ} (hP : 0 ≤ P) (h : Fin N → ℂ) :
    frobeniusNormSq (singleUserMRT P h) ≤ P := by
  by_cases hh : h = 0
  · subst hh; rw [frobeniusNormSq_def]; simp [hP]
  · exact le_of_eq (frobeniusNormSq_singleUserMRT_eq hP hh)

/-- Single-user SINR simplifies to `|hᴴ w|² / σ²` since there is no inter-user interference. -/
theorem sinr_singleUser_eq_norm_sq_div {N : ℕ} (H W : Matrix (Fin N) (Fin 1) ℂ) (σsq : ℝ) :
    sinr H W σsq 0 = ‖(Hᴴ * W) 0 0‖ ^ 2 / σsq := by
  rw [sinr_def]
  have hempty : (Finset.univ.filter fun k' : Fin 1 ↦ k' ≠ 0) = ∅ := by
    ext k'; fin_cases k'; simp
  simp [hempty]

/-- Cauchy-Schwarz upper bound on single-user SINR under power constraint `‖W‖_F² ≤ P`. -/
theorem sinr_singleUser_le {N : ℕ} (H W : Matrix (Fin N) (Fin 1) ℂ) {P σsq : ℝ}
    (hσ : 0 < σsq) (hW : frobeniusNormSq W ≤ P) :
    sinr H W σsq 0 ≤ P * (∑ n : Fin N, ‖H n 0‖ ^ 2) / σsq := by
  rw [sinr_singleUser_eq_norm_sq_div]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hσ)
  have hdot : (Hᴴ * W) 0 0 = ∑ n : Fin N, star (H n 0) * W n 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [Matrix.conjTranspose_apply]
  have hnorm_le : ‖(Hᴴ * W) 0 0‖ ≤ ∑ n : Fin N, ‖H n 0‖ * ‖W n 0‖ := by
    rw [hdot]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, norm_star])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun n ↦ ‖H n 0‖) (fun n ↦ ‖W n 0‖)
  have hW_sum : ∑ n : Fin N, ‖W n 0‖ ^ 2 = frobeniusNormSq W := by
    rw [frobeniusNormSq_eq_sum_col, Fin.sum_univ_one]
  have hprod :
      (∑ n : Fin N, ‖H n 0‖ ^ 2) * ∑ n : Fin N, ‖W n 0‖ ^ 2 ≤ P * ∑ n : Fin N, ‖H n 0‖ ^ 2 := by
    rw [hW_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right hW (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans (hcs.trans hprod)

/-- Single-user SINR attained by MRT equals `P ‖h‖² / σ²` when `h ≠ 0`. -/
theorem sinr_singleUserMRT_eq {N : ℕ} (H : Matrix (Fin N) (Fin 1) ℂ) {P σsq : ℝ}
    (hP : 0 ≤ P) (hH : (fun n ↦ H n 0) ≠ 0) :
    sinr H (singleUserMRT P (fun n ↦ H n 0)) σsq 0 =
      P * (∑ n : Fin N, ‖H n 0‖ ^ 2) / σsq := by
  rw [sinr_singleUser_eq_norm_sq_div]
  have hnorm_ne := euclidean_toLp_norm_ne_zero hH
  have hinner :
      (Hᴴ * singleUserMRT P (fun n ↦ H n 0)) 0 0 =
        ((Real.sqrt P * ‖(WithLp.toLp 2 (fun n ↦ H n 0) : EuclideanSpace ℂ (Fin N))‖ : ℝ) :
          ℂ) := by
    rw [Matrix.mul_apply]
    have hsum :
        (∑ n : Fin N, (Hᴴ) 0 n * singleUserMRT P (fun n ↦ H n 0) n 0) =
          (((Real.sqrt P : ℝ) : ℂ) /
            ((‖(WithLp.toLp 2 (fun n ↦ H n 0) : EuclideanSpace ℂ (Fin N))‖ : ℝ) : ℂ)) *
            ∑ n : Fin N, star (H n 0) * H n 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Matrix.conjTranspose_apply, singleUserMRT_apply]; ring
    have hsq :
        (∑ n : Fin N, star (H n 0) * H n 0) =
          ((‖(WithLp.toLp 2 (fun n ↦ H n 0) : EuclideanSpace ℂ (Fin N))‖ ^ 2 : ℝ) : ℂ) := by
      rw [euclidean_toLp_norm_sq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [hsum, hsq]
    have hnorm_c :
        ((‖(WithLp.toLp 2 (fun n ↦ H n 0) : EuclideanSpace ℂ (Fin N))‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hnorm_ne
    push_cast; field_simp [hnorm_c]
  rw [hinner, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg P) (norm_nonneg _)), mul_pow, Real.sq_sqrt hP,
    euclidean_toLp_norm_sq]

/-- Achievable rate upper bound for single-user PASS under power constraint `‖W‖_F² ≤ P`. -/
theorem achievableRate_singleUser_le {N : ℕ} (H W : Matrix (Fin N) (Fin 1) ℂ) {P σsq : ℝ}
    (hσ : 0 < σsq) (hW : frobeniusNormSq W ≤ P) :
    achievableRate H W σsq 0 ≤
      Real.logb 2 (1 + P * (∑ n : Fin N, ‖H n 0‖ ^ 2) / σsq) := by
  rw [achievableRate_def]
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith [sinr_nonneg H W (le_of_lt hσ) 0])
    (by linarith [sinr_singleUser_le H W hσ hW])

/-- Single-user achievable rate with MRT equals `log₂(1 + P ‖h‖² / σ²)` (Sec. III, preceding
Eq. 14). -/
theorem achievableRate_singleUserMRT_eq {N : ℕ} (H : Matrix (Fin N) (Fin 1) ℂ) {P σsq : ℝ}
    (hP : 0 ≤ P) (hH : (fun n ↦ H n 0) ≠ 0) :
    achievableRate H (singleUserMRT P (fun n ↦ H n 0)) σsq 0 =
      Real.logb 2 (1 + P * (∑ n : Fin N, ‖H n 0‖ ^ 2) / σsq) := by
  rw [achievableRate_def, sinr_singleUserMRT_eq H hP hH]

private theorem sinr_singleUserMRT_zero_col {N : ℕ} (H : Matrix (Fin N) (Fin 1) ℂ) (P σsq : ℝ)
    (hH : (fun n ↦ H n 0) = 0) :
    sinr H (singleUserMRT P (fun n ↦ H n 0)) σsq 0 = 0 := by
  rw [sinr_singleUser_eq_norm_sq_div]
  have hmul0 : (Hᴴ * singleUserMRT P (fun n ↦ H n 0)) 0 0 = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun n _ ↦ by simp [Matrix.conjTranspose_apply, congrFun hH n]
  simp [hmul0]

/-- MRT maximizes single-user SINR among all beamformers satisfying `‖W‖_F² ≤ P`. -/
theorem sinr_le_sinr_singleUserMRT {N : ℕ} (H W : Matrix (Fin N) (Fin 1) ℂ) {P σsq : ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σsq) (hW : frobeniusNormSq W ≤ P) :
    sinr H W σsq 0 ≤ sinr H (singleUserMRT P (fun n ↦ H n 0)) σsq 0 := by
  by_cases hH : (fun n ↦ H n 0) = 0
  · have hsum0 : (∑ n : Fin N, ‖H n 0‖ ^ 2) = 0 := by simp [congrFun hH]
    have hle := sinr_singleUser_le H W hσ hW
    rw [hsum0, mul_zero, zero_div] at hle
    rwa [sinr_singleUserMRT_zero_col H P σsq hH]
  · rw [sinr_singleUserMRT_eq H hP hH]; exact sinr_singleUser_le H W hσ hW

/-- MRT maximizes single-user achievable rate among all beamformers with `‖W‖_F² ≤ P`. -/
theorem achievableRate_le_achievableRate_singleUserMRT {N : ℕ} (H W : Matrix (Fin N) (Fin 1) ℂ)
    {P σsq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) (hW : frobeniusNormSq W ≤ P) :
    achievableRate H W σsq 0 ≤
      achievableRate H (singleUserMRT P (fun n ↦ H n 0)) σsq 0 := by
  rw [achievableRate_def, achievableRate_def]
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith [sinr_nonneg H W (le_of_lt hσ) 0])
    (by linarith [sinr_le_sinr_singleUserMRT H W hP hσ hW])

/-! ### 2. Large-Timescale Optimal PA Positions (Eq. 15) -/

/-- Optimal large-timescale PA `x`-position `x_n^∘ = min(max(X, D_n/2), S_x - D_n/2)` (Eq. 15). -/
def singleUserLargeOpt {N : ℕ} (g : PassGeometry N 1) (n : Fin N) : ℝ :=
  min (max (g.userPos 0 0) (g.smallLength n / 2)) (g.sx - g.smallLength n / 2)

theorem singleUserLargeOpt_def {N : ℕ} (g : PassGeometry N 1) (n : Fin N) :
    singleUserLargeOpt g n =
      min (max (g.userPos 0 0) (g.smallLength n / 2)) (g.sx - g.smallLength n / 2) := by
  rw [singleUserLargeOpt]

/-- `singleUserLargeOpt g n` belongs to the large-scale feasible interval `X_n^∘`. -/
theorem singleUserLargeOpt_mem_largeRegion {N : ℕ} {g : PassGeometry N 1} (hg : g.IsValid)
    (n : Fin N) : singleUserLargeOpt g n ∈ largeRegion g n := by
  rw [PassGeometry.isValid_def] at hg
  have hn := hg.2.2.2.1 n
  rw [singleUserLargeOpt_def, mem_largeRegion_iff]
  exact ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩

private theorem sq_sub_clamp_le {a b u t : ℝ} (hab : a ≤ b) (ht : a ≤ t ∧ t ≤ b) :
    (min (max u a) b - u) ^ 2 ≤ (t - u) ^ 2 := by
  rcases lt_or_ge u a with hua | hau
  · rw [max_eq_right (le_of_lt hua), min_eq_left hab]
    exact sq_le_sq' (by linarith [ht.1]) (by linarith [ht.1])
  · rcases le_or_gt u b with hub | hbu
    · rw [max_eq_left hau, min_eq_left hub, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
    · rw [max_eq_left hau, min_eq_right (le_of_lt hbu)]
      have hsq : (u - b) ^ 2 ≤ (u - t) ^ 2 := sq_le_sq' (by linarith [ht.2]) (by linarith [ht.2])
      linarith

private theorem sq_sub_clamp_lt {a b u t : ℝ} (hab : a ≤ b) (ht : a ≤ t ∧ t ≤ b)
    (hne : t ≠ min (max u a) b) : (min (max u a) b - u) ^ 2 < (t - u) ^ 2 := by
  rcases lt_or_ge u a with hua | hau
  · rw [max_eq_right (le_of_lt hua), min_eq_left hab] at hne ⊢
    have : a < t := lt_of_le_of_ne ht.1 hne.symm
    nlinarith
  · rcases le_or_gt u b with hub | hbu
    · rw [max_eq_left hau, min_eq_left hub] at hne ⊢
      rw [sub_self, zero_pow two_ne_zero]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    · rw [max_eq_left hau, min_eq_right (le_of_lt hbu)] at hne ⊢
      have : t < b := lt_of_le_of_ne ht.2 hne
      nlinarith

/-- `singleUserLargeOpt g n` minimizes Euclidean PA-to-user distance over `largeRegion g n`. -/
theorem distToUser_singleUserLargeOpt_le {N : ℕ} {g : PassGeometry N 1} (hg : g.IsValid)
    (x₀ : Fin N → ℝ) (n : Fin N) {t : ℝ} (ht : t ∈ largeRegion g n) :
    distToUser g (Function.update x₀ n (singleUserLargeOpt g n)) 0 n ≤
      distToUser g (Function.update x₀ n t) 0 n := by
  rw [PassGeometry.isValid_def] at hg; rw [mem_largeRegion_iff] at ht
  have hlen : g.smallLength n / 2 ≤ g.sx - g.smallLength n / 2 := by
    linarith only [(hg.2.2.2.1 n).2]
  refine le_of_sq_le_sq ?_ (distToUser_nonneg _ _ _ _)
  rw [distToUser_sq, distToUser_sq]; simp only [Function.update_self]; rw [singleUserLargeOpt_def]
  linarith [sq_sub_clamp_le (u := g.userPos 0 0) hlen ht]

/-- `singleUserLargeOpt g` minimizes Euclidean PA-to-user distance at coordinate `n` against any
feasible `x₀` satisfying `x₀ n ∈ largeRegion g n`. -/
theorem distToUser_singleUserLargeOpt_le_any {N : ℕ} {g : PassGeometry N 1} (hg : g.IsValid)
    (x₀ : Fin N → ℝ) (n : Fin N) (hx₀ : x₀ n ∈ largeRegion g n) :
    distToUser g (singleUserLargeOpt g) 0 n ≤ distToUser g x₀ 0 n := by
  have h := distToUser_singleUserLargeOpt_le hg x₀ n hx₀
  rw [Function.update_eq_self] at h
  rwa [show distToUser g (singleUserLargeOpt g) 0 n =
    distToUser g (Function.update x₀ n (singleUserLargeOpt g n)) 0 n from by
    rw [distToUser_def, distToUser_def, paPos_def, paPos_def, Function.update_self]]

/-- Strict distance minimality of `singleUserLargeOpt g n` for `t ≠ singleUserLargeOpt g n`. -/
theorem distToUser_singleUserLargeOpt_lt {N : ℕ} {g : PassGeometry N 1} (hg : g.IsValid)
    (x₀ : Fin N → ℝ) (n : Fin N) {t : ℝ} (ht : t ∈ largeRegion g n)
    (hne : t ≠ singleUserLargeOpt g n) :
    distToUser g (Function.update x₀ n (singleUserLargeOpt g n)) 0 n <
      distToUser g (Function.update x₀ n t) 0 n := by
  rw [PassGeometry.isValid_def] at hg; rw [mem_largeRegion_iff] at ht
  have hlen : g.smallLength n / 2 ≤ g.sx - g.smallLength n / 2 := by
    linarith only [(hg.2.2.2.1 n).2]
  refine lt_of_pow_lt_pow_left₀ 2 (distToUser_nonneg _ _ _ _) ?_
  rw [distToUser_sq, distToUser_sq]; simp only [Function.update_self]
  rw [singleUserLargeOpt_def] at hne ⊢
  linarith [sq_sub_clamp_lt (u := g.userPos 0 0) hlen ht hne]

/-- Path-loss gain `β₀ d_n^{-α}` for single-user PA `n`. -/
def pathLossGain {N : ℕ} (g : PassGeometry N 1) (p : ChannelParams N 1) (x₀ : Fin N → ℝ)
    (n : Fin N) : ℝ :=
  p.refGain * distToUser g x₀ 0 n ^ (-p.pathLossExp)

theorem pathLossGain_def {N : ℕ} (g : PassGeometry N 1) (p : ChannelParams N 1) (x₀ : Fin N → ℝ)
    (n : Fin N) :
    pathLossGain g p x₀ n = p.refGain * distToUser g x₀ 0 n ^ (-p.pathLossExp) := by
  rw [pathLossGain]

/-- Expected base-channel power `ρ_n² β₀ d_n^{-α}` combining LoS and NLoS path variances. -/
def nlosAndLosBasePower {N : ℕ} (g : PassGeometry N 1) (p : ChannelParams N 1) (x₀ : Fin N → ℝ)
    (n : Fin N) : ℝ :=
  p.powerScale n ^ 2 * (p.refGain * distToUser g x₀ 0 n ^ (-p.pathLossExp))

theorem nlosAndLosBasePower_def {N : ℕ} (g : PassGeometry N 1) (p : ChannelParams N 1)
    (x₀ : Fin N → ℝ) (n : Fin N) :
    nlosAndLosBasePower g p x₀ n =
      p.powerScale n ^ 2 * (p.refGain * distToUser g x₀ 0 n ^ (-p.pathLossExp)) := by
  rw [nlosAndLosBasePower]

private theorem distToUser_pos_of_transverse_pos {N : ℕ} (g : PassGeometry N 1) (x₀ : Fin N → ℝ)
    (n : Fin N) (hc : 0 < (g.yCoord n - g.userPos 0 1) ^ 2 + (g.height - g.userPos 0 2) ^ 2) :
    0 < distToUser g x₀ 0 n := by
  have hsq : 0 < distToUser g x₀ 0 n ^ 2 := by
    rw [distToUser_sq]; linarith [sq_nonneg (x₀ n - g.userPos 0 0)]
  exact lt_of_pow_lt_pow_left₀ 2 (distToUser_nonneg g x₀ 0 n) (by simpa using hsq)

/-- `singleUserLargeOpt g n` maximizes the path-loss gain `β₀ d_n^{-α}` over `largeRegion g n`
whenever the transverse distance `(y_n - Y₀)² + (h - Z₀)²` is positive. -/
theorem pathLossGain_singleUserLargeOpt_ge {N : ℕ} {g : PassGeometry N 1} (hg : g.IsValid)
    (p : ChannelParams N 1) (hβ : 0 ≤ p.refGain) (hα : 0 < p.pathLossExp)
    (x₀ : Fin N → ℝ) (n : Fin N)
    (hc : 0 < (g.yCoord n - g.userPos 0 1) ^ 2 + (g.height - g.userPos 0 2) ^ 2)
    {t : ℝ} (ht : t ∈ largeRegion g n) :
    pathLossGain g p (Function.update x₀ n t) n ≤
      pathLossGain g p (Function.update x₀ n (singleUserLargeOpt g n)) n := by
  rw [pathLossGain_def, pathLossGain_def]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (distToUser_pos_of_transverse_pos g _ n hc)
      (distToUser_singleUserLargeOpt_le hg x₀ n ht) (by linarith)) hβ

/-- `singleUserLargeOpt g n` maximizes `nlosAndLosBasePower` over `largeRegion g n`. -/
theorem nlosAndLosBasePower_singleUserLargeOpt_ge {N : ℕ} {g : PassGeometry N 1}
    (hg : g.IsValid) {p : ChannelParams N 1} (hp : p.IsValid) (x₀ : Fin N → ℝ) (n : Fin N)
    (hc : 0 < (g.yCoord n - g.userPos 0 1) ^ 2 + (g.height - g.userPos 0 2) ^ 2)
    {t : ℝ} (ht : t ∈ largeRegion g n) :
    nlosAndLosBasePower g p (Function.update x₀ n t) n ≤
      nlosAndLosBasePower g p (Function.update x₀ n (singleUserLargeOpt g n)) n := by
  rw [ChannelParams.isValid_def] at hp; rw [nlosAndLosBasePower_def, nlosAndLosBasePower_def]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simpa [pathLossGain_def] using
    pathLossGain_singleUserLargeOpt_ge hg p (le_of_lt hp.2.2.1) hp.2.2.2.1 x₀ n hc ht

/-! ### 3. Channel Gain Expansion (Eq. 16 and Eqs. 17a--17f) -/

/-- Per-PA instantaneous channel gain `G_n(x_n) = |h_{k,n}(x_n)|²`. -/
def channelGain {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) (xn : ℝ) : ℝ :=
  ‖userChannel p r x₀ (Function.update x₀ n xn) k n‖ ^ 2

theorem channelGain_def {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) (xn : ℝ) :
    channelGain p r x₀ k n xn = ‖userChannel p r x₀ (Function.update x₀ n xn) k n‖ ^ 2 := by
  rw [channelGain]

theorem channelGain_nonneg {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) (xn : ℝ) :
    0 ≤ channelGain p r x₀ k n xn := by
  rw [channelGain_def]; exact sq_nonneg _

/-- Explicit expression for `channelGain` in terms of `waveguideResp` and `phaseVec`. -/
theorem channelGain_eq_normSq_waveguide_sum {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) (xn : ℝ) :
    channelGain p r x₀ k n xn =
      ‖waveguideResp p n xn *
        ∑ l : Fin (p.numPaths k n),
          star (r.pathResp k n l) * phaseVec p r x₀ k n xn l‖ ^ 2 := by
  rw [channelGain_def, userChannel_apply, Function.update_self]

theorem channelGain_apply_eq {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    channelGain p r x₀ k n (x n) = ‖userChannel p r x₀ x k n‖ ^ 2 := by
  rw [channelGain_eq_normSq_waveguide_sum, userChannel_apply]

/-- Decomposition `‖h_k(x)‖₂² = ∑_n G_n(x_n)`. -/
theorem sum_channelGain_eq_normSq {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (k : Fin K) :
    ∑ n : Fin N, channelGain p r x₀ k n (x n) = ∑ n : Fin N, ‖userChannel p r x₀ x k n‖ ^ 2 :=
  Finset.sum_congr rfl fun n _ ↦ channelGain_apply_eq p r x₀ x k n

/-- Constant term `A_n = ρ_n² ∑_l |b_n^l|²` in Eq. (17a). -/
def gainConstA {N K : ℕ} [NeZero K] (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (n : Fin N) : ℝ :=
  p.powerScale n ^ 2 * ∑ l : Fin (p.numPaths 0 n), ‖r.pathResp 0 n l‖ ^ 2

theorem gainConstA_def {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (n : Fin N) :
    gainConstA p r n =
      p.powerScale n ^ 2 * ∑ l : Fin (p.numPaths 0 n), ‖r.pathResp 0 n l‖ ^ 2 := by
  rw [gainConstA]

/-- Path cross-product `b_n^{i,j} = b_n^i (b_n^j)^*` in Eq. (17b). -/
def pathCross {N K : ℕ} [NeZero K] {L : Fin K → Fin N → ℕ} (r : PathRealization N K L)
    (n : Fin N) (i j : Fin (L 0 n)) : ℂ :=
  r.pathResp 0 n i * star (r.pathResp 0 n j)

theorem pathCross_def {N K : ℕ} [NeZero K] {L : Fin K → Fin N → ℕ} (r : PathRealization N K L)
    (n : Fin N) (i j : Fin (L 0 n)) :
    pathCross r n i j = r.pathResp 0 n i * star (r.pathResp 0 n j) := by
  rw [pathCross]

/-- Virtual AoD `ϑ_n^l = cos θ_n^l` in Eq. (17e). -/
def virtAoD {N K : ℕ} [NeZero K] {L : Fin K → Fin N → ℕ} (r : PathRealization N K L)
    (n : Fin N) (l : Fin (L 0 n)) : ℝ :=
  Real.cos (r.aod 0 n l)

theorem virtAoD_def {N K : ℕ} [NeZero K] {L : Fin K → Fin N → ℕ} (r : PathRealization N K L)
    (n : Fin N) (l : Fin (L 0 n)) :
    virtAoD r n l = Real.cos (r.aod 0 n l) := by
  rw [virtAoD]

/-- Virtual AoD difference `ϑ_n^{i,j} = ϑ_n^j - ϑ_n^i` in Eq. (17f). -/
def virtAoDDiff {N K : ℕ} [NeZero K] {L : Fin K → Fin N → ℕ} (r : PathRealization N K L)
    (n : Fin N) (i j : Fin (L 0 n)) : ℝ :=
  virtAoD r n j - virtAoD r n i

theorem virtAoDDiff_def {N K : ℕ} [NeZero K] {L : Fin K → Fin N → ℕ}
    (r : PathRealization N K L) (n : Fin N) (i j : Fin (L 0 n)) :
    virtAoDDiff r n i j = virtAoD r n j - virtAoD r n i := by
  rw [virtAoDDiff]

theorem pathCross_conj_swap {N K : ℕ} [NeZero K] {L : Fin K → Fin N → ℕ}
    (r : PathRealization N K L) (n : Fin N) (i j : Fin (L 0 n)) :
    pathCross r n j i = star (pathCross r n i j) := by
  rw [pathCross_def, pathCross_def, star_mul, star_star, mul_comm]

theorem virtAoDDiff_swap {N K : ℕ} [NeZero K] {L : Fin K → Fin N → ℕ}
    (r : PathRealization N K L) (n : Fin N) (i j : Fin (L 0 n)) :
    virtAoDDiff r n j i = -virtAoDDiff r n i j := by
  rw [virtAoDDiff_def, virtAoDDiff_def]; ring

theorem virtAoDDiff_self {N K : ℕ} [NeZero K] {L : Fin K → Fin N → ℕ}
    (r : PathRealization N K L) (n : Fin N) (i : Fin (L 0 n)) :
    virtAoDDiff r n i i = 0 := by
  rw [virtAoDDiff_def, sub_self]

private theorem sum_symm_split {m : ℕ} (f : Fin m → Fin m → ℝ) (hsymm : ∀ i j, f j i = f i j) :
    (∑ i : Fin m, ∑ j : Fin m, f i j) =
      (∑ i : Fin m, f i i) + ∑ i : Fin m, ∑ j : Fin m with i < j, 2 * f i j := by
  have hsplit : ∀ i : Fin m, (∑ j : Fin m, f i j) =
      f i i + (∑ j ∈ Finset.univ.filter (i < ·), f i j) +
        (∑ j ∈ Finset.univ.filter (· < i), f i j) := by
    intro i
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (· = i) (f i)).symm
    have hsub : Finset.univ.filter (· ≠ i) =
        Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt.trans or_comm
    have hdisj : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) := by
      rw [Finset.disjoint_left]; intro j h1' h2'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'; exact lt_asymm h1' h2'
    have heq : (∑ j ∈ Finset.univ.filter (· = i), f i j) = f i i := by
      rw [Finset.filter_eq' Finset.univ i]; simp
    rw [h1, heq, hsub, Finset.sum_union hdisj, add_assoc]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (· < i), f i j) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [hsymm]
  rw [add_assoc, hswap, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem star_exp_I_ofReal (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

private theorem complex_mul_exp_re (z : ℂ) (φ : ℝ) :
    (z * Complex.exp (Complex.I * (φ : ℂ))).re = ‖z‖ * Real.cos (φ + Complex.arg z) := by
  conv_lhs => rw [(Complex.norm_mul_exp_arg_mul_I z).symm]
  rw [mul_assoc, ← Complex.exp_add]
  have harg : (Complex.arg z : ℂ) * Complex.I + Complex.I * (φ : ℂ) =
      ((φ + Complex.arg z : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

/-- Cosine-sum expansion of the single-user per-PA channel gain (Eq. 16). -/
theorem channelGain_eq_cos_sum {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (n : Fin N) (xn : ℝ) :
    channelGain p r x₀ 0 n xn =
      gainConstA p r n +
        p.powerScale n ^ 2 *
          ∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n) with i < j,
            2 * ‖pathCross r n i j‖ *
              Real.cos (2 * Real.pi / p.wavelength * (xn - x₀ n) * virtAoDDiff r n i j +
                Complex.arg (pathCross r n i j)) := by
  rw [channelGain_eq_normSq_waveguide_sum, norm_mul, mul_pow, norm_waveguideResp, sq_abs]
  set S : ℂ := ∑ l : Fin (p.numPaths 0 n), star (r.pathResp 0 n l) * phaseVec p r x₀ 0 n xn l
  have hS : ‖S‖ ^ 2 = (star S * S).re := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have hstar : star S = ∑ i : Fin (p.numPaths 0 n), r.pathResp 0 n i *
      Complex.exp (-Complex.I *
        ((2 * Real.pi / p.wavelength * (xn - x₀ n) * virtAoD r n i : ℝ) : ℂ)) := by
    simp only [S, star_sum, star_mul, star_star, phaseVec_apply, virtAoD_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (star _), star_exp_I_ofReal]
  have hprod : (star S * S).re = ∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n),
      (pathCross r n i j * Complex.exp (Complex.I *
        ((2 * Real.pi / p.wavelength * (xn - x₀ n) * virtAoDDiff r n i j : ℝ) : ℂ))).re := by
    rw [hstar, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pathCross_def, phaseVec_apply, virtAoDDiff_def]
    simp_rw [virtAoD_def]; congr 1
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_sub]; ring
  let f : Fin (p.numPaths 0 n) → Fin (p.numPaths 0 n) → ℝ := fun i j ↦
    (pathCross r n i j * Complex.exp (Complex.I *
      ((2 * Real.pi / p.wavelength * (xn - x₀ n) * virtAoDDiff r n i j : ℝ) : ℂ))).re
  have hsymm : ∀ i j, f j i = f i j := by
    intro i j; dsimp only [f]; rw [pathCross_conj_swap, virtAoDDiff_swap]
    have hst : star (pathCross r n i j) * Complex.exp (Complex.I *
        ((2 * Real.pi / p.wavelength * (xn - x₀ n) * (-virtAoDDiff r n i j) : ℝ) : ℂ)) =
        star (pathCross r n i j * Complex.exp (Complex.I *
          ((2 * Real.pi / p.wavelength * (xn - x₀ n) * virtAoDDiff r n i j : ℝ) : ℂ))) := by
      rw [star_mul, star_exp_I_ofReal, mul_comm (star _)]; congr 1; push_cast; ring_nf
    rw [hst, Complex.star_def, Complex.conj_re]
  have hdiag : ∀ i, f i i = ‖r.pathResp 0 n i‖ ^ 2 := by
    intro i; dsimp only [f]
    rw [virtAoDDiff_self, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      pathCross_def, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have hf_cos : ∀ i j, f i j = ‖pathCross r n i j‖ *
      Real.cos (2 * Real.pi / p.wavelength * (xn - x₀ n) * virtAoDDiff r n i j +
        Complex.arg (pathCross r n i j)) := fun i j ↦ complex_mul_exp_re _ _
  rw [hS, hprod, sum_symm_split f hsymm]; simp_rw [hdiag, hf_cos, ← mul_assoc]
  rw [gainConstA_def, mul_add]

/-! ### 4. One-Path Case (Eq. 18) -/

/-- In the one-path case `L_n = 1`, `channelGain` is independent of `x_n` (Eq. 18). -/
theorem channelGain_onePath {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (n : Fin N)
    (hL : p.numPaths 0 n = 1) (xn : ℝ) :
    channelGain p r x₀ 0 n xn =
      p.powerScale n ^ 2 * ‖r.pathResp 0 n ⟨0, hL ▸ Nat.zero_lt_one⟩‖ ^ 2 := by
  rw [channelGain_eq_cos_sum]
  have hsum_zero :
      (∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n) with i < j,
        2 * ‖pathCross r n i j‖ *
          Real.cos (2 * Real.pi / p.wavelength * (xn - x₀ n) * virtAoDDiff r n i j +
            Complex.arg (pathCross r n i j))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have : (i : ℕ) < (j : ℕ) := hj.2
    omega
  rw [hsum_zero, mul_zero, add_zero, gainConstA_def]
  congr 1
  have h1 : ∀ l : Fin (p.numPaths 0 n), l = ⟨0, hL ▸ Nat.zero_lt_one⟩ := fun l ↦ by ext; omega
  rw [Finset.sum_eq_single ⟨0, hL ▸ Nat.zero_lt_one⟩]
  · intro l _ hl; exact absurd (h1 l) hl
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem channelGain_onePath_eq_const {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (n : Fin N)
    (hL : p.numPaths 0 n = 1) (xn : ℝ) :
    channelGain p r x₀ 0 n xn = channelGain p r x₀ 0 n (x₀ n) := by
  rw [channelGain_onePath p r x₀ n hL xn, channelGain_onePath p r x₀ n hL (x₀ n)]

/-- One-path pure-LoS specialization `G_n = ρ_n² β₀ d_n^{-α}` (Eq. 18). -/
theorem channelGain_onePath_pureLoS {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (n : Fin N)
    (hL : p.numPaths 0 n = 1)
    (hpure : ‖r.pathResp 0 n ⟨0, hL ▸ Nat.zero_lt_one⟩‖ ^ 2 =
      p.refGain * distToUser g x₀ 0 n ^ (-p.pathLossExp))
    (xn : ℝ) :
    channelGain p r x₀ 0 n xn =
      p.powerScale n ^ 2 * (p.refGain * distToUser g x₀ 0 n ^ (-p.pathLossExp)) := by
  rw [channelGain_onePath p r x₀ n hL xn, hpure]

/-- In the one-path case, `x_n^∘` maximizes `channelGain` over `smallRegion g x₀ n`. -/
theorem channelGain_onePath_max {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (n : Fin N)
    (hL : p.numPaths 0 n = 1) (hD : 0 ≤ g.smallLength n) :
    x₀ n ∈ smallRegion g x₀ n ∧
      ∀ xn ∈ smallRegion g x₀ n,
        channelGain p r x₀ 0 n xn ≤ channelGain p r x₀ 0 n (x₀ n) := by
  refine ⟨?_, fun xn _ ↦ le_of_eq (channelGain_onePath_eq_const p r x₀ n hL xn)⟩
  rw [mem_smallRegion_iff]; exact ⟨by linarith, by linarith⟩

/-! ### 5. Parallel Search and Algorithm 1 (Eqs. 33--34 and Algorithm 1) -/

/-- Discretized candidate set `S_n` of `Q_n` grid points inside `X_n` (Eq. 33). -/
def smallGrid {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) (Q : Fin N → ℕ)
    (n : Fin N) : Finset ℝ :=
  (Finset.range (Q n)).image fun (q : ℕ) ↦
    x₀ n - g.smallLength n / 2 + g.smallLength n / ((Q n : ℝ) - 1) * (q : ℝ)

theorem smallGrid_def {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) (Q : Fin N → ℕ)
    (n : Fin N) :
    smallGrid g x₀ Q n =
      (Finset.range (Q n)).image fun (q : ℕ) ↦
        x₀ n - g.smallLength n / 2 + g.smallLength n / ((Q n : ℝ) - 1) * (q : ℝ) := by
  rw [smallGrid]

theorem mem_smallGrid_iff {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) (Q : Fin N → ℕ)
    (n : Fin N) (t : ℝ) :
    t ∈ smallGrid g x₀ Q n ↔
      ∃ q < Q n,
        x₀ n - g.smallLength n / 2 + g.smallLength n / ((Q n : ℝ) - 1) * (q : ℝ) = t := by
  rw [smallGrid_def, Finset.mem_image]; simp only [Finset.mem_range]

theorem smallGrid_nonempty {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) (Q : Fin N → ℕ)
    {n : Fin N} (hQ : 1 ≤ Q n) : (smallGrid g x₀ Q n).Nonempty := by
  rw [smallGrid_def]; exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hQ)⟩

/-- Every grid point in `S_n` lies inside `smallRegion g x₀ n` (`2 ≤ Q_n`, `0 ≤ D_n`). -/
theorem smallGrid_subset_smallRegion {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (Q : Fin N → ℕ) {n : Fin N} (hQ : 2 ≤ Q n) (hD : 0 ≤ g.smallLength n) {t : ℝ}
    (ht : t ∈ smallGrid g x₀ Q n) : t ∈ smallRegion g x₀ n := by
  rw [mem_smallGrid_iff] at ht
  rcases ht with ⟨q, hq, rfl⟩
  rw [mem_smallRegion_iff]
  have hQ_pos : (0 : ℝ) < (Q n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Q n : ℝ) := by exact_mod_cast hQ
    linarith
  have hq_le : (q : ℝ) ≤ (Q n : ℝ) - 1 := by
    have hq2 : (q : ℝ) ≤ ((Q n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_pred_of_lt hq
    rwa [Nat.cast_sub (by omega : 1 ≤ Q n), Nat.cast_one] at hq2
  have h0 : 0 ≤ g.smallLength n / ((Q n : ℝ) - 1) * (q : ℝ) := by positivity
  have h1 : g.smallLength n / ((Q n : ℝ) - 1) * (q : ℝ) ≤ g.smallLength n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hQ_pos]; exact mul_le_mul_of_nonneg_left hq_le hD
  exact ⟨by linarith, by linarith⟩

/-- Parallel small-timescale PA position maximizing `G_n` over `S_n` (Eq. 34). -/
def parallelSearchSmallPos {N K : ℕ} [NeZero K] (g : PassGeometry N K) (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (Q : Fin N → ℕ) (n : Fin N) : ℝ :=
  if h : (smallGrid g x₀ Q n).Nonempty then
    Classical.choose (Finset.exists_max_image (smallGrid g x₀ Q n) (channelGain p r x₀ 0 n) h)
  else x₀ n

theorem parallelSearchSmallPos_def {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ)
    (Q : Fin N → ℕ) (n : Fin N) :
    parallelSearchSmallPos g p r x₀ Q n =
      if h : (smallGrid g x₀ Q n).Nonempty then
        Classical.choose (Finset.exists_max_image (smallGrid g x₀ Q n) (channelGain p r x₀ 0 n) h)
      else x₀ n := by
  rw [parallelSearchSmallPos]

theorem parallelSearchSmallPos_mem_smallGrid {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ)
    (Q : Fin N → ℕ) {n : Fin N} (hQ : 1 ≤ Q n) :
    parallelSearchSmallPos g p r x₀ Q n ∈ smallGrid g x₀ Q n := by
  have hne := smallGrid_nonempty g x₀ Q hQ
  rw [parallelSearchSmallPos_def, dite_eq_left hne]
  exact (Classical.choose_spec
    (Finset.exists_max_image (smallGrid g x₀ Q n) (channelGain p r x₀ 0 n) hne)).1

theorem parallelSearchSmallPos_mem_smallRegion {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ)
    (Q : Fin N → ℕ) {n : Fin N} (hQ : 2 ≤ Q n) (hD : 0 ≤ g.smallLength n) :
    parallelSearchSmallPos g p r x₀ Q n ∈ smallRegion g x₀ n :=
  smallGrid_subset_smallRegion g x₀ Q hQ hD
    (parallelSearchSmallPos_mem_smallGrid g p r x₀ Q (by omega))

theorem channelGain_le_parallelSearchSmallPos {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ)
    (Q : Fin N → ℕ) {n : Fin N} (hQ : 1 ≤ Q n) {t : ℝ} (ht : t ∈ smallGrid g x₀ Q n) :
    channelGain p r x₀ 0 n t ≤
      channelGain p r x₀ 0 n (parallelSearchSmallPos g p r x₀ Q n) := by
  have hne := smallGrid_nonempty g x₀ Q hQ
  rw [parallelSearchSmallPos_def, dite_eq_left hne]
  exact (Classical.choose_spec
    (Finset.exists_max_image (smallGrid g x₀ Q n) (channelGain p r x₀ 0 n) hne)).2 t ht

/-- Choosing `parallelSearchSmallPos` per PA maximizes the total channel gain over all
grid-feasible position vectors `x` with `∀ n, x n ∈ S_n` (Eq. 34). -/
theorem parallelSearch_maximizes_sum_channelGain {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ)
    (Q : Fin N → ℕ) (hQ : ∀ n, 1 ≤ Q n) {x : Fin N → ℝ} (hx : ∀ n, x n ∈ smallGrid g x₀ Q n) :
    ∑ n : Fin N, channelGain p r x₀ 0 n (x n) ≤
      ∑ n : Fin N, channelGain p r x₀ 0 n (parallelSearchSmallPos g p r x₀ Q n) :=
  Finset.sum_le_sum fun n _ ↦ channelGain_le_parallelSearchSmallPos g p r x₀ Q (hQ n) (hx n)

/-- Overall single-user algorithm (Algorithm 1): computes `x^∘` via Eq. (15), `x` via parallel
grid search (Eq. 34), and `w` via MRT (Eq. 13). -/
def singleUserAlg1 {N : ℕ} (g : PassGeometry N 1) (p : ChannelParams N 1)
    (r : PathRealization N 1 p.numPaths) (P : ℝ) (Q : Fin N → ℕ) :
    (Fin N → ℝ) × Matrix (Fin N) (Fin 1) ℂ :=
  let x₀ := singleUserLargeOpt g
  let x := parallelSearchSmallPos g p r x₀ Q
  let w := singleUserMRT P (userChannel p r x₀ x 0)
  (x, w)

theorem singleUserAlg1_def {N : ℕ} (g : PassGeometry N 1) (p : ChannelParams N 1)
    (r : PathRealization N 1 p.numPaths) (P : ℝ) (Q : Fin N → ℕ) :
    singleUserAlg1 g p r P Q =
      (parallelSearchSmallPos g p r (singleUserLargeOpt g) Q,
        singleUserMRT P (userChannel p r (singleUserLargeOpt g)
          (parallelSearchSmallPos g p r (singleUserLargeOpt g) Q) 0)) := by
  rw [singleUserAlg1]

/-- Feasibility of the positions and beamformer returned by Algorithm 1. -/
theorem singleUserAlg1_feasible {N : ℕ} {g : PassGeometry N 1} (hg : g.IsValid)
    (p : ChannelParams N 1) (r : PathRealization N 1 p.numPaths) {P : ℝ} (hP : 0 ≤ P)
    (Q : Fin N → ℕ) (hQ : ∀ n, 2 ≤ Q n) :
    let res := singleUserAlg1 g p r P Q
    let x₀ := singleUserLargeOpt g
    (∀ n, x₀ n ∈ largeRegion g n) ∧
      (∀ n, res.1 n ∈ smallGrid g x₀ Q n) ∧
      (∀ n, res.1 n ∈ smallRegion g x₀ n) ∧
      (∀ n, res.1 n ∈ Set.Icc 0 g.sx) ∧
      frobeniusNormSq res.2 ≤ P := by
  have hg' := hg
  rw [PassGeometry.isValid_def] at hg'
  rw [singleUserAlg1_def]
  refine ⟨fun n ↦ singleUserLargeOpt_mem_largeRegion hg n,
    fun n ↦ parallelSearchSmallPos_mem_smallGrid g p r _ Q (by have := hQ n; omega),
    fun n ↦ parallelSearchSmallPos_mem_smallRegion g p r _ Q (hQ n) (hg'.2.2.2.1 n).1,
    fun n ↦ smallRegion_subset_waveguide g (singleUserLargeOpt_mem_largeRegion hg n)
      (parallelSearchSmallPos_mem_smallRegion g p r _ Q (hQ n) (hg'.2.2.2.1 n).1),
    frobeniusNormSq_singleUserMRT_le hP _⟩

/-- Algorithm 1 jointly maximizes single-user SINR and achievable rate over all grid-feasible
small-timescale positions `y n ∈ S_n` and power-feasible beamformers `‖W‖_F² ≤ P`. -/
theorem singleUserAlg1_optimal {N : ℕ} (g : PassGeometry N 1)
    (p : ChannelParams N 1) (r : PathRealization N 1 p.numPaths) {P σsq : ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σsq) (Q : Fin N → ℕ) (hQ : ∀ n, 2 ≤ Q n)
    {y : Fin N → ℝ} (hy : ∀ n, y n ∈ smallGrid g (singleUserLargeOpt g) Q n)
    {W : Matrix (Fin N) (Fin 1) ℂ} (hW : frobeniusNormSq W ≤ P) :
    let res := singleUserAlg1 g p r P Q
    let x₀ := singleUserLargeOpt g
    sinr (channelMatrix p r x₀ y) W σsq 0 ≤
        sinr (channelMatrix p r x₀ res.1) res.2 σsq 0 ∧
      achievableRate (channelMatrix p r x₀ y) W σsq 0 ≤
        achievableRate (channelMatrix p r x₀ res.1) res.2 σsq 0 := by
  rw [singleUserAlg1_def]
  set x₀ := singleUserLargeOpt g
  set x := parallelSearchSmallPos g p r x₀ Q
  set w := singleUserMRT P (userChannel p r x₀ x 0)
  have hgain_le :
      (∑ n : Fin N, ‖channelMatrix p r x₀ y n 0‖ ^ 2) ≤
        ∑ n : Fin N, ‖channelMatrix p r x₀ x n 0‖ ^ 2 := by
    simp only [channelMatrix_apply, ← channelGain_apply_eq]
    exact parallelSearch_maximizes_sum_channelGain g p r x₀ Q
      (fun n ↦ by have := hQ n; omega) hy
  have hsinr_le :
      sinr (channelMatrix p r x₀ y) W σsq 0 ≤ sinr (channelMatrix p r x₀ x) w σsq 0 := by
    have h1 := sinr_singleUser_le (channelMatrix p r x₀ y) W hσ hW
    have h2 :
        P * (∑ n : Fin N, ‖channelMatrix p r x₀ y n 0‖ ^ 2) / σsq ≤
          P * (∑ n : Fin N, ‖channelMatrix p r x₀ x n 0‖ ^ 2) / σsq :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgain_le hP) (le_of_lt hσ)
    have h3 :
        P * (∑ n : Fin N, ‖channelMatrix p r x₀ x n 0‖ ^ 2) / σsq =
          sinr (channelMatrix p r x₀ x) w σsq 0 := by
      by_cases hH : (fun n ↦ channelMatrix p r x₀ x n 0) = 0
      · have hsum0 : (∑ n : Fin N, ‖channelMatrix p r x₀ x n 0‖ ^ 2) = 0 := by
          simp only [congrFun hH, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
            Finset.sum_const_zero]
        have hmrt0 := sinr_singleUserMRT_zero_col (channelMatrix p r x₀ x) P σsq hH
        have hcol : (fun n ↦ channelMatrix p r x₀ x n 0) = userChannel p r x₀ x 0 := by
          funext n; simp [channelMatrix_apply]
        rw [hcol] at hmrt0
        rw [hsum0, mul_zero, zero_div, hmrt0]
      · have hcol : (fun n ↦ channelMatrix p r x₀ x n 0) = userChannel p r x₀ x 0 := by
          funext n; simp [channelMatrix_apply]
        have hmrt := sinr_singleUserMRT_eq (channelMatrix p r x₀ x) (σsq := σsq) hP hH
        rw [hcol] at hmrt
        exact hmrt.symm
    exact h1.trans (h2.trans_eq h3)
  refine ⟨hsinr_le, ?_⟩
  rw [achievableRate_def, achievableRate_def]
  exact Real.logb_le_logb_of_le (by norm_num)
    (by linarith [sinr_nonneg (channelMatrix p r x₀ y) W (le_of_lt hσ) 0]) (by linarith)

end Papers.arxiv_2610_30670

end
