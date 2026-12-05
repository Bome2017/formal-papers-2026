module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, "Sharp Capacity Estimates
   and Volume Growth for Fractional Sobolev Spaces", arXiv:2610.24752,
   https://arxiv.org/abs/2610.24752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24752.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Euclidean Metric-Measure Properties on $\mathbb{R}^n$

This module establishes the metric-measure hypotheses of `arxiv-2610.24752` for Lebesgue measure
`volume` on `EuclideanSpace ℝ (Fin n)` with `[NeZero n]` under standard Lean axioms
(`Corollary 1.2`, `main.tex:404-420`; remark at `main.tex:1084-1086`; annular decay remark at
`main.tex:1710`):

* `Papers.arxiv_2610_24752.ediam_univ_euclidean_eq_top`: unboundedness `ediam univ = ⊤`.
* `Papers.arxiv_2610_24752.isDoublingMeasureWith_volume_euclidean`: doubling with constant
  `2 ^ n`.
* `Papers.arxiv_2610_24752.isReverseDoublingMeasureWith_volume_euclidean`: reverse doubling with
  constant `(2⁻¹ : ℝ≥0) ^ n`.
* `Papers.arxiv_2610_24752.hasUpperAnnularDecay_volume_euclidean`: upper `1`-annular decay with
  constant `n`.
* `Papers.arxiv_2610_24752.hasReverseAnnularDecay_volume_euclidean`: reverse `1`-annular decay
  with constant `2 ^ (n - 1)`.
* `Papers.arxiv_2610_24752.hasDyadicTail_volume_euclidean`: dyadic tail condition `(D2)` when
  `divQ (n : ℝ) (ENNReal.ofReal p) - divQ (n : ℝ) q < s`.
* `Papers.arxiv_2610_24752.dyadicSum_volume_euclidean_eq_top`: divergence `dyadicSum = ⊤` when
  `s ≤ (n : ℝ) / p - divQ (n : ℝ) q`.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

section EuclideanVolume

private noncomputable def unitBallVol (n : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)

private lemma unitBallVol_pos (n : ℕ) : 0 < unitBallVol n := by
  unfold unitBallVol
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgam : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  exact div_pos (pow_pos hpi n) hgam

private lemma volume_ball_euclidean (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    volume (ball x r) = ENNReal.ofReal r ^ n * ENNReal.ofReal (unitBallVol n) := by
  simpa [unitBallVol, Fintype.card_fin] using EuclideanSpace.volume_ball (Fin n) x r

private lemma volume_closedBall_euclidean (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    (r : ℝ) :
    volume (closedBall x r) = ENNReal.ofReal r ^ n * ENNReal.ofReal (unitBallVol n) := by
  simpa [unitBallVol, Fintype.card_fin] using EuclideanSpace.volume_closedBall (Fin n) x r

private lemma volume_ball_sub_diff_euclidean (n : ℕ) [NeZero n] (O : EuclideanSpace ℝ (Fin n))
    {r δ₁ δ₂ : ℝ} (hr : 0 < r) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ 1) :
    volume (ball O (r - δ₁ * r) \ ball O (r - δ₂ * r)) =
      ENNReal.ofReal ((1 - δ₁) ^ n - (1 - δ₂) ^ n) * volume (ball O r) := by
  have hsub : ball O (r - δ₂ * r) ⊆ ball O (r - δ₁ * r) :=
    ball_subset_ball (by nlinarith)
  have hfin : volume (ball O (r - δ₂ * r)) ≠ ⊤ := measure_ball_lt_top_of_bounded.ne
  rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet hfin]
  have h1 : volume (ball O (r - δ₁ * r)) =
      ENNReal.ofReal ((1 - δ₁) ^ n) * volume (ball O r) := by
    rw [show r - δ₁ * r = (1 - δ₁) * r by ring, volume_ball_euclidean,
      ENNReal.ofReal_mul (sub_nonneg.mpr (h12.trans h2)), mul_pow,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr (h12.trans h2)), volume_ball_euclidean, mul_assoc]
  have h2_eq : volume (ball O (r - δ₂ * r)) =
      ENNReal.ofReal ((1 - δ₂) ^ n) * volume (ball O r) := by
    rw [show r - δ₂ * r = (1 - δ₂) * r by ring, volume_ball_euclidean,
      ENNReal.ofReal_mul (sub_nonneg.mpr h2), mul_pow,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr h2), volume_ball_euclidean, mul_assoc]
  rw [h1, h2_eq, ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top_of_bounded.ne),
    ← ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.mpr h2) n)]

private lemma pow_sub_pow_eq_mul_sum (b a : ℝ) :
    ∀ n : ℕ, b ^ n - a ^ n = (b - a) * ∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul]
    have hsplit : ∑ i ∈ Finset.range n, b ^ (i + 1) * a ^ (n - (i + 1)) =
        b * ∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < n := Finset.mem_range.mp hi
      rw [pow_succ', show n - (i + 1) = n - 1 - i by omega, mul_assoc]
    rw [hsplit, mul_add, ← mul_assoc, mul_comm (b - a) b, mul_assoc,
      ← pow_sub_pow_eq_mul_sum b a n]
    ring

private lemma mul_oneSubDivQ_eq (n : ℕ) {p : ℝ} (hp : 0 < p) (q : ℝ≥0∞) :
    (n : ℝ) * oneSubDivQ p q = p * (divQ (n : ℝ) (ENNReal.ofReal p) - divQ (n : ℝ) q) := by
  have hdiv : divQ (n : ℝ) (ENNReal.ofReal p) = (n : ℝ) / p := by
    rw [divQ_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  rw [hdiv]
  by_cases hq : q = ⊤
  · subst hq
    simp only [oneSubDivQ_top, divQ_top, mul_one, sub_zero]
    rw [mul_div_cancel₀ _ hp.ne']
  · simp only [oneSubDivQ_of_ne_top hq, divQ_of_ne_top hq]
    rw [mul_sub, mul_one, mul_sub, mul_div_cancel₀ _ hp.ne']
    ring

private lemma tsum_eq_top_of_pos_le {f : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hc : 0 < c) (hf : ∀ j, c ≤ f j) :
    ∑' j : ℕ, f j = ⊤ := by
  by_contra htop
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · have hle : ⊤ ≤ ∑' j : ℕ, f j := (hf 0).trans (le_tsum (f := f) 0)
    exact htop (top_unique hle)
  · have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hc_top
    obtain ⟨N, hN⟩ := exists_nat_gt ((∑' j : ℕ, f j).toReal / c.toReal)
    have hsum : (N : ℝ≥0∞) * c ≤ ∑' j : ℕ, f j := by
      calc (N : ℝ≥0∞) * c = ∑ _ ∈ Finset.range N, c := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range N, f j := Finset.sum_le_sum fun j _ ↦ hf j
        _ ≤ ∑' j : ℕ, f j := sum_le_tsum _
    have hreal := ENNReal.toReal_mono htop hsum
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
    have hlt := (div_lt_iff₀ hc_pos).mp hN
    linarith

/-- Extended diameter of `EuclideanSpace ℝ (Fin n)` is `⊤` whenever `n ≠ 0`. -/
theorem ediam_univ_euclidean_eq_top (n : ℕ) [NeZero n] :
    ediam (univ : Set (EuclideanSpace ℝ (Fin n))) = ⊤ := by
  by_contra htop
  set d : ℝ := (ediam (univ : Set (EuclideanSpace ℝ (Fin n)))).toReal
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have hv : 0 < ‖v‖ := by
    rw [norm_pos_iff]
    intro h0
    have h0' : (WithLp.ofLp v) ⟨0, NeZero.pos n⟩ = 0 := by simp [h0]
    simp [v] at h0'
  let c : ℝ := (d + 1) / ‖v‖
  have hdist : dist (0 : EuclideanSpace ℝ (Fin n)) (c • v) = d + 1 := by
    rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ hv.ne']
  have hle : ENNReal.ofReal (d + 1) ≤ ediam (univ : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← hdist, ← edist_dist]
    exact Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _)
  have hle' := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_ofReal (by positivity)] at hle'
  linarith

/-- Lebesgue measure on `EuclideanSpace ℝ (Fin n)` (`n ≠ 0`) is globally doubling with constant
`2 ^ n`. -/
theorem isDoublingMeasureWith_volume_euclidean (n : ℕ) [NeZero n] :
    IsDoublingMeasureWith ((2 : ℝ≥0) ^ n) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [isDoublingMeasureWith_iff]
  intro x r hr
  rw [volume_closedBall_euclidean, volume_closedBall_euclidean,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_pow, ENNReal.coe_pow,
    ENNReal.coe_ofNat, mul_assoc]

/-- Lebesgue measure on `EuclideanSpace ℝ (Fin n)` (`n ≠ 0`) is globally reverse doubling with
constant `(2⁻¹ : ℝ≥0) ^ n`. -/
theorem isReverseDoublingMeasureWith_volume_euclidean (n : ℕ) [NeZero n] :
    IsReverseDoublingMeasureWith ((2⁻¹ : ℝ≥0) ^ n)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [isReverseDoublingMeasureWith_iff]
  refine ⟨pow_pos (by norm_num) n, pow_lt_one₀ (by norm_num) (by norm_num) (NeZero.ne n),
    fun x {r} hr _ ↦ ?_⟩
  rw [volume_ball_euclidean, volume_ball_euclidean, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat, mul_pow, ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero,
    ENNReal.coe_ofNat, ← mul_assoc, ← mul_assoc, ← mul_pow,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]

/-- Lebesgue measure on `EuclideanSpace ℝ (Fin n)` (`n ≠ 0`) satisfies the upper `1`-annular
decay property with constant `n`. -/
theorem hasUpperAnnularDecay_volume_euclidean (n : ℕ) [NeZero n]
    (O : EuclideanSpace ℝ (Fin n)) :
    HasUpperAnnularDecay (volume : Measure (EuclideanSpace ℝ (Fin n))) O 1 n := by
  rw [hasUpperAnnularDecay_iff]
  refine ⟨one_pos, Nat.one_le_cast.mpr (NeZero.pos n), fun {r δ₁ δ₂} hr h0 h12 h2 ↦ ?_⟩
  rw [volume_ball_sub_diff_euclidean n O hr h12 h2]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  let b : ℝ := 1 - δ₁
  let a : ℝ := 1 - δ₂
  have ha0 : 0 ≤ a := sub_nonneg.mpr h2
  have ha1 : a ≤ 1 := sub_le_self 1 (h0.trans h12)
  have hb0 : 0 ≤ b := sub_nonneg.mpr (h12.trans h2)
  have hb1 : b ≤ 1 := sub_le_self 1 h0
  have hba : 0 ≤ b - a := by dsimp [b, a]; linarith
  have hsum : ∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i) ≤ (n : ℝ) := by
    calc ∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i)
      _ ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
          (mul_le_mul (pow_le_one₀ hb0 hb1) (pow_le_one₀ ha0 ha1)
            (pow_nonneg ha0 _) zero_le_one).trans_eq (one_mul 1)
      _ = n := by simp
  calc (1 - δ₁) ^ n - (1 - δ₂) ^ n
    _ = b ^ n - a ^ n := rfl
    _ = (b - a) * ∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i) := pow_sub_pow_eq_mul_sum b a n
    _ ≤ (b - a) * n := mul_le_mul_of_nonneg_left hsum hba
    _ = (n : ℝ) * (δ₂ - δ₁) ^ (1 : ℝ) := by
      dsimp [b, a]; rw [Real.rpow_one]; ring

/-- Lebesgue measure on `EuclideanSpace ℝ (Fin n)` (`n ≠ 0`) satisfies the reverse `1`-annular
decay property with constant `2 ^ (n - 1)` (`main.tex:1710`). -/
theorem hasReverseAnnularDecay_volume_euclidean (n : ℕ) [NeZero n]
    (O : EuclideanSpace ℝ (Fin n)) :
    HasReverseAnnularDecay (volume : Measure (EuclideanSpace ℝ (Fin n)))
      O 1 ((2 : ℝ) ^ (n - 1)) := by
  rw [hasReverseAnnularDecay_iff]
  refine ⟨one_pos, one_le_pow₀ one_le_two, fun {r δ₁ δ₂} hr h0 h12 h2 ↦ ?_⟩
  rw [volume_ball_sub_diff_euclidean n O hr h12 (by linarith)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  let b : ℝ := 1 - δ₁
  let a : ℝ := 1 - δ₂
  have ha_half : (1 / 2 : ℝ) ≤ a := by dsimp [a]; linarith
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hba : 0 ≤ b - a := by dsimp [b, a]; linarith
  have hsum : (1 / 2 : ℝ) ^ (n - 1) ≤ ∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i) := by
    calc (1 / 2 : ℝ) ^ (n - 1)
      _ ≤ a ^ (n - 1) := pow_le_pow_left₀ (by positivity) ha_half (n - 1)
      _ = b ^ 0 * a ^ (n - 1 - 0) := by simp
      _ ≤ ∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i) :=
        Finset.single_le_sum (f := fun i ↦ b ^ i * a ^ (n - 1 - i))
          (fun i _ ↦ mul_nonneg (pow_nonneg hb0 _) (pow_nonneg ha0 _))
          (Finset.mem_range.mpr (NeZero.pos n))
  calc ((2 : ℝ) ^ (n - 1))⁻¹ * (δ₂ - δ₁) ^ (1 : ℝ)
    _ = (b - a) * (1 / 2 : ℝ) ^ (n - 1) := by
      dsimp [b, a]; rw [Real.rpow_one, ← inv_pow, one_div]; ring
    _ ≤ (b - a) * ∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i) :=
      mul_le_mul_of_nonneg_left hsum hba
    _ = (1 - δ₁) ^ n - (1 - δ₂) ^ n := (pow_sub_pow_eq_mul_sum b a n).symm

/-- Lebesgue measure on `EuclideanSpace ℝ (Fin n)` (`n ≠ 0`) satisfies the dyadic tail condition
`(D2)` (`main.tex:405, 1111-1115`) whenever `0 < p`, `ENNReal.ofReal p < q`, and
`divQ (n : ℝ) (ENNReal.ofReal p) - divQ (n : ℝ) q < s`. -/
theorem hasDyadicTail_volume_euclidean (n : ℕ) [NeZero n] (O : EuclideanSpace ℝ (Fin n))
    {s p : ℝ} {q : ℝ≥0∞} (hp : 0 < p) (hpq : ENNReal.ofReal p < q)
    (hs : divQ (n : ℝ) (ENNReal.ofReal p) - divQ (n : ℝ) q < s) :
    ∃ C_DT : ℝ, HasDyadicTail (volume : Measure (EuclideanSpace ℝ (Fin n))) O s p q C_DT := by
  let α : ℝ := oneSubDivQ p q
  have hα : 0 < α := oneSubDivQ_pos_of_lt hp hpq
  let θ : ℝ := s * p - (n : ℝ) * α
  have hθ : 0 < θ := by
    dsimp [θ, α]
    rw [mul_oneSubDivQ_eq n hp q, mul_comm s p, ← mul_sub]
    exact mul_pos hp (sub_pos.mpr hs)
  let ρ : ℝ := (2 : ℝ) ^ (-θ)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  have hρ_lt : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hθ)
  let C_DT : ℝ := (1 - ρ)⁻¹
  have hC1 : 1 ≤ C_DT :=
    (one_le_inv₀ (sub_pos.mpr hρ_lt)).mpr (sub_le_self 1 hρ_pos.le)
  refine ⟨C_DT, ?_⟩
  rw [hasDyadicTail_iff]
  refine ⟨hC1, fun {r j₀} hr _ ↦ ?_⟩
  let R₀ : ℝ := (2 : ℝ) ^ j₀ * r
  have hR₀ : 0 < R₀ := by positivity
  let base : ℝ≥0∞ :=
    ENNReal.ofReal R₀ ^ (-(s * p)) * (volume (ball O R₀)) ^ α
  have hterm : ∀ j : ℕ, j₀ ≤ j →
      ENNReal.ofReal ((2 : ℝ) ^ j * r) ^ (-(s * p)) *
          (volume (ball O ((2 : ℝ) ^ j * r))) ^ α =
        ENNReal.ofReal (ρ ^ (j - j₀)) * base := by
    intro j hj
    set k : ℕ := j - j₀
    have hjk : j = j₀ + k := (Nat.add_sub_of_le hj).symm
    have hR : (2 : ℝ) ^ j * r = (2 : ℝ) ^ k * R₀ := by
      dsimp [R₀]; rw [hjk, pow_add]; ring
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hfac1 : ENNReal.ofReal ((2 : ℝ) ^ k * R₀) ^ (-(s * p)) =
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-(s * p))) * ENNReal.ofReal R₀ ^ (-(s * p)) := by
      rw [ENNReal.ofReal_rpow_of_pos (mul_pos h2k_pos hR₀),
        Real.mul_rpow h2k_pos.le hR₀.le, ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_pos hR₀]
    have hfac2 : (volume (ball O ((2 : ℝ) ^ k * R₀))) ^ α =
        ENNReal.ofReal ((((2 : ℝ) ^ k) ^ n) ^ α) * (volume (ball O R₀)) ^ α := by
      rw [volume_ball_euclidean, ENNReal.ofReal_mul h2k_pos.le, mul_pow, mul_assoc,
        ← volume_ball_euclidean, ENNReal.mul_rpow_of_nonneg _ _ hα.le,
        ← ENNReal.ofReal_pow h2k_pos.le, ENNReal.ofReal_rpow_of_pos (pow_pos h2k_pos n)]
    have hreal_pow : ((2 : ℝ) ^ k) ^ (-(s * p)) * (((2 : ℝ) ^ k) ^ n) ^ α = ρ ^ k := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast ((2 : ℝ) ^ (k : ℝ)) n,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      have hexp : (k : ℝ) * (-(s * p)) + (k : ℝ) * (n : ℝ) * α = (-θ) * (k : ℝ) := by
        dsimp [θ]; ring
      rw [hexp, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    rw [hR, hfac1, hfac2]
    calc ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-(s * p))) * ENNReal.ofReal R₀ ^ (-(s * p)) *
          (ENNReal.ofReal ((((2 : ℝ) ^ k) ^ n) ^ α) * (volume (ball O R₀)) ^ α)
      _ = (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-(s * p))) *
            ENNReal.ofReal ((((2 : ℝ) ^ k) ^ n) ^ α)) * base := by
          dsimp [base]; ring
      _ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-(s * p)) * (((2 : ℝ) ^ k) ^ n) ^ α) * base := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (ρ ^ k) * base := by rw [hreal_pow]
  let S := {j : ℕ // j₀ ≤ j ∧ ENNReal.ofReal ((2 : ℝ) ^ j * r) ≤
    ediam (univ : Set (EuclideanSpace ℝ (Fin n)))}
  have hsum_eq :
      (∑' j : S, ENNReal.ofReal ((2 : ℝ) ^ j.1 * r) ^ (-(s * p)) *
          (volume (ball O ((2 : ℝ) ^ j.1 * r))) ^ α) =
        (∑' j : S, ENNReal.ofReal (ρ ^ (j.1 - j₀))) * base := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun j ↦ hterm j.1 j.2.1
  have hinj : Function.Injective (fun j : S ↦ j.1 - j₀) := by
    intro j₁ j₂ h
    dsimp only at h
    apply Subtype.ext
    have h1 := j₁.2.1
    have h2 := j₂.2.1
    omega
  have hsub_le : (∑' j : S, ENNReal.ofReal (ρ ^ (j.1 - j₀))) ≤
      ∑' k : ℕ, ENNReal.ofReal (ρ ^ k) :=
    tsum_comp_le_tsum_of_injective hinj (fun k ↦ ENNReal.ofReal (ρ ^ k))
  have hgeom : (∑' k : ℕ, ENNReal.ofReal (ρ ^ k)) = ENNReal.ofReal C_DT := by
    simp_rw [ENNReal.ofReal_pow hρ_pos.le]
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hρ_pos.le,
      ENNReal.ofReal_inv_of_pos (sub_pos.mpr hρ_lt)]
  rw [hsum_eq]
  exact mul_le_mul_left (hsub_le.trans_eq hgeom) base

/-- Divergence of the dyadic sum `(D1)` on `EuclideanSpace ℝ (Fin n)` (`n ≠ 0`) when
`0 < p`, `ENNReal.ofReal p < q`, and `s ≤ n / p - divQ n q` (`main.tex:1084-1086`). -/
theorem dyadicSum_volume_euclidean_eq_top (n : ℕ) [NeZero n] (O : EuclideanSpace ℝ (Fin n))
    {s p : ℝ} {q : ℝ≥0∞} (hp : 0 < p) (hpq : ENNReal.ofReal p < q)
    (hs : s ≤ (n : ℝ) / p - divQ (n : ℝ) q) :
    dyadicSum (volume : Measure (EuclideanSpace ℝ (Fin n))) O s p q = ⊤ := by
  rw [dyadicSum_def]
  let α : ℝ := oneSubDivQ p q
  have hα : 0 < α := oneSubDivQ_pos_of_lt hp hpq
  let θ : ℝ := (n : ℝ) * α - s * p
  have hθ : 0 ≤ θ := by
    have hdiv : divQ (n : ℝ) (ENNReal.ofReal p) = (n : ℝ) / p := by
      rw [divQ_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
    have hmul : (n : ℝ) * α = p * ((n : ℝ) / p - divQ (n : ℝ) q) := by
      dsimp [α]; rw [mul_oneSubDivQ_eq n hp q, hdiv]
    dsimp [θ]
    rw [hmul, sub_nonneg]
    calc s * p = p * s := mul_comm s p
      _ ≤ p * ((n : ℝ) / p - divQ (n : ℝ) q) := mul_le_mul_of_nonneg_left hs hp.le
  let c : ℝ≥0∞ := (ENNReal.ofReal (unitBallVol n)) ^ α
  have hc_pos : 0 < c := by
    dsimp [c]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (unitBallVol_pos n)) ENNReal.ofReal_ne_top
  refine tsum_eq_top_of_pos_le hc_pos fun j ↦ ?_
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ one_le_two
  have hterm : ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) ^ (-(s * p)) *
        (volume (ball O ((2 : ℝ) ^ (j + 1)))) ^ α =
      ENNReal.ofReal (((2 : ℝ) ^ (j + 1)) ^ θ) * c := by
    rw [volume_ball_euclidean, ENNReal.mul_rpow_of_nonneg _ _ hα.le,
      ← ENNReal.ofReal_pow h2_pos.le,
      ENNReal.ofReal_rpow_of_pos h2_pos,
      ENNReal.ofReal_rpow_of_pos (pow_pos h2_pos n),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [← Real.rpow_natCast (2 : ℝ) (j + 1),
      ← Real.rpow_natCast ((2 : ℝ) ^ ((j + 1 : ℕ) : ℝ)) n,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    congr 1
    dsimp [θ]; ring
  rw [hterm]
  have h1 : 1 ≤ ENNReal.ofReal (((2 : ℝ) ^ (j + 1)) ^ θ) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow h2_ge hθ)
  calc c = 1 * c := (one_mul c).symm
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (j + 1)) ^ θ) * c := mul_le_mul_left h1 c

end EuclideanVolume

section InstanceChecks

example (n : ℕ) : IsFiniteMeasureOnBounded (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  inferInstance

example (n : ℕ) : (volume : Measure (EuclideanSpace ℝ (Fin n))).IsOpenPosMeasure :=
  inferInstance

example (n : ℕ) : TauCeti.IsLengthSpace (EuclideanSpace ℝ (Fin n)) :=
  inferInstance

end InstanceChecks

end Papers.arxiv_2610_24752

end
