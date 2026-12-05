module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "The Moran--Hutchinson
   formula in semimetric spaces", arXiv:2608.16817, https://arxiv.org/abs/2608.16817v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16817.Attractor
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Power Semimetrics on $\mathbb{R}$ and Anisotropic Semimetrics on $\mathbb{R}^2$

This module formalizes the concrete semimetric spaces, ball/topology/completeness/regularity
properties, geometric doubling, Hausdorff measure and dimension scaling identities, and model
contracting similitude families from Section 6 (`\label{sec:exa}`, Examples 6.1 and 6.2) of
Kazuki Okamura, *The Moran--Hutchinson formula in semimetric spaces* (`arXiv:2608.16817v1`),
under standard Lean axioms:

- **One-dimensional power semimetric (`realPowerSemimetric`)**: $d(x, y) = |x - y|^\beta$ on
  $\mathbb{R}$ for $\beta > 0$, metric triangle inequality when $0 < \beta \le 1$, ball identity
  $B_d(x, r) = B_{\mathrm{Euc}}(x, r^{1/\beta}) = (x - r^{1/\beta}, x + r^{1/\beta})$, agreement
  with the Euclidean topology, completeness, quasi-metric triangle inequality with constant
  $\max\{1, 2^{\beta - 1}\}$, normality, strong regularity, geometric doubling, Hausdorff measure
  scaling $\mathcal{H}^r_d(A) = \mathcal{H}^{\beta r}_{\mathrm{Euc}}(A)$, Hausdorff dimension
  scaling $\dim_{\mathrm{H}, d}(A) = \beta^{-1} \dim_{\mathrm{H}}^{\mathrm{Euc}}(A)$, and the
  two-map similitude family $f_1(x) = r_1^{1/\beta} x$,
  $f_2(x) = r_2^{1/\beta} x + 1 - r_2^{1/\beta}$ in both the open-set-condition regime
  $r_1^{1/\beta} + r_2^{1/\beta} \le 1$ and the overlapping regime
  $r_1^{1/\beta} + r_2^{1/\beta} > 1$ (where $K = [0, 1]$ and
  $\dim_{\mathrm{H}, d}(K) = 1/\beta$).
- **Planar anisotropic semimetric (`planarAnisotropicSemimetric`)**:
  $d((x_1, x_2), (y_1, y_2)) = \max\{|x_1 - y_1|^{\beta_1}, |x_2 - y_2|^{\beta_2}\}$ on
  $\mathbb{R} \times \mathbb{R}$ for $\beta_1, \beta_2 > 0$, rectangular ball identity, agreement
  with the product topology, completeness, quasi-metric inequality with constant
  $\max\{1, 2^{\beta_1 - 1}, 2^{\beta_2 - 1}\}$, normality, strong regularity, geometric doubling,
  and the four-map anisotropic similitude family `planarFourMapIFS`.
-/

public section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_16817

/-! ### Elementary power, interval-image, and covering helpers -/

section Helpers

private theorem rpow_lt_iff_lt_rpow_one_div {a r β : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hβ : 0 < β) :
    a ^ β < r ↔ a < r ^ (1 / β) := by
  have hβ_inv : 0 < 1 / β := one_div_pos.mpr hβ
  constructor
  · intro h
    have h1 : (a ^ β) ^ (1 / β) < r ^ (1 / β) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg ha β) h hβ_inv
    rwa [← Real.rpow_mul ha, mul_one_div_cancel hβ.ne', Real.rpow_one] at h1
  · intro h
    have h1 : a ^ β < (r ^ (1 / β)) ^ β := Real.rpow_lt_rpow ha h hβ
    rwa [← Real.rpow_mul hr.le, one_div_mul_cancel hβ.ne', Real.rpow_one] at h1

private theorem image_affine_Ioo {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x : ℝ ↦ a * x + b) '' Ioo (0 : ℝ) 1 = Ioo b (a + b) := by
  ext y
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hy0, hy1⟩
    refine ⟨(y - b) / a, ⟨div_pos (by linarith) ha, (div_lt_one ha).mpr (by linarith)⟩, ?_⟩
    field_simp
    ring

private theorem image_affine_Icc {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x : ℝ ↦ a * x + b) '' Icc (0 : ℝ) 1 = Icc b (a + b) := by
  ext y
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hy0, hy1⟩
    refine ⟨(y - b) / a, ⟨div_nonneg (by linarith) ha.le, (div_le_one ha).mpr (by linarith)⟩, ?_⟩
    field_simp
    ring

private theorem image_mul_Ioo {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ ↦ a * x) '' Ioo (0 : ℝ) 1 = Ioo 0 a := by
  have h := image_affine_Ioo ha 0
  simpa using h

private theorem image_mul_shift_Ioo {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ ↦ a * x + 1 - a) '' Ioo (0 : ℝ) 1 = Ioo (1 - a) 1 := by
  have h := image_affine_Ioo ha (1 - a)
  have heq : (fun x : ℝ ↦ a * x + 1 - a) = fun x : ℝ ↦ a * x + (1 - a) := by
    funext x; ring
  rw [heq, h]
  ring_nf

private theorem image_mul_Icc {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ ↦ a * x) '' Icc (0 : ℝ) 1 = Icc 0 a := by
  have h := image_affine_Icc ha 0
  simpa using h

private theorem image_mul_shift_Icc {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ ↦ a * x + 1 - a) '' Icc (0 : ℝ) 1 = Icc (1 - a) 1 := by
  have h := image_affine_Icc ha (1 - a)
  have heq : (fun x : ℝ ↦ a * x + 1 - a) = fun x : ℝ ↦ a * x + (1 - a) := by
    funext x; ring
  rw [heq, h]
  ring_nf

/-- Uniform-cardinality finite covering of any open interval `(x - R, x + R)` (`R > 0`) by open
intervals of half-width `c * R` (`c > 0`), with cardinality bound independent of `x` and `R`. -/
private theorem exists_finset_Ioo_cover {c : ℝ} (hc : 0 < c) :
    ∃ M : ℕ, ∀ (x : ℝ) {R : ℝ}, 0 < R →
      ∃ s : Finset ℝ, s.card ≤ M ∧
        Ioo (x - R) (x + R) ⊆ ⋃ y ∈ s, Ioo (y - c * R) (y + c * R) := by
  let M : ℕ := Nat.ceil (2 / c) + 1
  refine ⟨M, fun x {R} hR ↦ ?_⟩
  let s : Finset ℝ := (Finset.range M).image (fun k : ℕ ↦ x + R * (-1 + (k : ℝ) * c))
  refine ⟨s, Finset.card_image_le.trans (by simp), fun w hw ↦ ?_⟩
  rcases hw with ⟨hw_lo, hw_hi⟩
  let u : ℝ := (w - x) / R
  have hu_lo : -1 < u := by
    dsimp [u]
    rw [lt_div_iff₀ hR]
    linarith
  have hu_hi : u < 1 := by
    dsimp [u]
    rw [div_lt_iff₀ hR]
    linarith
  have hu_nonneg : 0 ≤ (u + 1) / c := div_nonneg (by linarith) hc.le
  let k : ℕ := Nat.floor ((u + 1) / c)
  have hk_le : (k : ℝ) ≤ (u + 1) / c := Nat.floor_le hu_nonneg
  have hk_lt_add : (u + 1) / c < (k : ℝ) + 1 := Nat.lt_floor_add_one ((u + 1) / c)
  have hk_mem : k ∈ Finset.range M := by
    rw [Finset.mem_range]
    have hlt_two : (u + 1) / c < 2 / c := (div_lt_div_iff_of_pos_right hc).mpr (by linarith)
    have hceil : 2 / c ≤ (Nat.ceil (2 / c) : ℝ) := Nat.le_ceil (2 / c)
    have hk_lt_M : (k : ℝ) < (M : ℝ) := by
      dsimp [M]
      push_cast
      linarith
    exact Nat.cast_lt.mp hk_lt_M
  let z : ℝ := -1 + (k : ℝ) * c
  have hkc_le : (k : ℝ) * c ≤ u + 1 := (le_div_iff₀ hc).mp hk_le
  have hu_lt_kc : u + 1 < ((k : ℝ) + 1) * c := (div_lt_iff₀ hc).mp hk_lt_add
  have hz_lo : z - c < u := by dsimp [z]; linarith
  have hz_hi : u < z + c := by dsimp [z]; linarith
  have hw_eq : w = x + R * u := by
    dsimp [u]
    field_simp
    ring
  refine mem_iUnion₂.mpr ⟨x + R * z, Finset.mem_image.mpr ⟨k, hk_mem, rfl⟩, ?_, ?_⟩
  · rw [hw_eq]; nlinarith
  · rw [hw_eq]; nlinarith

end Helpers

/-! ### Power semimetric on $\mathbb{R}$ and Hausdorff measure / dimension scaling -/

section RealPowerSemimetric

/-- The power semimetric $d(x, y) = |x - y|^\beta$ on $\mathbb{R}$. -/
noncomputable def realPowerSemimetric (β : ℝ) (x y : ℝ) : ℝ :=
  |x - y| ^ β

/-- Unapplied equational unfolding of `realPowerSemimetric`. -/
theorem realPowerSemimetric_def (β : ℝ) :
    realPowerSemimetric β = fun x y ↦ |x - y| ^ β := by
  rfl

/-- Pointwise evaluation of `realPowerSemimetric`. -/
@[simp]
theorem realPowerSemimetric_apply (β x y : ℝ) :
    realPowerSemimetric β x y = |x - y| ^ β := by
  rfl

/-- Representation of `realPowerSemimetric` as the $\beta$-th power of Euclidean `dist`. -/
theorem realPowerSemimetric_eq_dist_rpow (β x y : ℝ) :
    realPowerSemimetric β x y = dist x y ^ β := by
  rw [realPowerSemimetric_apply, Real.dist_eq]

/-- For $\beta > 0$, `realPowerSemimetric β` is a semimetric on $\mathbb{R}$. -/
theorem isSemimetric_realPowerSemimetric {β : ℝ} (hβ : 0 < β) :
    IsSemimetric (realPowerSemimetric β) := by
  have heq : realPowerSemimetric β = fun x y : ℝ ↦ dist x y ^ β := by
    funext x y; exact realPowerSemimetric_eq_dist_rpow β x y
  rw [heq]
  exact (isSemimetric_dist (X := ℝ)).rpow hβ

/-- For $\beta > 0$, `realPowerSemimetric β` is uniformly equivalent to the Euclidean metric on
$\mathbb{R}$. -/
theorem areUniformlyEquiv_realPowerSemimetric_dist {β : ℝ} (hβ : 0 < β) :
    AreUniformlyEquiv (realPowerSemimetric β) (dist : ℝ → ℝ → ℝ) := by
  have heq : realPowerSemimetric β = fun x y : ℝ ↦ dist x y ^ β := by
    funext x y; exact realPowerSemimetric_eq_dist_rpow β x y
  rw [heq]
  exact (areUniformlyEquiv_rpow (fun _ _ : ℝ ↦ dist_nonneg) hβ).symm

/-- Subadditivity $(u + v)^\beta \le u^\beta + v^\beta$ for $0 < \beta \le 1$ and $u, v \ge 0$. -/
theorem rpow_add_le_add_rpow_of_le_one {β u v : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ β ≤ u ^ β + v ^ β := by
  by_cases huv : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, Real.zero_rpow hβ0.ne']
  · have huv_pos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm huv)
    have hdom : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → t ≤ t ^ β := by
      intro t ht0 ht1
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simp [Real.zero_rpow hβ0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hβ1
    have ha : u / (u + v) ≤ (u / (u + v)) ^ β :=
      hdom (div_nonneg hu huv_pos.le) ((div_le_one huv_pos).mpr (by linarith))
    have hb : v / (u + v) ≤ (v / (u + v)) ^ β :=
      hdom (div_nonneg hv huv_pos.le) ((div_le_one huv_pos).mpr (by linarith))
    have hsum : 1 ≤ (u ^ β + v ^ β) / (u + v) ^ β := by
      have h1 : 1 = u / (u + v) + v / (u + v) := by
        rw [← add_div, div_self huv_pos.ne']
      calc (1 : ℝ) = u / (u + v) + v / (u + v) := h1
        _ ≤ (u / (u + v)) ^ β + (v / (u + v)) ^ β := add_le_add ha hb
        _ = (u ^ β + v ^ β) / (u + v) ^ β := by
            rw [Real.div_rpow hu huv_pos.le, Real.div_rpow hv huv_pos.le, add_div]
    have hpos_pow : 0 < (u + v) ^ β := Real.rpow_pos_of_pos huv_pos β
    exact (le_div_iff₀ hpos_pow).mp hsum |>.trans_eq' (one_mul _)

/-- When $0 < \beta \le 1$, `realPowerSemimetric β` satisfies the metric triangle inequality on
$\mathbb{R}$. -/
theorem realPowerSemimetric_triangle {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (x y z : ℝ) :
    realPowerSemimetric β x z ≤ realPowerSemimetric β x y + realPowerSemimetric β y z := by
  simp only [realPowerSemimetric_apply]
  calc |x - z| ^ β ≤ (|x - y| + |y - z|) ^ β :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le x y z) hβ0.le
    _ ≤ |x - y| ^ β + |y - z| ^ β :=
        rpow_add_le_add_rpow_of_le_one hβ0 hβ1 (abs_nonneg _) (abs_nonneg _)

/-- For all $\beta > 0$ and $u, v \ge 0$,
$(u + v)^\beta \le \max\{1, 2^{\beta - 1}\} (u^\beta + v^\beta)$. -/
theorem add_rpow_le_max_mul_rpow_add {β u v : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ β ≤ max 1 (2 ^ (β - 1)) * (u ^ β + v ^ β) := by
  have hsum_nonneg : 0 ≤ u ^ β + v ^ β :=
    add_nonneg (Real.rpow_nonneg hu β) (Real.rpow_nonneg hv β)
  rcases le_or_gt β 1 with hβ1 | hβ1
  · calc (u + v) ^ β ≤ 1 * (u ^ β + v ^ β) := by
          simpa using rpow_add_le_add_rpow_of_le_one hβ hβ1 hu hv
      _ ≤ max 1 (2 ^ (β - 1)) * (u ^ β + v ^ β) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hsum_nonneg
  · have hconv := convexOn_rpow hβ1.le
    have hmid : ((1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v) ^ β ≤
        (1 / 2 : ℝ) * u ^ β + (1 / 2 : ℝ) * v ^ β :=
      hconv.2 hu hv (by norm_num) (by norm_num) (by norm_num)
    have hhalf_eq : (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v = (u + v) / 2 := by ring
    rw [hhalf_eq, Real.div_rpow (add_nonneg hu hv) zero_le_two] at hmid
    have hpow2_pos : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos zero_lt_two β
    have hpow_eq : (2 : ℝ) ^ (β - 1) * 2 = (2 : ℝ) ^ β := by
      calc (2 : ℝ) ^ (β - 1) * 2 = (2 : ℝ) ^ (β - 1) * (2 : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (β - 1 + 1) := (Real.rpow_add zero_lt_two (β - 1) 1).symm
        _ = (2 : ℝ) ^ β := by ring_nf
    have h2 : (u + v) ^ β ≤ (2 : ℝ) ^ (β - 1) * (u ^ β + v ^ β) := by
      have hmul := (div_le_iff₀ hpow2_pos).mp hmid
      calc (u + v) ^ β ≤ ((1 / 2 : ℝ) * u ^ β + (1 / 2 : ℝ) * v ^ β) * (2 : ℝ) ^ β := hmul
        _ = ((1 / 2 : ℝ) * u ^ β + (1 / 2 : ℝ) * v ^ β) * ((2 : ℝ) ^ (β - 1) * 2) := by
              rw [hpow_eq]
        _ = (2 : ℝ) ^ (β - 1) * (u ^ β + v ^ β) := by ring
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum_nonneg)

/-- Open ball identity $B_d(x, r) = B_{\mathrm{Euc}}(x, r^{1/\beta})$ for $\beta > 0$ and
$r > 0$. -/
theorem semimetricBall_realPowerSemimetric {β : ℝ} (hβ : 0 < β) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    semimetricBall (realPowerSemimetric β) x r = Metric.ball x (r ^ (1 / β)) := by
  ext y
  rw [mem_semimetricBall_iff, realPowerSemimetric_apply, Metric.mem_ball, Real.dist_eq,
    abs_sub_comm y x]
  exact rpow_lt_iff_lt_rpow_one_div (abs_nonneg _) hr hβ

/-- Open interval form $B_d(x, r) = (x - r^{1/\beta}, x + r^{1/\beta})$ for $\beta > 0$ and
$r > 0$. -/
theorem semimetricBall_realPowerSemimetric_eq_Ioo {β : ℝ} (hβ : 0 < β) (x : ℝ) {r : ℝ}
    (hr : 0 < r) :
    semimetricBall (realPowerSemimetric β) x r = Ioo (x - r ^ (1 / β)) (x + r ^ (1 / β)) := by
  rw [semimetricBall_realPowerSemimetric hβ x hr, Real.ball_eq_Ioo]

/-- For $\beta > 0$, `semimetricTopology (realPowerSemimetric β)` coincides with the standard
topology on $\mathbb{R}$. -/
theorem semimetricTopology_realPowerSemimetric_eq {β : ℝ} (hβ : 0 < β) :
    semimetricTopology (realPowerSemimetric β) = (inferInstance : TopologicalSpace ℝ) :=
  (areUniformlyEquiv_realPowerSemimetric_dist hβ).semimetricTopology_eq.trans
    semimetricTopology_dist

/-- For $\beta > 0$, $(\mathbb{R}, |x - y|^\beta)$ is complete. -/
theorem isSemimetricComplete_realPowerSemimetric {β : ℝ} (hβ : 0 < β) :
    IsSemimetricComplete (realPowerSemimetric β) := by
  rw [(areUniformlyEquiv_realPowerSemimetric_dist hβ).isSemimetricComplete_iff
    (fun x y ↦ (isSemimetric_realPowerSemimetric hβ).nonneg x y) (fun _ _ ↦ dist_nonneg)]
  exact isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance

/-- Quasi-metric inequality for `realPowerSemimetric β` with constant
$\max\{1, 2^{\beta - 1}\}$. -/
theorem realPowerSemimetric_quasiMetric {β : ℝ} (hβ : 0 < β) (x y z : ℝ) :
    realPowerSemimetric β x z ≤
      max 1 (2 ^ (β - 1)) * (realPowerSemimetric β x y + realPowerSemimetric β y z) := by
  simp only [realPowerSemimetric_apply]
  calc |x - z| ^ β ≤ (|x - y| + |y - z|) ^ β :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le x y z) hβ.le
    _ ≤ max 1 (2 ^ (β - 1)) * (|x - y| ^ β + |y - z| ^ β) :=
        add_rpow_le_max_mul_rpow_add hβ (abs_nonneg _) (abs_nonneg _)

/-- For $\beta > 0$, `realPowerSemimetric β` is normal. -/
theorem isNormalSemimetric_realPowerSemimetric {β : ℝ} (hβ : 0 < β) :
    IsNormalSemimetric (realPowerSemimetric β) :=
  isNormalSemimetric_of_quasiMetric (le_max_left 1 _) (realPowerSemimetric_quasiMetric hβ)

/-- For $\beta > 0$, `realPowerSemimetric β` is strongly regular. -/
theorem isStronglyRegularSemimetric_realPowerSemimetric {β : ℝ} (hβ : 0 < β) :
    IsStronglyRegularSemimetric (realPowerSemimetric β) :=
  isStronglyRegularSemimetric_of_quasiMetric (isSemimetric_realPowerSemimetric hβ)
    (le_max_left 1 _) (realPowerSemimetric_quasiMetric hβ)

/-- For $\beta > 0$, `realPowerSemimetric β` is regular. -/
theorem isRegularSemimetric_realPowerSemimetric {β : ℝ} (hβ : 0 < β) :
    IsRegularSemimetric (realPowerSemimetric β) :=
  (isStronglyRegularSemimetric_realPowerSemimetric hβ).isRegularSemimetric

/-- For $\beta > 0$, `realPowerSemimetric β` satisfies the geometric doubling property. -/
theorem isSemimetricDoubling_realPowerSemimetric {β : ℝ} (hβ : 0 < β) :
    IsSemimetricDoubling (realPowerSemimetric β) := by
  let c : ℝ := (1 / 2 : ℝ) ^ (1 / β)
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) (1 / β)
  obtain ⟨M, hM⟩ := exists_finset_Ioo_cover hc
  refine isSemimetricDoubling_iff.mpr ⟨M, fun x {r} hr ↦ ?_⟩
  let R : ℝ := r ^ (1 / β)
  have hR : 0 < R := Real.rpow_pos_of_pos hr (1 / β)
  obtain ⟨s, hs_card, hs_cov⟩ := hM x hR
  have hhalf_eq : (r / 2) ^ (1 / β) = c * R := by
    dsimp [c, R]
    rw [show r / 2 = (1 / 2 : ℝ) * r by ring, Real.mul_rpow (by norm_num) hr.le]
  refine ⟨s, hs_card, ?_⟩
  rw [semimetricBall_realPowerSemimetric_eq_Ioo hβ x hr]
  refine hs_cov.trans (iUnion₂_mono fun y _ ↦ ?_)
  rw [semimetricBall_realPowerSemimetric_eq_Ioo hβ y (half_pos hr), hhalf_eq]

/-- For $\beta > 0$, the `realPowerSemimetric β`-diameter of any subset $B \subseteq \mathbb{R}$
equals $(\mathrm{ediam}\, B)^\beta$. -/
theorem semimetricDiam_realPowerSemimetric {β : ℝ} (hβ : 0 < β) (B : Set ℝ) :
    semimetricDiam (realPowerSemimetric β) B = ediam B ^ β := by
  rw [← semimetricDiam_dist B, semimetricDiam_def, semimetricDiam_def]
  have hterm : ∀ x y : ℝ, ENNReal.ofReal (realPowerSemimetric β x y) =
      ENNReal.ofReal (dist x y) ^ β := fun x y ↦ by
    rw [realPowerSemimetric_eq_dist_rpow, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβ.le]
  simp_rw [hterm]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ENNReal.rpow_le_rpow ?_ hβ.le
    exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
  · let S : ℝ≥0∞ := ⨆ x ∈ B, ⨆ y ∈ B, ENNReal.ofReal (dist x y) ^ β
    have hle_inv : (⨆ x ∈ B, ⨆ y ∈ B, ENNReal.ofReal (dist x y)) ≤ S ^ β⁻¹ := by
      refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
      have hxy : ENNReal.ofReal (dist x y) ^ β ≤ S :=
        le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
      have h1 := ENNReal.rpow_le_rpow hxy (inv_pos.mpr hβ).le
      rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hβ.ne', ENNReal.rpow_one] at h1
    calc (⨆ x ∈ B, ⨆ y ∈ B, ENNReal.ofReal (dist x y)) ^ β
        ≤ (S ^ β⁻¹) ^ β := ENNReal.rpow_le_rpow hle_inv hβ.le
      _ = S := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hβ.ne', ENNReal.rpow_one]

private theorem rpow_le_rpow_iff_ennreal {x δ : ℝ≥0∞} {β : ℝ} (hβ : 0 < β) :
    x ^ β ≤ δ ^ β ↔ x ≤ δ := by
  constructor
  · intro h
    have h1 := ENNReal.rpow_le_rpow h (inv_pos.mpr hβ).le
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ hβ.ne', ENNReal.rpow_one,
      ENNReal.rpow_one] at h1
  · exact fun h ↦ ENNReal.rpow_le_rpow h hβ.le

/-- Hausdorff measure scaling identity
$\mathcal{H}^r_d(A) = \mathcal{H}^{\beta r}_{\mathrm{Euc}}(A)$ for $\beta > 0$, $r \ge 0$, and
$A \subseteq \mathbb{R}$. -/
theorem semimetricHausdorffMeasure_realPowerSemimetric {β : ℝ} (hβ : 0 < β) {r : ℝ}
    (_hr : 0 ≤ r) (A : Set ℝ) :
    semimetricHausdorffMeasure (realPowerSemimetric β) r A =
      MeasureTheory.Measure.hausdorffMeasure (β * r) A := by
  rw [← semimetricHausdorffMeasure_dist (β * r) A]
  have hpre : ∀ δ : ℝ≥0∞,
      semimetricHausdorffPremeasure (realPowerSemimetric β) r (δ ^ β) A =
        semimetricHausdorffPremeasure (dist : ℝ → ℝ → ℝ) (β * r) δ A := fun δ ↦ by
    rw [semimetricHausdorffPremeasure_apply, semimetricHausdorffPremeasure_apply]
    simp_rw [semimetricDiam_realPowerSemimetric hβ, semimetricDiam_dist,
      rpow_le_rpow_iff_ennreal hβ, ← ENNReal.rpow_mul]
  change (⨆ (δ : ℝ≥0∞) (_ : 0 < δ),
      semimetricHausdorffPremeasure (realPowerSemimetric β) r δ) A =
    (⨆ (δ : ℝ≥0∞) (_ : 0 < δ),
      semimetricHausdorffPremeasure (dist : ℝ → ℝ → ℝ) (β * r) δ) A
  simp only [OuterMeasure.iSup_apply]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun δ' hδ' ↦ ?_
    have hpos_inv : 0 < δ' ^ β⁻¹ := by
      by_cases htop : δ' = ⊤
      · simp [htop, ENNReal.top_rpow_of_pos (inv_pos.mpr hβ)]
      · exact ENNReal.rpow_pos hδ' htop
    have heq_δ' : (δ' ^ β⁻¹) ^ β = δ' := by
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hβ.ne', ENNReal.rpow_one]
    rw [← heq_δ', hpre (δ' ^ β⁻¹)]
    exact le_iSup₂ (f := fun δ (_ : 0 < δ) ↦
      semimetricHausdorffPremeasure (dist : ℝ → ℝ → ℝ) (β * r) δ A) (δ' ^ β⁻¹) hpos_inv
  · refine iSup₂_le fun δ hδ ↦ ?_
    have hpos_pow : 0 < δ ^ β := by
      by_cases htop : δ = ⊤
      · simp [htop, ENNReal.top_rpow_of_pos hβ]
      · exact ENNReal.rpow_pos hδ htop
    rw [← hpre δ]
    exact le_iSup₂ (f := fun δ' (_ : 0 < δ') ↦
      semimetricHausdorffPremeasure (realPowerSemimetric β) r δ' A) (δ ^ β) hpos_pow

/-- Hausdorff dimension scaling identity
$\dim_{\mathrm{H}, d}(A) = \beta^{-1} \dim_{\mathrm{H}}^{\mathrm{Euc}}(A)$ for $\beta > 0$ and
$A \subseteq \mathbb{R}$. -/
theorem semimetricHausdorffDim_realPowerSemimetric {β : ℝ} (hβ : 0 < β) (A : Set ℝ) :
    semimetricHausdorffDim (realPowerSemimetric β) A = ENNReal.ofReal β⁻¹ * dimH A := by
  let b : ℝ≥0 := ⟨β, hβ.le⟩
  have hb_ne : b ≠ 0 := fun h ↦ hβ.ne' (congrArg NNReal.toReal h)
  have hcoe_inv : ENNReal.ofReal β⁻¹ = ((b⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hβ.le)]
    congr 1
  rw [semimetricHausdorffDim_def, dimH_def, hcoe_inv, ENNReal.mul_iSup]
  simp_rw [ENNReal.mul_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun r hr ↦ ?_
    rw [semimetricHausdorffMeasure_realPowerSemimetric hβ r.coe_nonneg A] at hr
    have hbr : ((b * r : ℝ≥0) : ℝ) = β * (r : ℝ) := NNReal.coe_mul b r
    have hr_top : μH[(b * r : ℝ≥0)] A = ⊤ := by rwa [hbr]
    have hinv_mul : ((b⁻¹ : ℝ≥0) : ℝ≥0∞) * ((b * r : ℝ≥0) : ℝ≥0∞) = (r : ℝ≥0∞) := by
      rw [← ENNReal.coe_mul, inv_mul_cancel_left₀ hb_ne]
    rw [← hinv_mul]
    exact le_iSup₂ (f := fun (d : ℝ≥0) (_ : μH[d] A = ⊤) ↦
      ((b⁻¹ : ℝ≥0) : ℝ≥0∞) * (d : ℝ≥0∞)) (b * r) hr_top
  · refine iSup₂_le fun d hd ↦ ?_
    let r : ℝ≥0 := b⁻¹ * d
    have hmul_eq : β * (r : ℝ) = (d : ℝ) := mul_inv_cancel_left₀ hβ.ne' (d : ℝ)
    have hr_top : semimetricHausdorffMeasure (realPowerSemimetric β) r A = ⊤ := by
      rw [semimetricHausdorffMeasure_realPowerSemimetric hβ r.coe_nonneg A, hmul_eq]
      exact hd
    have hcoe_r : ((b⁻¹ : ℝ≥0) : ℝ≥0∞) * (d : ℝ≥0∞) = (r : ℝ≥0∞) :=
      (ENNReal.coe_mul b⁻¹ d).symm
    rw [hcoe_r]
    exact le_iSup₂ (f := fun (r' : ℝ≥0) (_ :
      semimetricHausdorffMeasure (realPowerSemimetric β) r' A = ⊤) ↦ (r' : ℝ≥0∞)) r hr_top

/-- The Euclidean Hausdorff dimension of the unit interval $[0, 1] \subseteq \mathbb{R}$ is
$1$. -/
theorem dimH_Icc_zero_one : dimH (Icc (0 : ℝ) 1) = 1 := by
  have hne : (interior (Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_Icc]
    exact ⟨1 / 2, by norm_num⟩
  rw [Real.dimH_of_nonempty_interior hne, Module.finrank_self, Nat.cast_one]

/-- The `realPowerSemimetric β`-Hausdorff dimension of $[0, 1]$ equals $1 / \beta$. -/
theorem semimetricHausdorffDim_realPowerSemimetric_Icc_zero_one {β : ℝ} (hβ : 0 < β) :
    semimetricHausdorffDim (realPowerSemimetric β) (Icc 0 1) = ENNReal.ofReal (1 / β) := by
  rw [semimetricHausdorffDim_realPowerSemimetric hβ (Icc 0 1), dimH_Icc_zero_one, mul_one,
    one_div]

end RealPowerSemimetric

/-! ### Two-map similitude family on $(\mathbb{R}, |\cdot - \cdot|^\beta)$ -/

section RealTwoMapIFS

/-- The two-map similitude system on $(\mathbb{R}, |x - y|^\beta)$ given by
$f_0(x) = r_1^{1/\beta} x$ and $f_1(x) = r_2^{1/\beta} x + 1 - r_2^{1/\beta}$. -/
noncomputable def realTwoMapIFS (β r₁ r₂ : ℝ) (j : Fin 2) (x : ℝ) : ℝ :=
  if j = 0 then r₁ ^ (1 / β) * x else r₂ ^ (1 / β) * x + 1 - r₂ ^ (1 / β)

/-- Unapplied equational unfolding of `realTwoMapIFS`. -/
theorem realTwoMapIFS_def (β r₁ r₂ : ℝ) :
    realTwoMapIFS β r₁ r₂ =
      fun j x ↦ if j = 0 then r₁ ^ (1 / β) * x else r₂ ^ (1 / β) * x + 1 - r₂ ^ (1 / β) := by
  rfl

/-- Pointwise equational unfolding of `realTwoMapIFS`. -/
theorem realTwoMapIFS_apply (β r₁ r₂ : ℝ) (j : Fin 2) (x : ℝ) :
    realTwoMapIFS β r₁ r₂ j x =
      if j = 0 then r₁ ^ (1 / β) * x else r₂ ^ (1 / β) * x + 1 - r₂ ^ (1 / β) := by
  rfl

/-- Pointwise evaluation of `realTwoMapIFS` at index `0`. -/
@[simp]
theorem realTwoMapIFS_zero (β r₁ r₂ x : ℝ) :
    realTwoMapIFS β r₁ r₂ 0 x = r₁ ^ (1 / β) * x := by rfl

/-- Pointwise evaluation of `realTwoMapIFS` at index `1`. -/
@[simp]
theorem realTwoMapIFS_one (β r₁ r₂ x : ℝ) :
    realTwoMapIFS β r₁ r₂ 1 x = r₂ ^ (1 / β) * x + 1 - r₂ ^ (1 / β) := by rfl

/-- Each map in `realTwoMapIFS` is surjective when $r_1, r_2 > 0$. -/
theorem realTwoMapIFS_surjective {β r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (j : Fin 2) :
    Function.Surjective (realTwoMapIFS β r₁ r₂ j) := by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · intro y
    have ha : (r₁ ^ (1 / β)) ≠ 0 := (Real.rpow_pos_of_pos hr₁ (1 / β)).ne'
    exact ⟨y / r₁ ^ (1 / β), by rw [realTwoMapIFS_zero, mul_div_cancel₀ y ha]⟩
  · rw [Fin.eq_zero k]
    intro y
    have ha : (r₂ ^ (1 / β)) ≠ 0 := (Real.rpow_pos_of_pos hr₂ (1 / β)).ne'
    refine ⟨(y - 1 + r₂ ^ (1 / β)) / r₂ ^ (1 / β), ?_⟩
    change r₂ ^ (1 / β) * ((y - 1 + r₂ ^ (1 / β)) / r₂ ^ (1 / β)) + 1 - r₂ ^ (1 / β) = y
    rw [mul_div_cancel₀ _ ha]
    ring

/-- Similitude identity $d(f_j(x), f_j(y)) = r_j d(x, y)$ for `realTwoMapIFS` with ratio vector
`![r₁, r₂]`. -/
theorem realPowerSemimetric_realTwoMapIFS {β r₁ r₂ : ℝ} (hβ : 0 < β) (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (j : Fin 2) (x y : ℝ) :
    realPowerSemimetric β (realTwoMapIFS β r₁ r₂ j x) (realTwoMapIFS β r₁ r₂ j y) =
      ![r₁, r₂] j * realPowerSemimetric β x y := by
  have hscale : ∀ {r : ℝ}, 0 ≤ r → |(r ^ (1 / β)) * (x - y)| ^ β = r * |x - y| ^ β := by
    intro r hr
    have hrpow_nn : 0 ≤ r ^ (1 / β) := Real.rpow_nonneg hr (1 / β)
    rw [abs_mul, abs_of_nonneg hrpow_nn, Real.mul_rpow hrpow_nn (abs_nonneg _),
      ← Real.rpow_mul hr, one_div_mul_cancel hβ.ne', Real.rpow_one]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · simp only [realPowerSemimetric_apply, realTwoMapIFS_zero, Matrix.cons_val_zero]
    rw [show r₁ ^ (1 / β) * x - r₁ ^ (1 / β) * y = r₁ ^ (1 / β) * (x - y) by ring]
    exact hscale hr₁
  · rw [Fin.eq_zero k]
    change realPowerSemimetric β (realTwoMapIFS β r₁ r₂ 1 x) (realTwoMapIFS β r₁ r₂ 1 y) =
      ![r₁, r₂] 1 * realPowerSemimetric β x y
    simp only [realPowerSemimetric_apply, realTwoMapIFS_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [show (r₂ ^ (1 / β) * x + 1 - r₂ ^ (1 / β)) - (r₂ ^ (1 / β) * y + 1 - r₂ ^ (1 / β)) =
      r₂ ^ (1 / β) * (x - y) by ring]
    exact hscale hr₂

/-- For $\beta > 0$ and $r_1, r_2 \in (0, 1)$, each map of `realTwoMapIFS` is a linear
$\phi_j$-contraction on $(\mathbb{R}, |x - y|^\beta)$. -/
theorem isSemimetricPhiContraction_realTwoMapIFS {β r₁ r₂ : ℝ} (hβ : 0 < β) (hr₁0 : 0 < r₁)
    (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) (j : Fin 2) :
    IsSemimetricPhiContraction (realPowerSemimetric β) (fun t ↦ ![r₁, r₂] j * t)
      (realTwoMapIFS β r₁ r₂ j) := by
  have hrj : 0 ≤ ![r₁, r₂] j ∧ ![r₁, r₂] j < 1 := by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · exact ⟨hr₁0.le, hr₁1⟩
    · rw [Fin.eq_zero k]; exact ⟨hr₂0.le, hr₂1⟩
  refine isSemimetricPhiContraction_iff.mpr
    ⟨(isRightContinuousComparisonFunction_const_mul hrj.1 hrj.2).isComparisonFunction,
      fun x y ↦ ?_⟩
  rw [realPowerSemimetric_realTwoMapIFS hβ hr₁0.le hr₂0.le j x y]

/-- Existence and uniqueness of the compact attractor $K$ of `realTwoMapIFS` for $\beta > 0$ and
$r_1, r_2 \in (0, 1)$. -/
theorem realTwoMapIFS_attractor_existsUnique {β r₁ r₂ : ℝ} (hβ : 0 < β) (hr₁0 : 0 < r₁)
    (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) :
    ∃! K : @NonemptyCompacts ℝ (semimetricTopology (realPowerSemimetric β)),
      (K : Set ℝ) = ⋃ j : Fin 2, realTwoMapIFS β r₁ r₂ j '' (K : Set ℝ) := by
  refine attractor_existsUnique (isRegularSemimetric_realPowerSemimetric hβ)
    (isNormalSemimetric_realPowerSemimetric hβ) (isSemimetricComplete_realPowerSemimetric hβ)
    (φ := fun j t ↦ ![r₁, r₂] j * t) (fun j ↦ ?_)
    (isSemimetricPhiContraction_realTwoMapIFS hβ hr₁0 hr₁1 hr₂0 hr₂1)
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · exact isRightContinuousComparisonFunction_const_mul hr₁0.le hr₁1
  · rw [Fin.eq_zero k]
    exact isRightContinuousComparisonFunction_const_mul hr₂0.le hr₂1

/-- Image of $(0, 1)$ under the first map $f_0$ of `realTwoMapIFS`. -/
theorem image_realTwoMapIFS_zero_Ioo {β r₁ : ℝ} (hr₁ : 0 < r₁) (r₂ : ℝ) :
    realTwoMapIFS β r₁ r₂ 0 '' Ioo (0 : ℝ) 1 = Ioo 0 (r₁ ^ (1 / β)) := by
  have heq : realTwoMapIFS β r₁ r₂ 0 = fun x : ℝ ↦ r₁ ^ (1 / β) * x := by funext x; rfl
  rw [heq]
  exact image_mul_Ioo (Real.rpow_pos_of_pos hr₁ (1 / β))

/-- Image of $(0, 1)$ under the second map $f_1$ of `realTwoMapIFS`. -/
theorem image_realTwoMapIFS_one_Ioo {β r₂ : ℝ} (r₁ : ℝ) (hr₂ : 0 < r₂) :
    realTwoMapIFS β r₁ r₂ 1 '' Ioo (0 : ℝ) 1 = Ioo (1 - r₂ ^ (1 / β)) 1 := by
  have heq : realTwoMapIFS β r₁ r₂ 1 = fun x : ℝ ↦ r₂ ^ (1 / β) * x + 1 - r₂ ^ (1 / β) := by
    funext x; rfl
  rw [heq]
  exact image_mul_shift_Ioo (Real.rpow_pos_of_pos hr₂ (1 / β))

/-- The open unit interval $(0, 1) \subseteq \mathbb{R}$ is nonempty. -/
theorem nonempty_Ioo_zero_one : (Ioo (0 : ℝ) 1).Nonempty :=
  ⟨1 / 2, by norm_num⟩

/-- The open interval $(0, 1)$ is bounded with respect to `realPowerSemimetric β`. -/
theorem isSemimetricBounded_realPowerSemimetric_Ioo_zero_one {β : ℝ} (hβ : 0 < β) :
    IsSemimetricBounded (realPowerSemimetric β) (Ioo 0 1) := by
  refine isSemimetricBounded_iff.mpr ⟨0, 1, zero_lt_one, ?_⟩
  rw [semimetricBall_realPowerSemimetric_eq_Ioo hβ 0 zero_lt_one, Real.one_rpow]
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Every open interval $(a, b) \subseteq \mathbb{R}$ is open in
`semimetricTopology (realPowerSemimetric β)` when $\beta > 0$. -/
theorem isOpen_semimetricTopology_realPowerSemimetric_Ioo {β : ℝ} (hβ : 0 < β) (a b : ℝ) :
    @IsOpen ℝ (semimetricTopology (realPowerSemimetric β)) (Ioo a b) := by
  rw [semimetricTopology_realPowerSemimetric_eq hβ]
  exact isOpen_Ioo

/-- For $\beta > 0$ and $r_1, r_2 \in (0, 1)$, the open interval $V = (0, 1)$ satisfies
$\bigcup_{j=1}^2 f_j(V) \subseteq V$. -/
theorem realTwoMapIFS_iUnion_image_Ioo_subset {β r₁ r₂ : ℝ} (hβ : 0 < β) (hr₁0 : 0 < r₁)
    (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) :
    (⋃ j : Fin 2, realTwoMapIFS β r₁ r₂ j '' Ioo (0 : ℝ) 1) ⊆ Ioo (0 : ℝ) 1 := by
  have h1_lt : r₁ ^ (1 / β) < 1 := Real.rpow_lt_one hr₁0.le hr₁1 (one_div_pos.mpr hβ)
  have h2_lt : r₂ ^ (1 / β) < 1 := Real.rpow_lt_one hr₂0.le hr₂1 (one_div_pos.mpr hβ)
  refine iUnion_subset fun j ↦ ?_
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · rw [image_realTwoMapIFS_zero_Ioo hr₁0 r₂]
    exact fun x hx ↦ ⟨hx.1, hx.2.trans h1_lt⟩
  · rw [Fin.eq_zero k]
    change realTwoMapIFS β r₁ r₂ 1 '' Ioo 0 1 ⊆ Ioo 0 1
    rw [image_realTwoMapIFS_one_Ioo r₁ hr₂0]
    exact fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩

/-- When $r_1^{1/\beta} + r_2^{1/\beta} \le 1$, the open images $f_0((0, 1))$ and $f_1((0, 1))$
are disjoint. -/
theorem realTwoMapIFS_disjoint_image_Ioo {β r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₂0 : 0 < r₂)
    (hsum : r₁ ^ (1 / β) + r₂ ^ (1 / β) ≤ 1) :
    Disjoint (realTwoMapIFS β r₁ r₂ 0 '' Ioo (0 : ℝ) 1)
      (realTwoMapIFS β r₁ r₂ 1 '' Ioo (0 : ℝ) 1) := by
  rw [image_realTwoMapIFS_zero_Ioo hr₁0 r₂, image_realTwoMapIFS_one_Ioo r₁ hr₂0]
  refine disjoint_left.mpr fun x hx0 hx1 ↦ ?_
  linarith [hx0.2, hx1.1]

/-- Pairwise disjointness of `j ↦ realTwoMapIFS β r₁ r₂ j '' Ioo 0 1` when
$r_1^{1/\beta} + r_2^{1/\beta} \le 1$. -/
theorem realTwoMapIFS_pairwise_disjoint_image_Ioo {β r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₂0 : 0 < r₂)
    (hsum : r₁ ^ (1 / β) + r₂ ^ (1 / β) ≤ 1) :
    Pairwise (fun i j : Fin 2 ↦ Disjoint (realTwoMapIFS β r₁ r₂ i '' Ioo (0 : ℝ) 1)
      (realTwoMapIFS β r₁ r₂ j '' Ioo (0 : ℝ) 1)) := by
  intro i j hij
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k₁, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k₂, rfl⟩
  · exact absurd rfl hij
  · rw [Fin.eq_zero k₂]
    exact realTwoMapIFS_disjoint_image_Ioo hr₁0 hr₂0 hsum
  · rw [Fin.eq_zero k₁]
    exact (realTwoMapIFS_disjoint_image_Ioo hr₁0 hr₂0 hsum).symm
  · rw [Fin.eq_zero k₁, Fin.eq_zero k₂] at hij
    exact absurd rfl hij

/-- Image of $[0, 1]$ under $f_0$. -/
theorem image_realTwoMapIFS_zero_Icc {β r₁ : ℝ} (hr₁ : 0 < r₁) (r₂ : ℝ) :
    realTwoMapIFS β r₁ r₂ 0 '' Icc (0 : ℝ) 1 = Icc 0 (r₁ ^ (1 / β)) := by
  have heq : realTwoMapIFS β r₁ r₂ 0 = fun x : ℝ ↦ r₁ ^ (1 / β) * x := by funext x; rfl
  rw [heq]
  exact image_mul_Icc (Real.rpow_pos_of_pos hr₁ (1 / β))

/-- Image of $[0, 1]$ under $f_1$. -/
theorem image_realTwoMapIFS_one_Icc {β r₂ : ℝ} (r₁ : ℝ) (hr₂ : 0 < r₂) :
    realTwoMapIFS β r₁ r₂ 1 '' Icc (0 : ℝ) 1 = Icc (1 - r₂ ^ (1 / β)) 1 := by
  have heq : realTwoMapIFS β r₁ r₂ 1 = fun x : ℝ ↦ r₂ ^ (1 / β) * x + 1 - r₂ ^ (1 / β) := by
    funext x; rfl
  rw [heq]
  exact image_mul_shift_Icc (Real.rpow_pos_of_pos hr₂ (1 / β))

/-- When $1 \le r_1^{1/\beta} + r_2^{1/\beta}$ and $r_1, r_2 \in (0, 1)$, the unit interval
$[0, 1]$ satisfies $[0, 1] = f_0([0, 1]) \cup f_1([0, 1])$. -/
theorem realTwoMapIFS_Icc_eq_union {β r₁ r₂ : ℝ} (hβ : 0 < β) (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) (hsum : 1 ≤ r₁ ^ (1 / β) + r₂ ^ (1 / β)) :
    Icc (0 : ℝ) 1 =
      (realTwoMapIFS β r₁ r₂ 0 '' Icc (0 : ℝ) 1) ∪
        (realTwoMapIFS β r₁ r₂ 1 '' Icc (0 : ℝ) 1) := by
  have h1_lt : r₁ ^ (1 / β) < 1 := Real.rpow_lt_one hr₁0.le hr₁1 (one_div_pos.mpr hβ)
  have h2_lt : r₂ ^ (1 / β) < 1 := Real.rpow_lt_one hr₂0.le hr₂1 (one_div_pos.mpr hβ)
  rw [image_realTwoMapIFS_zero_Icc hr₁0 r₂, image_realTwoMapIFS_one_Icc r₁ hr₂0]
  ext x
  simp only [mem_Icc, mem_union]
  constructor
  · rintro ⟨hx0, hx1⟩
    by_cases hx : x ≤ r₁ ^ (1 / β)
    · exact Or.inl ⟨hx0, hx⟩
    · exact Or.inr ⟨by linarith, hx1⟩
  · rintro (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
    · exact ⟨hx0, hx1.trans h1_lt.le⟩
    · exact ⟨by linarith, hx1⟩

/-- Indexed union form $[0, 1] = \bigcup_{j : \mathrm{Fin}\, 2} f_j([0, 1])$ when
$1 \le r_1^{1/\beta} + r_2^{1/\beta}$. -/
theorem realTwoMapIFS_Icc_eq_iUnion {β r₁ r₂ : ℝ} (hβ : 0 < β) (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) (hsum : 1 ≤ r₁ ^ (1 / β) + r₂ ^ (1 / β)) :
    Icc (0 : ℝ) 1 = ⋃ j : Fin 2, realTwoMapIFS β r₁ r₂ j '' Icc (0 : ℝ) 1 := by
  refine (realTwoMapIFS_Icc_eq_union hβ hr₁0 hr₁1 hr₂0 hr₂1 hsum).trans ?_
  ext x
  simp [Fin.exists_fin_two]

/-- In the regime $1 \le r_1^{1/\beta} + r_2^{1/\beta}$ (in particular when
$r_1^{1/\beta} + r_2^{1/\beta} > 1$), the unique compact attractor $K$ of `realTwoMapIFS` equals
$[0, 1]$, and its `realPowerSemimetric β`-Hausdorff dimension is $1 / \beta$. -/
theorem realTwoMapIFS_attractor_eq_Icc {β r₁ r₂ : ℝ} (hβ : 0 < β) (hr₁0 : 0 < r₁)
    (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) (hsum : 1 ≤ r₁ ^ (1 / β) + r₂ ^ (1 / β))
    {K : @NonemptyCompacts ℝ (semimetricTopology (realPowerSemimetric β))}
    (hK : (K : Set ℝ) = ⋃ j : Fin 2, realTwoMapIFS β r₁ r₂ j '' (K : Set ℝ)) :
    (K : Set ℝ) = Icc 0 1 ∧
      semimetricHausdorffDim (realPowerSemimetric β) (K : Set ℝ) = ENNReal.ofReal (1 / β) := by
  have hcpt : @IsCompact ℝ (semimetricTopology (realPowerSemimetric β)) (Icc (0 : ℝ) 1) := by
    rw [semimetricTopology_realPowerSemimetric_eq hβ]
    exact isCompact_Icc
  let _ : TopologicalSpace ℝ := semimetricTopology (realPowerSemimetric β)
  let K₀ : NonemptyCompacts ℝ := ⟨⟨Icc 0 1, hcpt⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  obtain ⟨_, _, huniq⟩ := realTwoMapIFS_attractor_existsUnique hβ hr₁0 hr₁1 hr₂0 hr₂1
  have hK₀_fix : (K₀ : Set ℝ) = ⋃ j : Fin 2, realTwoMapIFS β r₁ r₂ j '' (K₀ : Set ℝ) :=
    realTwoMapIFS_Icc_eq_iUnion hβ hr₁0 hr₁1 hr₂0 hr₂1 hsum
  have hK_eq_K₀ : K = K₀ := (huniq K hK).trans (huniq K₀ hK₀_fix).symm
  have hset : (K : Set ℝ) = Icc 0 1 := congrArg SetLike.coe hK_eq_K₀
  exact ⟨hset, hset ▸ semimetricHausdorffDim_realPowerSemimetric_Icc_zero_one hβ⟩

/-- In the strict overlap regime $r_1^{1/\beta} + r_2^{1/\beta} > 1$, any similarity exponent
$\alpha$ satisfying $r_1^\alpha + r_2^\alpha = 1$ strictly exceeds $1 / \beta$, so the Moran
dimension formula $\dim_{\mathrm{H}, d}(K) = \alpha$ fails for the attractor $K = [0, 1]$. -/
theorem realTwoMapIFS_overlap_moran_fails {β r₁ r₂ α : ℝ} (hβ : 0 < β) (hr₁0 : 0 < r₁)
    (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) (hover : 1 < r₁ ^ (1 / β) + r₂ ^ (1 / β))
    (hα : r₁ ^ α + r₂ ^ α = 1)
    {K : @NonemptyCompacts ℝ (semimetricTopology (realPowerSemimetric β))}
    (hK : (K : Set ℝ) = ⋃ j : Fin 2, realTwoMapIFS β r₁ r₂ j '' (K : Set ℝ)) :
    1 / β < α ∧
      semimetricHausdorffDim (realPowerSemimetric β) (K : Set ℝ) ≠ ENNReal.ofReal α := by
  have hlt : 1 / β < α := by
    by_contra hle
    push Not at hle
    have h1 : r₁ ^ (1 / β) ≤ r₁ ^ α := Real.rpow_le_rpow_of_exponent_ge hr₁0 hr₁1.le hle
    have h2 : r₂ ^ (1 / β) ≤ r₂ ^ α := Real.rpow_le_rpow_of_exponent_ge hr₂0 hr₂1.le hle
    linarith
  obtain ⟨_, hdim⟩ := realTwoMapIFS_attractor_eq_Icc hβ hr₁0 hr₁1 hr₂0 hr₂1 hover.le hK
  have hα_pos : 0 < α := (one_div_pos.mpr hβ).trans hlt
  refine ⟨hlt, ?_⟩
  rw [hdim]
  exact ((ENNReal.ofReal_lt_ofReal_iff hα_pos).mpr hlt).ne

end RealTwoMapIFS

/-! ### Planar anisotropic semimetric on $\mathbb{R} \times \mathbb{R}$ and four-map IFS -/

section PlanarAnisotropicSemimetric

/-- The planar anisotropic semimetric
$d((x_1, x_2), (y_1, y_2)) = \max\{|x_1 - y_1|^{\beta_1}, |x_2 - y_2|^{\beta_2}\}$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarAnisotropicSemimetric (β₁ β₂ : ℝ) (p q : ℝ × ℝ) : ℝ :=
  max (|p.1 - q.1| ^ β₁) (|p.2 - q.2| ^ β₂)

/-- Unapplied equational unfolding of `planarAnisotropicSemimetric`. -/
theorem planarAnisotropicSemimetric_def (β₁ β₂ : ℝ) :
    planarAnisotropicSemimetric β₁ β₂ =
      fun p q ↦ max (|p.1 - q.1| ^ β₁) (|p.2 - q.2| ^ β₂) := by
  rfl

/-- Pointwise evaluation of `planarAnisotropicSemimetric`. -/
@[simp]
theorem planarAnisotropicSemimetric_apply (β₁ β₂ : ℝ) (p q : ℝ × ℝ) :
    planarAnisotropicSemimetric β₁ β₂ p q =
      max (|p.1 - q.1| ^ β₁) (|p.2 - q.2| ^ β₂) := by
  rfl

/-- Coordinatewise representation of `planarAnisotropicSemimetric` via `realPowerSemimetric`. -/
theorem planarAnisotropicSemimetric_eq_max (β₁ β₂ : ℝ) (p q : ℝ × ℝ) :
    planarAnisotropicSemimetric β₁ β₂ p q =
      max (realPowerSemimetric β₁ p.1 q.1) (realPowerSemimetric β₂ p.2 q.2) := by
  rfl

/-- For $\beta_1, \beta_2 > 0$, `planarAnisotropicSemimetric β₁ β₂` is a semimetric on
$\mathbb{R} \times \mathbb{R}$. -/
theorem isSemimetric_planarAnisotropicSemimetric {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    IsSemimetric (planarAnisotropicSemimetric β₁ β₂) := by
  have hs₁ := isSemimetric_realPowerSemimetric hβ₁
  have hs₂ := isSemimetric_realPowerSemimetric hβ₂
  refine isSemimetric_iff.mpr ⟨fun p q ↦ ?_, fun p q ↦ ?_, fun p q ↦ ?_⟩
  · exact le_max_of_le_left (hs₁.nonneg p.1 q.1)
  · rw [planarAnisotropicSemimetric_eq_max]
    constructor
    · intro h0
      have h1 : realPowerSemimetric β₁ p.1 q.1 = 0 :=
        le_antisymm ((le_max_left _ _).trans_eq h0) (hs₁.nonneg p.1 q.1)
      have h2 : realPowerSemimetric β₂ p.2 q.2 = 0 :=
        le_antisymm ((le_max_right _ _).trans_eq h0) (hs₂.nonneg p.2 q.2)
      exact Prod.ext (hs₁.eq_of_eq_zero h1) (hs₂.eq_of_eq_zero h2)
    · rintro rfl
      rw [hs₁.self p.1, hs₂.self p.2, max_self]
  · simp only [planarAnisotropicSemimetric_eq_max, hs₁.comm p.1 q.1, hs₂.comm p.2 q.2]

/-- Rectangular ball identity
$B_d((x_1, x_2), r) = (x_1 - r^{1/\beta_1}, x_1 + r^{1/\beta_1}) \times
(x_2 - r^{1/\beta_2}, x_2 + r^{1/\beta_2})$ for $\beta_1, \beta_2 > 0$ and $r > 0$. -/
theorem semimetricBall_planarAnisotropicSemimetric {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (p : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    semimetricBall (planarAnisotropicSemimetric β₁ β₂) p r =
      Ioo (p.1 - r ^ (1 / β₁)) (p.1 + r ^ (1 / β₁)) ×ˢ
        Ioo (p.2 - r ^ (1 / β₂)) (p.2 + r ^ (1 / β₂)) := by
  ext q
  rw [mem_semimetricBall_iff, planarAnisotropicSemimetric_eq_max, max_lt_iff,
    ← mem_semimetricBall_iff, ← mem_semimetricBall_iff,
    semimetricBall_realPowerSemimetric_eq_Ioo hβ₁ p.1 hr,
    semimetricBall_realPowerSemimetric_eq_Ioo hβ₂ p.2 hr]
  rfl

/-- Uniform equivalence between `planarAnisotropicSemimetric β₁ β₂` and the standard product
metric `dist` on $\mathbb{R} \times \mathbb{R}$. -/
theorem areUniformlyEquiv_planarAnisotropicSemimetric_dist {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) :
    AreUniformlyEquiv (planarAnisotropicSemimetric β₁ β₂) (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) := by
  refine areUniformlyEquiv_iff.mpr ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · refine ⟨min (ε ^ β₁) (ε ^ β₂),
      lt_min (Real.rpow_pos_of_pos hε β₁) (Real.rpow_pos_of_pos hε β₂), fun p q hpq ↦ ?_⟩
    rw [planarAnisotropicSemimetric_apply, max_lt_iff] at hpq
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    have h1 : |p.1 - q.1| < ε := by
      have hlt := hpq.1.trans_le (min_le_left _ _)
      have := (rpow_lt_iff_lt_rpow_one_div (abs_nonneg _)
        (Real.rpow_pos_of_pos hε β₁) hβ₁).mp hlt
      rwa [← Real.rpow_mul hε.le, mul_one_div_cancel hβ₁.ne', Real.rpow_one] at this
    have h2 : |p.2 - q.2| < ε := by
      have hlt := hpq.2.trans_le (min_le_right _ _)
      have := (rpow_lt_iff_lt_rpow_one_div (abs_nonneg _)
        (Real.rpow_pos_of_pos hε β₂) hβ₂).mp hlt
      rwa [← Real.rpow_mul hε.le, mul_one_div_cancel hβ₂.ne', Real.rpow_one] at this
    exact ⟨h1, h2⟩
  · refine ⟨min (ε ^ (1 / β₁)) (ε ^ (1 / β₂)),
      lt_min (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos hε _), fun p q hpq ↦ ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hpq
    rw [planarAnisotropicSemimetric_apply, max_lt_iff]
    exact ⟨(rpow_lt_iff_lt_rpow_one_div (abs_nonneg _) hε hβ₁).mpr
      (hpq.1.trans_le (min_le_left _ _)),
      (rpow_lt_iff_lt_rpow_one_div (abs_nonneg _) hε hβ₂).mpr
      (hpq.2.trans_le (min_le_right _ _))⟩

/-- For $\beta_1, \beta_2 > 0$, `semimetricTopology (planarAnisotropicSemimetric β₁ β₂)`
coincides with the standard product topology on $\mathbb{R} \times \mathbb{R}$. -/
theorem semimetricTopology_planarAnisotropicSemimetric_eq {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) :
    semimetricTopology (planarAnisotropicSemimetric β₁ β₂) =
      (inferInstance : TopologicalSpace (ℝ × ℝ)) :=
  (areUniformlyEquiv_planarAnisotropicSemimetric_dist hβ₁ hβ₂).semimetricTopology_eq.trans
    semimetricTopology_dist

/-- For $\beta_1, \beta_2 > 0$, $(\mathbb{R} \times \mathbb{R}, d)$ is complete. -/
theorem isSemimetricComplete_planarAnisotropicSemimetric {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) :
    IsSemimetricComplete (planarAnisotropicSemimetric β₁ β₂) := by
  rw [(areUniformlyEquiv_planarAnisotropicSemimetric_dist hβ₁ hβ₂).isSemimetricComplete_iff
    (fun p q ↦ (isSemimetric_planarAnisotropicSemimetric hβ₁ hβ₂).nonneg p q)
    (fun _ _ ↦ dist_nonneg)]
  exact isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance

/-- Quasi-metric triangle inequality for `planarAnisotropicSemimetric β₁ β₂` with constant
$\max\{1, 2^{\beta_1 - 1}, 2^{\beta_2 - 1}\}$. -/
theorem planarAnisotropicSemimetric_quasiMetric {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (p q r : ℝ × ℝ) :
    planarAnisotropicSemimetric β₁ β₂ p r ≤
      max 1 (max (2 ^ (β₁ - 1)) (2 ^ (β₂ - 1))) *
        (planarAnisotropicSemimetric β₁ β₂ p q + planarAnisotropicSemimetric β₁ β₂ q r) := by
  let K : ℝ := max 1 (max (2 ^ (β₁ - 1)) (2 ^ (β₂ - 1)))
  have hK_pos : 0 ≤ K := zero_le_one.trans (le_max_left 1 _)
  have hK₁ : max 1 (2 ^ (β₁ - 1)) ≤ K :=
    max_le (le_max_left 1 _) ((le_max_left _ _).trans (le_max_right 1 _))
  have hK₂ : max 1 (2 ^ (β₂ - 1)) ≤ K :=
    max_le (le_max_left 1 _) ((le_max_right _ _).trans (le_max_right 1 _))
  have hsum_nn : 0 ≤ planarAnisotropicSemimetric β₁ β₂ p q +
      planarAnisotropicSemimetric β₁ β₂ q r :=
    add_nonneg ((isSemimetric_planarAnisotropicSemimetric hβ₁ hβ₂).nonneg p q)
      ((isSemimetric_planarAnisotropicSemimetric hβ₁ hβ₂).nonneg q r)
  rw [planarAnisotropicSemimetric_eq_max]
  refine max_le ?_ ?_
  · calc realPowerSemimetric β₁ p.1 r.1
        ≤ max 1 (2 ^ (β₁ - 1)) *
            (realPowerSemimetric β₁ p.1 q.1 + realPowerSemimetric β₁ q.1 r.1) :=
          realPowerSemimetric_quasiMetric hβ₁ p.1 q.1 r.1
      _ ≤ K * (realPowerSemimetric β₁ p.1 q.1 + realPowerSemimetric β₁ q.1 r.1) :=
          mul_le_mul_of_nonneg_right hK₁
            (add_nonneg ((isSemimetric_realPowerSemimetric hβ₁).nonneg _ _)
              ((isSemimetric_realPowerSemimetric hβ₁).nonneg _ _))
      _ ≤ K * (planarAnisotropicSemimetric β₁ β₂ p q + planarAnisotropicSemimetric β₁ β₂ q r) :=
          mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_left _ _)) hK_pos
  · calc realPowerSemimetric β₂ p.2 r.2
        ≤ max 1 (2 ^ (β₂ - 1)) *
            (realPowerSemimetric β₂ p.2 q.2 + realPowerSemimetric β₂ q.2 r.2) :=
          realPowerSemimetric_quasiMetric hβ₂ p.2 q.2 r.2
      _ ≤ K * (realPowerSemimetric β₂ p.2 q.2 + realPowerSemimetric β₂ q.2 r.2) :=
          mul_le_mul_of_nonneg_right hK₂
            (add_nonneg ((isSemimetric_realPowerSemimetric hβ₂).nonneg _ _)
              ((isSemimetric_realPowerSemimetric hβ₂).nonneg _ _))
      _ ≤ K * (planarAnisotropicSemimetric β₁ β₂ p q + planarAnisotropicSemimetric β₁ β₂ q r) :=
          mul_le_mul_of_nonneg_left (add_le_add (le_max_right _ _) (le_max_right _ _)) hK_pos

/-- For $\beta_1, \beta_2 > 0$, `planarAnisotropicSemimetric β₁ β₂` is normal. -/
theorem isNormalSemimetric_planarAnisotropicSemimetric {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) :
    IsNormalSemimetric (planarAnisotropicSemimetric β₁ β₂) :=
  isNormalSemimetric_of_quasiMetric (le_max_left 1 _)
    (planarAnisotropicSemimetric_quasiMetric hβ₁ hβ₂)

/-- For $\beta_1, \beta_2 > 0$, `planarAnisotropicSemimetric β₁ β₂` is strongly regular. -/
theorem isStronglyRegularSemimetric_planarAnisotropicSemimetric {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) :
    IsStronglyRegularSemimetric (planarAnisotropicSemimetric β₁ β₂) :=
  isStronglyRegularSemimetric_of_quasiMetric
    (isSemimetric_planarAnisotropicSemimetric hβ₁ hβ₂) (le_max_left 1 _)
    (planarAnisotropicSemimetric_quasiMetric hβ₁ hβ₂)

/-- For $\beta_1, \beta_2 > 0$, `planarAnisotropicSemimetric β₁ β₂` is regular. -/
theorem isRegularSemimetric_planarAnisotropicSemimetric {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) :
    IsRegularSemimetric (planarAnisotropicSemimetric β₁ β₂) :=
  (isStronglyRegularSemimetric_planarAnisotropicSemimetric hβ₁ hβ₂).isRegularSemimetric

/-- For $\beta_1, \beta_2 > 0$, `planarAnisotropicSemimetric β₁ β₂` satisfies the geometric
doubling property. -/
theorem isSemimetricDoubling_planarAnisotropicSemimetric {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) :
    IsSemimetricDoubling (planarAnisotropicSemimetric β₁ β₂) := by
  let c₁ : ℝ := (1 / 2 : ℝ) ^ (1 / β₁)
  let c₂ : ℝ := (1 / 2 : ℝ) ^ (1 / β₂)
  obtain ⟨M₁, hM₁⟩ := exists_finset_Ioo_cover (c := c₁) (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨M₂, hM₂⟩ := exists_finset_Ioo_cover (c := c₂) (Real.rpow_pos_of_pos (by norm_num) _)
  refine isSemimetricDoubling_iff.mpr ⟨M₁ * M₂, fun p {r} hr ↦ ?_⟩
  let R₁ : ℝ := r ^ (1 / β₁)
  let R₂ : ℝ := r ^ (1 / β₂)
  obtain ⟨s₁, hs₁_card, hs₁_cov⟩ := hM₁ p.1 (Real.rpow_pos_of_pos hr (1 / β₁))
  obtain ⟨s₂, hs₂_card, hs₂_cov⟩ := hM₂ p.2 (Real.rpow_pos_of_pos hr (1 / β₂))
  have hhalf₁ : (r / 2) ^ (1 / β₁) = c₁ * R₁ := by
    dsimp [c₁, R₁]
    rw [show r / 2 = (1 / 2 : ℝ) * r by ring, Real.mul_rpow (by norm_num) hr.le]
  have hhalf₂ : (r / 2) ^ (1 / β₂) = c₂ * R₂ := by
    dsimp [c₂, R₂]
    rw [show r / 2 = (1 / 2 : ℝ) * r by ring, Real.mul_rpow (by norm_num) hr.le]
  refine ⟨s₁ ×ˢ s₂, ?_, ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul hs₁_card hs₂_card
  · intro q hq
    rw [semimetricBall_planarAnisotropicSemimetric hβ₁ hβ₂ p hr] at hq
    obtain ⟨y₁, hy₁_mem, hq₁⟩ := mem_iUnion₂.mp (hs₁_cov hq.1)
    obtain ⟨y₂, hy₂_mem, hq₂⟩ := mem_iUnion₂.mp (hs₂_cov hq.2)
    refine mem_iUnion₂.mpr ⟨(y₁, y₂), Finset.mem_product.mpr ⟨hy₁_mem, hy₂_mem⟩, ?_⟩
    rw [semimetricBall_planarAnisotropicSemimetric hβ₁ hβ₂ (y₁, y₂) (half_pos hr),
      hhalf₁, hhalf₂]
    exact ⟨hq₁, hq₂⟩

/-- The four-map anisotropic similitude family on $\mathbb{R} \times \mathbb{R}$ mapping the unit
square toward the four corners $(0, 0)$, $(0, 1)$, $(1, 0)$, $(1, 1)$ with scaling exponents
$(1/\beta_1, 1/\beta_2)$. -/
noncomputable def planarFourMapIFS (β₁ β₂ : ℝ) (r : Fin 4 → ℝ) (j : Fin 4)
    (x : ℝ × ℝ) : ℝ × ℝ :=
  match j with
  | ⟨0, _⟩ => (r 0 ^ (1 / β₁) * x.1, r 0 ^ (1 / β₂) * x.2)
  | ⟨1, _⟩ => (r 1 ^ (1 / β₁) * x.1, r 1 ^ (1 / β₂) * x.2 + 1 - r 1 ^ (1 / β₂))
  | ⟨2, _⟩ => (r 2 ^ (1 / β₁) * x.1 + 1 - r 2 ^ (1 / β₁), r 2 ^ (1 / β₂) * x.2)
  | ⟨_ + 3, _⟩ =>
      (r 3 ^ (1 / β₁) * x.1 + 1 - r 3 ^ (1 / β₁),
        r 3 ^ (1 / β₂) * x.2 + 1 - r 3 ^ (1 / β₂))

/-- Unapplied equational unfolding of `planarFourMapIFS`. -/
theorem planarFourMapIFS_def (β₁ β₂ : ℝ) (r : Fin 4 → ℝ) :
    planarFourMapIFS β₁ β₂ r = fun j x ↦
      match j with
      | ⟨0, _⟩ => (r 0 ^ (1 / β₁) * x.1, r 0 ^ (1 / β₂) * x.2)
      | ⟨1, _⟩ => (r 1 ^ (1 / β₁) * x.1, r 1 ^ (1 / β₂) * x.2 + 1 - r 1 ^ (1 / β₂))
      | ⟨2, _⟩ => (r 2 ^ (1 / β₁) * x.1 + 1 - r 2 ^ (1 / β₁), r 2 ^ (1 / β₂) * x.2)
      | ⟨_ + 3, _⟩ =>
          (r 3 ^ (1 / β₁) * x.1 + 1 - r 3 ^ (1 / β₁),
            r 3 ^ (1 / β₂) * x.2 + 1 - r 3 ^ (1 / β₂)) := by rfl

/-- Evaluation of `planarFourMapIFS` at index `0`. -/
@[simp]
theorem planarFourMapIFS_zero (β₁ β₂ : ℝ) (r : Fin 4 → ℝ) (x : ℝ × ℝ) :
    planarFourMapIFS β₁ β₂ r 0 x = (r 0 ^ (1 / β₁) * x.1, r 0 ^ (1 / β₂) * x.2) := by rfl

/-- Evaluation of `planarFourMapIFS` at index `1`. -/
@[simp]
theorem planarFourMapIFS_one (β₁ β₂ : ℝ) (r : Fin 4 → ℝ) (x : ℝ × ℝ) :
    planarFourMapIFS β₁ β₂ r 1 x =
      (r 1 ^ (1 / β₁) * x.1, r 1 ^ (1 / β₂) * x.2 + 1 - r 1 ^ (1 / β₂)) := by rfl

/-- Evaluation of `planarFourMapIFS` at index `2`. -/
@[simp]
theorem planarFourMapIFS_two (β₁ β₂ : ℝ) (r : Fin 4 → ℝ) (x : ℝ × ℝ) :
    planarFourMapIFS β₁ β₂ r 2 x =
      (r 2 ^ (1 / β₁) * x.1 + 1 - r 2 ^ (1 / β₁), r 2 ^ (1 / β₂) * x.2) := by rfl

/-- Evaluation of `planarFourMapIFS` at index `3`. -/
@[simp]
theorem planarFourMapIFS_three (β₁ β₂ : ℝ) (r : Fin 4 → ℝ) (x : ℝ × ℝ) :
    planarFourMapIFS β₁ β₂ r 3 x =
      (r 3 ^ (1 / β₁) * x.1 + 1 - r 3 ^ (1 / β₁),
        r 3 ^ (1 / β₂) * x.2 + 1 - r 3 ^ (1 / β₂)) := by rfl

/-- Each map in `planarFourMapIFS` is surjective when all ratios $r_j > 0$. -/
theorem planarFourMapIFS_surjective {β₁ β₂ : ℝ} {r : Fin 4 → ℝ} (hr : ∀ j, 0 < r j)
    (j : Fin 4) :
    Function.Surjective (planarFourMapIFS β₁ β₂ r j) := by
  have hmul_surj : ∀ {a : ℝ}, 0 < a → Function.Surjective (fun t : ℝ ↦ a * t) := fun ha y ↦
    ⟨y / _, mul_div_cancel₀ y ha.ne'⟩
  have hshift_surj : ∀ {a : ℝ}, 0 < a → Function.Surjective (fun t : ℝ ↦ a * t + 1 - a) :=
    fun {a} ha y ↦ ⟨(y - 1 + a) / a, by dsimp only; rw [mul_div_cancel₀ _ ha.ne']; ring⟩
  rcases j with ⟨_ | _ | _ | _ | k, hk⟩
  · rintro ⟨y₁, y₂⟩
    obtain ⟨x₁, rfl⟩ := hmul_surj (Real.rpow_pos_of_pos (hr 0) (1 / β₁)) y₁
    obtain ⟨x₂, rfl⟩ := hmul_surj (Real.rpow_pos_of_pos (hr 0) (1 / β₂)) y₂
    exact ⟨(x₁, x₂), rfl⟩
  · rintro ⟨y₁, y₂⟩
    obtain ⟨x₁, rfl⟩ := hmul_surj (Real.rpow_pos_of_pos (hr 1) (1 / β₁)) y₁
    obtain ⟨x₂, rfl⟩ := hshift_surj (Real.rpow_pos_of_pos (hr 1) (1 / β₂)) y₂
    exact ⟨(x₁, x₂), rfl⟩
  · rintro ⟨y₁, y₂⟩
    obtain ⟨x₁, rfl⟩ := hshift_surj (Real.rpow_pos_of_pos (hr 2) (1 / β₁)) y₁
    obtain ⟨x₂, rfl⟩ := hmul_surj (Real.rpow_pos_of_pos (hr 2) (1 / β₂)) y₂
    exact ⟨(x₁, x₂), rfl⟩
  · rintro ⟨y₁, y₂⟩
    obtain ⟨x₁, rfl⟩ := hshift_surj (Real.rpow_pos_of_pos (hr 3) (1 / β₁)) y₁
    obtain ⟨x₂, rfl⟩ := hshift_surj (Real.rpow_pos_of_pos (hr 3) (1 / β₂)) y₂
    exact ⟨(x₁, x₂), rfl⟩
  · omega

/-- Similitude identity $d(f_j(p), f_j(q)) = r_j d(p, q)$ for `planarFourMapIFS`. -/
theorem planarAnisotropicSemimetric_planarFourMapIFS {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {r : Fin 4 → ℝ} (hr : ∀ j, 0 ≤ r j) (j : Fin 4) (p q : ℝ × ℝ) :
    planarAnisotropicSemimetric β₁ β₂ (planarFourMapIFS β₁ β₂ r j p)
      (planarFourMapIFS β₁ β₂ r j q) =
        r j * planarAnisotropicSemimetric β₁ β₂ p q := by
  have hscale : ∀ {β s : ℝ} (hβ : 0 < β), 0 ≤ s → ∀ u v : ℝ,
      |s ^ (1 / β) * (u - v)| ^ β = s * |u - v| ^ β := by
    intro β s hβ hs u v
    have hnn : 0 ≤ s ^ (1 / β) := Real.rpow_nonneg hs (1 / β)
    rw [abs_mul, abs_of_nonneg hnn, Real.mul_rpow hnn (abs_nonneg _),
      ← Real.rpow_mul hs, one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hsub₀ (a u v : ℝ) : a * u - a * v = a * (u - v) := by ring
  have hsub₁ (a u v : ℝ) : (a * u + 1 - a) - (a * v + 1 - a) = a * (u - v) := by ring
  rcases j with ⟨_ | _ | _ | _ | k, hk⟩
  · change planarAnisotropicSemimetric β₁ β₂ (planarFourMapIFS β₁ β₂ r 0 p)
        (planarFourMapIFS β₁ β₂ r 0 q) = r 0 * planarAnisotropicSemimetric β₁ β₂ p q
    simp only [planarAnisotropicSemimetric_apply, planarFourMapIFS_zero, hsub₀,
      hscale hβ₁ (hr 0), hscale hβ₂ (hr 0), ← mul_max_of_nonneg _ _ (hr 0)]
  · change planarAnisotropicSemimetric β₁ β₂ (planarFourMapIFS β₁ β₂ r 1 p)
        (planarFourMapIFS β₁ β₂ r 1 q) = r 1 * planarAnisotropicSemimetric β₁ β₂ p q
    simp only [planarAnisotropicSemimetric_apply, planarFourMapIFS_one, hsub₀, hsub₁,
      hscale hβ₁ (hr 1), hscale hβ₂ (hr 1), ← mul_max_of_nonneg _ _ (hr 1)]
  · change planarAnisotropicSemimetric β₁ β₂ (planarFourMapIFS β₁ β₂ r 2 p)
        (planarFourMapIFS β₁ β₂ r 2 q) = r 2 * planarAnisotropicSemimetric β₁ β₂ p q
    simp only [planarAnisotropicSemimetric_apply, planarFourMapIFS_two, hsub₀, hsub₁,
      hscale hβ₁ (hr 2), hscale hβ₂ (hr 2), ← mul_max_of_nonneg _ _ (hr 2)]
  · change planarAnisotropicSemimetric β₁ β₂ (planarFourMapIFS β₁ β₂ r 3 p)
        (planarFourMapIFS β₁ β₂ r 3 q) = r 3 * planarAnisotropicSemimetric β₁ β₂ p q
    simp only [planarAnisotropicSemimetric_apply, planarFourMapIFS_three, hsub₁,
      hscale hβ₁ (hr 3), hscale hβ₂ (hr 3), ← mul_max_of_nonneg _ _ (hr 3)]
  · omega

/-- Each map in `planarFourMapIFS` is a linear $\phi_j$-contraction when $r_j \in (0, 1)$. -/
theorem isSemimetricPhiContraction_planarFourMapIFS {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {r : Fin 4 → ℝ} (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) (j : Fin 4) :
    IsSemimetricPhiContraction (planarAnisotropicSemimetric β₁ β₂) (fun t ↦ r j * t)
      (planarFourMapIFS β₁ β₂ r j) := by
  refine isSemimetricPhiContraction_iff.mpr
    ⟨(isRightContinuousComparisonFunction_const_mul (hr0 j).le (hr1 j)).isComparisonFunction,
      fun p q ↦ ?_⟩
  rw [planarAnisotropicSemimetric_planarFourMapIFS hβ₁ hβ₂ (fun i ↦ (hr0 i).le) j p q]

/-- Existence and uniqueness of the compact attractor $K$ of `planarFourMapIFS` for
$\beta_1, \beta_2 > 0$ and $r_j \in (0, 1)$. -/
theorem planarFourMapIFS_attractor_existsUnique {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {r : Fin 4 → ℝ} (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) :
    ∃! K : @NonemptyCompacts (ℝ × ℝ) (semimetricTopology (planarAnisotropicSemimetric β₁ β₂)),
      (K : Set (ℝ × ℝ)) = ⋃ j : Fin 4, planarFourMapIFS β₁ β₂ r j '' (K : Set (ℝ × ℝ)) :=
  attractor_existsUnique (isRegularSemimetric_planarAnisotropicSemimetric hβ₁ hβ₂)
    (isNormalSemimetric_planarAnisotropicSemimetric hβ₁ hβ₂)
    (isSemimetricComplete_planarAnisotropicSemimetric hβ₁ hβ₂)
    (φ := fun j t ↦ r j * t)
    (fun j ↦ isRightContinuousComparisonFunction_const_mul (hr0 j).le (hr1 j))
    (isSemimetricPhiContraction_planarFourMapIFS hβ₁ hβ₂ hr0 hr1)

/-- The four open corner rectangles $(0, r_1^{1/\beta_1}) \times (0, r_1^{1/\beta_2})$,
$(0, r_2^{1/\beta_1}) \times (1 - r_2^{1/\beta_2}, 1)$,
$(1 - r_3^{1/\beta_1}, 1) \times (0, r_3^{1/\beta_2})$, and
$(1 - r_4^{1/\beta_1}, 1) \times (1 - r_4^{1/\beta_2}, 1)$ inside $(0, 1)^2$. -/
noncomputable def planarFourMapRect (β₁ β₂ : ℝ) (r : Fin 4 → ℝ) (j : Fin 4) : Set (ℝ × ℝ) :=
  match j with
  | ⟨0, _⟩ => Ioo 0 (r 0 ^ (1 / β₁)) ×ˢ Ioo 0 (r 0 ^ (1 / β₂))
  | ⟨1, _⟩ => Ioo 0 (r 1 ^ (1 / β₁)) ×ˢ Ioo (1 - r 1 ^ (1 / β₂)) 1
  | ⟨2, _⟩ => Ioo (1 - r 2 ^ (1 / β₁)) 1 ×ˢ Ioo 0 (r 2 ^ (1 / β₂))
  | ⟨_ + 3, _⟩ => Ioo (1 - r 3 ^ (1 / β₁)) 1 ×ˢ Ioo (1 - r 3 ^ (1 / β₂)) 1

/-- Unapplied equational unfolding of `planarFourMapRect`. -/
theorem planarFourMapRect_def (β₁ β₂ : ℝ) (r : Fin 4 → ℝ) :
    planarFourMapRect β₁ β₂ r = fun j ↦
      match j with
      | ⟨0, _⟩ => Ioo 0 (r 0 ^ (1 / β₁)) ×ˢ Ioo 0 (r 0 ^ (1 / β₂))
      | ⟨1, _⟩ => Ioo 0 (r 1 ^ (1 / β₁)) ×ˢ Ioo (1 - r 1 ^ (1 / β₂)) 1
      | ⟨2, _⟩ => Ioo (1 - r 2 ^ (1 / β₁)) 1 ×ˢ Ioo 0 (r 2 ^ (1 / β₂))
      | ⟨_ + 3, _⟩ => Ioo (1 - r 3 ^ (1 / β₁)) 1 ×ˢ Ioo (1 - r 3 ^ (1 / β₂)) 1 := by rfl

/-- Evaluation of `planarFourMapRect` at index `0`. -/
@[simp]
theorem planarFourMapRect_zero (β₁ β₂ : ℝ) (r : Fin 4 → ℝ) :
    planarFourMapRect β₁ β₂ r 0 = Ioo 0 (r 0 ^ (1 / β₁)) ×ˢ Ioo 0 (r 0 ^ (1 / β₂)) := by rfl

/-- Evaluation of `planarFourMapRect` at index `1`. -/
@[simp]
theorem planarFourMapRect_one (β₁ β₂ : ℝ) (r : Fin 4 → ℝ) :
    planarFourMapRect β₁ β₂ r 1 =
      Ioo 0 (r 1 ^ (1 / β₁)) ×ˢ Ioo (1 - r 1 ^ (1 / β₂)) 1 := by rfl

/-- Evaluation of `planarFourMapRect` at index `2`. -/
@[simp]
theorem planarFourMapRect_two (β₁ β₂ : ℝ) (r : Fin 4 → ℝ) :
    planarFourMapRect β₁ β₂ r 2 =
      Ioo (1 - r 2 ^ (1 / β₁)) 1 ×ˢ Ioo 0 (r 2 ^ (1 / β₂)) := by rfl

/-- Evaluation of `planarFourMapRect` at index `3`. -/
@[simp]
theorem planarFourMapRect_three (β₁ β₂ : ℝ) (r : Fin 4 → ℝ) :
    planarFourMapRect β₁ β₂ r 3 =
      Ioo (1 - r 3 ^ (1 / β₁)) 1 ×ˢ Ioo (1 - r 3 ^ (1 / β₂)) 1 := by rfl

private theorem image_prodMap_eq {g₁ g₂ : ℝ → ℝ} (A B : Set ℝ) :
    (fun p : ℝ × ℝ ↦ (g₁ p.1, g₂ p.2)) '' (A ×ˢ B) = (g₁ '' A) ×ˢ (g₂ '' B) := by
  ext ⟨y₁, y₂⟩
  simp only [mem_image, mem_prod, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x₁, x₂, ⟨hx₁, hx₂⟩, rfl, rfl⟩
    exact ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
  · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
    exact ⟨x₁, x₂, ⟨hx₁, hx₂⟩, rfl, rfl⟩

/-- Image of the open unit square $(0, 1) \times (0, 1)$ under `planarFourMapIFS β₁ β₂ r j`. -/
theorem image_planarFourMapIFS_unitSquare {β₁ β₂ : ℝ} {r : Fin 4 → ℝ} (hr : ∀ j, 0 < r j)
    (j : Fin 4) :
    planarFourMapIFS β₁ β₂ r j '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) =
      planarFourMapRect β₁ β₂ r j := by
  rcases j with ⟨_ | _ | _ | _ | k, hk⟩
  · change planarFourMapIFS β₁ β₂ r 0 '' (Ioo 0 1 ×ˢ Ioo 0 1) = planarFourMapRect β₁ β₂ r 0
    have heq : planarFourMapIFS β₁ β₂ r 0 =
        fun p : ℝ × ℝ ↦ (r 0 ^ (1 / β₁) * p.1, r 0 ^ (1 / β₂) * p.2) := by funext p; rfl
    rw [heq, image_prodMap_eq (g₁ := fun t ↦ r 0 ^ (1 / β₁) * t)
      (g₂ := fun t ↦ r 0 ^ (1 / β₂) * t), image_mul_Ioo (Real.rpow_pos_of_pos (hr 0) _),
      image_mul_Ioo (Real.rpow_pos_of_pos (hr 0) _), planarFourMapRect_zero]
  · change planarFourMapIFS β₁ β₂ r 1 '' (Ioo 0 1 ×ˢ Ioo 0 1) = planarFourMapRect β₁ β₂ r 1
    have heq : planarFourMapIFS β₁ β₂ r 1 = fun p : ℝ × ℝ ↦
        (r 1 ^ (1 / β₁) * p.1, r 1 ^ (1 / β₂) * p.2 + 1 - r 1 ^ (1 / β₂)) := by funext p; rfl
    rw [heq, image_prodMap_eq (g₁ := fun t ↦ r 1 ^ (1 / β₁) * t)
      (g₂ := fun t ↦ r 1 ^ (1 / β₂) * t + 1 - r 1 ^ (1 / β₂)),
      image_mul_Ioo (Real.rpow_pos_of_pos (hr 1) _),
      image_mul_shift_Ioo (Real.rpow_pos_of_pos (hr 1) _), planarFourMapRect_one]
  · change planarFourMapIFS β₁ β₂ r 2 '' (Ioo 0 1 ×ˢ Ioo 0 1) = planarFourMapRect β₁ β₂ r 2
    have heq : planarFourMapIFS β₁ β₂ r 2 = fun p : ℝ × ℝ ↦
        (r 2 ^ (1 / β₁) * p.1 + 1 - r 2 ^ (1 / β₁), r 2 ^ (1 / β₂) * p.2) := by funext p; rfl
    rw [heq, image_prodMap_eq (g₁ := fun t ↦ r 2 ^ (1 / β₁) * t + 1 - r 2 ^ (1 / β₁))
      (g₂ := fun t ↦ r 2 ^ (1 / β₂) * t),
      image_mul_shift_Ioo (Real.rpow_pos_of_pos (hr 2) _),
      image_mul_Ioo (Real.rpow_pos_of_pos (hr 2) _), planarFourMapRect_two]
  · change planarFourMapIFS β₁ β₂ r 3 '' (Ioo 0 1 ×ˢ Ioo 0 1) = planarFourMapRect β₁ β₂ r 3
    have heq : planarFourMapIFS β₁ β₂ r 3 = fun p : ℝ × ℝ ↦
        (r 3 ^ (1 / β₁) * p.1 + 1 - r 3 ^ (1 / β₁),
          r 3 ^ (1 / β₂) * p.2 + 1 - r 3 ^ (1 / β₂)) := by funext p; rfl
    rw [heq, image_prodMap_eq (g₁ := fun t ↦ r 3 ^ (1 / β₁) * t + 1 - r 3 ^ (1 / β₁))
      (g₂ := fun t ↦ r 3 ^ (1 / β₂) * t + 1 - r 3 ^ (1 / β₂)),
      image_mul_shift_Ioo (Real.rpow_pos_of_pos (hr 3) _),
      image_mul_shift_Ioo (Real.rpow_pos_of_pos (hr 3) _), planarFourMapRect_three]
  · omega

/-- The open unit square $(0, 1) \times (0, 1)$ is nonempty. -/
theorem nonempty_unitSquare : (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).Nonempty :=
  ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num⟩⟩

/-- The open unit square $(0, 1) \times (0, 1)$ is bounded under
`planarAnisotropicSemimetric β₁ β₂`. -/
theorem isSemimetricBounded_planarAnisotropicSemimetric_unitSquare {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) :
    IsSemimetricBounded (planarAnisotropicSemimetric β₁ β₂)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  refine isSemimetricBounded_iff.mpr ⟨(0, 0), 1, zero_lt_one, ?_⟩
  rw [semimetricBall_planarAnisotropicSemimetric hβ₁ hβ₂ (0, 0) zero_lt_one, Real.one_rpow,
    Real.one_rpow]
  intro p hp
  exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩

/-- The open unit square $(0, 1) \times (0, 1)$ is open in
`semimetricTopology (planarAnisotropicSemimetric β₁ β₂)`. -/
theorem isOpen_semimetricTopology_planarAnisotropicSemimetric_unitSquare {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    @IsOpen (ℝ × ℝ) (semimetricTopology (planarAnisotropicSemimetric β₁ β₂))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  rw [semimetricTopology_planarAnisotropicSemimetric_eq hβ₁ hβ₂]
  exact isOpen_Ioo.prod isOpen_Ioo

/-- For $\beta_1, \beta_2 > 0$ and $r_j \in (0, 1)$, the open unit square $V = (0, 1)^2$ satisfies
$\bigcup_{j=1}^4 f_j(V) \subseteq V$. -/
theorem planarFourMapIFS_iUnion_image_unitSquare_subset {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) {r : Fin 4 → ℝ} (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) :
    (⋃ j : Fin 4, planarFourMapIFS β₁ β₂ r j '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) ⊆
      Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  refine iUnion_subset fun j ↦ ?_
  rw [image_planarFourMapIFS_unitSquare hr0 j]
  have h1_lt : ∀ i : Fin 4, r i ^ (1 / β₁) < 1 := fun i ↦
    Real.rpow_lt_one (hr0 i).le (hr1 i) (one_div_pos.mpr hβ₁)
  have h2_lt : ∀ i : Fin 4, r i ^ (1 / β₂) < 1 := fun i ↦
    Real.rpow_lt_one (hr0 i).le (hr1 i) (one_div_pos.mpr hβ₂)
  rcases j with ⟨_ | _ | _ | _ | k, hk⟩
  · change planarFourMapRect β₁ β₂ r 0 ⊆ Ioo 0 1 ×ˢ Ioo 0 1
    rw [planarFourMapRect_zero]
    exact fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans (h1_lt 0)⟩, ⟨hp.2.1, hp.2.2.trans (h2_lt 0)⟩⟩
  · change planarFourMapRect β₁ β₂ r 1 ⊆ Ioo 0 1 ×ˢ Ioo 0 1
    rw [planarFourMapRect_one]
    exact fun p hp ↦
      ⟨⟨hp.1.1, hp.1.2.trans (h1_lt 1)⟩, ⟨by linarith [hp.2.1, h2_lt 1], hp.2.2⟩⟩
  · change planarFourMapRect β₁ β₂ r 2 ⊆ Ioo 0 1 ×ˢ Ioo 0 1
    rw [planarFourMapRect_two]
    exact fun p hp ↦
      ⟨⟨by linarith [hp.1.1, h1_lt 2], hp.1.2⟩, ⟨hp.2.1, hp.2.2.trans (h2_lt 2)⟩⟩
  · change planarFourMapRect β₁ β₂ r 3 ⊆ Ioo 0 1 ×ˢ Ioo 0 1
    rw [planarFourMapRect_three]
    exact fun p hp ↦
      ⟨⟨by linarith [hp.1.1, h1_lt 3], hp.1.2⟩, ⟨by linarith [hp.2.1, h2_lt 3], hp.2.2⟩⟩
  · omega

/-- When the four corner rectangles `planarFourMapRect β₁ β₂ r j` are pairwise disjoint, the
open-set-condition images `planarFourMapIFS β₁ β₂ r j '' ((0, 1) × (0, 1))` are pairwise
disjoint. -/
theorem planarFourMapIFS_pairwise_disjoint_image_unitSquare {β₁ β₂ : ℝ} {r : Fin 4 → ℝ}
    (hr0 : ∀ j, 0 < r j)
    (hdisj : Pairwise (fun i j : Fin 4 ↦
      Disjoint (planarFourMapRect β₁ β₂ r i) (planarFourMapRect β₁ β₂ r j))) :
    Pairwise (fun i j : Fin 4 ↦
      Disjoint (planarFourMapIFS β₁ β₂ r i '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
        (planarFourMapIFS β₁ β₂ r j '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))) := by
  intro i j hij
  rw [image_planarFourMapIFS_unitSquare hr0 i, image_planarFourMapIFS_unitSquare hr0 j]
  exact hdisj hij

end PlanarAnisotropicSemimetric

end Papers.arxiv_2608_16817
