module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2608_22488.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Euclidean Ball Volume Bounds (Supporting Theorem 3.1)

Self-contained Lebesgue-volume lower bound and shifted-ball volume-difference upper bound in
$\ell_2^d$ ($d \ge 1$), proved unconditionally under standard Lean axioms via inscribed cubes,
Householder reflections, and Fubini slicing.

## Main results

- `volume_closedBall_lower_bound`: inscribed-cube bound
  $\mathrm{vol}(B_2(0, R)) \ge (2R / \sqrt{d})^d$.
- `volume_closedBall_diff_le`: shifted-ball volume difference bound
  $\mathrm{vol}(B_2(0, R) \setminus B_2(v, R)) \le
  \frac{4\sqrt{d}}{3} \frac{\|v\|_2}{R} \mathrm{vol}(B_2(0, R))$.
- `two_sqrt_pow_le_two_rpow_mul_logb`: $(2\sqrt{d})^d \le 2^{d \log_2 d}$ for $d \ge 4$.
-/

public section

namespace Papers.arxiv_2608_22488

open MeasureTheory
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Elementary Euclidean ball volume lower bound and shifted-ball difference bound -/

/-- Inscribed-cube lower bound on the Euclidean ball volume:
$\mathrm{vol}(B_2(0, R)) \ge (2R / \sqrt{d})^d$ for all $d \ge 1$ and $R > 0$. -/
theorem volume_closedBall_lower_bound {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal ((2 * R / Real.sqrt d) ^ d) ≤
      volume (Metric.closedBall (0 : L2 d) R) := by
  set a : ℝ := R / Real.sqrt d
  have ha : 0 < a := div_pos hR (Real.sqrt_pos.2 (by exact_mod_cast hd))
  let Q : Set (Fin d → ℝ) := Set.univ.pi (fun _ : Fin d => Set.Icc (-a) a)
  have hsub : Q ⊆ (WithLp.toLp 2) ⁻¹' Metric.closedBall (0 : L2 d) R := by
    intro v hv
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin d, ‖(WithLp.toLp 2 v) i‖ ^ 2 ≤ a ^ 2 := by
        intro i
        have hi := hv i (Set.mem_univ i)
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [hi.1, hi.2]
      calc ∑ i : Fin d, ‖(WithLp.toLp 2 v) i‖ ^ 2
          ≤ ∑ _i : Fin d, a ^ 2 := Finset.sum_le_sum (fun i _ => hterm i)
        _ = (d : ℝ) * a ^ 2 := by simp
        _ = R ^ 2 := by
          have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
          simp only [a, div_pow, Real.sq_sqrt hd0.le]
          field_simp [hd0.ne']
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hvolQ : volume Q = ENNReal.ofReal ((2 * R / Real.sqrt d) ^ d) := by
    simp only [Q, volume_pi_pi, Real.volume_Icc, sub_neg_eq_add, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith)]
    congr 1
    simp only [a]
    ring
  rw [← (PiLp.volume_preserving_toLp (ι := Fin d)).measure_preimage
    measurableSet_closedBall.nullMeasurableSet, ← hvolQ]
  exact measure_mono hsub

theorem volume_closedBall_pos {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    0 < volume (Metric.closedBall (0 : L2 d) R) := by
  have hpos : 0 < ENNReal.ofReal ((2 * R / Real.sqrt d) ^ d) := by
    rw [ENNReal.ofReal_pos]
    exact pow_pos (div_pos (by linarith) (Real.sqrt_pos.2 (by exact_mod_cast hd))) d
  exact lt_of_lt_of_le hpos (volume_closedBall_lower_bound hd hR)

theorem volume_closedBall_ne_top {d : ℕ} (R : ℝ) :
    volume (Metric.closedBall (0 : L2 d) R) ≠ ⊤ :=
  (isCompact_closedBall (0 : L2 d) R).measure_lt_top.ne

/-- Householder reflection in $\ell_2^d$ mapping any unit vector `u` to any unit vector `e`. -/
private noncomputable def householderEquiv {d : ℕ} (u e : L2 d)
    (_hu : ‖u‖ = 1) (_he : ‖e‖ = 1) : L2 d ≃ₗᵢ[ℝ] L2 d := by
  classical
  exact if hue : u = e then LinearIsometryEquiv.refl ℝ (L2 d)
  else
    let a : L2 d := u - e
    have ha_ne : a ≠ 0 := sub_ne_zero.2 hue
    have ha_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ha_ne)
    let T : L2 d →ₗ[ℝ] L2 d :=
      { toFun := fun x => x - ((2 * ⟪x, a⟫) / ‖a‖ ^ 2) • a
        map_add' := fun x y => by
          rw [inner_add_left]
          have hsc : (2 * (⟪x, a⟫ + ⟪y, a⟫)) / ‖a‖ ^ 2 =
              (2 * ⟪x, a⟫) / ‖a‖ ^ 2 + (2 * ⟪y, a⟫) / ‖a‖ ^ 2 := by ring
          rw [hsc, add_smul]
          abel
        map_smul' := fun r x => by
          simp only [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real]
          have hsc : (2 * (r * ⟪x, a⟫)) / ‖a‖ ^ 2 = r * ((2 * ⟪x, a⟫) / ‖a‖ ^ 2) := by ring
          rw [hsc, mul_smul, ← smul_sub] }
    have hnorm : ∀ x : L2 d, ‖T x‖ = ‖x‖ := by
      intro x
      have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm a x]
        field_simp [ha_sq]
        ring
      nlinarith [norm_nonneg (T x), norm_nonneg x]
    have hinv : ∀ x : L2 d, T (T x) = x := by
      intro x
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have hc : (2 * (⟪x, a⟫ - 2 * ⟪x, a⟫ / ‖a‖ ^ 2 * ‖a‖ ^ 2)) / ‖a‖ ^ 2 =
          -((2 * ⟪x, a⟫) / ‖a‖ ^ 2) := by
        field_simp [ha_sq]; ring
      rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
    { toLinearEquiv := LinearEquiv.ofInvolutive T hinv
      norm_map' := hnorm }

private theorem householderEquiv_apply {d : ℕ} (u e : L2 d) (hu : ‖u‖ = 1) (he : ‖e‖ = 1) :
    householderEquiv u e hu he u = e := by
  classical
  unfold householderEquiv
  split_ifs with hue
  · exact hue
  · change u - ((2 * ⟪u, u - e⟫) / ‖u - e‖ ^ 2) • (u - e) = e
    have ha_ne : u - e ≠ 0 := sub_ne_zero.2 hue
    have ha_sq : ‖u - e‖ ^ 2 = 2 - 2 * ⟪u, e⟫ := by
      rw [norm_sub_sq_real, hu, he]; ring
    have hinner : ⟪u, u - e⟫ = 1 - ⟪u, e⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hu]; ring
    have ha_sq_ne : ‖u - e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ha_ne)
    have hcoeff : (2 * ⟪u, u - e⟫) / ‖u - e‖ ^ 2 = 1 := by
      rw [div_eq_one_iff_eq ha_sq_ne, hinner, ha_sq]
      ring
    rw [hcoeff, one_smul, sub_sub_cancel]

/-- Unit-ball slice lower bound: for $d = m + 1 \ge 1$,
$\mathrm{vol}_{m+1}(B_{m+1}(0, 1)) \ge \frac{3}{4\sqrt{m+1}} \mathrm{vol}_m(B_m(0, 1))$. -/
private theorem volume_unitBall_succ_ge (m : ℕ) :
    ENNReal.ofReal (3 / (4 * Real.sqrt (m + 1))) *
        volume (Metric.closedBall (0 : L2 m) 1) ≤
      volume (Metric.closedBall (0 : L2 (m + 1)) 1) := by
  set d : ℕ := m + 1
  have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_pos m
  set a : ℝ := 1 / (2 * Real.sqrt d)
  have ha_pos : 0 < a := by positivity
  have ha_sq : a ^ 2 = 1 / (4 * (d : ℝ)) := by
    simp only [a, div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ d)]
    ring
  set r : ℝ := Real.sqrt (1 - a ^ 2)
  have h1ma_pos : 0 < 1 - a ^ 2 := by
    rw [ha_sq]; have : 1 / (4 * (d : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hr_pos : 0 < r := Real.sqrt_pos.2 h1ma_pos
  have hr_sq : r ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h1ma_pos.le
  -- Embed `[-a, a] × B_m(0, r)` into `B_{m+1}(0, 1)` via `MeasurableEquiv.piFinSuccAbove` at `0`.
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmp_e : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  set B_m_r : Set (Fin m → ℝ) := (WithLp.toLp 2) ⁻¹' Metric.closedBall (0 : L2 m) r
  set B_d_1 : Set (Fin (m + 1) → ℝ) := (WithLp.toLp 2) ⁻¹' Metric.closedBall (0 : L2 (m + 1)) 1
  have hsub : e.symm ⁻¹' B_d_1 ⊇ Set.Icc (-a) a ×ˢ B_m_r := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    simp only [Set.mem_preimage, B_d_1, Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 (e.symm (t, z))‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      have h0 : ‖(WithLp.toLp 2 (e.symm (t, z))) 0‖ ^ 2 = t ^ 2 := by
        simp [e, Real.norm_eq_abs, sq_abs]
      have htail : ∑ i : Fin m, ‖(WithLp.toLp 2 (e.symm (t, z))) i.succ‖ ^ 2 =
          ‖WithLp.toLp 2 z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [e]
      rw [h0, htail]
      have ht_sq : t ^ 2 ≤ a ^ 2 := by nlinarith [ht.1, ht.2]
      have hz_le : ‖WithLp.toLp 2 z‖ ≤ r := by
        simpa [B_m_r, Metric.mem_closedBall, dist_zero_right] using hz
      have hz_sq : ‖WithLp.toLp 2 z‖ ^ 2 ≤ r ^ 2 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 z)]
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (e.symm (t, z)))]
  have hvol_Bm_r : volume B_m_r =
    ENNReal.ofReal (r ^ m) * volume (Metric.closedBall (0 : L2 m) 1) := by
    rw [(PiLp.volume_preserving_toLp (ι := Fin m)).measure_preimage
      measurableSet_closedBall.nullMeasurableSet]
    have hsmul : Metric.closedBall (0 : L2 m) r = r • Metric.closedBall (0 : L2 m) 1 := by
      ext y
      simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
      constructor
      · intro hy
        refine ⟨r⁻¹ • y, ?_, smul_inv_smul₀ hr_pos.ne' y⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
        calc r⁻¹ * ‖y‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hy (inv_nonneg.2 hr_pos.le)
          _ = 1 := inv_mul_cancel₀ hr_pos.ne'
      · rintro ⟨x, hx, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
        nlinarith
    rw [hsmul, Measure.addHaar_smul_of_nonneg _ hr_pos.le, finrank_euclideanSpace_fin]
  have hvol_Bd : volume (Metric.closedBall (0 : L2 (m + 1)) 1) = volume (e.symm ⁻¹' B_d_1) := by
    rw [← (PiLp.volume_preserving_toLp (ι := Fin (m + 1))).measure_preimage
      measurableSet_closedBall.nullMeasurableSet]
    have hB_meas : MeasurableSet B_d_1 :=
      measurableSet_closedBall.preimage (PiLp.continuous_toLp 2 _).measurable
    rw [← hmp_e.measure_preimage (hB_meas.preimage e.symm.measurable).nullMeasurableSet]
    congr 1; ext v; simp [B_d_1, Metric.mem_closedBall, dist_zero_right]
  have hprod_le : volume (Set.Icc (-a) a) * volume B_m_r ≤
      volume (Metric.closedBall (0 : L2 (m + 1)) 1) := by
    rw [hvol_Bd, ← Measure.prod_prod]
    exact measure_mono hsub
  rw [Real.volume_Icc, sub_neg_eq_add, hvol_Bm_r, ← mul_assoc,
    ← ENNReal.ofReal_mul (by linarith)] at hprod_le
  -- Bound `(2 * a) * r ^ m ≥ 3 / (4 * √d)` using `r ^ m ≥ (1 - a^2) ^ d ≥ 1 - d * a^2 = 3/4`.
  have hrm_ge : (3 / 4 : ℝ) ≤ r ^ m := by
    have hr1 : r ≤ 1 := by
      have : r ^ 2 ≤ 1 := by linarith [sq_nonneg a]
      nlinarith
    have h1 : (1 - a ^ 2) ^ d ≤ r ^ m := by
      have hpow_le : r ^ (2 * d) ≤ r ^ m :=
        pow_le_pow_of_le_one hr_pos.le hr1 (by omega : m ≤ 2 * d)
      have h2d : r ^ (2 * d) = (1 - a ^ 2) ^ d := by
        rw [pow_mul, hr_sq]
      linarith
    have hbern : 1 - (d : ℝ) * a ^ 2 ≤ (1 - a ^ 2) ^ d := by
      have h2 := one_add_mul_le_pow (a := -(a ^ 2)) (by linarith : (-2 : ℝ) ≤ -(a ^ 2)) d
      simpa [sub_eq_add_neg, mul_neg] using h2
    have hda : (d : ℝ) * a ^ 2 = 1 / 4 := by
      rw [ha_sq]; field_simp [(by linarith : (d : ℝ) ≠ 0)]
    linarith
  have h2a : a + a = 1 / Real.sqrt d := by simp only [a]; field_simp; ring
  have hcoeff : 3 / (4 * Real.sqrt d) ≤ (a + a) * r ^ m := by
    rw [h2a]
    calc 3 / (4 * Real.sqrt d) = (1 / Real.sqrt d) * (3 / 4) := by ring
      _ ≤ (1 / Real.sqrt d) * r ^ m := mul_le_mul_of_nonneg_left hrm_ge (by positivity)
  have hstep_mul : ENNReal.ofReal (3 / (4 * Real.sqrt d)) *
        volume (Metric.closedBall (0 : L2 m) 1) ≤
      ENNReal.ofReal ((a + a) * r ^ m) * volume (Metric.closedBall (0 : L2 m) 1) := by
    gcongr
  have hd_cast : (d : ℝ) = (m : ℝ) + 1 := by simp [d]
  simpa [hd_cast] using hstep_mul.trans hprod_le

/-- Unit-ball slice upper bound for an axis-aligned shift $s e_0$ ($s \ge 0$):
$\mathrm{vol}_{m+1}(B_{m+1}(0, 1) \setminus B_{m+1}(s e_0, 1)) \le s \cdot \mathrm{vol}_m(B_m(0,
  1))$. -/
private theorem volume_unitBall_diff_single_le (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    volume (Metric.closedBall (0 : L2 (m + 1)) 1 \
        Metric.closedBall (EuclideanSpace.single (0 : Fin (m + 1)) s) 1) ≤
      ENNReal.ofReal s * volume (Metric.closedBall (0 : L2 m) 1) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmp_e : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  set S : Set (L2 (m + 1)) :=
    Metric.closedBall (0 : L2 (m + 1)) 1 \
      Metric.closedBall (EuclideanSpace.single (0 : Fin (m + 1)) s) 1
  have hSm : MeasurableSet S := measurableSet_closedBall.diff measurableSet_closedBall
  set S_pi : Set (Fin (m + 1) → ℝ) := (WithLp.toLp 2) ⁻¹' S
  have hS_pi_m : MeasurableSet S_pi := hSm.preimage (PiLp.continuous_toLp 2 _).measurable
  set S_prod : Set (ℝ × (Fin m → ℝ)) := e.symm ⁻¹' S_pi
  have hS_prod_m : MeasurableSet S_prod := hS_pi_m.preimage e.symm.measurable
  have hvol_eq : volume S = (volume.prod volume) S_prod := by
    rw [← (PiLp.volume_preserving_toLp (ι := Fin (m + 1))).measure_preimage hSm.nullMeasurableSet]
    have h1 : (volume : Measure (Fin (m + 1) → ℝ)) S_pi =
        (volume : Measure (ℝ × (Fin m → ℝ))) S_prod := by
      rw [← hmp_e.measure_preimage hS_prod_m.nullMeasurableSet]
      congr 1; ext v; simp [S_prod]
    exact h1
  rw [hvol_eq, Measure.prod_apply_symm hS_prod_m]
  set B_m : Set (Fin m → ℝ) := (WithLp.toLp 2) ⁻¹' Metric.closedBall (0 : L2 m) 1
  have hBm_m : MeasurableSet B_m :=
    measurableSet_closedBall.preimage (PiLp.continuous_toLp 2 _).measurable
  have hslice : ∀ z : Fin m → ℝ,
      volume ((Prod.mk · z) ⁻¹' S_prod) ≤
        Set.indicator B_m (fun _ => ENNReal.ofReal s) z := by
    intro z
    by_cases hz : z ∈ B_m
    · rw [Set.indicator_of_mem hz]
      have hz_norm : ‖WithLp.toLp 2 z‖ ^ 2 ≤ 1 := by
        have h1 : ‖WithLp.toLp 2 z‖ ≤ 1 := by
          simpa [B_m, Metric.mem_closedBall, dist_zero_right] using hz
        nlinarith [norm_nonneg (WithLp.toLp 2 z)]
      set r := Real.sqrt (1 - ‖WithLp.toLp 2 z‖ ^ 2)
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have hr_sq : r ^ 2 = 1 - ‖WithLp.toLp 2 z‖ ^ 2 := Real.sq_sqrt (by linarith)
      have hsub : (Prod.mk · z) ⁻¹' S_prod ⊆ Set.Icc (-r) (s - r) := by
        intro t ht
        simp only [Set.mem_preimage, S_prod, S_pi, S, Set.mem_sdiff, Metric.mem_closedBall,
          dist_zero_right] at ht
        rcases ht with ⟨hin, hout⟩
        have h1 : t ^ 2 + ‖WithLp.toLp 2 z‖ ^ 2 ≤ 1 := by
          have hsq : ‖WithLp.toLp 2 (e.symm (t, z))‖ ^ 2 ≤ 1 := by
            nlinarith [norm_nonneg (WithLp.toLp 2 (e.symm (t, z)))]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at hsq
          have h0 : ‖(WithLp.toLp 2 (e.symm (t, z))) 0‖ ^ 2 = t ^ 2 := by
            simp [e, Real.norm_eq_abs, sq_abs]
          have htail : ∑ i : Fin m, ‖(WithLp.toLp 2 (e.symm (t, z))) i.succ‖ ^ 2 =
              ‖WithLp.toLp 2 z‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp [e]
          linarith
        have h2 : 1 < (t - s) ^ 2 + ‖WithLp.toLp 2 z‖ ^ 2 := by
          push Not at hout
          have hsq : 1 < dist (WithLp.toLp 2 (e.symm (t, z)))
              (EuclideanSpace.single (0 : Fin (m + 1)) s) ^ 2 := by nlinarith
          rw [dist_l2_sq_eq_sum, Fin.sum_univ_succ] at hsq
          have h0 : ((WithLp.toLp 2 (e.symm (t, z))) 0 -
              EuclideanSpace.single (0 : Fin (m + 1)) s 0) ^ 2 = (t - s) ^ 2 := by
            simp [e]
          have htail : ∑ i : Fin m, ((WithLp.toLp 2 (e.symm (t, z))) i.succ -
              EuclideanSpace.single (0 : Fin (m + 1)) s i.succ) ^ 2 =
              ‖WithLp.toLp 2 z‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp [e, Real.norm_eq_abs, sq_abs]
          linarith
        have htsq : t ^ 2 ≤ r ^ 2 := by linarith
        have hlo : -r ≤ t := by nlinarith
        have hhi_r : t ≤ r := by nlinarith
        have hdiff_gt : r ^ 2 < (t - s) ^ 2 := by linarith
        have hhi : t ≤ s - r := by
          by_contra hgt
          push Not at hgt
          -- Since `t ≤ r ≤ r + s` and `s - r < t`, we have `|t - s| < r`, contradicting `r^2 <
          -- (t-s)^2`.
          have hts1 : -r < t - s := by linarith
          have hts2 : t - s ≤ r := by linarith
          nlinarith
        exact ⟨hlo, hhi⟩
      calc volume ((Prod.mk · z) ⁻¹' S_prod)
          ≤ volume (Set.Icc (-r) (s - r)) := measure_mono hsub
        _ = ENNReal.ofReal s := by rw [Real.volume_Icc]; congr 1; ring
    · rw [Set.indicator_of_notMem hz]
      have hempty : (Prod.mk · z) ⁻¹' S_prod = ∅ := by
        ext t
        simp only [Set.mem_preimage, S_prod, S_pi, S, Set.mem_sdiff, Metric.mem_closedBall,
          dist_zero_right, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hin, _⟩
        apply hz
        simp only [B_m, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖WithLp.toLp 2 (e.symm (t, z))‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg (WithLp.toLp 2 (e.symm (t, z)))]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at hsq
        have htail : ∑ i : Fin m, ‖(WithLp.toLp 2 (e.symm (t, z))) i.succ‖ ^ 2 =
            ‖WithLp.toLp 2 z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp [e]
        have hz_sq : ‖WithLp.toLp 2 z‖ ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg ‖(WithLp.toLp 2 (e.symm (t, z))) 0‖]
        nlinarith [norm_nonneg (WithLp.toLp 2 z)]
      rw [hempty, measure_empty]
  calc ∫⁻ z, volume ((Prod.mk · z) ⁻¹' S_prod)
      ≤ ∫⁻ z, Set.indicator B_m (fun _ => ENNReal.ofReal s) z := lintegral_mono hslice
    _ = ENNReal.ofReal s * volume B_m := by rw [lintegral_indicator_const hBm_m]
    _ = ENNReal.ofReal s * volume (Metric.closedBall (0 : L2 m) 1) := by
        rw [(PiLp.volume_preserving_toLp (ι := Fin m)).measure_preimage
          measurableSet_closedBall.nullMeasurableSet]

/-- Shifted-ball volume difference bound in $\ell_2^d$ ($d \ge 1$):
$\mathrm{vol}(B_2(0, R) \setminus B_2(v, R)) \le
\frac{4\sqrt{d}}{3} \cdot \frac{\|v\|_2}{R} \cdot \mathrm{vol}(B_2(0, R))$. -/
theorem volume_closedBall_diff_le {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (v : L2 d) :
    (volume (Metric.closedBall (0 : L2 d) R \ Metric.closedBall v R)).toReal ≤
      (4 * Real.sqrt d / 3) * (‖v‖ / R) * (volume (Metric.closedBall (0 : L2 d) R)).toReal := by
  cases d with
  | zero => omega
  | succ m =>
    set w : L2 (m + 1) := R⁻¹ • v
    have hw_norm : ‖w‖ = ‖v‖ / R := by
      simp only [w, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), div_eq_inv_mul]
    -- Scale both balls by `R` to reduce to the unit ball `R = 1`.
    have hsmul_diff : Metric.closedBall (0 : L2 (m + 1)) R \ Metric.closedBall v R =
        R • (Metric.closedBall (0 : L2 (m + 1)) 1 \ Metric.closedBall w 1) := by
      ext y
      simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨R⁻¹ • y, ⟨?_, ?_⟩, smul_inv_smul₀ hR.ne' y⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
          calc R⁻¹ * ‖y‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hR.le)
            _ = 1 := inv_mul_cancel₀ hR.ne'
        · intro hle
          apply h2
          rw [show v = R • w from (smul_inv_smul₀ hR.ne' v).symm,
            show y = R • (R⁻¹ • y) from (smul_inv_smul₀ hR.ne' y).symm,
            dist_smul₀, Real.norm_of_nonneg hR.le]
          nlinarith
      · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg hR.le]; nlinarith
        · intro hle
          apply h2
          rw [show v = R • w from (smul_inv_smul₀ hR.ne' v).symm,
            dist_smul₀, Real.norm_of_nonneg hR.le] at hle
          nlinarith
    have hsmul_ball : Metric.closedBall (0 : L2 (m + 1)) R =
        R • Metric.closedBall (0 : L2 (m + 1)) 1 := by
      ext y
      simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
      constructor
      · intro hy
        refine ⟨R⁻¹ • y, ?_, smul_inv_smul₀ hR.ne' y⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
        calc R⁻¹ * ‖y‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hy (inv_nonneg.2 hR.le)
          _ = 1 := inv_mul_cancel₀ hR.ne'
      · rintro ⟨x, hx, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg hR.le]; nlinarith
    rw [hsmul_diff, hsmul_ball, Measure.addHaar_smul_of_nonneg _ hR.le,
      Measure.addHaar_smul_of_nonneg _ hR.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hmain_unit :
        (volume (Metric.closedBall (0 : L2 (m + 1)) 1 \ Metric.closedBall w 1)).toReal ≤
          (4 * Real.sqrt (m + 1) / 3) * ‖w‖ *
            (volume (Metric.closedBall (0 : L2 (m + 1)) 1)).toReal := by
      by_cases hw0 : ‖w‖ = 0
      · have hweq : w = 0 := norm_eq_zero.1 hw0
        rw [hweq]
        simp
      · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
        set u : L2 (m + 1) := ‖w‖⁻¹ • w
        set e0 : L2 (m + 1) := EuclideanSpace.single (0 : Fin (m + 1)) 1
        have hu : ‖u‖ = 1 := by
          simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le)]
          exact inv_mul_cancel₀ hw_pos.ne'
        have he0 : ‖e0‖ = 1 := by simp [e0]
        let T := householderEquiv u e0 hu he0
        have hTw : T w = EuclideanSpace.single (0 : Fin (m + 1)) ‖w‖ := by
          have hw_eq : w = ‖w‖ • u := by simp only [u, smul_inv_smul₀ hw_pos.ne']
          conv_lhs => rw [hw_eq]
          rw [map_smul, householderEquiv_apply u e0 hu he0]
          ext i
          by_cases hi : i = 0
          · subst hi; simp [e0]
          · simp [e0, EuclideanSpace.single, hi]
        have hpre : T ⁻¹' (Metric.closedBall (0 : L2 (m + 1)) 1 \
              Metric.closedBall (EuclideanSpace.single (0 : Fin (m + 1)) ‖w‖) 1) =
            Metric.closedBall (0 : L2 (m + 1)) 1 \ Metric.closedBall w 1 := by
          ext x
          simp only [Set.mem_preimage, Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right,
            T.norm_map, ← hTw, T.dist_map]
        have hrot : volume (Metric.closedBall (0 : L2 (m + 1)) 1 \ Metric.closedBall w 1) =
            volume (Metric.closedBall (0 : L2 (m + 1)) 1 \
              Metric.closedBall (EuclideanSpace.single (0 : Fin (m + 1)) ‖w‖) 1) := by
          rw [← hpre, T.measurePreserving.measure_preimage
            (measurableSet_closedBall.diff measurableSet_closedBall).nullMeasurableSet]
        rw [hrot]
        have hup := volume_unitBall_diff_single_le m (norm_nonneg w)
        have hlo := volume_unitBall_succ_ge m
        have hbm_ne_top : volume (Metric.closedBall (0 : L2 m) 1) ≠ ⊤ :=
          volume_closedBall_ne_top 1
        have hbd_ne_top : volume (Metric.closedBall (0 : L2 (m + 1)) 1) ≠ ⊤ :=
          volume_closedBall_ne_top 1
        have hup_r : (volume (Metric.closedBall (0 : L2 (m + 1)) 1 \
              Metric.closedBall (EuclideanSpace.single (0 : Fin (m + 1)) ‖w‖) 1)).toReal ≤
            ‖w‖ * (volume (Metric.closedBall (0 : L2 m) 1)).toReal := by
          have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbm_ne_top) hup
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg w)] at this
        have hlo_r : (3 / (4 * Real.sqrt (m + 1))) *
              (volume (Metric.closedBall (0 : L2 m) 1)).toReal ≤
            (volume (Metric.closedBall (0 : L2 (m + 1)) 1)).toReal := by
          have := ENNReal.toReal_mono hbd_ne_top hlo
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
        have hbm_le : (volume (Metric.closedBall (0 : L2 m) 1)).toReal ≤
            (4 * Real.sqrt (m + 1) / 3) *
              (volume (Metric.closedBall (0 : L2 (m + 1)) 1)).toReal := by
          have hpos : 0 < 3 / (4 * Real.sqrt (m + 1)) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hlo_r
            (by positivity : 0 ≤ 4 * Real.sqrt (m + 1) / 3)
          have hcancel : (4 * Real.sqrt (m + 1) / 3) * (3 / (4 * Real.sqrt (m + 1))) = 1 := by
            have : Real.sqrt (m + 1) ≠ 0 := by positivity
            field_simp [this]
          rw [← mul_assoc, hcancel, one_mul] at hmul
          exact hmul
        calc (volume (Metric.closedBall (0 : L2 (m + 1)) 1 \
                Metric.closedBall (EuclideanSpace.single (0 : Fin (m + 1)) ‖w‖) 1)).toReal
            ≤ ‖w‖ * (volume (Metric.closedBall (0 : L2 m) 1)).toReal := hup_r
          _ ≤ ‖w‖ * ((4 * Real.sqrt (m + 1) / 3) *
                (volume (Metric.closedBall (0 : L2 (m + 1)) 1)).toReal) :=
              mul_le_mul_of_nonneg_left hbm_le (norm_nonneg w)
          _ = (4 * Real.sqrt (m + 1) / 3) * ‖w‖ *
                (volume (Metric.closedBall (0 : L2 (m + 1)) 1)).toReal := by ring
    rw [hw_norm] at hmain_unit
    have hRp : (0 : ℝ) ≤ R ^ (m + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hmain_unit hRp
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith

/-- Comparison $(2\sqrt{d})^d \le 2^{d \log_2 d}$ for $d \ge 4$. -/
theorem two_sqrt_pow_le_two_rpow_mul_logb {d : ℕ} (hd : 4 ≤ d) :
    (2 * Real.sqrt d) ^ d ≤ (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 d) := by
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hbase : 2 * Real.sqrt d ≤ (d : ℝ) := by
    have hsq : (2 * Real.sqrt d) ^ 2 ≤ (d : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    nlinarith [Real.sqrt_nonneg d]
  have h1 : (2 * Real.sqrt d) ^ d ≤ (d : ℝ) ^ d :=
    pow_le_pow_left₀ (by positivity) hbase d
  have h2 : (d : ℝ) ^ d = (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 d) := by
    rw [mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast]
  linarith


end Papers.arxiv_2608_22488
