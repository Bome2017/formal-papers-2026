module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "Ptolemaic negative type and
   the values q(6) and q(7)", arXiv:2608.20606, https://arxiv.org/abs/2608.20606. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20606.CouplingChamber
public import Papers.arxiv_2608_20606.StarAndDoubleGeodesic
public import Papers.arxiv_2608_20606.StarAndLineEstimates
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Geodesic Reductions, Inversion Covariance, and the Double-Geodesic Face

This module formalizes the geodesic reduction lemmas and the complete double-geodesic theorem
from Eren Ercan, "Ptolemaic negative type and the values q(6) and q(7)" (`arXiv:2608.20606`):

## Main declarations
- `sharedSegment_pencilChi_bounds`, `sharedSegment_partialCorr_bounds_of_dist_pos`,
  `sharedSegment_partialCorr_bounds`: partial-correlation bounds when `P` lies on geodesics
  from both `A` and `O` to `B` (`lem:shared-segment`), including the `x = c` endpoint.
- `positiveToLine_partialCorr_le`: upper bound `χ_q ≤ λ_q` whenever `χ_q > 0`
  (`lem:positive-to-line`).
- `inversion_partialCorr_eq`, `inversion_geodesics`, `ptolemyInversion_partialCorr_and_geodesics`:
  metric-inversion covariance of `partialCorr` and geodesic conversion (`lem:inversion`).
- `coalescing_doubleGeodesic_tendsto`, `fullDoubleGeodesic_pencilChi_lower_bound`,
  `fullDoubleGeodesic_partialCorr_bounds`: sharp bounds on the complete double-geodesic face
  (`thm:full-double-geodesic`), handling the coalescing endpoint `u = v` via the positive
  approximation limit (`rem:pseudometric-boundary`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_20606

/-! ### Auxiliary analytic and pencil lemmas -/

private lemma pencilU_eq_pencilV (x y z : ℝ) : pencilU x y z = pencilV x y z := by
  rw [pencilU_def, pencilV_def]

private lemma rpow_add_lt_of_lt_one {r a b : ℝ} (hr1 : r < 1) (ha : 0 < a) (hb : 0 < b) :
    (a + b) ^ r < a ^ r + b ^ r := by
  have hrneg : r - 1 < 0 := sub_neg.mpr hr1
  have hpow (c : ℝ) (hc : 0 < c) : c ^ r = c * c ^ (r - 1) := by
    have h := Real.rpow_add hc 1 (r - 1)
    simpa [show (1 : ℝ) + (r - 1) = r by ring, Real.rpow_one] using h
  rw [hpow _ (add_pos ha hb), hpow _ ha, hpow _ hb]
  nlinarith [Real.rpow_lt_rpow_of_neg ha (lt_add_of_pos_right a hb) hrneg,
    Real.rpow_lt_rpow_of_neg hb (lt_add_of_pos_left b ha) hrneg]

private lemma pencilU_rpow_pos {x y z q : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hlo : |x - y| ≤ z) (hhi : z ≤ x + y) (hq0 : 0 < q) (hq2 : q < 2) :
    0 < pencilU (x ^ q) (z ^ q) (y ^ q) := by
  rw [show pencilU (x ^ q) (z ^ q) (y ^ q) = heronPoly (x ^ q) (y ^ q) (z ^ q) by
    rw [pencilU_def, heronPoly_def]; ring]
  have hsq (c : ℝ) (hc : 0 < c) : (c ^ (q / 2)) ^ 2 = c ^ q := by
    rw [← Real.rpow_two, ← Real.rpow_mul hc.le, show q / 2 * 2 = q by ring]
  rw [← hsq x hx, ← hsq y hy, ← hsq z hz, heronPoly_sq]
  have habs := abs_le.mp hlo
  have htri (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (h : c ≤ a + b) :
      c ^ (q / 2) < a ^ (q / 2) + b ^ (q / 2) :=
    (Real.rpow_le_rpow hc h (by linarith)).trans_lt (rpow_add_lt_of_lt_one (by linarith) ha hb)
  have h1 := htri x y z hx hy hz.le hhi
  have h2 := htri x z y hx hz hy.le (by linarith)
  have h3 := htri y z x hy hz hx.le (by linarith)
  have := Real.rpow_pos_of_pos hx (q / 2)
  have := Real.rpow_pos_of_pos hy (q / 2)
  have := Real.rpow_pos_of_pos hz (q / 2)
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

private lemma pencilU_eq_four_mul {Y A R : ℝ} (hY : 0 < Y) (hR : 0 < R) :
    pencilU Y A R = 4 * R * Y * (1 - ((R + Y - A) / (2 * Real.sqrt (R * Y))) ^ 2) := by
  rw [pencilU_def, div_pow, mul_pow, Real.sq_sqrt (mul_pos hR hY).le]
  field_simp [hR.ne', hY.ne']; ring

private lemma abs_corrRatio_lt_one {x y z q : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hlo : |x - y| ≤ z) (hhi : z ≤ x + y) (hq0 : 0 < q) (hq2 : q < 2) :
    |(y ^ q + x ^ q - z ^ q) / (2 * Real.sqrt (y ^ q * x ^ q))| < 1 := by
  have hU := pencilU_rpow_pos hx hy hz hlo hhi hq0 hq2
  rw [pencilU_eq_four_mul (Real.rpow_pos_of_pos hx q) (Real.rpow_pos_of_pos hy q)] at hU
  have h1 := (mul_pos_iff_of_pos_left (by positivity)).mp hU
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private lemma metric_pencilUV_pos {X : Type*} [MetricSpace X] {A B P O : X}
    (hAP : A ≠ P) (hAO : A ≠ O) (hBP : B ≠ P) (hBO : B ≠ O) (hPO : P ≠ O)
    {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) :
    0 < pencilU (dist P A ^ q) (dist O A ^ q) (dist P O ^ q) ∧
      0 < pencilV (dist P B ^ q) (dist O B ^ q) (dist P O ^ q) := by
  have hdPO : 0 < dist P O := dist_pos.mpr hPO
  have h1 := schurEntry_pos_of_lt_two hAP.symm hPO hAO hq0 hq2
  have h2 := schurEntry_pos_of_lt_two hBP.symm hPO hBO hq0 hq2
  rw [schurEntry_eq_pencilU_div hq0.ne' hdPO] at h1 h2
  rw [← pencilU_eq_pencilV]
  exact ⟨(div_pos_iff_of_pos_right (by positivity)).mp h1,
    (div_pos_iff_of_pos_right (by positivity)).mp h2⟩

private noncomputable def corrRatio (γ β ρ : ℝ) : ℝ :=
  (γ - ρ * β) / Real.sqrt ((1 - ρ ^ 2) * (1 - β ^ 2))

private lemma corrRatio_comm (γ β ρ : ℝ) : corrRatio γ β ρ = corrRatio γ ρ β := by
  simp only [corrRatio, mul_comm β ρ, mul_comm (1 - ρ ^ 2) (1 - β ^ 2)]

private lemma pencilChi_eq_corrRatio {Y Z A B S R : ℝ} (hY : 0 < Y) (hZ : 0 < Z) (hR : 0 < R)
    (hU : 0 < pencilU Y A R) (hV : 0 < pencilV Z B R) :
    let ρA := (R + Y - A) / (2 * Real.sqrt (R * Y))
    let ρB := (R + Z - B) / (2 * Real.sqrt (R * Z))
    let ρ0 := (Y + Z - S) / (2 * Real.sqrt (Y * Z))
    |ρA| < 1 ∧ |ρB| < 1 ∧ pencilChi Y Z A B S R = corrRatio ρ0 ρB ρA := by
  intro ρA ρB ρ0
  have hU_eq : pencilU Y A R = 4 * R * Y * (1 - ρA ^ 2) := pencilU_eq_four_mul hY hR
  have hV_eq : pencilV Z B R = 4 * R * Z * (1 - ρB ^ 2) := by
    rw [pencilV_def, ← pencilU_def]; exact pencilU_eq_four_mul hZ hR
  have h1A : 0 < 1 - ρA ^ 2 := by
    rw [hU_eq] at hU; exact (mul_pos_iff_of_pos_left (by positivity)).mp hU
  have h1B : 0 < 1 - ρB ^ 2 := by
    rw [hV_eq] at hV; exact (mul_pos_iff_of_pos_left (by positivity)).mp hV
  have hprod_rt : Real.sqrt (R * Y) * Real.sqrt (R * Z) = R * Real.sqrt (Y * Z) := by
    rw [← Real.sqrt_mul (mul_pos hR hY).le, show R * Y * (R * Z) = R ^ 2 * (Y * Z) by ring,
      Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
  have hW_eq : pencilW Y Z A B S R = 4 * R * Real.sqrt (Y * Z) * (ρ0 - ρA * ρB) := by
    rw [pencilW_def]
    have hsYZ : Real.sqrt (Y * Z) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hY hZ)).ne'
    have hsRY : Real.sqrt (R * Y) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hR hY)).ne'
    have hsRZ : Real.sqrt (R * Z) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hR hZ)).ne'
    have h1 : Y + Z - S = 2 * Real.sqrt (Y * Z) * ρ0 := by simp only [ρ0]; field_simp [hsYZ]
    have h2 : R + Y - A = 2 * Real.sqrt (R * Y) * ρA := by simp only [ρA]; field_simp [hsRY]
    have h3 : R + Z - B = 2 * Real.sqrt (R * Z) * ρB := by simp only [ρB]; field_simp [hsRZ]
    rw [h1, h2, h3]
    calc 2 * R * (2 * Real.sqrt (Y * Z) * ρ0) -
          (2 * Real.sqrt (R * Y) * ρA) * (2 * Real.sqrt (R * Z) * ρB)
        = 4 * R * Real.sqrt (Y * Z) * ρ0 -
            4 * (Real.sqrt (R * Y) * Real.sqrt (R * Z)) * (ρA * ρB) := by ring
      _ = 4 * R * Real.sqrt (Y * Z) * (ρ0 - ρA * ρB) := by rw [hprod_rt]; ring
  refine ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [pencilChi_def, corrRatio, hU_eq, hV_eq, hW_eq]
  have hUV : (4 * R * Y * (1 - ρA ^ 2)) * (4 * R * Z * (1 - ρB ^ 2)) =
      (4 * R * Real.sqrt (Y * Z)) ^ 2 * ((1 - ρA ^ 2) * (1 - ρB ^ 2)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hY hZ).le]; ring
  rw [hUV, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    mul_div_mul_left _ _ (by positivity)]

private lemma corrRatio_hasDerivAt (γ β t : ℝ) (ht : |t| < 1) (hβ : |β| < 1) :
    HasDerivAt (corrRatio γ β)
      ((γ * t - β) / ((1 - t ^ 2) * Real.sqrt ((1 - t ^ 2) * (1 - β ^ 2)))) t := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
  have h1β : 0 < 1 - β ^ 2 := by nlinarith [abs_lt.mp hβ]
  have hnum : HasDerivAt (fun s ↦ γ - s * β) (-β) t := by
    simpa using (hasDerivAt_const t γ).fun_sub ((hasDerivAt_id t).mul_const β)
  have hsqin : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
    simpa [mul_comm] using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).fun_pow 2)
  have hrt : HasDerivAt (fun s ↦ Real.sqrt (1 - s ^ 2))
      ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2))) t := hsqin.sqrt h1t.ne'
  have hsrt_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
  have hquot := (hnum.div hrt hsrt_pos.ne').div_const (Real.sqrt (1 - β ^ 2))
  have hev : (fun s ↦ (γ - s * β) / Real.sqrt (1 - s ^ 2) / Real.sqrt (1 - β ^ 2)) =ᶠ[nhds t]
      corrRatio γ β := by
    filter_upwards [(continuousAt_id.abs).eventually (Iio_mem_nhds ht)] with s hs
    have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith [abs_lt.mp (by simpa using hs : |s| < 1)]
    rw [corrRatio, Real.sqrt_mul h1s, div_div]
  refine (hquot.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hsrt_β : 0 < Real.sqrt (1 - β ^ 2) := Real.sqrt_pos.mpr h1β
  rw [Real.sqrt_mul h1t.le]; field_simp [hsrt_pos.ne', hsrt_β.ne']; rw [Real.sq_sqrt h1t.le]; ring

private lemma corrRatio_mono_of_nonneg {γ β r₁ r₂ : ℝ} (hβ : |β| < 1)
    (hr₁ : -1 < r₁) (hr : r₁ ≤ r₂) (hr₂ : r₂ < 1)
    (hnonneg : ∀ t ∈ Set.Icc r₁ r₂, 0 ≤ γ * t - β) :
    corrRatio γ β r₁ ≤ corrRatio γ β r₂ := by
  have hderiv : ∀ t ∈ Set.Icc r₁ r₂, HasDerivAt (corrRatio γ β)
      ((γ * t - β) / ((1 - t ^ 2) * Real.sqrt ((1 - t ^ 2) * (1 - β ^ 2)))) t := fun t ht ↦
    corrRatio_hasDerivAt γ β t (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) hβ
  have hmono : MonotoneOn (corrRatio γ β) (Set.Icc r₁ r₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have hmem := interior_subset ht
    rw [(hderiv t hmem).deriv]
    exact div_nonneg (hnonneg t hmem)
      (mul_nonneg (by nlinarith [hmem.1, hmem.2] : 0 ≤ 1 - t ^ 2) (Real.sqrt_nonneg _))
  exact hmono (Set.left_mem_Icc.mpr hr) (Set.right_mem_Icc.mpr hr) hr

private lemma corrRatio_anti_of_nonpos {γ β r₁ r₂ : ℝ} (hβ : |β| < 1)
    (hr₁ : -1 < r₁) (hr : r₁ ≤ r₂) (hr₂ : r₂ < 1)
    (hnonpos : ∀ t ∈ Set.Icc r₁ r₂, γ * t - β ≤ 0) :
    corrRatio γ β r₂ ≤ corrRatio γ β r₁ := by
  have hneg (x : ℝ) : corrRatio (-γ) (-β) x = -corrRatio γ β x := by
    simp only [corrRatio, neg_sq]; ring
  have hmono := corrRatio_mono_of_nonneg (γ := -γ) (β := -β) (by simpa) hr₁ hr hr₂
    fun t ht ↦ by have := hnonpos t ht; linarith
  linarith [hneg r₁, hneg r₂]

private lemma pencilChi_swap (Y Z A B S R : ℝ) :
    pencilChi Y Z A B S R = pencilChi Z Y B A S R := by
  rw [pencilChi_def, pencilChi_def, pencilU_def, pencilU_def, pencilV_def, pencilV_def,
    pencilW_def, pencilW_def]
  rw [show 2 * R * (Y + Z - S) - (R + Y - A) * (R + Z - B) =
      2 * R * (Z + Y - S) - (R + Z - B) * (R + Y - A) by ring,
    mul_comm (4 * R * Y - (R + Y - A) ^ 2)]

private lemma pencilChi_scale {c Y Z A B S R : ℝ} (hc : 0 < c) :
    pencilChi (c * Y) (c * Z) (c * A) (c * B) (c * S) (c * R) = pencilChi Y Z A B S R := by
  rw [pencilChi_def, pencilChi_def,
    show pencilU (c * Y) (c * A) (c * R) = c ^ 2 * pencilU Y A R by
      rw [pencilU_def, pencilU_def]; ring,
    show pencilV (c * Z) (c * B) (c * R) = c ^ 2 * pencilV Z B R by
      rw [pencilV_def, pencilV_def]; ring,
    show pencilW (c * Y) (c * Z) (c * A) (c * B) (c * S) (c * R) =
        c ^ 2 * pencilW Y Z A B S R by
      rw [pencilW_def, pencilW_def]; ring,
    show c ^ 2 * pencilU Y A R * (c ^ 2 * pencilV Z B R) =
        (c ^ 2) ^ 2 * (pencilU Y A R * pencilV Z B R) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg c),
    mul_div_mul_left _ _ (sq_pos_of_pos hc).ne']

private lemma sqrt_rpow_mul_rpow {r s q : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Real.sqrt (r ^ q * s ^ q) = (r * s) ^ (q / 2) := by
  rw [← Real.mul_rpow hr hs, Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hr hs), mul_one_div]

private lemma sum_corrRatio_eq_neg_defect {q r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (r ^ q + s ^ q - (r + s) ^ q) / (2 * Real.sqrt (r ^ q * s ^ q)) =
      -convexityDefect q r s := by
  rw [sqrt_rpow_mul_rpow hr.le hs.le, convexityDefect_def]; ring

private lemma sharedSegment_pos_deriv_nonneg {γ β ρ t : ℝ} (hγ0 : γ ≤ 0) (hβ0 : β < 0)
    (hnum : 0 < γ - ρ * β) (hρt : ρ ≤ t) (ht1 : t < 1) :
    0 ≤ γ * t - β := by
  have h1 : γ ≤ γ * t := by nlinarith
  have h2 : γ - ρ * β < γ - β := by nlinarith
  linarith

private lemma neg_kappaQ_le_of_line_bound {q x : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    (hx : -2 * hq q / (4 - hq q ^ 2) ≤ x) : -kappaQ q ≤ x := by
  have hcmp := (endpoint_constant_comparisons (hq_nonneg hq1) (hq_le_one hq3)).2.1
  rw [← kappaQ_eq_hq] at hcmp
  rw [show -2 * hq q / (4 - hq q ^ 2) = -(2 * hq q / (4 - hq q ^ 2)) by ring] at hx
  linarith

/-! ### Shared geodesic segment (`lem:shared-segment`) -/

private lemma sharedSegment_pencilChi_endpoint_min_le {x b c a q : ℝ}
    (hx : 0 < x) (hb : 0 < b) (hc : 0 < c) (ha : 0 < a)
    (hlo : |x - c| ≤ a) (hhi : a ≤ x + c) (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) :
    0 < pencilU (x ^ q) (a ^ q) (c ^ q) ∧
      0 < pencilV (b ^ q) ((c + b) ^ q) (c ^ q) ∧
      min (-hq q / (2 - hq q)) (-2 * hq q / (4 - hq q ^ 2)) ≤
        pencilChi (x ^ q) (b ^ q) (a ^ q) ((c + b) ^ q) ((x + b) ^ q) (c ^ q) ∧
      pencilChi (x ^ q) (b ^ q) (a ^ q) ((c + b) ^ q) ((x + b) ^ q) (c ^ q) ≤ lambdaQ q := by
  have hq0 : 0 < q := by linarith
  have hq2 : q < 2 := lt_of_le_of_lt hq3 log2_three_lt_two
  have hU : 0 < pencilU (x ^ q) (a ^ q) (c ^ q) :=
    pencilU_rpow_pos hx hc ha hlo hhi hq0 hq2
  have hV : 0 < pencilV (b ^ q) ((c + b) ^ q) (c ^ q) := by
    rw [← pencilU_eq_pencilV]
    exact pencilU_rpow_pos hb hc (add_pos hc hb)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith) hq0 hq2
  refine ⟨hU, hV, ?_⟩
  obtain ⟨hρ_abs, hβ_abs, hchi_eq⟩ := pencilChi_eq_corrRatio (Real.rpow_pos_of_pos hx q)
    (Real.rpow_pos_of_pos hb q) (Real.rpow_pos_of_pos hc q) hU hV
  set ρ := (c ^ q + x ^ q - a ^ q) / (2 * Real.sqrt (c ^ q * x ^ q))
  set β := (c ^ q + b ^ q - (c + b) ^ q) / (2 * Real.sqrt (c ^ q * b ^ q))
  set γ := (x ^ q + b ^ q - (x + b) ^ q) / (2 * Real.sqrt (x ^ q * b ^ q))
  have hβ_eq : β = -convexityDefect q c b := sum_corrRatio_eq_neg_defect hc hb
  have hγ_eq : γ = -convexityDefect q x b := sum_corrRatio_eq_neg_defect hx hb
  have hβ0 : β ≤ 0 := by rw [hβ_eq]; linarith [convexityDefect_nonneg hq1 hc hb]
  have hγ0 : γ ≤ 0 := by rw [hγ_eq]; linarith [convexityDefect_nonneg hq1 hx hb]
  set ρ_star := (c ^ q + x ^ q - (x + c) ^ q) / (2 * Real.sqrt (c ^ q * x ^ q))
  have hρ_star_abs : |ρ_star| < 1 :=
    abs_corrRatio_lt_one hx hc (add_pos hx hc) (abs_le.mpr ⟨by linarith, by linarith⟩)
      le_rfl hq0 hq2
  have hρ_star_le : ρ_star ≤ ρ :=
    div_le_div_of_nonneg_right (by linarith [Real.rpow_le_rpow ha.le hhi hq0.le]) (by positivity)
  have hU_star : 0 < pencilU (x ^ q) ((x + c) ^ q) (c ^ q) :=
    pencilU_rpow_pos hx hc (add_pos hx hc) (abs_le.mpr ⟨by linarith, by linarith⟩)
      le_rfl hq0 hq2
  have hchi_star :
      pencilChi (x ^ q) (b ^ q) ((x + c) ^ q) ((c + b) ^ q) ((x + b) ^ q) (c ^ q) =
        corrRatio γ β ρ_star :=
    (pencilChi_eq_corrRatio (Real.rpow_pos_of_pos hx q) (Real.rpow_pos_of_pos hb q)
      (Real.rpow_pos_of_pos hc q) hU_star hV).2.2
  have hstar_lo : -hq q / (2 - hq q) ≤ corrRatio γ β ρ_star := by
    rw [← hchi_star, add_comm c b]
    have hst := (star_pencilChi_bounds hq1 hq3 hx hb hc).1
    simpa [neg_div] using hst
  have hρ_lt1 : ρ < 1 := (abs_lt.mp hρ_abs).2
  have hρ_star_gt1 : -1 < ρ_star := (abs_lt.mp hρ_star_abs).1
  rw [hchi_eq]
  by_cases hxc : x = c
  · subst hxc
    have hγβ : γ = β := by rw [hγ_eq, hβ_eq]
    have hmono := corrRatio_mono_of_nonneg (γ := γ) (β := β) hβ_abs hρ_star_gt1 hρ_star_le
      hρ_lt1 fun t ht ↦ by rw [hγβ]; nlinarith [ht.2, hρ_lt1]
    have hle0 : corrRatio γ β ρ ≤ 0 := by
      rw [corrRatio, hγβ]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hρ_lt1]) (Real.sqrt_nonneg _)
    exact ⟨le_trans (min_le_left _ _) (le_trans hstar_lo hmono),
      le_trans hle0 (lambdaQ_nonneg hq1 hq3)⟩
  · set a_lo := |x - c|
    have ha_lo : 0 < a_lo := abs_pos.mpr (sub_ne_zero.mpr hxc)
    set ρ_line := (c ^ q + x ^ q - a_lo ^ q) / (2 * Real.sqrt (c ^ q * x ^ q))
    have hρ_le_line : ρ ≤ ρ_line :=
      div_le_div_of_nonneg_right (by linarith [Real.rpow_le_rpow ha_lo.le hlo hq0.le])
        (by positivity)
    have ha_hi_line : a_lo ≤ x + c := by
      rcases le_total c x with hcx | hxc'
      · rw [show a_lo = x - c from abs_of_nonneg (by linarith)]; linarith
      · rw [show a_lo = -(x - c) from abs_of_nonpos (by linarith)]; linarith
    have hU_line : 0 < pencilU (x ^ q) (a_lo ^ q) (c ^ q) :=
      pencilU_rpow_pos hx hc ha_lo le_rfl ha_hi_line hq0 hq2
    have hρ_line_lt1 : ρ_line < 1 :=
      (abs_lt.mp (abs_corrRatio_lt_one hx hc ha_lo le_rfl ha_hi_line hq0 hq2)).2
    have hchi_line :
        pencilChi (x ^ q) (b ^ q) (a_lo ^ q) ((c + b) ^ q) ((x + b) ^ q) (c ^ q) =
          corrRatio γ β ρ_line :=
      (pencilChi_eq_corrRatio (Real.rpow_pos_of_pos hx q) (Real.rpow_pos_of_pos hb q)
        (Real.rpow_pos_of_pos hc q) hU_line hV).2.2
    have hline_bounds :
        -2 * hq q / (4 - hq q ^ 2) ≤ corrRatio γ β ρ_line ∧ corrRatio γ β ρ_line ≤ lambdaQ q := by
      rw [← hchi_line]
      rcases lt_or_gt_of_ne hxc with hlt | hgt
      · have halo : a_lo = c - x := (abs_of_neg (sub_neg.mpr hlt)).trans (by ring)
        have hlb := line_pencilChi_bounds_OAPB (sub_pos.mpr hlt) hx hb hq1 hq3
        rw [show c - x + x = c by ring] at hlb
        rw [halo]
        exact hlb.2.2
      · have halo : a_lo = x - c := abs_of_pos (sub_pos.mpr hgt)
        have hlb := line_pencilChi_bounds (sub_pos.mpr hgt) hc hb hq1 hq3
        rw [show x - c + c = x by ring] at hlb
        rw [halo]
        exact hlb.2.2
    refine ⟨?_, ?_⟩
    · rcases le_total 0 (γ * ρ - β) with hge | hle
      · exact le_trans (min_le_left _ _)
          (le_trans hstar_lo (corrRatio_mono_of_nonneg hβ_abs hρ_star_gt1 hρ_star_le hρ_lt1
            fun t ht ↦ by nlinarith [ht.2]))
      · exact le_trans (min_le_right _ _)
          (le_trans hline_bounds.1 (corrRatio_anti_of_nonpos hβ_abs
            (by linarith [hρ_star_gt1, hρ_star_le]) hρ_le_line hρ_line_lt1 fun t ht ↦ by
              nlinarith [ht.1]))
    · rcases le_or_gt (corrRatio γ β ρ) 0 with hle0 | hpos0
      · exact le_trans hle0 (lambdaQ_nonneg hq1 hq3)
      · have hden_pos : 0 < Real.sqrt ((1 - ρ ^ 2) * (1 - β ^ 2)) :=
          Real.sqrt_pos.mpr (mul_pos (by nlinarith [abs_lt.mp hρ_abs])
            (by nlinarith [abs_lt.mp hβ_abs]))
        have hnum_pos : 0 < γ - ρ * β := (div_pos_iff_of_pos_right hden_pos).mp hpos0
        have hβ_neg : β < 0 := by
          by_contra hge; push Not at hge
          rw [le_antisymm hβ0 hge, mul_zero, sub_zero] at hnum_pos; linarith
        exact le_trans (corrRatio_mono_of_nonneg hβ_abs (abs_lt.mp hρ_abs).1 hρ_le_line
          hρ_line_lt1 fun t ht ↦ sharedSegment_pos_deriv_nonneg hγ0 hβ_neg hnum_pos ht.1
            (lt_of_le_of_lt ht.2 hρ_line_lt1)) hline_bounds.2

/-- Shared-segment correlation bounds (`lem:shared-segment`) in pencil coordinates for positive
distances `x = d(A, P)`, `b = d(P, B)`, `c = d(O, P)`, `a = d(A, O)` with `d(A, B) = x + b` and
`d(O, B) = c + b`, handling `x = c` directly. -/
theorem sharedSegment_pencilChi_bounds {x b c a q : ℝ}
    (hx : 0 < x) (hb : 0 < b) (hc : 0 < c) (ha : 0 < a)
    (hlo : |x - c| ≤ a) (hhi : a ≤ x + c) (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) :
    0 < pencilU (x ^ q) (a ^ q) (c ^ q) ∧
      0 < pencilV (b ^ q) ((c + b) ^ q) (c ^ q) ∧
      -kappaQ q ≤ pencilChi (x ^ q) (b ^ q) (a ^ q) ((c + b) ^ q) ((x + b) ^ q) (c ^ q) ∧
      pencilChi (x ^ q) (b ^ q) (a ^ q) ((c + b) ^ q) ((x + b) ^ q) (c ^ q) ≤ lambdaQ q := by
  obtain ⟨hU, hV, hlo_bd, hhi_bd⟩ :=
    sharedSegment_pencilChi_endpoint_min_le hx hb hc ha hlo hhi hq1 hq3
  have hcmp := endpoint_constant_comparisons (hq_nonneg hq1) (hq_le_one hq3)
  rw [← kappaQ_eq_hq] at hcmp
  have hstar_ge : -kappaQ q ≤ -hq q / (2 - hq q) := by
    rw [neg_div]; linarith [hcmp.1]
  have hline_ge : -kappaQ q ≤ -2 * hq q / (4 - hq q ^ 2) := by
    rw [show -2 * hq q / (4 - hq q ^ 2) = -(2 * hq q / (4 - hq q ^ 2)) by ring]
    linarith [hcmp.2.1]
  exact ⟨hU, hV, le_trans (le_min hstar_ge hline_ge) hlo_bd, hhi_bd⟩

/-- Strict `-1 / 2` lower bound on the shared-segment face at `q = q_*` (`thm:geodesic-insertion`
equality analysis). -/
theorem sharedSegment_pencilChi_qstar_gt_neg_half {x b c a : ℝ}
    (hx : 0 < x) (hb : 0 < b) (hc : 0 < c) (ha : 0 < a)
    (hlo : |x - c| ≤ a) (hhi : a ≤ x + c) :
    -(1 / 2 : ℝ) <
      pencilChi (x ^ qstar) (b ^ qstar) (a ^ qstar) ((c + b) ^ qstar) ((x + b) ^ qstar)
        (c ^ qstar) := by
  obtain ⟨_, _, hlo_bd, _⟩ := sharedSegment_pencilChi_endpoint_min_le hx hb hc ha hlo hhi
    one_lt_qstar.le qstar_lt_log2_three.le
  exact lt_of_lt_of_le
    (lt_min star_const_qstar_gt_neg_half line_const_qstar_gt_neg_half) hlo_bd

/-- Positive-distance `[PseudoMetricSpace X]` form of `lem:shared-segment`. -/
theorem sharedSegment_partialCorr_bounds_of_dist_pos {X : Type*} [PseudoMetricSpace X]
    {A B P O : X} (hAP : 0 < dist A P) (hPB : 0 < dist P B) (hOP : 0 < dist O P)
    (hAO : 0 < dist A O) (hgeoP : dist A B = dist A P + dist P B)
    (hgeoO : dist O B = dist O P + dist P B) {q : ℝ} (hq1 : 1 ≤ q)
    (hq3 : q ≤ Real.logb 2 3) :
    -kappaQ q ≤ partialCorr dist q A B P O ∧ partialCorr dist q A B P O ≤ lambdaQ q := by
  have hlo : |dist A P - dist O P| ≤ dist A O := by
    have h1 := dist_triangle O A P; have h2 := dist_triangle A O P
    rw [dist_comm O A] at h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hhi : dist A O ≤ dist A P + dist O P := by
    have h := dist_triangle A P O; rw [dist_comm P O] at h; exact h
  obtain ⟨hU, hV, hlo_bd, hhi_bd⟩ :=
    sharedSegment_pencilChi_bounds hAP hPB hOP hAO hlo hhi hq1 hq3
  have hPO : 0 < dist P O := by rw [dist_comm]; exact hOP
  have hU' : 0 ≤ pencilU (dist P A ^ q) (dist O A ^ q) (dist P O ^ q) := by
    rw [dist_comm P A, dist_comm O A, dist_comm P O]; exact hU.le
  have hV' : 0 ≤ pencilV (dist P B ^ q) (dist O B ^ q) (dist P O ^ q) := by
    rw [hgeoO, dist_comm P O]; exact hV.le
  rw [partialCorr_eq_pencilChi (by linarith) hPO hU' hV', dist_comm P A, dist_comm O A,
    dist_comm P O, hgeoO, hgeoP]
  exact ⟨hlo_bd, hhi_bd⟩

/-- Shared geodesic segment (`lem:shared-segment`): if `P` lies on geodesics from both `A` and
`O` to `B`, then `-κ_q ≤ χ_q(A, B | P; O) ≤ λ_q` for `1 ≤ q ≤ log_2 3`. -/
theorem sharedSegment_partialCorr_bounds {X : Type*} [MetricSpace X] {A B P O : X}
    (hAP : A ≠ P) (hAO : A ≠ O) (hBP : B ≠ P) (hPO : P ≠ O)
    (hgeoP : dist A B = dist A P + dist P B)
    (hgeoO : dist O B = dist O P + dist P B) {q : ℝ} (hq1 : 1 ≤ q)
    (hq3 : q ≤ Real.logb 2 3) :
    -kappaQ q ≤ partialCorr dist q A B P O ∧ partialCorr dist q A B P O ≤ lambdaQ q :=
  sharedSegment_partialCorr_bounds_of_dist_pos (dist_pos.mpr hAP) (dist_pos.mpr hBP.symm)
    (dist_pos.mpr hPO.symm) (dist_pos.mpr hAO) hgeoP hgeoO hq1 hq3

/-! ### Positive correlations reduce to a line (`lem:positive-to-line`) -/

private lemma metric_geodesic_corrRatio {X : Type*} [MetricSpace X] {A B P O : X}
    (hAP : A ≠ P) (hAO : A ≠ O) (hBP : B ≠ P) (hBO : B ≠ O) (hPO : P ≠ O)
    (hgeoP : dist A B = dist A P + dist P B) {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2)
    (hpos : 0 < partialCorr dist q A B P O) :
    let ρA := (dist P O ^ q + dist P A ^ q - dist O A ^ q) /
      (2 * Real.sqrt (dist P O ^ q * dist P A ^ q))
    let ρB := (dist P O ^ q + dist P B ^ q - dist O B ^ q) /
      (2 * Real.sqrt (dist P O ^ q * dist P B ^ q))
    let ρ0 := (dist P A ^ q + dist P B ^ q - dist A B ^ q) /
      (2 * Real.sqrt (dist P A ^ q * dist P B ^ q))
    0 < pencilU (dist P A ^ q) (dist O A ^ q) (dist P O ^ q) ∧
      |ρA| < 1 ∧ |ρB| < 1 ∧ ρ0 ≤ 0 ∧ 0 < ρ0 - ρA * ρB ∧
      partialCorr dist q A B P O = corrRatio ρ0 ρB ρA := by
  intro ρA ρB ρ0
  have hq0 : 0 < q := by linarith
  have hdAP : 0 < dist A P := dist_pos.mpr hAP
  have hdPA : 0 < dist P A := dist_pos.mpr hAP.symm
  have hdPB : 0 < dist P B := dist_pos.mpr hBP.symm
  have hdPO : 0 < dist P O := dist_pos.mpr hPO
  obtain ⟨hU_pos, hV_pos⟩ := metric_pencilUV_pos hAP hAO hBP hBO hPO hq0 hq2
  have hchi : partialCorr dist q A B P O =
      pencilChi (dist P A ^ q) (dist P B ^ q) (dist O A ^ q) (dist O B ^ q)
        (dist A B ^ q) (dist P O ^ q) :=
    partialCorr_eq_pencilChi hq0.ne' hdPO hU_pos.le hV_pos.le
  obtain ⟨hρA_abs, hρB_abs, hcorr⟩ := pencilChi_eq_corrRatio
    (Real.rpow_pos_of_pos hdPA q) (Real.rpow_pos_of_pos hdPB q) (Real.rpow_pos_of_pos hdPO q)
    hU_pos hV_pos
  have hρ0_nonpos : ρ0 ≤ 0 := by
    have hadd : dist P A ^ q + dist P B ^ q ≤ dist A B ^ q := by
      rw [dist_comm P A, hgeoP]; exact Real.add_rpow_le_rpow_add hdAP.le hdPB.le hq1
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hnum_pos : 0 < ρ0 - ρA * ρB := by
    have hpos' := hpos
    rw [hchi, hcorr, corrRatio] at hpos'
    have hden_pos : 0 < Real.sqrt ((1 - ρA ^ 2) * (1 - ρB ^ 2)) :=
      Real.sqrt_pos.mpr (mul_pos (by nlinarith [abs_lt.mp hρA_abs])
        (by nlinarith [abs_lt.mp hρB_abs]))
    exact (div_pos_iff_of_pos_right hden_pos).mp hpos'
  exact ⟨hU_pos, hρA_abs, hρB_abs, hρ0_nonpos, hnum_pos, hchi.trans hcorr⟩

private lemma positiveToLine_wlog {X : Type*} [MetricSpace X] {A B P O : X}
    (hAP : A ≠ P) (hAO : A ≠ O) (hBP : B ≠ P) (hBO : B ≠ O) (hPO : P ≠ O)
    (hgeoP : dist A B = dist A P + dist P B) {q : ℝ} (hq1 : 1 ≤ q)
    (hq3 : q ≤ Real.logb 2 3)
    (hρA_pos : 0 < (dist P O ^ q + dist P A ^ q - dist O A ^ q) /
      (2 * Real.sqrt (dist P O ^ q * dist P A ^ q)))
    (hρB_neg : (dist P O ^ q + dist P B ^ q - dist O B ^ q) /
      (2 * Real.sqrt (dist P O ^ q * dist P B ^ q)) < 0)
    (hpos : 0 < partialCorr dist q A B P O) :
    partialCorr dist q A B P O ≤ lambdaQ q := by
  have hq0 : 0 < q := by linarith
  have hq2 : q < 2 := lt_of_le_of_lt hq3 log2_three_lt_two
  obtain ⟨hU_pos, hρA_abs, hρB_abs, hρ0_nonpos, hnum_pos, hcorr⟩ :=
    metric_geodesic_corrRatio hAP hAO hBP hBO hPO hgeoP hq1 hq2 hpos
  have hdAP : 0 < dist A P := dist_pos.mpr hAP
  have hdPB : 0 < dist P B := dist_pos.mpr hBP.symm
  have hdOP : 0 < dist O P := dist_pos.mpr hPO.symm
  have hdAO : 0 < dist A O := dist_pos.mpr hAO
  have hdPO : 0 < dist P O := dist_pos.mpr hPO
  have hdPA : 0 < dist P A := dist_pos.mpr hAP.symm
  set ρA := (dist P O ^ q + dist P A ^ q - dist O A ^ q) /
    (2 * Real.sqrt (dist P O ^ q * dist P A ^ q))
  set ρB := (dist P O ^ q + dist P B ^ q - dist O B ^ q) /
    (2 * Real.sqrt (dist P O ^ q * dist P B ^ q))
  set ρ0 := (dist P A ^ q + dist P B ^ q - dist A B ^ q) /
    (2 * Real.sqrt (dist P A ^ q * dist P B ^ q))
  set ρB_min := (dist P O ^ q + dist P B ^ q - (dist O P + dist P B) ^ q) /
    (2 * Real.sqrt (dist P O ^ q * dist P B ^ q))
  have hρB_min_eq : ρB_min = -convexityDefect q (dist O P) (dist P B) := by
    simp only [ρB_min, dist_comm P O]; exact sum_corrRatio_eq_neg_defect hdOP hdPB
  have hρB_min_gt : -1 < ρB_min := by
    have hle := convexityDefect_le hq1 hq2.le hdOP hdPB
    have hh1 := hq_le_one hq3
    rw [hρB_min_eq]; linarith
  have hρB_min_le : ρB_min ≤ ρB := by
    have hpow := Real.rpow_le_rpow dist_nonneg (dist_triangle O P B) hq0.le
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hanti : corrRatio ρ0 ρA ρB ≤ corrRatio ρ0 ρA ρB_min := by
    refine corrRatio_anti_of_nonpos hρA_abs hρB_min_gt hρB_min_le
      (by linarith [(abs_lt.mp hρB_abs).2]) fun t ht ↦ ?_
    have ht_lt0 : t < 0 := lt_of_le_of_lt ht.2 hρB_neg
    have ht_gt : -1 < t := lt_of_lt_of_le hρB_min_gt ht.1
    nlinarith [ht.2]
  have hV_min : 0 < pencilV (dist P B ^ q) ((dist O P + dist P B) ^ q) (dist P O ^ q) := by
    rw [← pencilU_eq_pencilV, dist_comm P O]
    exact pencilU_rpow_pos hdPB hdOP (add_pos hdOP hdPB)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith) hq0 hq2
  have hchi_min :
      pencilChi (dist P A ^ q) (dist P B ^ q) (dist O A ^ q) ((dist O P + dist P B) ^ q)
        (dist A B ^ q) (dist P O ^ q) = corrRatio ρ0 ρB_min ρA :=
    (pencilChi_eq_corrRatio (Real.rpow_pos_of_pos hdPA q) (Real.rpow_pos_of_pos hdPB q)
      (Real.rpow_pos_of_pos hdPO q) hU_pos hV_min).2.2
  have hlo_OAP : |dist A P - dist O P| ≤ dist A O := by
    have h1 := dist_triangle O A P; have h2 := dist_triangle A O P
    rw [dist_comm O A] at h1; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hhi_OAP : dist A O ≤ dist A P + dist O P := by
    have h := dist_triangle A P O; rw [dist_comm P O] at h; exact h
  have hseg := (sharedSegment_pencilChi_bounds hdAP hdPB hdOP hdAO hlo_OAP hhi_OAP hq1 hq3).2.2.2
  rw [hcorr, corrRatio_comm]
  refine le_trans hanti ?_
  rw [corrRatio_comm, ← hchi_min, dist_comm P A, dist_comm O A, dist_comm P O, hgeoP]
  exact hseg

/-- Positive correlations reduce to a line (`lem:positive-to-line`): in any metric space
on four distinct points with `d(A, B) = d(A, P) + d(P, B)`, if `χ_q(A, B | P; O) > 0` for
`1 ≤ q ≤ log_2 3`, then `χ_q(A, B | P; O) ≤ λ_q`. -/
theorem positiveToLine_partialCorr_le {X : Type*} [MetricSpace X]
    {A B P O : X} (hAP : A ≠ P) (hAO : A ≠ O)
    (hBP : B ≠ P) (hBO : B ≠ O) (hPO : P ≠ O)
    (hgeoP : dist A B = dist A P + dist P B) {q : ℝ} (hq1 : 1 ≤ q)
    (hq3 : q ≤ Real.logb 2 3) (hpos : 0 < partialCorr dist q A B P O) :
    partialCorr dist q A B P O ≤ lambdaQ q := by
  obtain ⟨_, _, _, hρ0_nonpos, hnum_pos, _⟩ := metric_geodesic_corrRatio hAP hAO hBP hBO hPO
    hgeoP hq1 (lt_of_le_of_lt hq3 log2_three_lt_two) hpos
  have hmul_neg :
      ((dist P O ^ q + dist P A ^ q - dist O A ^ q) /
          (2 * Real.sqrt (dist P O ^ q * dist P A ^ q))) *
        ((dist P O ^ q + dist P B ^ q - dist O B ^ q) /
          (2 * Real.sqrt (dist P O ^ q * dist P B ^ q))) < 0 := by linarith
  rcases mul_neg_iff.mp hmul_neg with ⟨hA_pos, hB_neg⟩ | ⟨hA_neg, hB_pos⟩
  · exact positiveToLine_wlog hAP hAO hBP hBO hPO hgeoP hq1 hq3 hA_pos hB_neg hpos
  · rw [partialCorr_symm] at hpos ⊢
    exact positiveToLine_wlog hBP hBO hAP hAO hPO
      (by rw [dist_comm B A, dist_comm B P, dist_comm P A, hgeoP, add_comm])
      hq1 hq3 hB_pos hA_neg hpos

/-! ### Metric inversion covariance (`lem:inversion`) -/

/-- Metric inversion at `P` preserves `partialCorr` for `0 < q < 2` (`lem:inversion`). -/
theorem inversion_partialCorr_eq {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X]
    {A B P O : X} (hAB : A ≠ B) (hAP : A ≠ P) (hAO : A ≠ O)
    (hBP : B ≠ P) (hBO : B ≠ O) (hPO : P ≠ O) {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) :
    partialCorr (Metric.ptolemyInversionDist dist P) q A B P O = partialCorr dist q A B P O := by
  let A' : Metric.PtolemyInversion X P := Metric.PtolemyInversion.of A
  let B' : Metric.PtolemyInversion X P := Metric.PtolemyInversion.of B
  let P' : Metric.PtolemyInversion X P := Metric.PtolemyInversion.of P
  let O' : Metric.PtolemyInversion X P := Metric.PtolemyInversion.of O
  have hne {Y Z : X} (h : Y ≠ Z) :
      Metric.PtolemyInversion.of (p := P) Y ≠ Metric.PtolemyInversion.of Z :=
    fun heq ↦ h (congrArg Metric.PtolemyInversion.val heq)
  have hdPA : 0 < dist P A := dist_pos.mpr hAP.symm
  have hdPB : 0 < dist P B := dist_pos.mpr hBP.symm
  have hdPO : 0 < dist P O := dist_pos.mpr hPO
  have hdP'O' : 0 < dist P' O' := dist_pos.mpr (hne hPO)
  obtain ⟨hU_pos, hV_pos⟩ := metric_pencilUV_pos hAP hAO hBP hBO hPO hq0 hq2
  obtain ⟨hU'_pos, hV'_pos⟩ :=
    metric_pencilUV_pos (hne hAP) (hne hAO) (hne hBP) (hne hBO) (hne hPO) hq0 hq2
  have hpc_inv : partialCorr (Metric.ptolemyInversionDist dist P) q A B P O =
      partialCorr dist q A' B' P' O' := by
    simp only [partialCorr_def, schurEntry_def, schoenbergEntry_def, Metric.dist_ptolemyInversion]
    rfl
  rw [hpc_inv, partialCorr_eq_pencilChi hq0.ne' hdP'O' hU'_pos.le hV'_pos.le,
    partialCorr_eq_pencilChi hq0.ne' hdPO hU_pos.le hV_pos.le]
  have hbase {Y : X} (hYP : Y ≠ P) :
      dist P' (Metric.PtolemyInversion.of Y) ^ q = (dist P Y ^ q)⁻¹ := by
    rw [Metric.dist_ptolemyInversion, Metric.ptolemyInversionDist_base_left dist hYP,
      one_div, Real.inv_rpow dist_nonneg]
  have hof {Y Z : X} (hYZ : Y ≠ Z) (hYP : Y ≠ P) (hZP : Z ≠ P) :
      dist (Metric.PtolemyInversion.of (p := P) Y) (Metric.PtolemyInversion.of (p := P) Z) ^ q =
        dist Y Z ^ q / (dist P Y ^ q * dist P Z ^ q) := by
    rw [Metric.dist_ptolemyInversion, Metric.ptolemyInversionDist_of_ne dist hYZ hYP hZP,
      Real.div_rpow dist_nonneg (mul_nonneg dist_nonneg dist_nonneg),
      Real.mul_rpow dist_nonneg dist_nonneg, dist_comm Y P, dist_comm Z P]
  rw [hbase hAP, hbase hBP, hbase hPO.symm,
    show dist O' A' ^ q = dist O A ^ q / (dist P A ^ q * dist P O ^ q) by
      simpa [mul_comm (dist P O ^ q)] using hof hAO.symm hPO.symm hAP,
    show dist O' B' ^ q = dist O B ^ q / (dist P B ^ q * dist P O ^ q) by
      simpa [mul_comm (dist P O ^ q)] using hof hBO.symm hPO.symm hBP,
    hof hAB hAP hBP]
  exact pencilChi_inversion (Real.rpow_pos_of_pos hdPA q) (Real.rpow_pos_of_pos hdPB q)
    (Real.rpow_pos_of_pos hdPO q)

/-- Metric inversion at `P` turns a geodesic `A-P-B` and crossing Ptolemy equality into a
complete double-geodesic configuration (`lem:inversion`). -/
theorem inversion_geodesics {X : Type*} [MetricSpace X] {A B P O : X}
    (hAB : A ≠ B) (hAP : A ≠ P) (hAO : A ≠ O) (hBP : B ≠ P) (hBO : B ≠ O) (hPO : P ≠ O)
    (hgeoP : dist A B = dist A P + dist P B)
    (hptol : dist A B * dist O P = dist A P * dist O B + dist O A * dist P B) :
    Metric.ptolemyInversionDist dist P A B =
        Metric.ptolemyInversionDist dist P A P + Metric.ptolemyInversionDist dist P P B ∧
      Metric.ptolemyInversionDist dist P A B =
        Metric.ptolemyInversionDist dist P A O + Metric.ptolemyInversionDist dist P O B := by
  have hdAP : dist A P ≠ 0 := (dist_pos.mpr hAP).ne'
  have hdPB : dist P B ≠ 0 := (dist_pos.mpr hBP.symm).ne'
  have hdOP : dist O P ≠ 0 := (dist_pos.mpr hPO.symm).ne'
  rw [Metric.ptolemyInversionDist_of_ne dist hAB hAP hBP,
    Metric.ptolemyInversionDist_base_right dist hAP,
    Metric.ptolemyInversionDist_base_left dist hBP,
    Metric.ptolemyInversionDist_of_ne dist hAO hAP hPO.symm,
    Metric.ptolemyInversionDist_of_ne dist hBO.symm hPO.symm hBP]
  rw [dist_comm B P, dist_comm O A] at *
  constructor
  · field_simp [hdAP, hdPB]; linarith
  · field_simp [hdAP, hdPB, hdOP]; linarith

/-- Combined `Metric.PtolemyInversion X P` form of `lem:inversion`. -/
theorem ptolemyInversion_partialCorr_and_geodesics {X : Type*} [MetricSpace X]
    [Metric.IsPtolemaic X] {A B P O : X} (hAB : A ≠ B) (hAP : A ≠ P) (hAO : A ≠ O)
    (hBP : B ≠ P) (hBO : B ≠ O) (hPO : P ≠ O) (hgeoP : dist A B = dist A P + dist P B)
    (hptol : dist A B * dist O P = dist A P * dist O B + dist O A * dist P B)
    {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) :
    let A' : Metric.PtolemyInversion X P := Metric.PtolemyInversion.of A
    let B' : Metric.PtolemyInversion X P := Metric.PtolemyInversion.of B
    let P' : Metric.PtolemyInversion X P := Metric.PtolemyInversion.of P
    let O' : Metric.PtolemyInversion X P := Metric.PtolemyInversion.of O
    Metric.IsPtolemaic (Metric.PtolemyInversion X P) ∧
      partialCorr dist q A' B' P' O' = partialCorr dist q A B P O ∧
      dist A' B' = dist A' P' + dist P' B' ∧
      dist A' B' = dist A' O' + dist O' B' := by
  refine ⟨inferInstance, ?_, ?_⟩
  · simpa only [partialCorr_def, schurEntry_def, schoenbergEntry_def,
      Metric.dist_ptolemyInversion] using
      inversion_partialCorr_eq hAB hAP hAO hBP hBO hPO hq0 hq2
  · simpa only [Metric.dist_ptolemyInversion] using
      inversion_geodesics hAB hAP hAO hBP hBO hPO hgeoP hptol

/-! ### Complete double-geodesic face (`thm:full-double-geodesic`, `rem:pseudometric-boundary`) -/

private lemma fullDoubleGeodesic_pencilUV_pos {v u t q : ℝ}
    (hv0 : 0 < v) (hv1 : v < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (ht0 : 0 < t) (ht1 : |u - v| ≤ t) (ht2 : t ≤ u + v - 2 * u * v)
    (hq0 : 0 < q) (hq2 : q < 2) :
    0 < pencilU (v ^ q) (u ^ q) (t ^ q) ∧
      0 < pencilV ((1 - v) ^ q) ((1 - u) ^ q) (t ^ q) := by
  have h1v : 0 < 1 - v := sub_pos.mpr hv1
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have huv_nn : 0 ≤ u * v := mul_nonneg hu0.le hv0.le
  have h1uv_nn : 0 ≤ (1 - u) * (1 - v) := mul_nonneg h1u.le h1v.le
  have habs := abs_le.mp ht1
  refine ⟨pencilU_rpow_pos hv0 ht0 hu0 (abs_le.mpr ⟨by linarith, by linarith⟩)
    (by linarith) hq0 hq2, ?_⟩
  rw [← pencilU_eq_pencilV]
  exact pencilU_rpow_pos h1v ht0 h1u (abs_le.mpr ⟨by nlinarith, by linarith⟩)
    (by nlinarith) hq0 hq2

/-- Positive approximation limit (`rem:pseudometric-boundary`) at the coalescing endpoint `u = v`
of the complete double-geodesic face. -/
theorem coalescing_doubleGeodesic_tendsto {v q : ℝ} (hv0 : 0 < v) (hv1 : v < 1)
    (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) :
    Filter.Tendsto
        (fun R ↦ pencilChi (v ^ q) ((1 - v) ^ q) (v ^ q) ((1 - v) ^ q) 1 R)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-convexityDefect q v (1 - v))) ∧
      Filter.Tendsto
        (fun m ↦ partialCorr (couplingDist v 0 v m) q 0 2 1 3)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-convexityDefect q v (1 - v))) ∧
      -kappaQ q < -convexityDefect q v (1 - v) := by
  have hq0 : 0 < q := by linarith
  have hq2 : q < 2 := lt_of_le_of_lt hq3 log2_three_lt_two
  have h1v : 0 < 1 - v := sub_pos.mpr hv1
  set Y := v ^ q; set Z := (1 - v) ^ q
  have hY : 0 < Y := Real.rpow_pos_of_pos hv0 q
  have hZ : 0 < Z := Real.rpow_pos_of_pos h1v q
  let g : ℝ → ℝ := fun R ↦ (2 * (Y + Z - 1) - R) / Real.sqrt ((4 * Y - R) * (4 * Z - R))
  have hg_cont : ContinuousAt g 0 := by
    have hsq : Real.sqrt ((4 * Y - 0) * (4 * Z - 0)) ≠ 0 := by rw [sub_zero, sub_zero]; positivity
    fun_prop (disch := exact hsq)
  have hg0 : g 0 = -convexityDefect q v (1 - v) := by
    simp only [g, sub_zero, Y, Z]
    rw [show 4 * v ^ q * (4 * (1 - v) ^ q) = 4 ^ 2 * (v ^ q * (1 - v) ^ q) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num), sqrt_rpow_mul_rpow hv0.le h1v.le,
      convexityDefect_def, show v + (1 - v) = 1 by ring, Real.one_rpow]
    have hden : (v * (1 - v)) ^ (q / 2) ≠ 0 := (Real.rpow_pos_of_pos (mul_pos hv0 h1v) _).ne'
    field_simp [hden]; ring
  have hchi_eq : ∀ R ∈ Set.Ioo (0 : ℝ) (min (4 * Y) (4 * Z)), pencilChi Y Z Y Z 1 R = g R := by
    intro R ⟨hR0, _⟩
    rw [pencilChi_def,
      show pencilU Y Y R = R * (4 * Y - R) by rw [pencilU_def]; ring,
      show pencilV Z Z R = R * (4 * Z - R) by rw [pencilV_def]; ring,
      show pencilW Y Z Y Z 1 R = R * (2 * (Y + Z - 1) - R) by rw [pencilW_def]; ring,
      show R * (4 * Y - R) * (R * (4 * Z - R)) = R ^ 2 * ((4 * Y - R) * (4 * Z - R)) by ring,
      Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR0.le, mul_div_mul_left _ _ hR0.ne']
  have ht1 : Filter.Tendsto (fun R ↦ pencilChi Y Z Y Z 1 R)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-convexityDefect q v (1 - v))) := by
    rw [← hg0]
    refine Filter.Tendsto.congr' ?_ (hg_cont.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (lt_min (by positivity) (by positivity) :
      (0 : ℝ) < min (4 * Y) (4 * Z))] with R hR using (hchi_eq R hR).symm
  have hrpow : Filter.Tendsto (fun m : ℝ ↦ m ^ q) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht := ((Real.continuous_rpow_const hq0.le).continuousAt :
        ContinuousAt (fun x : ℝ ↦ x ^ q) 0).tendsto
      rw [Real.zero_rpow hq0.ne'] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm using Real.rpow_pos_of_pos hm q
  have ht2 : Filter.Tendsto (fun m ↦ partialCorr (couplingDist v 0 v m) q 0 2 1 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-convexityDefect q v (1 - v))) := by
    refine (ht1.comp hrpow).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * v * (1 - v))] with m ⟨hm0, hm_le⟩
    have hm2 : m ≤ v + v - 2 * v * v := by linarith
    have hm1 : |v - v| ≤ m := by simp [hm0.le]
    let inst := couplingPseudoMetricSpace v 0 v m hv0.le hv1.le le_rfl hv0.le hv1.le hm1 hm2
    have hUV := fullDoubleGeodesic_pencilUV_pos hv0 hv1 hv0 hv1 hm0 hm1 hm2 hq0 hq2
    have hd_eq : (@dist (Fin 4) inst.toDist) = couplingDist v 0 v m :=
      funext fun i ↦ funext fun j ↦
        couplingPseudoMetricSpace_dist v 0 v m hv0.le hv1.le le_rfl hv0.le hv1.le hm1 hm2 i j
    have hpc := @partialCorr_eq_pencilChi (Fin 4) inst 0 2 1 3 q hq0.ne'
      (by simpa [inst] using hm0) (by simpa [inst] using hUV.1.le)
      (by simpa [inst] using hUV.2.le)
    dsimp only [Function.comp_def]; rw [← hd_eq, hpc]; simp [inst, Y, Z]
  have hlt : -kappaQ q < -convexityDefect q v (1 - v) := by
    have hcd := convexityDefect_le hq1 hq2.le hv0 h1v
    have hh0 := hq_nonneg hq1
    rw [kappaQ_eq_hq]; linarith
  exact ⟨ht1, ht2, hlt⟩

/-- Lower bound for `thm:full-double-geodesic` in normalized pencil coordinates. -/
theorem fullDoubleGeodesic_pencilChi_lower_bound {v u m q : ℝ}
    (hv0 : 0 < v) (hv1 : v < 1) (hu0 : 0 < u) (hu1 : u < 1) (hm0 : 0 < m)
    (hm1 : |u - v| ≤ m) (hm2 : m ≤ u + v - 2 * u * v)
    (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) :
    -kappaQ q ≤ pencilChi (v ^ q) ((1 - v) ^ q) (u ^ q) ((1 - u) ^ q) 1 (m ^ q) := by
  by_cases hnonneg : 0 ≤ pencilChi (v ^ q) ((1 - v) ^ q) (u ^ q) ((1 - u) ^ q) 1 (m ^ q)
  · exact le_trans (neg_nonpos.mpr (kappaQ_nonneg hq1)) hnonneg
  have hneg : pencilChi (v ^ q) ((1 - v) ^ q) (u ^ q) ((1 - u) ^ q) 1 (m ^ q) < 0 :=
    lt_of_not_ge hnonneg
  have hq0 : 0 < q := by linarith
  have hq2 : q < 2 := lt_of_le_of_lt hq3 log2_three_lt_two
  set m_hi := u + v - 2 * u * v
  have hm_hi_pos : 0 < m_hi := by
    have := mul_pos hu0 (sub_pos.mpr hv1); have := mul_pos hv0 (sub_pos.mpr hu1); linarith
  have hhi_bd : -kappaQ q ≤
      pencilChi (v ^ q) ((1 - v) ^ q) (u ^ q) ((1 - u) ^ q) 1 (m_hi ^ q) := by
    let inst := crossingFaceMetricSpace v u hv0 hv1 hu0 hu1
    have hdg := (@double_geodesic_partialCorr (Fin 4) inst 0 1 2 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [inst]) (by simp [inst]) (by simp [inst]; ring) q hq1 hq3).1.1
    have h1 : 0 ≤ 2 * u * (1 - v) := mul_nonneg (by positivity) (sub_nonneg.mpr hv1.le)
    have h2 : 0 ≤ 2 * v * (1 - u) := mul_nonneg (by positivity) (sub_nonneg.mpr hu1.le)
    have hUV := fullDoubleGeodesic_pencilUV_pos hv0 hv1 hu0 hu1 hm_hi_pos
      (abs_le.mpr ⟨by linarith, by linarith⟩) le_rfl hq0 hq2
    have hm_hi_eq : v + u - 2 * v * u = m_hi := by dsimp [m_hi]; ring
    have hpc := @partialCorr_eq_pencilChi (Fin 4) inst.toPseudoMetricSpace 0 1 2 3 q hq0.ne'
      (by simpa [inst, hm_hi_eq] using hm_hi_pos) (by simpa [inst, hm_hi_eq] using hUV.1.le)
      (by simpa [inst, hm_hi_eq] using hUV.2.le)
    rw [hpc] at hdg; simpa [inst, hm_hi_eq] using hdg
  have hUV_interval : ∀ {rMin : ℝ}, 0 < rMin → |u - v| ^ q ≤ rMin →
      ∀ R ∈ Set.Icc rMin (m_hi ^ q),
        0 < pencilU (v ^ q) (u ^ q) R ∧ 0 < pencilV ((1 - v) ^ q) ((1 - u) ^ q) R := by
    intro rMin hrMin hlo_r R hR
    have hR0 : 0 < R := lt_of_lt_of_le hrMin hR.1
    set t := R ^ q⁻¹
    have ht0 : 0 < t := Real.rpow_pos_of_pos hR0 _
    have htq : t ^ q = R := by
      simp only [t, ← Real.rpow_mul hR0.le, inv_mul_cancel₀ hq0.ne', Real.rpow_one]
    have ht1 : |u - v| ≤ t := by
      have hpow : |u - v| ^ q ≤ t ^ q := htq ▸ le_trans hlo_r hR.1
      rcases eq_or_lt_of_le (abs_nonneg (u - v)) with h0 | _
      · rw [← h0]; exact ht0.le
      · exact (Real.rpow_le_rpow_iff (abs_nonneg _) ht0.le hq0).mp hpow
    rw [← htq]
    exact fullDoubleGeodesic_pencilUV_pos hv0 hv1 hu0 hu1 ht0 ht1
      ((Real.rpow_le_rpow_iff ht0.le hm_hi_pos.le hq0).mp (htq ▸ hR.2)) hq0 hq2
  by_cases huv : u = v
  · rw [huv] at hneg hhi_bd hUV_interval ⊢
    obtain ⟨ht1, _, hlt⟩ := coalescing_doubleGeodesic_tendsto hv0 hv1 hq1 hq3
    have hev : ∀ᶠ R in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        -kappaQ q < pencilChi (v ^ q) ((1 - v) ^ q) (v ^ q) ((1 - v) ^ q) 1 R :=
      ht1.eventually (Ioi_mem_nhds hlt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_prop⟩ := hev
    set rMin := min (m ^ q / 2) (δ / 2)
    have hrMin_pos : 0 < rMin := lt_min (half_pos (Real.rpow_pos_of_pos hm0 q)) (half_pos hδ)
    have hrMin_lt_m : rMin < m ^ q := lt_of_le_of_lt (min_le_left _ _)
      (half_lt_self (Real.rpow_pos_of_pos hm0 q))
    have hm_le_hi : m ^ q ≤ m_hi ^ q := Real.rpow_le_rpow hm0.le hm2 hq0.le
    have hlo_bd : -kappaQ q ≤
        pencilChi (v ^ q) ((1 - v) ^ q) (v ^ q) ((1 - v) ^ q) 1 rMin := by
      have hd : dist rMin 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hrMin_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
      exact (hδ_prop hd hrMin_pos).le
    have hUV := hUV_interval hrMin_pos (by simp [Real.zero_rpow hq0.ne', hrMin_pos.le])
    exact le_trans (le_min hlo_bd hhi_bd)
      (endpoint_principle_min_attained hrMin_pos (lt_of_lt_of_le hrMin_lt_m hm_le_hi) hUV
        ⟨hrMin_lt_m.le, hm_le_hi⟩ hneg)
  · set m_lo := |u - v|
    have hm_lo_pos : 0 < m_lo := abs_pos.mpr (sub_ne_zero.mpr huv)
    have hm_lo_prop : m_lo < m_hi ∧
        -kappaQ q ≤ pencilChi (v ^ q) ((1 - v) ^ q) (u ^ q) ((1 - u) ^ q) 1 (m_lo ^ q) := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · have hval : m_lo = v - u := (abs_of_neg (sub_neg.mpr hlt)).trans (by ring)
        have : 0 < 2 * u * (1 - v) := mul_pos (by positivity) (sub_pos.mpr hv1)
        have hlb := line_pencilChi_bounds hu0 (sub_pos.mpr hlt) (sub_pos.mpr hv1) hq1 hq3
        rw [show u + (v - u) = v by ring, show v - u + (1 - v) = 1 - u by ring,
          show v + (1 - v) = 1 by ring, Real.one_rpow] at hlb
        exact ⟨by linarith, by rw [hval]; exact neg_kappaQ_le_of_line_bound hq1 hq3 hlb.2.2.1⟩
      · have hval : m_lo = u - v := abs_of_pos (sub_pos.mpr hgt)
        have : 0 < 2 * v * (1 - u) := mul_pos (by positivity) (sub_pos.mpr hu1)
        have hlb := line_pencilChi_bounds (sub_pos.mpr hu1) (sub_pos.mpr hgt) hv0 hq1 hq3
        rw [show 1 - u + (u - v) = 1 - v by ring, show u - v + v = u by ring,
          show 1 - v + v = 1 by ring, Real.one_rpow] at hlb
        exact ⟨by linarith, by
          rw [pencilChi_swap, hval]; exact neg_kappaQ_le_of_line_bound hq1 hq3 hlb.2.2.1⟩
    have hr_min_pos : 0 < m_lo ^ q := Real.rpow_pos_of_pos hm_lo_pos q
    have hr_lt : m_lo ^ q < m_hi ^ q := Real.rpow_lt_rpow hm_lo_pos.le hm_lo_prop.1 hq0
    have hm_mem : m ^ q ∈ Set.Icc (m_lo ^ q) (m_hi ^ q) :=
      ⟨Real.rpow_le_rpow hm_lo_pos.le hm1 hq0.le, Real.rpow_le_rpow hm0.le hm2 hq0.le⟩
    exact le_trans (le_min hm_lo_prop.2 hhi_bd)
      (endpoint_principle_min_attained hr_min_pos hr_lt (hUV_interval hr_min_pos le_rfl)
        hm_mem hneg)

/-- Complete double-geodesic face (`thm:full-double-geodesic`): if `P` and `O` both lie on
geodesics from `A` to `B` in a Ptolemaic metric space, then `-κ_q ≤ χ_q(A, B | P; O) ≤ λ_q`
for all `1 ≤ q ≤ log_2 3`. -/
theorem fullDoubleGeodesic_partialCorr_bounds {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X]
    {A B P O : X} (hAB : A ≠ B) (hAP : A ≠ P) (hAO : A ≠ O)
    (hBP : B ≠ P) (hBO : B ≠ O) (hPO : P ≠ O)
    (hgeoP : dist A B = dist A P + dist P B)
    (hgeoO : dist A B = dist A O + dist O B)
    {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) :
    -kappaQ q ≤ partialCorr dist q A B P O ∧ partialCorr dist q A B P O ≤ lambdaQ q := by
  refine ⟨?_, ?_⟩
  · have hq0 : 0 < q := by linarith
    have hq2 : q < 2 := lt_of_le_of_lt hq3 log2_three_lt_two
    have hs : 0 < dist A B := dist_pos.mpr hAB
    have hdAP : 0 < dist A P := dist_pos.mpr hAP
    have hdPB : 0 < dist P B := dist_pos.mpr hBP.symm
    have hdAO : 0 < dist A O := dist_pos.mpr hAO
    have hdOB : 0 < dist O B := dist_pos.mpr hBO.symm
    have hdOP : 0 < dist O P := dist_pos.mpr hPO.symm
    let v := dist A P / dist A B; let u := dist A O / dist A B; let m := dist O P / dist A B
    have hv0 : 0 < v := div_pos hdAP hs
    have hv1 : v < 1 := (div_lt_one hs).mpr (by linarith)
    have hu0 : 0 < u := div_pos hdAO hs
    have hu1 : u < 1 := (div_lt_one hs).mpr (by linarith)
    have hm0 : 0 < m := div_pos hdOP hs
    have hm1 : |u - v| ≤ m := by
      have h1 := dist_triangle O P A; have h2 := dist_triangle O P B
      rw [dist_comm O A, dist_comm P A] at h1
      rw [show dist P B = dist A B - dist A P by linarith,
        show dist O B = dist A B - dist A O by linarith] at h2
      simp only [u, v, m]
      rw [← sub_div, abs_div, abs_of_pos hs]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hs.le
    have hm2 : m ≤ u + v - 2 * u * v := by
      have hp := Metric.ptolemy_ineq A B O P
      rw [dist_comm A O, dist_comm B P, dist_comm B O,
        show dist O A = dist A B * u by simp only [u]; rw [dist_comm O A]; field_simp [hs.ne'],
        show dist P B = dist A B * (1 - v) by simp only [v]; field_simp [hs.ne']; linarith,
        show dist A P = dist A B * v by simp only [v]; field_simp [hs.ne'],
        show dist O B = dist A B * (1 - u) by simp only [u]; field_simp [hs.ne']; linarith,
        show dist O P = dist A B * m by simp only [m]; field_simp [hs.ne']] at hp
      exact le_of_mul_le_mul_left
        (by nlinarith : dist A B ^ 2 * m ≤ dist A B ^ 2 * (u + v - 2 * u * v))
        (sq_pos_of_pos hs)
    obtain ⟨hU_pos, hV_pos⟩ := metric_pencilUV_pos hAP hAO hBP hBO hPO hq0 hq2
    have hpc : partialCorr dist q A B P O =
        pencilChi (v ^ q) ((1 - v) ^ q) (u ^ q) ((1 - u) ^ q) 1 (m ^ q) := by
      rw [partialCorr_eq_pencilChi hq0.ne' (dist_pos.mpr hPO) hU_pos.le hV_pos.le,
        ← pencilChi_scale (inv_pos.mpr (Real.rpow_pos_of_pos hs q))]
      have h1v : 1 - v = dist P B / dist A B := by simp only [v]; field_simp [hs.ne']; linarith
      have h1u : 1 - u = dist O B / dist A B := by simp only [u]; field_simp [hs.ne']; linarith
      have hpow (x : ℝ) (hx : 0 ≤ x) : (dist A B ^ q)⁻¹ * x ^ q = (x / dist A B) ^ q := by
        rw [Real.div_rpow hx hs.le, inv_mul_eq_div]
      rw [hpow _ dist_nonneg, hpow _ dist_nonneg, hpow _ dist_nonneg, hpow _ dist_nonneg,
        hpow _ dist_nonneg, hpow _ dist_nonneg, div_self hs.ne', Real.one_rpow,
        dist_comm P A, dist_comm O A, dist_comm P O, ← h1v, ← h1u]
    rw [hpc]
    exact fullDoubleGeodesic_pencilChi_lower_bound hv0 hv1 hu0 hu1 hm0 hm1 hm2 hq1 hq3
  · rcases le_or_gt (partialCorr dist q A B P O) 0 with hle | hpos
    · exact le_trans hle (lambdaQ_nonneg hq1 hq3)
    · exact positiveToLine_partialCorr_le hAP hAO hBP hBO hPO hgeoP hq1 hq3 hpos

end Papers.arxiv_2608_20606
