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
public import Papers.arxiv_2610_24752.Prelims
public import Papers.arxiv_2610_24752.Lipschitz
public import Papers.arxiv_2610_24752.FatAnnuliLower
public import Papers.arxiv_2610_24752.FatAnnuliUpper

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue

/-!
# Capacity Estimates for Thin Annuli

Formalizes Section 4.1–4.2 (`main.tex:1626-1842`) of `arxiv-2610.24752` under standard Lean
axioms: sphere nullity (`measure_sphere_eq_zero_of_upperAnnularDecay`), `Lemma 4.1`
(`relCap_thin_annulus_ge`), `Remark 4.2` (`exists_ball_subset_inter_of_isLengthSpace`),
`Lemma 4.3` (`relCap_thin_annulus_le`), `Theorem 4.4` (`relCap_thin_annulus_two_sided`,
`relCap_thin_annulus_two_sided_of_isLengthSpace`), the critical-exponent `Remark`, and the
repaired parameter-independence `Corollary`.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

/-! ### 1. Sphere Nullity under Upper Annular Decay -/

section SphereNull

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Any positive-radius sphere centered at `O` has `μ`-measure zero under `HasUpperAnnularDecay`,
doubling, and bounded finiteness. -/
theorem measure_sphere_eq_zero_of_upperAnnularDecay {cD : ℝ≥0} {μ : Measure X} {O : X}
    {η c_A : ℝ} (hA : HasUpperAnnularDecay μ O η c_A) (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] {R : ℝ} (hR : 0 < R) : μ (sphere O R) = 0 := by
  obtain ⟨hη, _, _⟩ := hasUpperAnnularDecay_iff.mp hA
  have hzero : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (c_A * (((k : ℝ) + 1)⁻¹) ^ η))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (by simpa [Real.zero_rpow hη.ne'] using
        ((Real.continuousAt_rpow_const 0 η (Or.inr hη.le)).tendsto.comp
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (1 : ℝ)))))).const_mul c_A)
  have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (c_A * (((k : ℝ) + 1)⁻¹) ^ η) *
      ((cD : ℝ≥0∞) ^ 2 * μ (ball O R))) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hzero
      (Or.inr (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
        (measure_ball_ne_top_of_bounded (μ := μ) (x := O) (r := R))))
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ ?_) zero_le
  have hdec := hA.measure_ball_add_diff_le hD hR le_rfl (by positivity)
    (inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1))
  rw [sub_zero] at hdec
  refine (measure_mono fun x hx ↦ ?_).trans (hdec.trans_eq (mul_assoc _ _ _))
  have hx_eq : dist x O = R := mem_sphere.mp hx
  exact ⟨by rw [mem_ball, hx_eq]; nlinarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity],
    by rw [mem_ball, hx_eq]; linarith⟩

/-- Closed and open balls centered at `O` of positive radius have equal `μ`-measure under
`HasUpperAnnularDecay`. -/
theorem measure_closedBall_eq_ball_of_upperAnnularDecay {cD : ℝ≥0} {μ : Measure X} {O : X}
    {η c_A : ℝ} (hA : HasUpperAnnularDecay μ O η c_A) (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] {R : ℝ} (hR : 0 < R) : μ (closedBall O R) = μ (ball O R) :=
  le_antisymm ((measure_mono fun _ hx ↦ lt_or_eq_of_le (mem_closedBall.mp hx)).trans
    ((measure_union_le (ball O R) (sphere O R)).trans_eq
      (by rw [measure_sphere_eq_zero_of_upperAnnularDecay hA hD hR, add_zero])))
    (measure_mono ball_subset_closedBall)

end SphereNull

/-! ### 2. Lower Bound for Thin Annuli (`Lemma 4.1`, `Remark 4.2`) -/

section ThinAnnuliLower

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma one_le_cD_thin {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] (x₀ : X) : 1 ≤ cD :=
  hD.one_le_of_exists_closedBall_pos_ne_top ⟨x₀, 1, one_pos, (measure_ball_pos_of_openPos μ x₀
    one_pos).trans_le (measure_mono ball_subset_closedBall), measure_closedBall_ne_top_of_bounded⟩

private lemma coe_pow_eq_ofReal_thin (c : ℝ≥0) (k : ℕ) :
    (c : ℝ≥0∞) ^ k = ENNReal.ofReal ((c : ℝ) ^ k) := by
  rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]

private lemma ofReal_rpow_inv {x y : ℝ} (hx : 0 < x) :
    (ENNReal.ofReal (x ^ y))⁻¹ = ENNReal.ofReal (x ^ (-y)) := by
  rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hx _), Real.rpow_neg hx.le]

private lemma ofReal_mul_rpow_inv {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (ENNReal.ofReal ((a * b) ^ y))⁻¹ =
      ENNReal.ofReal (a ^ (-y)) * (ENNReal.ofReal (b ^ y))⁻¹ := by
  rw [Real.mul_rpow ha.le hb.le, ENNReal.ofReal_mul (by positivity), ENNReal.mul_inv
    (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ha _)).ne')
    (Or.inl ENNReal.ofReal_ne_top), ofReal_rpow_inv ha]

private lemma two_pow_rpow_comm (a : ℝ) (k : ℕ) : ((2 : ℝ) ^ k) ^ a = ((2 : ℝ) ^ a) ^ k := by
  rw [← Real.rpow_natCast 2, ← Real.rpow_natCast ((2 : ℝ) ^ a), ← Real.rpow_mul zero_le_two,
    ← Real.rpow_mul zero_le_two, mul_comm]

omit [PseudoMetricSpace X] in
private lemma setLIntegral_le_mul_const {μ : Measure X} {S : Set X} {g : X → ℝ≥0∞} {c : ℝ≥0∞}
    (hpt : ∀ x ∈ S, g x ≤ c) : ∫⁻ x in S, g x ∂μ ≤ c * μ S :=
  (setLIntegral_mono_ae measurable_const.aemeasurable (Eventually.of_forall hpt)).trans_eq
    (setLIntegral_const _ _)

omit [PseudoMetricSpace X] in
private lemma setLIntegral_const_le_of_mem {μ : Measure X} {S : Set X} (hS : MeasurableSet S)
    {c : ℝ≥0∞} {g : X → ℝ≥0∞} (hpt : ∀ x ∈ S, c ≤ g x) : c * μ S ≤ ∫⁻ x in S, g x ∂μ := by
  rw [← setLIntegral_const S c, ← lintegral_indicator hS, ← lintegral_indicator hS]
  exact lintegral_mono fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, hpt]

private lemma setLIntegral_fracInner_ge_of_witness {μ : Measure X}
    {s p : ℝ} (hs0 : 0 < s) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) {C_B R : ℝ} (hC_B : 0 < C_B)
    (hR : 0 < R) {E : Set X} (hE : MeasurableSet E) (F : X → Set X)
    (hF_meas : ∀ x ∈ E, MeasurableSet (F x)) (hF_pos : ∀ x ∈ E, 0 < μ (F x))
    (hF_fin : ∀ x ∈ E, μ (F x) ≠ ⊤) {u : X → ℝ} (hgeom : ∀ x ∈ E, ∀ y ∈ F x, 0 < dist x y ∧
      dist x y ≤ R ∧ 1 ≤ |u x - u y| ∧ μ (ball x (dist x y)) ≤ ENNReal.ofReal C_B * μ (F x)) :
    ENNReal.ofReal (if q = ⊤ then 1 else C_B ^ (-(p / q.toReal))) *
      (μ E / ENNReal.ofReal (R ^ (s * p))) ≤ ∫⁻ x in E, (fracInner μ s q u x) ^ p ∂μ := by
  refine le_trans (le_of_eq (by rw [div_eq_mul_inv (μ E), mul_comm (μ E), ← mul_assoc]))
    (setLIntegral_const_le_of_mem hE fun x hx ↦ ?_)
  by_cases htop : q = ⊤
  · subst htop
    have hess : ENNReal.ofReal (R ^ (-s)) ≤ fracInner μ s ⊤ u x := by
      rw [fracInner_top]; by_contra! hlt
      refine (hF_pos x hx).ne' (measure_mono_null (fun y hy ↦ ?_)
        (ae_iff.mp ((ae_le_essSup (μ := μ)).mono fun y hy ↦ hy.trans_lt hlt)))
      obtain ⟨hdp, hdu, huv, _⟩ := hgeom x hx y hy
      simp only [mem_ofPred_eq, not_lt, hdp.ne', ↓reduceIte, Real.rpow_neg hR.le, ← one_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div₀ (abs_nonneg _) huv
        (Real.rpow_pos_of_pos hdp s) (Real.rpow_le_rpow hdp.le hdu hs0.le))
    refine (ENNReal.rpow_le_rpow hess hp0.le).trans_eq' ?_
    simp [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR _), ← Real.rpow_mul hR.le,
      ofReal_rpow_inv hR]
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
    have hpq0 : 0 ≤ p / q.toReal := (div_pos hp0 hqr).le
    have hint_y : (ENNReal.ofReal C_B * ENNReal.ofReal (R ^ (s * q.toReal)))⁻¹ ≤
        ∫⁻ y, fracKernel μ s q.toReal u x y ∂μ := by
      rw [show (ENNReal.ofReal C_B * ENNReal.ofReal (R ^ (s * q.toReal)))⁻¹ =
          ((ENNReal.ofReal C_B * ENNReal.ofReal (R ^ (s * q.toReal))) * μ (F x))⁻¹ * μ (F x) by
        rw [ENNReal.mul_inv (Or.inr (hF_fin x hx)) (Or.inl (ENNReal.mul_ne_top
          ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)), mul_assoc,
          ENNReal.inv_mul_cancel (hF_pos x hx).ne' (hF_fin x hx), mul_one]]
      refine (setLIntegral_const_le_of_mem (hF_meas x hx) fun y hy ↦ ?_).trans
        (setLIntegral_le_lintegral (F x) _)
      obtain ⟨hdp, hdu, huv, hμ⟩ := hgeom x hx y hy; rw [fracKernel_of_dist_pos hqr hdp, ← one_div]
      exact ENNReal.div_le_div (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
        (Real.one_le_rpow huv hqr.le)) ((mul_le_mul (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow hdp.le hdu (mul_pos hs0 hqr).le)) hμ zero_le zero_le).trans_eq
          (by ring))
    rw [fracInner_of_ne_top _ _ htop, ← ENNReal.rpow_mul, one_div_mul_eq_div]
    refine (ENNReal.rpow_le_rpow hint_y hpq0).trans_eq' ?_
    rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hC_B).ne') (Or.inl ENNReal.ofReal_ne_top)]
    simp [htop, ENNReal.mul_rpow_of_nonneg _ _ hpq0, ENNReal.inv_rpow,
      ENNReal.ofReal_rpow_of_pos hC_B, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR _),
      ← Real.rpow_mul hR.le, show s * q.toReal * (p / q.toReal) = s * p by field_simp [hqr.ne'],
      ofReal_rpow_inv hC_B]

private lemma lintegral_fracInner_ge_of_witness {μ : Measure X}
    {s p : ℝ} (hs0 : 0 < s) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) {C_B R : ℝ} (hC_B : 0 < C_B)
    (hR : 0 < R) {E : Set X} (hE : MeasurableSet E) (F : X → Set X)
    (hF_meas : ∀ x ∈ E, MeasurableSet (F x)) (hF_pos : ∀ x ∈ E, 0 < μ (F x))
    (hF_fin : ∀ x ∈ E, μ (F x) ≠ ⊤) {u : X → ℝ} (hgeom : ∀ x ∈ E, ∀ y ∈ F x, 0 < dist x y ∧
      dist x y ≤ R ∧ 1 ≤ |u x - u y| ∧ μ (ball x (dist x y)) ≤ ENNReal.ofReal C_B * μ (F x)) :
    ENNReal.ofReal (if q = ⊤ then 1 else C_B ^ (-(p / q.toReal))) *
      (μ E / ENNReal.ofReal (R ^ (s * p))) ≤ fracEnergy μ s p q u :=
  (setLIntegral_fracInner_ge_of_witness hs0 hp0 hq hC_B hR hE F hF_meas hF_pos hF_fin
    hgeom).trans (by rw [fracEnergy_def]; exact setLIntegral_le_lintegral _ _)

private lemma relCap_thin_annulus_base_ge [OpensMeasurableSpace X] {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {s p : ℝ} (hs0 : 0 < s) (hp0 : 0 < p)
    {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (O : X) {r ε : ℝ}, 0 < r → ENNReal.ofReal (4 * r) < ediam (univ : Set X) →
      0 < ε → ε < 1 → ENNReal.ofReal C * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) ≤
        relCap μ s p q (ball O r) (ball O (r + ε * r)) := by
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩; · exact ⟨1, one_pos, fun O ↦ IsEmpty.elim hE O⟩
  have hcD_pos : (0 : ℝ) < cD := by exact_mod_cast zero_lt_one.trans_le (one_le_cD_thin hD x₀)
  have h1sub_pos : 0 < 1 - (cRD : ℝ) := sub_pos.mpr (by exact_mod_cast hRD.lt_one)
  let C_B : ℝ := (cD : ℝ) ^ 2 * (1 - (cRD : ℝ))⁻¹
  let C_base : ℝ := (5 : ℝ) ^ (-(s * p)) * if q = ⊤ then 1 else C_B ^ (-(p / q.toReal))
  have hC_B : 0 < C_B := by positivity
  refine ⟨C_base, by dsimp [C_base]; split_ifs <;> positivity,
    fun O {r ε} hr hdiam hε0 hε1 ↦ le_relCap fun u hu ↦ ?_⟩
  let A₁ : Set X := ball O (4 * r) \ ball O (2 * r)
  have hA₁_ge : ENNReal.ofReal (1 - (cRD : ℝ)) * μ (ball O (4 * r)) ≤ μ A₁ := by
    have hann := hRD.measure_annulus_ge O (mul_pos two_pos hr)
      (by rwa [show 2 * (2 * r) = 4 * r by ring])
    rwa [show 2 * (2 * r) = 4 * r by ring, ← ENNReal.ofReal_one, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_sub _ (NNReal.coe_nonneg cRD)] at hann
  have hCB_ball : (cD : ℝ≥0∞) ^ 2 * μ (ball O (4 * r)) ≤ ENNReal.ofReal C_B * μ A₁ :=
    (mul_le_mul_right hA₁_ge _).trans_eq' (by
      rw [coe_pow_eq_ofReal_thin cD 2, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos h1sub_pos, mul_assoc, ← mul_assoc (ENNReal.ofReal _)⁻¹,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h1sub_pos).ne' ENNReal.ofReal_ne_top,
        one_mul])
  have hgeom : ∀ x ∈ ball O r, ∀ y ∈ A₁, 0 < dist x y ∧ dist x y ≤ 5 * r ∧ 1 ≤ |u x - u y| ∧
      μ (ball x (dist x y)) ≤ ENNReal.ofReal C_B * μ A₁ := fun x hx y hy ↦ by
    have hxO : dist O x < r := by simpa [mem_ball, dist_comm] using hx
    have hyO : 2 * r ≤ dist O y ∧ dist O y < 4 * r := by
      simpa [A₁, mem_ball, dist_comm, and_comm] using hy
    have huy0 : u y = 0 := hu.zero_compl fun hyB ↦ by
      have : dist O y < r + ε * r := by simpa [mem_ball, dist_comm] using hyB
      nlinarith
    refine ⟨by linarith [dist_triangle O x y], by linarith [dist_triangle x O y, dist_comm x O],
      by simp [hu.eq_one_of_mem hx, huy0], ((measure_mono fun z hz ↦ by
        rw [mem_ball] at hz ⊢; linarith [dist_triangle z x O, dist_triangle x O y, dist_comm x O]
        ).trans (hD.measure_ball_two_mul_le O (show 0 < 4 * r by positivity))).trans hCB_ball⟩
  refine le_trans (le_of_eq ?_) (lintegral_fracInner_ge_of_witness hs0 hp0 hq hC_B
    (by positivity : 0 < 5 * r) measurableSet_ball (fun _ ↦ A₁)
    (fun _ _ ↦ measurableSet_ball.diff measurableSet_ball)
    (fun _ _ ↦ lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h1sub_pos).ne'
      (measure_ball_pos_of_openPos μ O (by positivity)).ne') hA₁_ge)
    (fun _ _ ↦ ne_top_of_le_ne_top measure_ball_ne_top_of_bounded (measure_mono sdiff_subset))
    hgeom)
  rw [div_eq_mul_inv (μ (ball O r)), div_eq_mul_inv (μ (ball O r)),
    ofReal_mul_rpow_inv (by norm_num : (0 : ℝ) < 5) hr, ENNReal.ofReal_mul (by positivity),
    mul_assoc]; ring

/-- `Lemma 4.1` (`thin annuli_lb`, `main.tex:1643-1652`): lower bound on the relative capacity
of a thin annulus `(ball O r, ball O (r + ε * r))` when `ENNReal.ofReal (4 * r) < ediam univ`. -/
theorem relCap_thin_annulus_ge [OpensMeasurableSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    (hRD : IsReverseDoublingMeasureWith cRD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {s p : ℝ} (hs0 : 0 < s) (_hs1 : s < 1) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    {lam' c : ℝ} (hlam' : 1 < lam') (hc0 : 0 < c) (_hc1 : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (O : X) {r ε lam : ℝ} {E : Set X},
      0 < r → ENNReal.ofReal (4 * r) < ediam (univ : Set X) →
      0 < ε → ε < 1 → 1 < lam → lam * ε < 1 → MeasurableSet E →
      E ⊆ ball O (r + lam * ε * r) \ ball O (r + ε * r) →
      ENNReal.ofReal c * μ (ball O (r + lam * ε * r) \ ball O (r + ε * r)) ≤ μ E →
      (∀ x ∈ E, ∃ x' : X, ball x' (ε * r / 2) ⊆ ball x (lam' * ε * r) ∩ ball O r) →
      ENNReal.ofReal C *
        (μ (ball O (r + lam * ε * r) \ ball O (r + ε * r)) / ENNReal.ofReal ((ε * r) ^ (s * p)) +
          μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) ≤
        relCap μ s p q (ball O r) (ball O (r + ε * r)) := by
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩; · exact ⟨1, one_pos, fun O ↦ IsEmpty.elim hE O⟩
  have hcD_pos : (0 : ℝ) < cD := by exact_mod_cast zero_lt_one.trans_le (one_le_cD_thin hD x₀)
  have hlam'_pos : 0 < lam' := zero_lt_one.trans hlam'
  obtain ⟨k₁, hk₁⟩ := measure_ball_mul_le_of_pos hD (4 * lam')
  let C_B : ℝ := (cD : ℝ) ^ (2 * k₁)
  let C₁ : ℝ := c * (lam' ^ (-(s * p)) * if q = ⊤ then 1 else C_B ^ (-(p / q.toReal)))
  have hC_B : 0 < C_B := pow_pos hcD_pos _
  have hC₁ : 0 < C₁ := by dsimp [C₁]; split_ifs <;> positivity
  obtain ⟨C₂, hC₂, hbase⟩ := relCap_thin_annulus_base_ge hD hRD hs0 hp0 hq
  refine ⟨min C₁ C₂ / 2, half_pos (lt_min hC₁ hC₂), fun O {r ε lam} {E} hr hdiam hε0 hε1 _ _
      hE_meas hE_sub hE_ge hE_ball ↦ le_relCap fun u hu ↦ ?_⟩
  classical
  let witness : X → X := fun x ↦ if hx : x ∈ E then (hE_ball x hx).choose else O
  have hwit : ∀ x ∈ E, ball (witness x) (ε * r / 2) ⊆ ball x (lam' * ε * r) ∩ ball O r :=
    fun x hx ↦ by simp only [witness, hx, ↓reduceDIte]; exact (hE_ball x hx).choose_spec
  have hgeom : ∀ x ∈ E, ∀ y ∈ ball (witness x) (ε * r / 2), 0 < dist x y ∧
      dist x y ≤ lam' * ε * r ∧ 1 ≤ |u x - u y| ∧
      μ (ball x (dist x y)) ≤ ENNReal.ofReal C_B * μ (ball (witness x) (ε * r / 2)) :=
    fun x hx y hy ↦ by
      have hy_inter := hwit x hx hy; have hhalf : 0 < ε * r / 2 := by positivity
      have hxO_ge : r + ε * r ≤ dist O x := by simpa [mem_ball, dist_comm] using (hE_sub hx).2
      have hyO : dist O y < r := by simpa [mem_ball, dist_comm] using hy_inter.2
      have hxy_lt : dist x y < lam' * ε * r := by simpa [mem_ball, dist_comm] using hy_inter.1
      have hx'x : dist (witness x) x < lam' * ε * r := by
        simpa [mem_ball] using (hwit x hx (mem_ball_self hhalf)).1
      exact ⟨by linarith [dist_triangle O y x, dist_comm x y, mul_pos hε0 hr], hxy_lt.le,
        by simp [hu.zero_compl (hE_sub hx).2, hu.eq_one_of_mem hy_inter.2],
        ((measure_mono fun z hz ↦ by
          rw [mem_ball] at hz ⊢; linarith [dist_triangle z x (witness x), dist_comm x (witness x)]
          ).trans (hk₁ (witness x) hhalf)).trans_eq (by rw [coe_pow_eq_ofReal_thin])⟩
  have hwit_int := lintegral_fracInner_ge_of_witness hs0 hp0 hq hC_B
    (by positivity : 0 < lam' * (ε * r)) hE_meas (fun x ↦ ball (witness x) (ε * r / 2))
    (fun _ _ ↦ measurableSet_ball)
    (fun x _ ↦ measure_ball_pos_of_openPos μ (witness x) (by positivity))
    (fun _ _ ↦ measure_ball_ne_top_of_bounded) (by simpa [mul_assoc] using hgeom)
  have h1 : ENNReal.ofReal C₁ * (μ (ball O (r + lam * ε * r) \ ball O (r + ε * r)) /
      ENNReal.ofReal ((ε * r) ^ (s * p))) ≤ fracEnergy μ s p q u := by
    let K_q := ENNReal.ofReal (if q = ⊤ then 1 else C_B ^ (-(p / q.toReal)))
    refine (le_of_eq ?_).trans ((mul_le_mul_left hE_ge
      (K_q * ENNReal.ofReal (lam' ^ (-(s * p))) * (ENNReal.ofReal ((ε * r) ^ (s * p)))⁻¹)).trans
      ((le_of_eq ?_).trans hwit_int))
    · dsimp [C₁, K_q]; rw [div_eq_mul_inv (μ _), ENNReal.ofReal_mul hc0.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg hlam'_pos.le _)]; ring
    · rw [div_eq_mul_inv (μ E), ofReal_mul_rpow_inv hlam'_pos (mul_pos hε0 hr)]; ring
  refine le_trans ?_ ((mul_le_mul_right (add_le_add
    ((mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_left C₁ C₂)) _).trans h1)
    ((mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right C₁ C₂)) _).trans
      ((hbase O hr hdiam hε0 hε1).trans (relCap_le_of_isCapAdmissible hu)))) 2⁻¹).trans_eq
    (by rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]))
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (le_min hC₁.le hC₂.le), ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat, mul_comm (ENNReal.ofReal (min C₁ C₂)), mul_assoc, mul_add]

omit [MeasurableSpace X] in
/-- `Remark 4.2` (`weak assu_thin`, `main.tex:1674-1678`): on any length space, every point
`x ∈ ball O (r + lam * ε * r) \ ball O (r + ε * r)` admits a ball `ball x' (ε * r / 2)` inside
`ball x ((lam + 3 / 2) * ε * r) ∩ ball O r`. -/
theorem exists_ball_subset_inter_of_isLengthSpace [TauCeti.IsLengthSpace X] {O x : X}
    {r ε lam : ℝ} (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε < 1) (_hlam : 1 < lam)
    (_hlam_eps : lam * ε < 1) (hx : x ∈ ball O (r + lam * ε * r) \ ball O (r + ε * r)) :
    ∃ x' : X, ball x' (ε * r / 2) ⊆ ball x ((lam + 3 / 2) * ε * r) ∩ ball O r := by
  have hx_ub : dist O x < r + lam * ε * r := by simpa [mem_ball, dist_comm] using hx.1
  have hx_lb : r + ε * r ≤ dist O x := by simpa [mem_ball, dist_comm] using hx.2
  have hεr_pos : 0 < ε * r := mul_pos hε0 hr
  obtain ⟨γ, hγ, hvar⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal
    (x := O) (y := x) (r := dist O x + ε * r / 4) (by linarith)
  obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc zero_le_one
    (continuous_const.dist continuous_id |>.comp_continuousOn hγ.continuousOn) (by
      rw [hγ.source, hγ.target, dist_self]; exact ⟨by nlinarith, by linarith⟩ :
        r - ε * r / 2 ∈ Icc (dist O (γ 0)) (dist O (γ 1)))
  dsimp at ht₀_eq
  have hsplit := eVariationOn.Icc_add_Icc γ (s := univ) ht₀.1 ht₀.2 (mem_univ t₀)
  rw [univ_inter, univ_inter, univ_inter] at hsplit
  have hreal_lt : dist O (γ t₀) + dist (γ t₀) x < dist O x + ε * r / 4 :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (by
      rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist]
      refine (add_le_add ?_ ?_).trans_lt (hsplit ▸ hvar)
      · simpa only [hγ.source] using
          eVariationOn.edist_le γ (left_mem_Icc.mpr ht₀.1) (right_mem_Icc.mpr ht₀.1)
      · simpa only [hγ.target] using
          eVariationOn.edist_le γ (left_mem_Icc.mpr ht₀.2) (right_mem_Icc.mpr ht₀.2))
  refine ⟨γ t₀, fun y hy ↦ ⟨by rw [mem_ball]; linarith [mem_ball.mp hy, dist_triangle y (γ t₀) x],
    by rw [mem_ball]; linarith [mem_ball.mp hy, dist_triangle y (γ t₀) O, dist_comm (γ t₀) O]⟩⟩

end ThinAnnuliLower

/-! ### 3. Upper Bound for Thin Annuli (`Lemma 4.3`) -/

section ThinAnnuliUpper

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private noncomputable def thinAnnulusCutoff (O : X) (r ε : ℝ) (x : X) : ℝ :=
  max 0 (min 1 (1 - Metric.infDist x (ball O r) / (ε * r)))

omit [MeasurableSpace X] in
private lemma infDist_ball_sub_abs_le (O x y : X) (r : ℝ) :
    |Metric.infDist y (ball O r) - Metric.infDist x (ball O r)| ≤ dist x y :=
  abs_le.mpr ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := ball O r)],
    by linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := ball O r),
      dist_comm y x]⟩

private lemma thinAnnulusCutoff_isCapAdmissible [OpensMeasurableSpace X] {O : X} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) :
    IsCapAdmissible (ball O r) (ball O (r + ε * r)) (thinAnnulusCutoff O r ε) := by
  have hcont : Continuous (fun x : X ↦ Metric.infDist x (ball O r)) := Metric.continuous_iff.mpr
    fun x η hη ↦ ⟨η, hη, fun y hy ↦ (infDist_ball_sub_abs_le O x y r).trans_lt (by
      simpa [dist_comm] using hy)⟩
  rw [isCapAdmissible_iff]
  refine ⟨(continuous_const.max (continuous_const.min (continuous_const.sub
      (hcont.div_const _)))).measurable, ⟨ball O r, isOpen_ball, Subset.rfl, fun x hx ↦ by
    simp [thinAnnulusCutoff, Metric.infDist_zero_of_mem hx]⟩,
    fun _ _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun x hx ↦ ?_⟩
  have hx_ge : r + ε * r ≤ dist x O := by simpa [mem_ball] using hx
  have hle0 : 1 - Metric.infDist x (ball O r) / (ε * r) ≤ 0 :=
    sub_nonpos.mpr ((one_le_div (mul_pos hε hr)).mpr ((Metric.le_infDist ⟨O, mem_ball_self hr⟩).mpr
      fun y hy ↦ by linarith [mem_ball.mp hy, dist_triangle x y O]))
  dsimp [thinAnnulusCutoff]; rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

omit [MeasurableSpace X] in
private lemma thinAnnulusCutoff_lipschitz {O : X} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (x y : X) :
    |thinAnnulusCutoff O r ε x - thinAnnulusCutoff O r ε y| ≤ (ε * r)⁻¹ * dist x y := by
  have hεr : 0 < ε * r := mul_pos hε hr
  let f z := 1 - Metric.infDist z (ball O r) / (ε * r)
  have hmax : |thinAnnulusCutoff O r ε x - thinAnnulusCutoff O r ε y| ≤
      |min 1 (f x) - min 1 (f y)| := by
    dsimp [f]; rw [thinAnnulusCutoff, thinAnnulusCutoff, max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ 0
  have hmin := abs_min_sub_min_le_max 1 (f x) 1 (f y)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), show f x - f y =
    (Metric.infDist y (ball O r) - Metric.infDist x (ball O r)) / (ε * r) by dsimp [f]; ring]
    at hmin
  refine (hmax.trans hmin).trans ?_
  rw [abs_div, abs_of_pos hεr, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left (infDist_ball_sub_abs_le O x y r) (inv_nonneg.mpr hεr.le)

private lemma exists_dyadic_compl_index {R t : ℝ} (hR : 0 < R) (ht : R ≤ t) :
    ∃ j : ℕ, (2 : ℝ) ^ j * R ≤ t ∧ t < (2 : ℝ) ^ (j + 1) * R := by
  classical
  have hex : ∃ m : ℕ, t < (2 : ℝ) ^ m * R :=
    let ⟨m, hm⟩ := pow_unbounded_of_one_lt (t / R) one_lt_two; ⟨m, (div_lt_iff₀ hR).mp hm⟩
  let k := Nat.find hex; have hk_lt : t < (2 : ℝ) ^ k * R := Nat.find_spec hex
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) fun h0 ↦ by
    rw [h0, pow_zero, one_mul] at hk_lt; linarith
  exact ⟨j, not_lt.mp fun hlt ↦ Nat.find_min hex (by change j < k; omega) hlt,
    by simpa [hj] using hk_lt⟩

private lemma exists_half_pow_mul_lt {R t : ℝ} (ht0 : 0 < t) :
    ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * R < t := by
  rcases le_or_gt R 0 with hR | hR; · exact ⟨0, by nlinarith⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (R / t) one_lt_two
  have hlt : (1 / 2 : ℝ) ^ m * R < t := by
    rw [one_div, inv_pow, inv_mul_lt_iff₀ (by positivity)]; exact (div_lt_iff₀ ht0).mp hm
  exact ⟨m, by rw [pow_succ']; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m]⟩

private lemma exists_half_pow_lt_le {R t : ℝ} (ht0 : 0 < t) (htR : t ≤ R) :
    ∃ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * R < t ∧ t ≤ (1 / 2 : ℝ) ^ j * R := by
  classical
  have hex := exists_half_pow_mul_lt (R := R) ht0; let j := Nat.find hex
  refine ⟨j, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos j with hj0 | hj; · simpa [hj0] using htR
  have hmin : ¬ (1 / 2 : ℝ) ^ (j - 1 + 1) * R < t := Nat.find_min hex (by omega)
  rwa [Nat.sub_add_cancel hj, not_lt] at hmin

private lemma exists_half_pow_le_lt {R t : ℝ} (ht0 : 0 < t) (htR : t < R) :
    ∃ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * R ≤ t ∧ t < (1 / 2 : ℝ) ^ j * R := by
  classical
  have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * R ≤ t :=
    (exists_half_pow_mul_lt (R := R) ht0).imp fun _ hm ↦ hm.le
  let j := Nat.find hex; refine ⟨j, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos j with hj0 | hj; · simpa [hj0] using htR
  have hmin : ¬ (1 / 2 : ℝ) ^ (j - 1 + 1) * R ≤ t := Nat.find_min hex (by omega)
  rwa [Nat.sub_add_cancel hj, not_le] at hmin

private lemma fracInner_rpow_le_of_dist_ge [OpensMeasurableSpace X] {cD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : X → ℝ} {A : Set X} {x : X} {d : ℝ}, 0 < d →
      (∀ y ∉ A, u y = u x) → (∀ y, |u x - u y| ≤ 1) → (∀ y ∈ A, d ≤ dist x y) →
      (fracInner μ s q u x) ^ p ≤ ENNReal.ofReal (C * d ^ (-(s * p))) := by
  obtain ⟨C_Lip, hC_Lip, hLip⟩ := exists_fracInner_le_of_lipschitz hD hs0 hs1 hq
  refine ⟨C_Lip ^ p, Real.rpow_pos_of_pos hC_Lip _, fun {u A x d} hd hu_eq hu_bd hd_ge ↦ ?_⟩
  let w : X → ℝ := fun y ↦ min 1 (d⁻¹ * dist x y)
  have hdiff : ∀ y, |u x - u y| ≤ |w x - w y| := fun y ↦ by
    by_cases hyA : y ∈ A
    · have h1 : 1 ≤ d⁻¹ * dist x y := by rw [← div_eq_inv_mul, one_le_div hd]; exact hd_ge y hyA
      simpa [w, min_eq_left h1] using hu_bd y
    · simp [hu_eq y hyA]
  have hinner : fracInner μ s q u x ≤ fracInner μ s q w x := by
    by_cases htop : q = ⊤
    · subst htop; rw [fracInner_top, fracInner_top]
      refine essSup_mono_ae (Eventually.of_forall fun y ↦ ?_); dsimp only; split_ifs
      · exact le_rfl
      · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hdiff y) (by positivity))
    · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
      rw [fracInner_of_ne_top _ _ htop, fracInner_of_ne_top _ _ htop]
      refine ENNReal.rpow_le_rpow (lintegral_mono fun y ↦ ?_) (one_div_nonneg.mpr hqr.le)
      by_cases hxy : dist x y = 0; · simp [fracKernel_def, hxy]
      have hdp : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
      rw [fracKernel_of_dist_pos hqr hdp, fracKernel_of_dist_pos hqr hdp]
      exact ENNReal.div_le_div_right
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hdiff y) hqr.le)) _
  have hw_lip : ∀ y z, |w y - w z| ≤ d⁻¹ * dist y z := fun y z ↦
    (by simpa using abs_min_sub_min_le_max 1 (d⁻¹ * dist x y) 1 (d⁻¹ * dist x z) :
      |w y - w z| ≤ |d⁻¹ * dist x y - d⁻¹ * dist x z|).trans (by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hd)]
      exact mul_le_mul_of_nonneg_left (by simpa [dist_comm] using abs_dist_sub_le y z x)
        (inv_pos.mpr hd).le)
  refine (ENNReal.rpow_le_rpow (hinner.trans (hLip (inv_pos.mpr hd).le hw_lip
    (fun y ↦ ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩) x)) hp0.le).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow hC_Lip.le (by positivity),
    ← Real.rpow_mul (by positivity), Real.inv_rpow hd.le, ← Real.rpow_neg hd.le]

private lemma thinAnnulusCutoff_outer_tail_le [OpensMeasurableSpace X] {cD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X}
    {s p : ℝ} (hs0 : 0 < s) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) {C_DT : ℝ}
    (hDT : HasDyadicTail μ O s p q C_DT) (j₀ : ℕ) (hj₀ : 1 ≤ j₀) {θ : ℝ} (_hθ0 : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r ε : ℝ}, 0 < r → 0 < ε → ε < 1 →
      r + ε * r ≤ θ * ((2 : ℝ) ^ j₀ * r) →
      ∫⁻ x in (ball O ((2 : ℝ) ^ j₀ * r))ᶜ,
          (fracInner μ s q (thinAnnulusCutoff O r ε) x) ^ p ∂μ ≤
        ENNReal.ofReal C * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
  have hcD_pos : (0 : ℝ) < cD := by exact_mod_cast zero_lt_one.trans_le (one_le_cD_thin hD O)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  obtain ⟨k₀, hk₀⟩ := measure_ball_mul_le_of_pos hD (3 / (1 - θ))
  let K₀ : ℝ := ((cD : ℝ) ^ (2 * k₀)) ^ (divQ p q) * (1 - θ) ^ (-(s * p)) * (cD : ℝ) ^ 2
  let C_tail : ℝ := K₀ * C_DT * (2 : ℝ) ^ (-((j₀ : ℝ) * (s * p))) * (cD : ℝ) ^ (2 * j₀)
  have hC_DT1 : 1 ≤ C_DT := (hasDyadicTail_iff.mp hDT).1
  refine ⟨C_tail, by positivity, fun {r ε} hr hε0 hε1 hrad ↦ ?_⟩
  let u := thinAnnulusCutoff O r ε; have hadm := thinAnnulusCutoff_isCapAdmissible (O := O) hr hε0
  by_cases hcompl : ((ball O ((2 : ℝ) ^ j₀ * r))ᶜ).Nonempty; swap
  · simp [Set.not_nonempty_iff_eq_empty.mp hcompl]
  obtain ⟨y₀, hy₀⟩ := hcompl
  have hdiam_j₀ : ENNReal.ofReal ((2 : ℝ) ^ j₀ * r) ≤ ediam (univ : Set X) :=
    (ENNReal.ofReal_le_ofReal (by simpa [mem_ball, dist_comm] using hy₀)).trans
      ((edist_dist O y₀).symm.trans_le (Metric.edist_le_ediam_of_mem (mem_univ O) (mem_univ y₀)))
  let S := {j : ℕ // j₀ ≤ j ∧ ENNReal.ofReal ((2 : ℝ) ^ j * r) ≤ ediam (univ : Set X)}
  let A : ℕ → Set X := fun j ↦ ball O ((2 : ℝ) ^ (j + 1) * r) \ ball O ((2 : ℝ) ^ j * r)
  have hcov : (ball O ((2 : ℝ) ^ j₀ * r))ᶜ ⊆ ⋃ j : S, A j.1 := fun x hx ↦ by
    obtain ⟨k, hk1, hk2⟩ := exists_dyadic_compl_index (by positivity : 0 < (2 : ℝ) ^ j₀ * r)
      (by simpa [mem_ball, dist_comm] using hx)
    rw [← mul_assoc, ← pow_add] at hk1 hk2
    exact mem_iUnion.mpr ⟨⟨k + j₀, Nat.le_add_left j₀ k, (ENNReal.ofReal_le_ofReal hk1).trans
      ((edist_dist O x).symm.trans_le (Metric.edist_le_ediam_of_mem (mem_univ O) (mem_univ x)))⟩,
      by rw [Set.mem_sdiff, mem_ball, mem_ball, dist_comm, show k + j₀ + 1 = k + 1 + j₀ by omega]
         exact ⟨hk2, not_lt.mpr hk1⟩⟩
  have hshell : ∀ j : S, ∫⁻ x in A j.1, (fracInner μ s q u x) ^ p ∂μ ≤
      (ENNReal.ofReal K₀ * (μ (ball O (2 * r))) ^ (divQ p q)) *
        (ENNReal.ofReal ((2 : ℝ) ^ j.1 * r) ^ (-(s * p)) *
          (μ (ball O ((2 : ℝ) ^ j.1 * r))) ^ (oneSubDivQ p q)) := fun j ↦ by
    let Rj : ℝ := (2 : ℝ) ^ j.1 * r; have hRj : 0 < Rj := by positivity
    have hj₀_le : (2 : ℝ) ^ j₀ * r ≤ Rj :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two j.2.1) hr.le
    have hμ_A : μ (A j.1) ≤ (cD : ℝ≥0∞) ^ 2 * μ (ball O Rj) := (measure_mono fun x hx ↦ by
      simpa [Rj, pow_succ', mul_assoc, mem_ball] using mem_ball.mp hx.1).trans
      (hD.measure_ball_two_mul_le O hRj)
    have hgeom : ∀ x ∈ A j.1, u x = 0 ∧
        ∀ y ∈ ball O (r + ε * r), (1 - θ) * Rj < dist x y := fun x hx ↦ by
      have hx_lb : Rj ≤ dist O x := by simpa [A, Rj, mem_ball, dist_comm] using hx.2
      exact ⟨hadm.zero_compl fun hxB ↦ by
          have : dist O x < r + ε * r := by simpa [mem_ball, dist_comm] using hxB
          nlinarith, fun y hyB ↦ by
          have : dist O y < r + ε * r := by simpa [mem_ball, dist_comm] using hyB
          nlinarith [dist_triangle O y x, dist_comm x y]⟩
    by_cases htop : q = ⊤
    · subst htop
      refine (setLIntegral_le_mul_const (c := ENNReal.ofReal ((1 - θ) ^ (-(s * p))) *
          ENNReal.ofReal Rj ^ (-(s * p))) fun x hx ↦ ?_).trans
        ((mul_le_mul_right hμ_A _).trans_eq ?_)
      · obtain ⟨hx0, hdist⟩ := hgeom x hx
        have hess : fracInner μ s ⊤ u x ≤ ENNReal.ofReal (((1 - θ) * Rj) ^ (-s)) := by
          rw [fracInner_top]; refine essSup_le_of_ae_le _ (Eventually.of_forall fun y ↦ ?_)
          dsimp only; split_ifs with hd; · exact zero_le
          by_cases hyB : y ∈ ball O (r + ε * r)
          · rw [Real.rpow_neg (by positivity), ← one_div]
            exact ENNReal.ofReal_le_ofReal (div_le_div₀ zero_le_one (by
              rw [hx0, zero_sub, abs_neg, abs_of_nonneg (hadm.nonneg y)]; exact hadm.le_one y)
              (by positivity) (Real.rpow_le_rpow (by positivity) (hdist y hyB).le hs0.le))
          · simp [u, hx0, hadm.zero_compl hyB]
        refine (ENNReal.rpow_le_rpow hess hp0.le).trans_eq (by
          rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by positivity),
            show (-s) * p = -(s * p) by ring, Real.mul_rpow h1θ_pos.le hRj.le,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos hRj])
      · dsimp [K₀, Rj]; rw [divQ_top, Real.rpow_zero, one_mul, coe_pow_eq_ofReal_thin cD 2,
          oneSubDivQ_top, ENNReal.rpow_zero, ENNReal.rpow_one,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring
    · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
      have hcD2k : (cD : ℝ≥0∞) ^ (2 * k₀) ≠ 0 := by exact_mod_cast (pow_pos hcD_pos (2 * k₀)).ne'
      let M : ℝ≥0∞ := (cD : ℝ≥0∞) ^ (2 * k₀) * ENNReal.ofReal ((1 - θ) ^ (-(s * q.toReal))) *
        ENNReal.ofReal Rj ^ (-(s * q.toReal)) * (μ (ball O Rj))⁻¹
      refine (setLIntegral_le_mul_const (c := ((cD : ℝ≥0∞) ^ (2 * k₀)) ^ (p / q.toReal) *
          ENNReal.ofReal ((1 - θ) ^ (-(s * p))) * ENNReal.ofReal Rj ^ (-(s * p)) *
          (μ (ball O (2 * r))) ^ (p / q.toReal) * (μ (ball O Rj)) ^ (-(p / q.toReal)))
          fun x hx ↦ ?_).trans ((mul_le_mul_right hμ_A _).trans_eq ?_)
      · obtain ⟨hx0, hdist⟩ := hgeom x hx
        have hx_ub : dist O x < 2 * Rj := by
          simpa [A, Rj, pow_succ', mul_assoc, mem_ball, dist_comm] using hx.1
        have hsub : ball O Rj ⊆ ball x (3 * Rj) := fun z hz ↦ by
          rw [mem_ball]; linarith [mem_ball.mp hz, dist_triangle z O x]
        have hker : ∀ y ∈ ball O (r + ε * r), fracKernel μ s q.toReal u x y ≤ M := fun y hyB ↦ by
          have hd_lb := hdist y hyB; have hd_pos : 0 < dist x y := lt_trans (by positivity) hd_lb
          have hinv := ENNReal.inv_le_inv.mpr ((measure_mono (hsub.trans (ball_subset_ball
            (by rw [div_mul_eq_mul_div, le_div_iff₀ h1θ_pos]; linarith)))).trans (hk₀ x hd_pos))
          rw [ENNReal.mul_inv (Or.inl hcD2k) (Or.inl (ENNReal.pow_ne_top ENNReal.coe_ne_top))]
            at hinv
          have hμ_inv : (μ (ball x (dist x y)))⁻¹ ≤ (cD : ℝ≥0∞) ^ (2 * k₀) * (μ (ball O Rj))⁻¹ :=
            (mul_le_mul_right hinv _).trans_eq' (by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hcD2k
                (ENNReal.pow_ne_top ENNReal.coe_ne_top), one_mul])
          rw [fracKernel_of_dist_pos hqr hd_pos, div_eq_mul_inv, ENNReal.mul_inv (Or.inl
            (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hd_pos _)).ne')
            (Or.inl ENNReal.ofReal_ne_top)]
          refine (mul_le_mul (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
            (Real.rpow_le_one (x := |u x - u y|) (abs_nonneg _) (by
              rw [hx0, zero_sub, abs_neg, abs_of_nonneg (hadm.nonneg y)]
              exact hadm.le_one y) hqr.le))
            (mul_le_mul ((ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
              (by positivity) hd_lb.le (mul_pos hs0 hqr).le))).trans_eq (by
              rw [ofReal_mul_rpow_inv h1θ_pos hRj, ← ENNReal.ofReal_rpow_of_pos hRj,
                ← ENNReal.rpow_neg])) hμ_inv zero_le zero_le) zero_le zero_le).trans_eq
            (by dsimp [M]; ring)
        have hint : ∫⁻ y, fracKernel μ s q.toReal u x y ∂μ ≤ M * μ (ball O (2 * r)) := by
          rw [show (fun y ↦ fracKernel μ s q.toReal u x y) =
              (ball O (r + ε * r)).indicator (fracKernel μ s q.toReal u x) by
            ext y; by_cases hy : y ∈ ball O (r + ε * r); · simp [hy]
            simp [u, hy, fracKernel_def, hx0, hadm.zero_compl hy],
            lintegral_indicator measurableSet_ball]
          exact (setLIntegral_le_mul_const hker).trans
            (mul_le_mul_right (measure_mono (ball_subset_ball (by nlinarith))) _)
        have hpq0 : 0 ≤ p / q.toReal := (div_pos hp0 hqr).le
        rw [fracInner_of_ne_top _ _ htop, ← ENNReal.rpow_mul, one_div_mul_eq_div]
        refine (ENNReal.rpow_le_rpow hint hpq0).trans_eq ?_; dsimp [M]
        simp only [ENNReal.mul_rpow_of_nonneg _ _ hpq0]
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h1θ_pos _),
          ← Real.rpow_mul h1θ_pos.le, ← ENNReal.rpow_mul, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
          show -(s * q.toReal) * (p / q.toReal) = -(s * p) by field_simp [hqr.ne']]; ring
      · have hcomb : (μ (ball O Rj)) ^ (-(p / q.toReal)) * μ (ball O Rj) =
            (μ (ball O Rj)) ^ (oneSubDivQ p q) := by
          nth_rw 2 [← ENNReal.rpow_one (μ (ball O Rj))]
          rw [← ENNReal.rpow_add (-(p / q.toReal)) 1 (measure_ball_pos_of_openPos μ O hRj).ne'
            measure_ball_ne_top_of_bounded, oneSubDivQ_of_ne_top htop]; ring_nf
        have hK₀_eq : ((cD : ℝ≥0∞) ^ (2 * k₀)) ^ (p / q.toReal) *
            ENNReal.ofReal ((1 - θ) ^ (-(s * p))) * (cD : ℝ≥0∞) ^ 2 = ENNReal.ofReal K₀ := by
          dsimp [K₀]; rw [divQ_of_ne_top htop, coe_pow_eq_ofReal_thin cD (2 * k₀),
            ENNReal.ofReal_rpow_of_pos (pow_pos hcD_pos _), coe_pow_eq_ofReal_thin cD 2,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        rw [← hK₀_eq, ← hcomb, divQ_of_ne_top htop]; dsimp only [Rj]; ring
  have hμ_comb : (μ (ball O (2 * r))) ^ (divQ p q) *
      (μ (ball O ((2 : ℝ) ^ j₀ * r))) ^ (oneSubDivQ p q) ≤
      (cD : ℝ≥0∞) ^ (2 * j₀) * μ (ball O r) := by
    have hμ_le : μ (ball O (2 * r)) ≤ μ (ball O ((2 : ℝ) ^ j₀ * r)) := measure_mono
      (ball_subset_ball (by simpa [pow_one] using
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj₀) hr.le))
    refine le_trans ?_ (measure_ball_two_pow_mul_le hD j₀ O hr)
    by_cases htop : q = ⊤; · subst htop; simp [divQ_top, oneSubDivQ_top]
    have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop; rw [divQ_of_ne_top htop]
    refine (mul_le_mul_left (ENNReal.rpow_le_rpow hμ_le (div_pos hp0 hqr).le) _).trans_eq ?_
    rw [← ENNReal.rpow_add (p / q.toReal) (oneSubDivQ p q)
      (measure_ball_pos_of_openPos μ O (by positivity)).ne' measure_ball_ne_top_of_bounded,
      oneSubDivQ_of_ne_top htop, add_sub_cancel, ENNReal.rpow_one]
  have hsum : ∫⁻ x in (ball O ((2 : ℝ) ^ j₀ * r))ᶜ, (fracInner μ s q u x) ^ p ∂μ ≤
      (ENNReal.ofReal K₀ * (μ (ball O (2 * r))) ^ (divQ p q)) * ∑' j : S,
        ENNReal.ofReal ((2 : ℝ) ^ j.1 * r) ^ (-(s * p)) *
          (μ (ball O ((2 : ℝ) ^ j.1 * r))) ^ (oneSubDivQ p q) := by
    rw [← ENNReal.tsum_mul_left]
    exact (lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans (tsum_le_tsum hshell))
  refine hsum.trans ((mul_le_mul_right ((hasDyadicTail_iff.mp hDT).2 hr hdiam_j₀) _).trans
    ((le_of_eq (by ring)).trans ((mul_le_mul_right hμ_comb
      (ENNReal.ofReal K₀ * ENNReal.ofReal C_DT *
        ENNReal.ofReal ((2 : ℝ) ^ j₀ * r) ^ (-(s * p)))).trans_eq ?_)))
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (by positivity) hr.le,
    two_pow_rpow_comm, ← Real.rpow_natCast ((2 : ℝ) ^ (-(s * p))) j₀,
    ← Real.rpow_mul zero_le_two, neg_mul, mul_comm (s * p),
    ENNReal.ofReal_mul (p := (2 : ℝ) ^ (-((j₀ : ℝ) * (s * p)))) (by positivity),
    ← ofReal_rpow_inv hr, coe_pow_eq_ofReal_thin cD, div_eq_mul_inv (μ (ball O r)),
    show ENNReal.ofReal C_tail = ENNReal.ofReal K₀ * ENNReal.ofReal C_DT *
      ENNReal.ofReal ((2 : ℝ) ^ (-((j₀ : ℝ) * (s * p)))) * ENNReal.ofReal ((cD : ℝ) ^ (2 * j₀))
      by dsimp [C_tail]; repeat rw [← ENNReal.ofReal_mul (by positivity)]]
  ring

private lemma lintegral_dyadic_decay_sum {μ : Measure X} {O : X} {s p η r A₀ B₀ : ℝ}
    (_hr : 0 < r) (hη : s * p < η) (_hsp : 0 < s * p) (hA₀ : 0 < A₀) (hB₀ : 0 < B₀)
    {U : Set X} {S : ℕ → Set X} {g : X → ℝ≥0∞} (hcov : U ⊆ ⋃ j : ℕ, S j)
    (hμ_S : ∀ j : ℕ, μ (S j) ≤ ENNReal.ofReal (A₀ * ((2 : ℝ) ^ (-η)) ^ (j + 1)) * μ (ball O r))
    (hpt : ∀ j : ℕ, ∀ x ∈ S j, g x ≤
      ENNReal.ofReal (B₀ * ((2 : ℝ) ^ (s * p)) ^ (j + 1)) * (ENNReal.ofReal (r ^ (s * p)))⁻¹) :
    ∫⁻ x in U, g x ∂μ ≤ ENNReal.ofReal
      (B₀ * A₀ * (2 : ℝ) ^ (s * p - η) * (1 - (2 : ℝ) ^ (s * p - η))⁻¹) *
        (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
  have h2_lt : (2 : ℝ) ^ (s * p - η) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hη)
  have h1_pos : 0 < 1 - (2 : ℝ) ^ (s * p - η) := sub_pos.mpr h2_lt
  have hsumb := hasSum_geometric_of_lt_one (by positivity) h2_lt
  have htsum_eq : ∑' j : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (s * p - η)) ^ j) =
      ENNReal.ofReal (1 - (2 : ℝ) ^ (s * p - η))⁻¹ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (by positivity) k) hsumb.summable,
      hsumb.tsum_eq]
  have hterm : ∀ j : ℕ, ∫⁻ x in S j, g x ∂μ ≤
      (ENNReal.ofReal (B₀ * A₀ * (2 : ℝ) ^ (s * p - η)) *
        (μ (ball O r) / ENNReal.ofReal (r ^ (s * p)))) *
        ENNReal.ofReal (((2 : ℝ) ^ (s * p - η)) ^ j) := fun j ↦ by
    have hcomb : B₀ * ((2 : ℝ) ^ (s * p)) ^ (j + 1) * (A₀ * ((2 : ℝ) ^ (-η)) ^ (j + 1)) =
        B₀ * A₀ * (2 : ℝ) ^ (s * p - η) * ((2 : ℝ) ^ (s * p - η)) ^ j := by
      rw [pow_succ', pow_succ', show B₀ * ((2 : ℝ) ^ (s * p) * ((2 : ℝ) ^ (s * p)) ^ j) *
          (A₀ * ((2 : ℝ) ^ (-η) * ((2 : ℝ) ^ (-η)) ^ j)) = B₀ * A₀ * ((2 : ℝ) ^ (s * p) *
          (2 : ℝ) ^ (-η)) * (((2 : ℝ) ^ (s * p) * (2 : ℝ) ^ (-η)) ^ j) by ring,
        ← Real.rpow_add zero_lt_two, sub_eq_add_neg]
    refine ((setLIntegral_le_mul_const (hpt j)).trans (mul_le_mul_right (hμ_S j) _)).trans_eq ?_
    rw [div_eq_mul_inv (μ (ball O r)), show ENNReal.ofReal (B₀ * ((2 : ℝ) ^ (s * p)) ^ (j + 1)) *
        (ENNReal.ofReal (r ^ (s * p)))⁻¹ * (ENNReal.ofReal (A₀ * ((2 : ℝ) ^ (-η)) ^ (j + 1)) *
        μ (ball O r)) = (ENNReal.ofReal (B₀ * ((2 : ℝ) ^ (s * p)) ^ (j + 1)) *
        ENNReal.ofReal (A₀ * ((2 : ℝ) ^ (-η)) ^ (j + 1))) *
        (μ (ball O r) * (ENNReal.ofReal (r ^ (s * p)))⁻¹) by ring,
      ← ENNReal.ofReal_mul (by positivity), hcomb, ENNReal.ofReal_mul (by positivity)]; ring
  refine ((lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans
    (tsum_le_tsum hterm))).trans_eq ?_
  rw [ENNReal.tsum_mul_left, htsum_eq, mul_comm _ (ENNReal.ofReal _⁻¹), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr h1_pos.le)]; congr 2; ring

private lemma half_pow_sub_eq_rpow_neg (η : ℝ) (j : ℕ) :
    ((1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ (j + 1)) ^ η = ((2 : ℝ) ^ (-η)) ^ (j + 1) := by
  rw [show (1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ (j + 1) = ((2 : ℝ) ^ (j + 1))⁻¹ by
    simp only [one_div, inv_pow]; rw [pow_succ']; ring,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), two_pow_rpow_comm]

private lemma fracInner_rpow_half_pow_le {μ : Measure X} {s p : ℝ} {q : ℝ≥0∞} {C_d r d : ℝ}
    (hC_d : 0 < C_d) (hr : 0 < r) (hsp : 0 ≤ s * p) {u : X → ℝ} (A : Set X) {x : X} {j : ℕ}
    (hdist_bd : ∀ {u : X → ℝ} {A : Set X} {x : X} {d : ℝ}, 0 < d →
      (∀ y ∉ A, u y = u x) → (∀ y, |u x - u y| ≤ 1) → (∀ y ∈ A, d ≤ dist x y) →
      (fracInner μ s q u x) ^ p ≤ ENNReal.ofReal (C_d * d ^ (-(s * p))))
    (hdx : (1 / 2 : ℝ) ^ (j + 1) * r ≤ d) (hu_eq : ∀ y ∉ A, u y = u x)
    (hu_bd : ∀ y, |u x - u y| ≤ 1) (hd_ge : ∀ y ∈ A, d ≤ dist x y) :
    (fracInner μ s q u x) ^ p ≤ ENNReal.ofReal
      (C_d * ((2 : ℝ) ^ (s * p)) ^ (j + 1)) * (ENNReal.ofReal (r ^ (s * p)))⁻¹ := by
  refine (hdist_bd (lt_of_lt_of_le (by positivity) hdx) hu_eq hu_bd hd_ge).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr _), ← ENNReal.ofReal_mul (by positivity)]
  have hpow_le : d ^ (-(s * p)) ≤ ((2 : ℝ) ^ (s * p)) ^ (j + 1) * (r ^ (s * p))⁻¹ := by
    rw [Real.rpow_neg (lt_of_lt_of_le (by positivity) hdx).le, ← one_div]
    refine (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (Real.rpow_le_rpow (by positivity) hdx hsp)).trans_eq ?_
    rw [one_div, Real.mul_rpow (by positivity) hr.le, mul_inv,
      show (1 / 2 : ℝ) ^ (j + 1) = ((2 : ℝ) ^ (j + 1))⁻¹ by simp only [one_div, inv_pow],
      Real.inv_rpow (by positivity), inv_inv, two_pow_rpow_comm, mul_comm]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hpow_le hC_d.le).trans_eq (by ring))

/-- `Lemma 4.3` (`thin annuli_ub`, `main.tex:1723-1805`): upper bound on
`relCap μ s p q (ball O r) (ball O (r + ε * r))` under `HasUpperAnnularDecay`, covering both
`0 < q ≤ p < ∞` and `0 < p < q ≤ ∞` with `HasDyadicTail`, and both `η ≤ s * p` and `s * p < η`.
-/
theorem relCap_thin_annulus_le [OpensMeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X} {η c_A : ℝ}
    (hA : HasUpperAnnularDecay μ O η c_A) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) {C_DT : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r ε : ℝ}, 0 < r → 0 < ε → ε < 1 →
      (η ≤ s * p → relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤
          ENNReal.ofReal (C * (1 + ε ^ (η - s * p) + ε ^ (-(s * p)))) *
            (μ (ball O r) / ENNReal.ofReal (r ^ (s * p)))) ∧
      (s * p < η → relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤
          ENNReal.ofReal (C * (1 + ε ^ (η - s * p))) *
            (μ (ball O r) / ENNReal.ofReal (r ^ (s * p)))) := by
  rcases hTail.elim (fun hqp ↦ hasDyadicTail_of_ge μ O hs0 hq hqp) (fun h ↦ ⟨C_DT, h⟩) with
    ⟨C_DT', hDT⟩
  obtain ⟨_, hc_A1, hA_dec⟩ := hasUpperAnnularDecay_iff.mp hA
  have hc_A_pos : 0 < c_A := zero_lt_one.trans_le hc_A1
  have hcD_pos : (0 : ℝ) < cD := by exact_mod_cast zero_lt_one.trans_le (one_le_cD_thin hD O)
  obtain ⟨C_Lip, hC_Lip, hLip⟩ := exists_fracInner_le_of_lipschitz hD hs0 hs1 hq
  obtain ⟨C_t2, hC_t2, ht2⟩ := thinAnnulusCutoff_outer_tail_le hD hs0 hp0 hq hDT 2 (by omega)
    (θ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C_t1, hC_t1, ht1⟩ := thinAnnulusCutoff_outer_tail_le hD hs0 hp0 hq hDT 1 le_rfl
    (θ := 3 / 4) (by norm_num) (by norm_num)
  have hlip_mul : ∀ {r ε A : ℝ} {S : Set X}, 0 < r → 0 < ε → 0 ≤ A →
      μ S ≤ ENNReal.ofReal A * μ (ball O r) →
      ∫⁻ x in S, (fracInner μ s q (thinAnnulusCutoff O r ε) x) ^ p ∂μ ≤
        ENNReal.ofReal (A * C_Lip ^ p * ε ^ (-(s * p))) *
          (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := fun {r ε A S} hr hε0 hA0 hμS ↦ by
    have hadm := thinAnnulusCutoff_isCapAdmissible (O := O) hr hε0
    refine ((setLIntegral_le_mul_const
      (c := ENNReal.ofReal (C_Lip ^ p * ε ^ (-(s * p))) * (ENNReal.ofReal (r ^ (s * p)))⁻¹)
      fun x _ ↦ ?_).trans (mul_le_mul_right hμS _)).trans_eq ?_
    · refine (ENNReal.rpow_le_rpow (hLip (inv_pos.mpr (mul_pos hε0 hr)).le
        (thinAnnulusCutoff_lipschitz hr hε0) (fun y ↦ ⟨hadm.nonneg y, hadm.le_one y⟩) x)
        hp0.le).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow hC_Lip.le (by positivity),
        ← Real.rpow_mul (by positivity), Real.inv_rpow (mul_pos hε0 hr).le,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
        ofReal_mul_rpow_inv hε0 hr, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    · rw [div_eq_mul_inv (μ (ball O r)), show A * C_Lip ^ p * ε ^ (-(s * p)) =
          A * (C_Lip ^ p * ε ^ (-(s * p))) by ring, ENNReal.ofReal_mul hA0]; ring
  let C_ge : ℝ := max ((cD : ℝ) ^ 4 * C_Lip ^ p) C_t2
  have hC_ge : 0 < C_ge := lt_max_of_lt_right hC_t2
  have hge_bd : ∀ {r ε : ℝ}, 0 < r → 0 < ε → ε < 1 →
      relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤
        ENNReal.ofReal (C_ge * (1 + ε ^ (-(s * p)))) *
          (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := fun {r ε} hr hε0 hε1 ↦ by
    have hμ4 : μ (ball O (4 * r)) ≤ ENNReal.ofReal ((cD : ℝ) ^ 4) * μ (ball O r) := by
      simpa only [show (2 : ℝ) ^ 2 * r = 4 * r by norm_num, show 2 * 2 = 4 by norm_num,
        coe_pow_eq_ofReal_thin cD 4] using measure_ball_two_pow_mul_le hD 2 O hr
    have htail2 : ∫⁻ x in (ball O (4 * r))ᶜ,
        (fracInner μ s q (thinAnnulusCutoff O r ε) x) ^ p ∂μ ≤
        ENNReal.ofReal C_t2 * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
      simpa only [show (2 : ℝ) ^ 2 * r = 4 * r by norm_num] using
        ht2 hr hε0 hε1 (by nlinarith : r + ε * r ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ 2 * r))
    refine (relCap_le_of_isCapAdmissible (thinAnnulusCutoff_isCapAdmissible hr hε0)).trans ?_
    rw [fracEnergy_def, ← lintegral_add_compl (s := ball O (4 * r)) _ measurableSet_ball]
    refine (add_le_add (hlip_mul (S := ball O (4 * r)) hr hε0 (by positivity) hμ4) htail2).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hC_t2.le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
      linarith [mul_le_mul_of_nonneg_right (le_max_left ((cD : ℝ) ^ 4 * C_Lip ^ p) C_t2)
        (Real.rpow_nonneg hε0.le (-(s * p))),
        show C_t2 ≤ C_ge * 1 by rw [mul_one]; exact le_max_right _ _])) _
  by_cases hη : η ≤ s * p
  · refine ⟨C_ge, hC_ge, fun {r ε} hr hε0 hε1 ↦ ⟨fun _ ↦ ?_, fun hlt ↦ absurd hη hlt.not_ge⟩⟩
    refine (hge_bd hr hε0 hε1).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    linarith [mul_nonneg hC_ge.le (Real.rpow_nonneg hε0.le (η - s * p))]
  · have hη_lt : s * p < η := lt_of_not_ge hη
    obtain ⟨C_d, hC_d, hdist_bd⟩ := fracInner_rpow_le_of_dist_ge hD hs0 hs1 hp0 hq
    let K_geo : ℝ := (2 : ℝ) ^ (s * p - η) * (1 - (2 : ℝ) ^ (s * p - η))⁻¹
    let C_in : ℝ := C_d * c_A * K_geo; let C_mid : ℝ := C_d * (c_A * (cD : ℝ) ^ 4) * K_geo
    let C_sh : ℝ := C_Lip ^ p * c_A * (cD : ℝ) ^ 2
    let C_tot : ℝ := max (C_ge * (1 + (2 : ℝ) ^ (s * p))) (max (C_t1 + C_in + C_mid) C_sh)
    have hK_geo : 0 < K_geo := mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hη_lt))))
    have hC_in : 0 < C_in := by dsimp [C_in]; positivity
    have hC_mid : 0 < C_mid := by dsimp [C_mid]; positivity
    have hC_tot : 0 < C_tot := lt_max_of_lt_left (mul_pos hC_ge (by positivity))
    refine ⟨C_tot, hC_tot, fun {r ε} hr hε0 hε1 ↦ ⟨fun hle ↦ absurd hη_lt hle.not_gt, fun _ ↦ ?_⟩⟩
    by_cases hε_half : ε < 1 / 2
    · let u := thinAnnulusCutoff O r ε
      have hadm := thinAnnulusCutoff_isCapAdmissible (O := O) hr hε0
      have htail1 : ∫⁻ x in (ball O (2 * r))ᶜ, (fracInner μ s q u x) ^ p ∂μ ≤
          ENNReal.ofReal C_t1 * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
        simpa [pow_one] using ht1 hr hε0 hε1 (by nlinarith)
      have h_in : ∫⁻ x in ball O r, (fracInner μ s q u x) ^ p ∂μ ≤
          ENNReal.ofReal C_in * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
        let S : ℕ → Set X := fun j ↦
          ball O (r - (1 / 2 : ℝ) ^ (j + 1) * r) \ ball O (r - (1 / 2 : ℝ) ^ j * r)
        refine (lintegral_dyadic_decay_sum (S := S) hr hη_lt (mul_pos hs0 hp0) hc_A_pos hC_d
          (fun x hx ↦ by
            obtain ⟨j, _, _⟩ := exists_half_pow_lt_le
              (sub_pos.mpr (by simpa [mem_ball, dist_comm] using hx)) (sub_le_self r dist_nonneg)
            exact mem_iUnion.mpr ⟨j, by
              rw [Set.mem_sdiff, mem_ball, mem_ball, dist_comm]; exact ⟨by linarith, by linarith⟩⟩)
          (fun j ↦ (hA_dec hr (by positivity) (pow_le_pow_of_le_one (by positivity) (by norm_num)
            (Nat.le_succ j)) (pow_le_one₀ (by positivity) (by norm_num))).trans_eq
            (by rw [half_pow_sub_eq_rpow_neg])) (fun j x hx ↦ by
            have hx_lt : dist O x < r - (1 / 2 : ℝ) ^ (j + 1) * r := by
              simpa [S, mem_ball, dist_comm] using hx.1
            have hx_B : x ∈ ball O r := by
              rw [mem_ball, dist_comm]
              linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) * r by positivity]
            refine fracInner_rpow_half_pow_le hC_d hr (mul_pos hs0 hp0).le (ball O r)ᶜ hdist_bd
              (d := (1 / 2 : ℝ) ^ (j + 1) * r) le_rfl
              (fun y hy ↦ (hadm.eq_one_of_mem (not_not.mp hy)).trans (hadm.eq_one_of_mem hx_B).symm)
              (fun y ↦ by
                rw [show u x = 1 from hadm.eq_one_of_mem hx_B]
                exact abs_le.mpr
                  ⟨by linarith [hadm.le_one y], by linarith [hadm.nonneg y]⟩)
              (fun y hy ↦ by
                have hy_ge : r ≤ dist O y := by simpa [mem_ball, dist_comm] using hy
                linarith [dist_triangle O x y]))).trans_eq (by dsimp [C_in, K_geo]; ring_nf)
      have h_mid : ∫⁻ x in ball O (2 * r) \ closedBall O (r + ε * r),
          (fracInner μ s q u x) ^ p ∂μ ≤
          ENNReal.ofReal C_mid * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
        let R₁ : ℝ := r + ε * r; have hR₁_pos : 0 < R₁ := by positivity
        let T : ℕ → Set X := fun j ↦
          ball O (R₁ + (1 / 2 : ℝ) ^ j * R₁) \ ball O (R₁ + (1 / 2 : ℝ) ^ (j + 1) * R₁)
        refine (lintegral_dyadic_decay_sum (S := T) hr hη_lt (mul_pos hs0 hp0)
          (mul_pos hc_A_pos (pow_pos hcD_pos 4)) hC_d (fun x hx ↦ by
            have hx_ub : dist O x < 2 * r := by simpa [mem_ball, dist_comm] using hx.1
            have hx_lb : R₁ < dist O x := by simpa [mem_closedBall, dist_comm] using hx.2
            obtain ⟨j, _, _⟩ := exists_half_pow_le_lt (R := R₁) (sub_pos.mpr hx_lb)
              (by dsimp only [R₁]; linarith [mul_pos hε0 hr])
            exact mem_iUnion.mpr ⟨j, by
              rw [Set.mem_sdiff, mem_ball, mem_ball, dist_comm]; exact ⟨by linarith, by linarith⟩⟩)
          (fun j ↦ by
            have hdec := hA.measure_ball_add_diff_le hD hR₁_pos
              (δ₁ := (1 / 2 : ℝ) ^ (j + 1)) (δ₂ := (1 / 2 : ℝ) ^ j) (by positivity)
              (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ j))
              (pow_le_one₀ (by positivity) (by norm_num))
            rw [half_pow_sub_eq_rpow_neg] at hdec
            refine (hdec.trans (mul_le_mul_right ((measure_mono (ball_subset_ball (by
              dsimp [R₁]; nlinarith))).trans (hD.measure_ball_two_mul_le O hr)) _)).trans_eq ?_
            rw [coe_pow_eq_ofReal_thin cD 2, mul_assoc (ENNReal.ofReal _),
              ← mul_assoc (ENNReal.ofReal ((cD : ℝ) ^ 2)), ← ENNReal.ofReal_mul (by positivity),
              ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring)
          (fun j x hx ↦ by
            have hx_lb : R₁ + (1 / 2 : ℝ) ^ (j + 1) * R₁ ≤ dist O x := by
              simpa [T, mem_ball, dist_comm] using hx.2
            have hx0 : u x = 0 := hadm.zero_compl fun hxB ↦ by
              have : dist O x < R₁ := by simpa [mem_ball, dist_comm] using hxB
              linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) * R₁ by positivity]
            have hdx_lb : (1 / 2 : ℝ) ^ (j + 1) * r ≤ dist O x - R₁ := by
              have : (1 / 2 : ℝ) ^ (j + 1) * r ≤ (1 / 2 : ℝ) ^ (j + 1) * R₁ :=
                mul_le_mul_of_nonneg_left (by dsimp [R₁]; linarith [mul_pos hε0 hr]) (by positivity)
              linarith
            refine fracInner_rpow_half_pow_le hC_d hr (mul_pos hs0 hp0).le (ball O R₁) hdist_bd
              hdx_lb (fun y hy ↦ (hadm.zero_compl hy).trans hx0.symm)
              (fun y ↦ by rw [hx0, zero_sub, abs_neg, abs_of_nonneg (hadm.nonneg y)]
                          exact hadm.le_one y)
              (fun y hy ↦ by
                have hyO : dist O y < R₁ := by simpa [mem_ball, dist_comm] using hy
                linarith [dist_triangle O y x, dist_comm x y]))).trans_eq
          (by dsimp [C_mid, K_geo]; ring_nf)
      have hlip_ann : ∫⁻ x in ball O (r + ε * r) \ ball O r, (fracInner μ s q u x) ^ p ∂μ ≤
          ENNReal.ofReal (C_sh * ε ^ (η - s * p)) *
            (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
        have hμ_ann := hA.measure_ball_add_diff_le hD hr le_rfl hε0.le hε1.le
        rw [zero_mul, add_zero, sub_zero, coe_pow_eq_ofReal_thin cD 2,
          ← ENNReal.ofReal_mul (by positivity)] at hμ_ann
        refine (hlip_mul hr hε0 (by positivity) hμ_ann).trans_eq ?_; congr 2; dsimp [C_sh]
        rw [show (c_A * ε ^ η * (cD : ℝ) ^ 2) * C_Lip ^ p * ε ^ (-(s * p)) =
            C_Lip ^ p * c_A * (cD : ℝ) ^ 2 * (ε ^ η * ε ^ (-(s * p))) by ring,
          ← Real.rpow_add hε0, sub_eq_add_neg]
      have hball_2r : ∫⁻ x in ball O (2 * r), (fracInner μ s q u x) ^ p ∂μ ≤
          ENNReal.ofReal (C_in + C_sh * ε ^ (η - s * p) + C_mid) *
            (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
        refine (lintegral_mono_set (fun x hx ↦ by
          rcases lt_or_ge (dist x O) r with hx1 | hx1; · exact Or.inl (Or.inl (Or.inl hx1))
          rcases lt_trichotomy (dist x O) (r + ε * r) with hx2 | hx2 | hx2
          · exact Or.inl (Or.inl (Or.inr ⟨hx2, fun hxB ↦
              not_le_of_gt (by simpa [mem_ball] using hxB) hx1⟩))
          · exact Or.inl (Or.inr hx2)
          · exact Or.inr ⟨hx, by simpa [mem_closedBall] using hx2⟩ :
          ball O (2 * r) ⊆ ((ball O r ∪ (ball O (r + ε * r) \ ball O r)) ∪
            sphere O (r + ε * r)) ∪ (ball O (2 * r) \ closedBall O (r + ε * r)))).trans
          ((lintegral_union_le _ _ _).trans ((add_le_add ((lintegral_union_le _ _ _).trans
            (add_le_add (lintegral_union_le _ _ _) le_rfl)) le_rfl).trans ?_))
        rw [setLIntegral_measure_zero _ _
          (measure_sphere_eq_zero_of_upperAnnularDecay hA hD (by positivity)), add_zero]
        refine (add_le_add (add_le_add h_in hlip_ann) h_mid).trans_eq ?_
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add hC_in.le (by positivity),
          ← ENNReal.ofReal_add (by positivity) hC_mid.le]
      refine (relCap_le_of_isCapAdmissible hadm).trans ?_
      rw [fracEnergy_def, ← lintegral_add_compl (s := ball O (2 * r)) _ measurableSet_ball]
      refine (add_le_add hball_2r htail1).trans ?_
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hC_t1.le]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [show C_in + C_sh * ε ^ (η - s * p) + C_mid + C_t1 =
          (C_t1 + C_in + C_mid) + C_sh * ε ^ (η - s * p) by ring, mul_add, mul_one]
      exact add_le_add ((le_max_left _ _).trans (le_max_right _ _))
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
    · have hε_ge : 1 / 2 ≤ ε := le_of_not_gt hε_half
      have hpow_le : ε ^ (-(s * p)) ≤ (2 : ℝ) ^ (s * p) :=
        (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hε_ge
          (neg_nonpos.mpr (mul_pos hs0 hp0).le)).trans_eq (by
            rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
              Real.rpow_neg zero_le_two, inv_inv])
      refine (hge_bd hr hε0 hε1).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (((mul_le_mul_of_nonneg_left (by linarith) hC_ge.le).trans (le_max_left _ _)).trans
          (le_mul_of_one_le_right hC_tot.le
            (by linarith [Real.rpow_nonneg hε0.le (η - s * p)])))) _)

end ThinAnnuliUpper

/-! ### 4. Two-Sided Estimates (`Theorem 4.4`), Remark, and Repaired Corollary -/

section ThinAnnuliMain

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma reverseAnnular_shell_div_ge {μ : Measure X} {O : X} {η c_A_rev s p r ε lam : ℝ}
    (hA_rev : HasReverseAnnularDecay μ O η c_A_rev) (hr : 0 < r) (hε0 : 0 < ε) (hlam : 1 < lam)
    (hlam_eps : lam * ε < 1) :
    ENNReal.ofReal (c_A_rev⁻¹ * (2 : ℝ) ^ (-η) * (lam - 1) ^ η * ε ^ (η - s * p)) *
        (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) ≤
      μ (ball O (r + lam * ε * r) \ ball O (r + ε * r)) / ENNReal.ofReal ((ε * r) ^ (s * p)) := by
  have hcA0 : 0 < c_A_rev := zero_lt_one.trans_le (hasReverseAnnularDecay_iff.mp hA_rev).2.1
  have hlam1 : 0 < lam - 1 := sub_pos.mpr hlam
  have hrev := hA_rev.measure_ball_add_diff_ge hr hε0.le (le_mul_of_one_le_left hε0.le hlam.le)
    hlam_eps.le
  rw [show lam * ε - ε = (lam - 1) * ε by ring, Real.mul_rpow hlam1.le hε0.le] at hrev
  have hmul : c_A_rev⁻¹ * (2 : ℝ) ^ (-η) * (lam - 1) ^ η * ε ^ (η - s * p) =
      (c_A_rev⁻¹ * (2 : ℝ) ^ (-η) * ((lam - 1) ^ η * ε ^ η)) * ε ^ (-(s * p)) := by
    rw [show ε ^ (η - s * p) = ε ^ η * ε ^ (-(s * p)) by rw [← Real.rpow_add hε0, sub_eq_add_neg]]
    ring
  rw [div_eq_mul_inv (μ (ball O r)), div_eq_mul_inv (μ _), ofReal_mul_rpow_inv hε0 hr, hmul,
    ENNReal.ofReal_mul (by positivity)]
  calc (ENNReal.ofReal (c_A_rev⁻¹ * (2 : ℝ) ^ (-η) * ((lam - 1) ^ η * ε ^ η)) *
          ENNReal.ofReal (ε ^ (-(s * p)))) * (μ (ball O r) * (ENNReal.ofReal (r ^ (s * p)))⁻¹)
      = (ENNReal.ofReal (c_A_rev⁻¹ * (2 : ℝ) ^ (-η) * ((lam - 1) ^ η * ε ^ η)) * μ (ball O r)) *
          (ENNReal.ofReal (ε ^ (-(s * p))) * (ENNReal.ofReal (r ^ (s * p)))⁻¹) := by ring
    _ ≤ _ := mul_le_mul_left hrev _

variable [OpensMeasurableSpace X]

/-- `Theorem 4.4` (`thin annuli_main`, `main.tex:1811-1828`): sharp two-sided bounds for the
capacity of thin annuli under the upper and reverse `η`-annular decay properties and the
ball-in-intersection condition. -/
theorem relCap_thin_annulus_two_sided {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X} {η c_A_up c_A_rev : ℝ}
    (hA_up : HasUpperAnnularDecay μ O η c_A_up) (hA_rev : HasReverseAnnularDecay μ O η c_A_rev)
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    {C_DT : ℝ} (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT)
    {lam lam' c : ℝ} (hlam : 1 < lam) (hlam' : 1 < lam') (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ c_lo C_hi : ℝ, 0 < c_lo ∧ 0 < C_hi ∧ ∀ {r ε : ℝ} {E : Set X},
      0 < r → ENNReal.ofReal (4 * r) < ediam (univ : Set X) → 0 < ε → ε < 1 → lam * ε < 1 →
      MeasurableSet E → E ⊆ ball O (r + lam * ε * r) \ ball O (r + ε * r) →
      ENNReal.ofReal c * μ (ball O (r + lam * ε * r) \ ball O (r + ε * r)) ≤ μ E →
      (∀ x ∈ E, ∃ x' : X, ball x' (ε * r / 2) ⊆ ball x (lam' * ε * r) ∩ ball O r) →
      (η ≤ s * p → ENNReal.ofReal (c_lo * (ε ^ (η - s * p) + 1)) *
          (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) ≤
          relCap μ s p q (ball O r) (ball O (r + ε * r)) ∧
        relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤
          ENNReal.ofReal (C_hi * (1 + ε ^ (η - s * p) + ε ^ (-(s * p)))) *
            (μ (ball O r) / ENNReal.ofReal (r ^ (s * p)))) ∧
      (s * p < η → ENNReal.ofReal c_lo * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) ≤
          relCap μ s p q (ball O r) (ball O (r + ε * r)) ∧
        relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤
          ENNReal.ofReal C_hi * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p)))) := by
  obtain ⟨_, hcA1, _⟩ := hasReverseAnnularDecay_iff.mp hA_rev
  obtain ⟨C_lb, hC_lb, hlb⟩ := relCap_thin_annulus_ge hD hRD hs0 hs1 hp0 hq hlam' hc0 hc1
  obtain ⟨C_ub, hC_ub, hub⟩ := relCap_thin_annulus_le hD hA_up hs0 hs1 hp0 hq hTail
  let k_rev : ℝ := c_A_rev⁻¹ * (2 : ℝ) ^ (-η) * (lam - 1) ^ η
  have hk_rev : 0 < k_rev := mul_pos (mul_pos (inv_pos.mpr (zero_lt_one.trans_le hcA1))
    (by positivity)) (Real.rpow_pos_of_pos (sub_pos.mpr hlam) _)
  let c_lo : ℝ := min (C_lb * k_rev) C_lb
  have hc_lo : 0 < c_lo := lt_min (mul_pos hC_lb hk_rev) hC_lb
  refine ⟨c_lo, 2 * C_ub, hc_lo, by positivity,
    fun {r ε} {E} hr hdiam hε0 hε1 hlam_eps hE_meas hE_sub hE_ge hE_ball ↦ ?_⟩
  have hcap_ge := hlb O hr hdiam hε0 hε1 hlam hlam_eps hE_meas hE_sub hE_ge hE_ball
  have hdiv := reverseAnnular_shell_div_ge (s := s) (p := p) hA_rev hr hε0 hlam hlam_eps
  have hlowB : ENNReal.ofReal c_lo * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) ≤
      ENNReal.ofReal C_lb * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) :=
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _
  refine ⟨fun hη ↦ ⟨?_, ((hub hr hε0 hε1).1 hη).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) _)⟩,
    fun hη ↦ ⟨(hlowB.trans (mul_le_mul_right le_add_self _)).trans hcap_ge, ?_⟩⟩
  · have hmulA : ENNReal.ofReal (c_lo * ε ^ (η - s * p)) *
        (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) ≤
        ENNReal.ofReal C_lb * (μ (ball O (r + lam * ε * r) \ ball O (r + ε * r)) /
          ENNReal.ofReal ((ε * r) ^ (s * p))) := by
      calc ENNReal.ofReal (c_lo * ε ^ (η - s * p)) *
            (μ (ball O r) / ENNReal.ofReal (r ^ (s * p)))
          ≤ ENNReal.ofReal (C_lb * k_rev * ε ^ (η - s * p)) *
              (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
              (min_le_left _ _) (by positivity))) _
        _ = ENNReal.ofReal C_lb * (ENNReal.ofReal (k_rev * ε ^ (η - s * p)) *
              (μ (ball O r) / ENNReal.ofReal (r ^ (s * p)))) := by
            rw [mul_assoc C_lb, ENNReal.ofReal_mul hC_lb.le, mul_assoc]
        _ ≤ _ := mul_le_mul_right hdiv _
    refine (le_of_eq ?_).trans ((add_le_add hmulA hlowB).trans
      ((le_of_eq (mul_add _ _ _).symm).trans hcap_ge))
    rw [mul_add, mul_one, ENNReal.ofReal_add (by positivity) hc_lo.le, add_mul]
  · have hpow := Real.rpow_le_one hε0.le hε1.le (sub_pos.mpr hη).le
    refine ((hub hr hε0 hε1).2 hη).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    linarith [mul_nonneg hC_ub.le (show 0 ≤ 2 - (1 + ε ^ (η - s * p)) by linarith)]

/-- Length-space specialization of `Theorem 4.4` (`thin annuli_main` + `Remark 4.2`,
`main.tex:1674-1678, 1811-1828`), removing the `E`, `lam`, `lam'`, `c` hypotheses and holding
uniformly across all `0 < ε < 1`. -/
theorem relCap_thin_annulus_two_sided_of_isLengthSpace [TauCeti.IsLengthSpace X]
    {cD cRD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    (hRD : IsReverseDoublingMeasureWith cRD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {O : X} {η c_A_up c_A_rev : ℝ} (hA_up : HasUpperAnnularDecay μ O η c_A_up)
    (hA_rev : HasReverseAnnularDecay μ O η c_A_rev) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) {C_DT : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) :
    ∃ c_lo C_hi : ℝ, 0 < c_lo ∧ 0 < C_hi ∧ ∀ {r ε : ℝ},
      0 < r → ENNReal.ofReal (4 * r) < ediam (univ : Set X) → 0 < ε → ε < 1 →
      (η ≤ s * p → ENNReal.ofReal (c_lo * (ε ^ (η - s * p) + 1)) *
          (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) ≤
          relCap μ s p q (ball O r) (ball O (r + ε * r)) ∧
        relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤
          ENNReal.ofReal (C_hi * (1 + ε ^ (η - s * p) + ε ^ (-(s * p)))) *
            (μ (ball O r) / ENNReal.ofReal (r ^ (s * p)))) ∧
      (s * p < η → ENNReal.ofReal c_lo * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) ≤
          relCap μ s p q (ball O r) (ball O (r + ε * r)) ∧
        relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤
          ENNReal.ofReal C_hi * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p)))) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, htwo⟩ := relCap_thin_annulus_two_sided hD hRD hA_up hA_rev
    hs0 hs1 hp0 hq hTail (lam := 2) (lam' := 2 + 3 / 2) (c := 1) one_lt_two
    (by norm_num) one_pos le_rfl
  obtain ⟨C_base, hC_base, hbase⟩ := relCap_thin_annulus_base_ge hD hRD hs0 hp0 hq
  obtain ⟨C_ub, hC_ub, hub⟩ := relCap_thin_annulus_le hD hA_up hs0 hs1 hp0 hq hTail
  let c_lo : ℝ := min c₁ (C_base / ((2 : ℝ) ^ (s * p - η) + 1))
  let C_hi : ℝ := max C₁ (2 * C_ub)
  refine ⟨c_lo, C_hi, lt_min hc₁ (div_pos hC_base (by positivity)), lt_max_of_lt_left hC₁,
    fun {r ε} hr hdiam hε0 hε1 ↦ ?_⟩
  by_cases hε_half : ε < 1 / 2
  · have hm := htwo (E := ball O (r + 2 * ε * r) \ ball O (r + ε * r)) hr hdiam hε0 hε1
      (by linarith) (measurableSet_ball.diff measurableSet_ball) Subset.rfl (by simp)
      fun x hx ↦ exists_ball_subset_inter_of_isLengthSpace hr hε0 hε1 one_lt_two (by linarith) hx
    refine ⟨fun hη ↦ ⟨(mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_left _ _) (by positivity))) _).trans (hm.1 hη).1, (hm.1 hη).2.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity))) _)⟩, fun hη ↦ ⟨(mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (min_le_left _ _)) _).trans (hm.2 hη).1, (hm.2 hη).2.trans (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)⟩⟩
  · have hε_ge : 1 / 2 ≤ ε := le_of_not_gt hε_half
    have hlow := hbase O hr hdiam hε0 hε1
    have hden_ge : 1 ≤ (2 : ℝ) ^ (s * p - η) + 1 := by
      linarith [Real.rpow_pos_of_pos zero_lt_two (s * p - η)]
    refine ⟨fun hη ↦ ⟨(mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _).trans hlow,
        ((hub hr hε0 hε1).1 hη).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _))
            (by positivity))) _)⟩,
      fun hη ↦ ⟨(mul_le_mul_left (ENNReal.ofReal_le_ofReal
          ((min_le_right _ _).trans (div_le_self hC_base.le hden_ge))) _).trans hlow,
        ((hub hr hε0 hε1).2 hη).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)⟩⟩
    · have hpow : ε ^ (η - s * p) ≤ (2 : ℝ) ^ (s * p - η) := by
        rw [← neg_sub (s * p) η, Real.rpow_neg hε0.le, ← Real.inv_rpow hε0.le]
        exact Real.rpow_le_rpow (by positivity) ((inv_le_iff_one_le_mul₀ hε0).mpr (by linarith))
          (sub_nonneg.mpr hη)
      exact (mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    · have hpow := Real.rpow_le_one hε0.le hε1.le (sub_pos.mpr hη).le
      exact (mul_le_mul_of_nonneg_left (by linarith : 1 + ε ^ (η - s * p) ≤ 2) hC_ub.le).trans
        ((mul_comm C_ub 2).le.trans (le_max_right _ _))

/-- `Remark` (`main.tex:1831-1835`), subcritical case `s * p < η`: the capacity of thin annuli
satisfies uniform positive and finite bounds across all `0 < ε < 1`. -/
theorem relCap_thin_annulus_pos_and_lt_top_of_subcritical {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X} {η c_A : ℝ}
    (hA : HasUpperAnnularDecay μ O η c_A) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) {C_DT : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT) (hη : s * p < η) :
    ∃ c_lo C_hi : ℝ, 0 < c_lo ∧ 0 < C_hi ∧ ∀ {r ε : ℝ},
      0 < r → ENNReal.ofReal (4 * r) < ediam (univ : Set X) → 0 < ε → ε < 1 →
      ENNReal.ofReal c_lo * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) ≤
        relCap μ s p q (ball O r) (ball O (r + ε * r)) ∧
      relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤
        ENNReal.ofReal C_hi * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) ∧
      0 < relCap μ s p q (ball O r) (ball O (r + ε * r)) ∧
      relCap μ s p q (ball O r) (ball O (r + ε * r)) < ⊤ := by
  obtain ⟨c_lo, hc_lo, hbase⟩ := relCap_thin_annulus_base_ge hD hRD hs0 hp0 hq
  obtain ⟨C_ub, hC_ub, hub⟩ := relCap_thin_annulus_le hD hA hs0 hs1 hp0 hq hTail
  refine ⟨c_lo, 2 * C_ub, hc_lo, by positivity, fun {r ε} hr hdiam hε0 hε1 ↦ ?_⟩
  have hlow := hbase O hr hdiam hε0 hε1
  have hpow := Real.rpow_le_one hε0.le hε1.le (sub_pos.mpr hη).le
  have hup := ((hub hr hε0 hε1).2 hη).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left (by linarith : 1 + ε ^ (η - s * p) ≤ 2) hC_ub.le).trans_eq
      (mul_comm C_ub 2))) _)
  exact ⟨hlow, hup, lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_lo).ne'
      (ENNReal.div_pos (measure_ball_pos_of_openPos μ O hr).ne' ENNReal.ofReal_ne_top).ne') hlow,
    hup.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.div_lt_top
      measure_ball_ne_top_of_bounded (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'))⟩

/-- `Remark` (`main.tex:1831-1835`), critical and supercritical blowup `η ≤ s * p`: the capacity
of `(ball O r, ball O (r + ε * r))` tends to `∞` as `ε → 0⁺`. -/
theorem relCap_thin_annulus_tendsto_top {cD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {O : X} {η c_A_rev : ℝ} (hA_rev : HasReverseAnnularDecay μ O η c_A_rev)
    {s p : ℝ} (hs0 : 0 < s) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) (hη : η ≤ s * p)
    {r : ℝ} (hr : 0 < r) {lam lam' c ε₁ : ℝ} (hlam : 1 < lam) (hlam' : 1 < lam')
    (hc0 : 0 < c) (hε₁ : 0 < ε₁) (hlam_ε₁ : lam * ε₁ ≤ 1)
    (h_small : ∀ {ε : ℝ}, 0 < ε → ε < ε₁ → ∃ E : Set X, MeasurableSet E ∧
      E ⊆ ball O (r + lam * ε * r) \ ball O (r + ε * r) ∧
      ENNReal.ofReal c * μ (ball O (r + lam * ε * r) \ ball O (r + ε * r)) ≤ μ E ∧
      ∀ x ∈ E, ∃ x' : X, ball x' (ε * r / 2) ⊆ ball x (lam' * ε * r) ∩ ball O r) :
    Tendsto (fun ε : ℝ ↦ relCap μ s p q (ball O r) (ball O (r + ε * r))) (𝓝[>] 0) (𝓝 ⊤) := by
  obtain ⟨_, hcA1, _⟩ := hasReverseAnnularDecay_iff.mp hA_rev
  have hcD_pos : (0 : ℝ) < cD := by exact_mod_cast zero_lt_one.trans_le (one_le_cD_thin hD O)
  have hlam'_pos : 0 < lam' := zero_lt_one.trans hlam'
  obtain ⟨k₁, hk₁⟩ := measure_ball_mul_le_of_pos hD (4 * lam')
  let C_B : ℝ := (cD : ℝ) ^ (2 * k₁)
  let K_q : ℝ := if q = ⊤ then 1 else C_B ^ (-(p / q.toReal))
  let C₁ : ℝ := c * (lam' ^ (-(s * p)) * K_q)
  have hC_B : 0 < C_B := pow_pos hcD_pos _
  have hK_q : 0 < K_q := by dsimp [K_q]; split_ifs <;> positivity
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  let k_rev : ℝ := c_A_rev⁻¹ * (2 : ℝ) ^ (-η) * (lam - 1) ^ η
  have hk_rev : 0 < k_rev := mul_pos (mul_pos (inv_pos.mpr (zero_lt_one.trans_le hcA1))
    (by positivity)) (Real.rpow_pos_of_pos (sub_pos.mpr hlam) _)
  let M_ball : ℝ≥0∞ := μ (ball O r) / ENNReal.ofReal (r ^ (s * p))
  have hM_pos : 0 < M_ball :=
    ENNReal.div_pos (measure_ball_pos_of_openPos μ O hr).ne' ENNReal.ofReal_ne_top
  let c_step : ℝ≥0∞ := ENNReal.ofReal (C₁ * k_rev) * M_ball
  have hc_step_pos : 0 < c_step :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (mul_pos hC₁ hk_rev)).ne' hM_pos.ne'
  have hstep_bd : ∀ K : ℕ, ∀ {ε : ℝ}, 0 < ε → ε < ε₁ / lam ^ K →
      (K : ℝ≥0∞) * c_step ≤ relCap μ s p q (ball O r) (ball O (r + ε * r)) := by
    intro K ε hε0 hε_bd
    refine le_relCap fun u hu ↦ ?_
    let εk : ℕ → ℝ := fun k ↦ lam ^ k * ε
    have hεk_pos : ∀ k, 0 < εk k := fun k ↦ by dsimp [εk]; positivity
    have hεk_lt : ∀ k ∈ Finset.range K, εk k < ε₁ := fun k hk ↦ by
      have hpow : lam ^ k ≤ lam ^ K := pow_le_pow_right₀ hlam.le (Finset.mem_range.mp hk).le
      calc lam ^ k * ε ≤ lam ^ K * ε := mul_le_mul_of_nonneg_right hpow hε0.le
        _ < lam ^ K * (ε₁ / lam ^ K) :=
          mul_lt_mul_of_pos_left hε_bd (pow_pos (zero_lt_one.trans hlam) K)
        _ = ε₁ := mul_div_cancel₀ _ (pow_pos (zero_lt_one.trans hlam) K).ne'
    have hlam_εk : ∀ k ∈ Finset.range K, lam * εk k < 1 := fun k hk ↦
      (mul_lt_mul_of_pos_left (hεk_lt k hk) (zero_lt_one.trans hlam)).trans_le hlam_ε₁
    have hεk_lt1 : ∀ k ∈ Finset.range K, εk k < 1 := fun k hk ↦ by
      have h1 : 1 * εk k < lam * εk k := mul_lt_mul_of_pos_right hlam (hεk_pos k)
      linarith [hlam_εk k hk]
    have hε_le_εk : ∀ k : ℕ, ε ≤ εk k := fun k ↦ by
      simpa [εk] using mul_le_mul_of_nonneg_right (one_le_pow₀ hlam.le) hε0.le
    classical
    let E : ℕ → Set X := fun k ↦ if hk : k ∈ Finset.range K then
      (h_small (hεk_pos k) (hεk_lt k hk)).choose else ∅
    have hE_meas : ∀ k ∈ Finset.range K, MeasurableSet (E k) := fun k hk ↦ by
      simp only [E, hk, ↓reduceDIte]; exact (h_small (hεk_pos k) (hεk_lt k hk)).choose_spec.1
    have hE_sub : ∀ k ∈ Finset.range K,
        E k ⊆ ball O (r + lam * εk k * r) \ ball O (r + εk k * r) := fun k hk ↦ by
      simp only [E, hk, ↓reduceDIte]; exact (h_small (hεk_pos k) (hεk_lt k hk)).choose_spec.2.1
    have hE_ge : ∀ k ∈ Finset.range K,
        ENNReal.ofReal c * μ (ball O (r + lam * εk k * r) \ ball O (r + εk k * r)) ≤ μ (E k) :=
      fun k hk ↦ by
        simp only [E, hk, ↓reduceDIte]; exact (h_small (hεk_pos k) (hεk_lt k hk)).choose_spec.2.2.1
    have hE_ball : ∀ k ∈ Finset.range K, ∀ x ∈ E k,
        ∃ x' : X, ball x' (εk k * r / 2) ⊆ ball x (lam' * εk k * r) ∩ ball O r :=
      fun k hk ↦ by
        simp only [E, hk, ↓reduceDIte]; exact (h_small (hεk_pos k) (hεk_lt k hk)).choose_spec.2.2.2
    have hterm : ∀ k ∈ Finset.range K,
        c_step ≤ ∫⁻ x in E k, (fracInner μ s q u x) ^ p ∂μ := fun k hk ↦ by
      let witness : X → X := fun x ↦ if hx : x ∈ E k then (hE_ball k hk x hx).choose else O
      have hwit : ∀ x ∈ E k,
          ball (witness x) (εk k * r / 2) ⊆ ball x (lam' * εk k * r) ∩ ball O r :=
        fun x hx ↦ by
          simp only [witness, hx, ↓reduceDIte]; exact (hE_ball k hk x hx).choose_spec
      have hgeom : ∀ x ∈ E k, ∀ y ∈ ball (witness x) (εk k * r / 2), 0 < dist x y ∧
          dist x y ≤ lam' * (εk k * r) ∧ 1 ≤ |u x - u y| ∧
          μ (ball x (dist x y)) ≤ ENNReal.ofReal C_B * μ (ball (witness x) (εk k * r / 2)) :=
        fun x hx y hy ↦ by
          have hy_inter := hwit x hx hy; have hhalf : 0 < εk k * r / 2 := by positivity
          have hxO_ge : r + εk k * r ≤ dist O x := by
            simpa [mem_ball, dist_comm] using (hE_sub k hk hx).2
          have hx_out : x ∉ ball O (r + ε * r) := by
            rw [mem_ball, dist_comm, not_lt]
            linarith [mul_le_mul_of_nonneg_right (hε_le_εk k) hr.le]
          have hyO : dist O y < r := by simpa [mem_ball, dist_comm] using hy_inter.2
          have hxy_lt : dist x y < lam' * εk k * r := by
            simpa [mem_ball, dist_comm] using hy_inter.1
          have hx'x : dist (witness x) x < lam' * εk k * r := by
            simpa [mem_ball] using (hwit x hx (mem_ball_self hhalf)).1
          exact ⟨by linarith [dist_triangle O y x, dist_comm x y, mul_pos (hεk_pos k) hr],
            by linarith, by simp [hu.zero_compl hx_out, hu.eq_one_of_mem hy_inter.2],
            ((measure_mono fun z hz ↦ by
              rw [mem_ball] at hz ⊢; linarith [dist_triangle z x (witness x),
                dist_comm x (witness x)]).trans (hk₁ (witness x) hhalf)).trans_eq
              (by rw [coe_pow_eq_ofReal_thin])⟩
      have hwit_int := setLIntegral_fracInner_ge_of_witness hs0 hp0 hq hC_B
        (by positivity : 0 < lam' * (εk k * r)) (hE_meas k hk)
        (fun x ↦ ball (witness x) (εk k * r / 2)) (fun _ _ ↦ measurableSet_ball)
        (fun x _ ↦ measure_ball_pos_of_openPos μ (witness x) (by positivity))
        (fun _ _ ↦ measure_ball_ne_top_of_bounded) hgeom
      have h1 : ENNReal.ofReal C₁ *
          (μ (ball O (r + lam * εk k * r) \ ball O (r + εk k * r)) /
            ENNReal.ofReal ((εk k * r) ^ (s * p))) ≤
          ∫⁻ x in E k, (fracInner μ s q u x) ^ p ∂μ := by
        refine (le_of_eq ?_).trans ((mul_le_mul_left (hE_ge k hk)
          (ENNReal.ofReal K_q * ENNReal.ofReal (lam' ^ (-(s * p))) *
            (ENNReal.ofReal ((εk k * r) ^ (s * p)))⁻¹)).trans ((le_of_eq ?_).trans hwit_int))
        · dsimp [C₁]; rw [div_eq_mul_inv (μ _), ENNReal.ofReal_mul hc0.le,
            ENNReal.ofReal_mul (Real.rpow_nonneg hlam'_pos.le _)]; ring
        · rw [div_eq_mul_inv (μ (E k)), ofReal_mul_rpow_inv hlam'_pos (mul_pos (hεk_pos k) hr)]
          dsimp [K_q]; ring
      have hrev := reverseAnnular_shell_div_ge (s := s) (p := p) hA_rev hr (hεk_pos k) hlam
        (hlam_εk k hk)
      have hpow_ge : (1 : ℝ) ≤ (εk k) ^ (η - s * p) := by
        simpa [Real.one_rpow] using
          Real.rpow_le_rpow_of_nonpos (hεk_pos k) (hεk_lt1 k hk).le (sub_nonpos.mpr hη)
      have hcstep_le : c_step ≤ ENNReal.ofReal C₁ *
          (μ (ball O (r + lam * εk k * r) \ ball O (r + εk k * r)) /
            ENNReal.ofReal ((εk k * r) ^ (s * p))) := by
        calc c_step = ENNReal.ofReal C₁ * (ENNReal.ofReal (k_rev * 1) * M_ball) := by
              dsimp [c_step]; rw [mul_one, ENNReal.ofReal_mul hC₁.le, mul_assoc]
          _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (k_rev * (εk k) ^ (η - s * p)) * M_ball) := by
              gcongr
          _ ≤ _ := mul_le_mul_right hrev _
      exact hcstep_le.trans h1
    have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint E := fun i hi j hj hij ↦ by
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have h1 := (hE_sub i hi hxi).1
        have h2 := (hE_sub j hj hxj).2
        rw [mem_ball, dist_comm] at h1 h2
        have hpow : lam * εk i ≤ εk j := by
          dsimp [εk]; rw [← mul_assoc, ← pow_succ']
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlam.le hlt) hε0.le
        linarith [mul_le_mul_of_nonneg_right hpow hr.le]
      · have h1 := (hE_sub j hj hxj).1
        have h2 := (hE_sub i hi hxi).2
        rw [mem_ball, dist_comm] at h1 h2
        have hpow : lam * εk j ≤ εk i := by
          dsimp [εk]; rw [← mul_assoc, ← pow_succ']
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlam.le hlt) hε0.le
        linarith [mul_le_mul_of_nonneg_right hpow hr.le]
    calc (K : ℝ≥0∞) * c_step
      _ = ∑ _k ∈ Finset.range K, c_step := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range K, ∫⁻ x in E k, (fracInner μ s q u x) ^ p ∂μ :=
          Finset.sum_le_sum hterm
      _ = ∫⁻ x in ⋃ k ∈ Finset.range K, E k, (fracInner μ s q u x) ^ p ∂μ :=
          (lintegral_biUnion_finset hdisj hE_meas _).symm
      _ ≤ fracEnergy μ s p q u := by
          rw [fracEnergy_def]; exact setLIntegral_le_lintegral _ _
  have htend_nat : Tendsto (fun K : ℕ ↦ (K : ℝ≥0∞) * c_step) atTop (𝓝 ⊤) := by
    have h := ENNReal.Tendsto.mul_const (b := c_step) ENNReal.tendsto_nat_nhds_top
      (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.top_mul hc_step_pos.ne'] at h
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun _ htop ↦ absurd htop (not_lt_of_ge le_top)⟩
  obtain ⟨K, hK⟩ := (htend_nat.eventually (lt_mem_nhds ha)).exists
  have hpos_rad : 0 < ε₁ / lam ^ K := div_pos hε₁ (pow_pos (zero_lt_one.trans hlam) K)
  refine (eventually_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds hpos_rad)) fun ε ⟨hε0, hε_lt⟩ ↦
    hK.trans_le (hstep_bd K hε0 hε_lt))

/-- Length-space specialization of the critical and supercritical blowup remark
(`main.tex:1831-1835`): if `η ≤ s * p`, then `relCap μ s p q (ball O r) (ball O (r + ε * r)) → ∞`
as `ε → 0⁺`. -/
theorem relCap_thin_annulus_tendsto_top_of_isLengthSpace
    [TauCeti.IsLengthSpace X] {cD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {O : X} {η c_A_rev : ℝ} (hA_rev : HasReverseAnnularDecay μ O η c_A_rev)
    {s p : ℝ} (hs0 : 0 < s) (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) (hη : η ≤ s * p)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ relCap μ s p q (ball O r) (ball O (r + ε * r))) (𝓝[>] 0) (𝓝 ⊤) :=
  relCap_thin_annulus_tendsto_top hD hA_rev hs0 hp0 hq hη hr
    (lam := 2) (lam' := 2 + 3 / 2) (c := 1) (ε₁ := 1 / 2) one_lt_two (by norm_num) one_pos
    (half_pos one_pos) (by norm_num) fun {ε} hε0 hε_half ↦
      ⟨ball O (r + 2 * ε * r) \ ball O (r + ε * r), measurableSet_ball.diff measurableSet_ball,
        Subset.rfl, by simp, fun x hx ↦ exists_ball_subset_inter_of_isLengthSpace hr hε0
          (hε_half.trans (by norm_num)) one_lt_two (by linarith) hx⟩

/-- `Remark` (`main.tex:1831-1835`), bounded-away-from-zero regime: when `η ≤ s * p` and
`0 < ε₀ ≤ ε < 1`, thin annuli satisfy sharp two-sided bounds `≃ μ (ball O r) / r ^ (s * p)` with
constants depending on `ε₀`. -/
theorem relCap_thin_annulus_two_sided_of_eps_ge {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X} {η c_A : ℝ}
    (hA : HasUpperAnnularDecay μ O η c_A) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp0 : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) {C_DT : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT)
    (hη : η ≤ s * p) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (_hε₀1 : ε₀ < 1) :
    ∃ c_lo C_hi : ℝ, 0 < c_lo ∧ 0 < C_hi ∧ ∀ {r ε : ℝ},
      0 < r → ENNReal.ofReal (4 * r) < ediam (univ : Set X) → ε₀ ≤ ε → ε < 1 →
      ENNReal.ofReal c_lo * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) ≤
        relCap μ s p q (ball O r) (ball O (r + ε * r)) ∧
      relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤
        ENNReal.ofReal C_hi * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) := by
  obtain ⟨c_lo, hc_lo, hbase⟩ := relCap_thin_annulus_base_ge hD hRD hs0 hp0 hq
  obtain ⟨C_ub, hC_ub, hub⟩ := relCap_thin_annulus_le hD hA hs0 hs1 hp0 hq hTail
  refine ⟨c_lo, C_ub * (1 + ε₀ ^ (η - s * p) + ε₀ ^ (-(s * p))), hc_lo, by positivity,
    fun {r ε} hr hdiam hε_ge hε1 ↦ ⟨hbase O hr hdiam (hε₀.trans_le hε_ge) hε1, ?_⟩⟩
  have h1 := Real.rpow_le_rpow_of_nonpos hε₀ hε_ge (sub_nonpos.mpr hη)
  have h2 := Real.rpow_le_rpow_of_nonpos hε₀ hε_ge (neg_nonpos.mpr (mul_pos hs0 hp0).le)
  exact ((hub hr (hε₀.trans_le hε_ge) hε1).1 hη).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (by linarith) hC_ub.le)) _)

omit [OpensMeasurableSpace X] in
private lemma equiv_relCap_triple_of_bounds {P : ℝ → ℝ → Prop} {μ : Measure X} {O : X}
    {s p s' p' : ℝ} {q q' : ℝ≥0∞} {C_DT C_DT' : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p) (hs'0 : 0 < s') (hs'1 : s' < 1) (hp'0 : 0 < p')
    (hq : 0 < q) (hq' : 0 < q') (hsp : s * p = s' * p')
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT)
    (hTail' : q' ≤ ENNReal.ofReal p' ∨ HasDyadicTail μ O s' p' q' C_DT')
    (hbd : ∀ {s₀ p₀ : ℝ} {q₀ : ℝ≥0∞}, 0 < s₀ → s₀ < 1 → 0 < p₀ → 0 < q₀ → s₀ * p₀ = s * p →
      ∀ {C₀ : ℝ}, (q₀ ≤ ENNReal.ofReal p₀ ∨ HasDyadicTail μ O s₀ p₀ q₀ C₀) →
      ∃ c C, 0 < c ∧ 0 < C ∧ ∀ {r ε}, P r ε →
        ENNReal.ofReal c * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p))) ≤
          relCap μ s₀ p₀ q₀ (ball O r) (ball O (r + ε * r)) ∧
        relCap μ s₀ p₀ q₀ (ball O r) (ball O (r + ε * r)) ≤
          ENNReal.ofReal C * (μ (ball O r) / ENNReal.ofReal (r ^ (s * p)))) :
    ∃ c₁ C₁ c₂ C₂ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ ∀ {r ε : ℝ}, P r ε →
      (ENNReal.ofReal c₁ * relCap μ s' p' q' (ball O r) (ball O (r + ε * r)) ≤
          relCap μ s p q (ball O r) (ball O (r + ε * r)) ∧
        relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤
          ENNReal.ofReal C₁ * relCap μ s' p' q' (ball O r) (ball O (r + ε * r))) ∧
      (ENNReal.ofReal c₂ * relCap μ s p (ENNReal.ofReal p) (ball O r) (ball O (r + ε * r)) ≤
          relCap μ s p q (ball O r) (ball O (r + ε * r)) ∧
        relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤ ENNReal.ofReal C₂ *
          relCap μ s p (ENNReal.ofReal p) (ball O r) (ball O (r + ε * r))) := by
  obtain ⟨cA, CA, hcA, hCA, hA⟩ := hbd hs0 hs1 hp0 hq rfl hTail
  obtain ⟨cB, CB, hcB, hCB, hB⟩ := hbd hs'0 hs'1 hp'0 hq' hsp.symm hTail'
  obtain ⟨cP, CP, hcP, hCP, hP⟩ :=
    hbd hs0 hs1 hp0 (ENNReal.ofReal_pos.mpr hp0) rfl (C₀ := 1) (Or.inl le_rfl)
  have hp : ∀ {U V W : ℝ≥0∞} {cU CU cV CV : ℝ}, 0 < cU → 0 < CU → 0 < cV → 0 < CV →
      ENNReal.ofReal cU * W ≤ U → U ≤ ENNReal.ofReal CU * W →
      ENNReal.ofReal cV * W ≤ V → V ≤ ENNReal.ofReal CV * W →
      ENNReal.ofReal (cU / CV) * V ≤ U ∧ U ≤ ENNReal.ofReal (CU / cV) * V :=
    fun hcU hCU hcV hCV h1 h2 h3 h4 ↦ ⟨(mul_le_mul_right h4 _).trans ((le_of_eq (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hcU.le hCV.le),
        div_mul_cancel₀ _ hCV.ne'])).trans h1), h2.trans ((le_of_eq (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hCU.le hcV.le),
        div_mul_cancel₀ _ hcV.ne'])).trans (mul_le_mul_right h3 _))⟩
  exact ⟨cA / CB, CA / cB, cA / CP, CA / cP, div_pos hcA hCB, div_pos hCA hcB, div_pos hcA hCP,
    div_pos hCA hcP, fun hR ↦ ⟨hp hcA hCA hcB hCB (hA hR).1 (hA hR).2 (hB hR).1 (hB hR).2,
      hp hcA hCA hcP hCP (hA hR).1 (hA hR).2 (hP hR).1 (hP hR).2⟩⟩

/-- Repaired `Corollary` (`main.tex:1839-1841`), subcritical case `s * p = s' * p' < η`:
under `(D2)` when `p < q` or `p' < q'`, `cap_{s,p,q}(B_r, B_{r+εr}) ≃ cap_{s',p',q'}(B_r,
B_{r+εr}) ≃ cap_{s,p,p}(B_r, B_{r+εr})` uniformly for `0 < ε < 1`. -/
theorem relCap_thin_annulus_equiv_of_subcritical {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X} {η c_A : ℝ}
    (hA : HasUpperAnnularDecay μ O η c_A) {s p s' p' : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp0 : 0 < p) (hs'0 : 0 < s') (hs'1 : s' < 1) (hp'0 : 0 < p') {q q' : ℝ≥0∞} (hq : 0 < q)
    (hq' : 0 < q') (hsp : s * p = s' * p') (hη : s * p < η) {C_DT C_DT' : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT)
    (hTail' : q' ≤ ENNReal.ofReal p' ∨ HasDyadicTail μ O s' p' q' C_DT') :
    ∃ c₁ C₁ c₂ C₂ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ ∀ {r ε : ℝ},
      0 < r → ENNReal.ofReal (4 * r) < ediam (univ : Set X) → 0 < ε → ε < 1 →
      (ENNReal.ofReal c₁ * relCap μ s' p' q' (ball O r) (ball O (r + ε * r)) ≤
          relCap μ s p q (ball O r) (ball O (r + ε * r)) ∧
        relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤
          ENNReal.ofReal C₁ * relCap μ s' p' q' (ball O r) (ball O (r + ε * r))) ∧
      (ENNReal.ofReal c₂ * relCap μ s p (ENNReal.ofReal p) (ball O r) (ball O (r + ε * r)) ≤
          relCap μ s p q (ball O r) (ball O (r + ε * r)) ∧
        relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤ ENNReal.ofReal C₂ *
          relCap μ s p (ENNReal.ofReal p) (ball O r) (ball O (r + ε * r))) := by
  let P (r ε : ℝ) : Prop := 0 < r ∧ ENNReal.ofReal (4 * r) < ediam (univ : Set X) ∧ 0 < ε ∧ ε < 1
  obtain ⟨c₁, C₁, c₂, C₂, h1, h2, h3, h4, hres⟩ := equiv_relCap_triple_of_bounds (P := P)
    hs0 hs1 hp0 hs'0 hs'1 hp'0 hq hq' hsp hTail hTail' fun hs₀ hs₀1 hp₀ hq₀ heq _ hT₀ ↦ by
      obtain ⟨c, C, hc, hC, hb⟩ := relCap_thin_annulus_pos_and_lt_top_of_subcritical hD hRD hA
        hs₀ hs₀1 hp₀ hq₀ hT₀ (heq.symm ▸ hη)
      exact ⟨c, C, hc, hC, fun {r ε} hP ↦ by
        have h := hb hP.1 hP.2.1 hP.2.2.1 hP.2.2.2; rw [← heq]; exact ⟨h.1, h.2.1⟩⟩
  exact ⟨c₁, C₁, c₂, C₂, h1, h2, h3, h4, fun hr hd hε0 hε1 ↦ hres ⟨hr, hd, hε0, hε1⟩⟩

/-- Repaired `Corollary` (`main.tex:1839-1841`), bounded-away-from-zero regime
`s * p = s' * p' ≥ η` with `0 < ε₀ ≤ ε < 1`: `cap_{s,p,q}(B_r, B_{r+εr}) ≃ cap_{s',p',q'}(B_r,
B_{r+εr}) ≃ cap_{s,p,p}(B_r, B_{r+εr})` with constants depending on `ε₀`. -/
theorem relCap_thin_annulus_equiv_of_eps_ge {cD cRD : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith cD μ) (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X} {η c_A : ℝ}
    (hA : HasUpperAnnularDecay μ O η c_A) {s p s' p' : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp0 : 0 < p) (hs'0 : 0 < s') (hs'1 : s' < 1) (hp'0 : 0 < p') {q q' : ℝ≥0∞} (hq : 0 < q)
    (hq' : 0 < q') (hsp : s * p = s' * p') (hη : η ≤ s * p) {C_DT C_DT' : ℝ}
    (hTail : q ≤ ENNReal.ofReal p ∨ HasDyadicTail μ O s p q C_DT)
    (hTail' : q' ≤ ENNReal.ofReal p' ∨ HasDyadicTail μ O s' p' q' C_DT')
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀1 : ε₀ < 1) :
    ∃ c₁ C₁ c₂ C₂ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ ∀ {r ε : ℝ},
      0 < r → ENNReal.ofReal (4 * r) < ediam (univ : Set X) → ε₀ ≤ ε → ε < 1 →
      (ENNReal.ofReal c₁ * relCap μ s' p' q' (ball O r) (ball O (r + ε * r)) ≤
          relCap μ s p q (ball O r) (ball O (r + ε * r)) ∧
        relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤
          ENNReal.ofReal C₁ * relCap μ s' p' q' (ball O r) (ball O (r + ε * r))) ∧
      (ENNReal.ofReal c₂ * relCap μ s p (ENNReal.ofReal p) (ball O r) (ball O (r + ε * r)) ≤
          relCap μ s p q (ball O r) (ball O (r + ε * r)) ∧
        relCap μ s p q (ball O r) (ball O (r + ε * r)) ≤ ENNReal.ofReal C₂ *
          relCap μ s p (ENNReal.ofReal p) (ball O r) (ball O (r + ε * r))) := by
  let P (r ε : ℝ) : Prop := 0 < r ∧ ENNReal.ofReal (4 * r) < ediam (univ : Set X) ∧ ε₀ ≤ ε ∧ ε < 1
  obtain ⟨c₁, C₁, c₂, C₂, h1, h2, h3, h4, hres⟩ := equiv_relCap_triple_of_bounds (P := P)
    hs0 hs1 hp0 hs'0 hs'1 hp'0 hq hq' hsp hTail hTail' fun hs₀ hs₀1 hp₀ hq₀ heq _ hT₀ ↦ by
      obtain ⟨c, C, hc, hC, hb⟩ := relCap_thin_annulus_two_sided_of_eps_ge hD hRD hA
        hs₀ hs₀1 hp₀ hq₀ hT₀ (heq.symm ▸ hη) hε₀ hε₀1
      exact ⟨c, C, hc, hC, fun {r ε} hP ↦ by rw [← heq]; exact hb hP.1 hP.2.1 hP.2.2.1 hP.2.2.2⟩
  exact ⟨c₁, C₁, c₂, C₂, h1, h2, h3, h4, fun hr hd hε_ge hε1 ↦ hres ⟨hr, hd, hε_ge, hε1⟩⟩

end ThinAnnuliMain

end Papers.arxiv_2610_24752

end
