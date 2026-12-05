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

public import Papers.arxiv_2608_20606.GeodesicReduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Geodesic-Insertion Partial-Correlation Theorem

This module formalizes the main sharp four-point geodesic-insertion partial-correlation bounds
(`thm:geodesic-insertion` / `thm:geodesic-section`, `\eqref{eq:geodesic-section-bound}`,
`\eqref{eq:geodesic-main}`, `\eqref{eq:qstar-main}`) and the `q_* = log_2(9/4)` equality
characterization from Eren Ercan, "Ptolemaic negative type and the values q(6) and q(7)"
(`arXiv:2608.20606`), under standard Lean axioms.

## Main declarations
- `crossingFace_half_partialCorr_eq_neg_kappaQ`: sharpness witness in `crossingFaceMetricSpace
  (1 / 2) (1 / 2)`.
- `fullDoubleGeodesic_qstar_eq_neg_half_imp`: rigidity of `-1 / 2` on the complete
  double-geodesic face at `q = q_*`.
- `geodesicInsertion_pencilChi_bounds_and_qstar_eq`: full normalized coupling-chamber bounds and
  `q_* = log_2(9/4)` equality classification.
- `geodesicInsertion_partialCorr_bounds`, `geodesicInsertion_sharp`,
  `geodesicInsertion_qstar_bounds`, `geodesicInsertion_qstar_eq_neg_half_iff`,
  `geodesicInsertion_qstar_eq_neg_half_inversion`: sharp geodesic-insertion correlation bounds,
  sharpness, `q_*` bounds, and equality characterization (`thm:geodesic-insertion`,
  `thm:geodesic-section`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_20606

/-! ### Private coupling-chamber, rescaling, and pencil helpers -/

private lemma pencilChi_swap (Y Z A B S R : ℝ) :
    pencilChi Y Z A B S R = pencilChi Z Y B A S R := by
  rw [pencilChi_def, pencilChi_def, pencilU_def, pencilU_def, pencilV_def, pencilV_def,
    pencilW_def, pencilW_def]
  rw [show 2 * R * (Y + Z - S) - (R + Y - A) * (R + Z - B) =
      2 * R * (Z + Y - S) - (R + Z - B) * (R + Y - A) by ring,
    mul_comm (4 * R * Y - (R + Y - A) ^ 2)]

private lemma pencilChi_scale (c Y Z A B S R : ℝ) (hc : 0 < c) :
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

private lemma neg_kappaQ_le_of_line_bound {q x : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    (hx : -2 * hq q / (4 - hq q ^ 2) ≤ x) : -kappaQ q ≤ x := by
  have hcmp := (endpoint_constant_comparisons (hq_nonneg hq1) (hq_le_one hq3)).2.1
  rw [← kappaQ_eq_hq] at hcmp
  rw [show -2 * hq q / (4 - hq q ^ 2) = -(2 * hq q / (4 - hq q ^ 2)) by ring] at hx
  linarith

@[instance_reducible]
private noncomputable def scaledPseudoMetricSpace {X : Type*} (inst : PseudoMetricSpace X)
    {s : ℝ} (hs : 0 < s) : PseudoMetricSpace X where
  dist x y := @dist X inst.toDist x y / s
  dist_self x := by rw [inst.dist_self, zero_div]
  dist_comm x y := by rw [inst.dist_comm]
  dist_triangle x y z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (inst.dist_triangle x y z) hs.le
  edist x y := ENNReal.ofReal (@dist X inst.toDist x y / s)
  edist_dist x y := by simp

private lemma scaledPseudoMetricSpace_isPtolemaic {X : Type*} (inst : PseudoMetricSpace X)
    (hpt : @Metric.IsPtolemaic X inst) {s : ℝ} (hs : 0 < s) :
    @Metric.IsPtolemaic X (scaledPseudoMetricSpace inst hs) := by
  refine @Metric.IsPtolemaic.mk X (scaledPseudoMetricSpace inst hs) fun a b c e ↦ ?_
  change (@dist X inst.toDist a b / s) * (@dist X inst.toDist c e / s) ≤
    (@dist X inst.toDist a c / s) * (@dist X inst.toDist b e / s) +
      (@dist X inst.toDist a e / s) * (@dist X inst.toDist b c / s)
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div]
  exact div_le_div_of_nonneg_right (hpt.ptolemy a b c e) (mul_nonneg hs.le hs.le)

@[instance_reducible]
private noncomputable def couplingMetricSpace (v τ u m : ℝ)
    (hv0 : 0 < v) (hv1 : v < 1) (hτ : 0 ≤ τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm1 : |u - v| ≤ m) (hm2 : m ≤ u + v - 2 * u * v)
    (hτu : 0 < τ + u) (hτ1u : 0 < τ + 1 - u) (hτm : 0 < τ + m) : MetricSpace (Fin 4) where
  toPseudoMetricSpace :=
    couplingPseudoMetricSpace v τ u m hv0.le hv1.le hτ hu0 hu1 hm1 hm2
  eq_of_dist_eq_zero {i j} h := by
    change @dist (Fin 4)
      (couplingPseudoMetricSpace v τ u m hv0.le hv1.le hτ hu0 hu1 hm1 hm2).toDist i j = 0 at h
    rw [couplingPseudoMetricSpace_dist] at h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith

private lemma couplingMetricSpace_dist (v τ u m : ℝ)
    (hv0 : 0 < v) (hv1 : v < 1) (hτ : 0 ≤ τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm1 : |u - v| ≤ m) (hm2 : m ≤ u + v - 2 * u * v)
    (hτu : 0 < τ + u) (hτ1u : 0 < τ + 1 - u) (hτm : 0 < τ + m) (i j : Fin 4) :
    @dist (Fin 4)
      (couplingMetricSpace v τ u m hv0 hv1 hτ hu0 hu1 hm1 hm2 hτu hτ1u hτm).toDist i j =
      couplingDist v τ u m i j :=
  couplingPseudoMetricSpace_dist v τ u m hv0.le hv1.le hτ hu0 hu1 hm1 hm2 i j

private lemma coupling_pencilUV_pos {v τ u t q : ℝ}
    (hv0 : 0 < v) (hv1 : v < 1) (hτ : 0 ≤ τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hτu : 0 < τ + u) (hτ1u : 0 < τ + 1 - u)
    (ht0 : 0 < t) (ht1 : τ + |u - v| ≤ t) (ht2 : t ≤ τ + (u + v - 2 * u * v))
    (hq0 : 0 < q) (hq2 : q < 2) :
    0 < pencilU (v ^ q) ((τ + u) ^ q) (t ^ q) ∧
      0 < pencilV ((1 - v) ^ q) ((τ + 1 - u) ^ q) (t ^ q) := by
  let m' := t - τ
  have hm1 : |u - v| ≤ m' := by dsimp [m']; linarith
  have hm2 : m' ≤ u + v - 2 * u * v := by dsimp [m']; linarith
  let inst := couplingPseudoMetricSpace v τ u m' hv0.le hv1.le hτ hu0 hu1 hm1 hm2
  have hd10 : 0 < @dist (Fin 4) inst.toDist 1 0 := by simpa [inst] using hv0
  have hd12 : 0 < @dist (Fin 4) inst.toDist 1 2 := by simpa [inst] using sub_pos.mpr hv1
  have hd13 : 0 < @dist (Fin 4) inst.toDist 1 3 := by simpa [inst, m'] using ht0
  have hd03 : 0 < @dist (Fin 4) inst.toDist 0 3 := by simpa [inst] using hτu
  have hd23 : 0 < @dist (Fin 4) inst.toDist 2 3 := by simpa [inst] using hτ1u
  have hs0 := @schurEntry_pos_of_dist_pos (Fin 4) inst 1 0 3 hd10 hd13 hd03 q hq0 hq2
  have hs2 := @schurEntry_pos_of_dist_pos (Fin 4) inst 1 2 3 hd12 hd13 hd23 q hq0 hq2
  rw [@schurEntry_eq_pencilU_div (Fin 4) inst 1 0 3 q hq0.ne' hd13] at hs0
  rw [@schurEntry_eq_pencilU_div (Fin 4) inst 1 2 3 q hq0.ne' hd13] at hs2
  have hU_eq : pencilU (@dist (Fin 4) inst.toDist 1 0 ^ q) (@dist (Fin 4) inst.toDist 3 0 ^ q)
      (@dist (Fin 4) inst.toDist 1 3 ^ q) = pencilU (v ^ q) ((τ + u) ^ q) (t ^ q) := by
    simp [inst, m']
  have hV_eq : pencilU (@dist (Fin 4) inst.toDist 1 2 ^ q) (@dist (Fin 4) inst.toDist 3 2 ^ q)
      (@dist (Fin 4) inst.toDist 1 3 ^ q) = pencilV ((1 - v) ^ q) ((τ + 1 - u) ^ q) (t ^ q) := by
    rw [pencilU_def, pencilV_def]; simp [inst, m']
  rw [hU_eq] at hs0
  rw [hV_eq] at hs2
  exact ⟨(div_pos_iff_of_pos_right (by positivity)).mp hs0,
    (div_pos_iff_of_pos_right (by positivity)).mp hs2⟩

private lemma coupling_pencilUV_Icc {v τ u q rMin : ℝ}
    (hv0 : 0 < v) (hv1 : v < 1) (hτ : 0 ≤ τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hτu : 0 < τ + u) (hτ1u : 0 < τ + 1 - u)
    (hrMin : 0 < rMin) (hlo : (τ + |u - v|) ^ q ≤ rMin) (hq0 : 0 < q) (hq2 : q < 2) :
    ∀ R ∈ Set.Icc rMin ((τ + (u + v - 2 * u * v)) ^ q),
      0 < pencilU (v ^ q) ((τ + u) ^ q) R ∧
        0 < pencilV ((1 - v) ^ q) ((τ + 1 - u) ^ q) R := by
  intro R hR
  have hR0 : 0 < R := lt_of_lt_of_le hrMin hR.1
  set t := R ^ q⁻¹
  have ht0 : 0 < t := Real.rpow_pos_of_pos hR0 _
  have htq : t ^ q = R := by
    simp only [t, ← Real.rpow_mul hR0.le, inv_mul_cancel₀ hq0.ne', Real.rpow_one]
  have hτabs_nn : 0 ≤ τ + |u - v| := add_nonneg hτ (abs_nonneg _)
  have ht1 : τ + |u - v| ≤ t := by
    rcases eq_or_lt_of_le hτabs_nn with h0 | hpos
    · rw [← h0]; exact ht0.le
    · exact (Real.rpow_le_rpow_iff hpos.le ht0.le hq0).mp (htq ▸ le_trans hlo hR.1)
  have huv_pos : 0 < u + v - 2 * u * v := by
    have h1 : 0 ≤ u * (1 - v) := mul_nonneg hu0 (sub_pos.mpr hv1).le
    have h2 : 0 ≤ v * (1 - u) := mul_nonneg hv0.le (sub_nonneg.mpr hu1)
    rcases eq_or_lt_of_le hu1 with rfl | hu1'
    · have : 0 < 1 - v := sub_pos.mpr hv1; linarith
    · have : 0 < v * (1 - u) := mul_pos hv0 (sub_pos.mpr hu1'); linarith
  have hτm_hi : 0 < τ + (u + v - 2 * u * v) := add_pos_of_nonneg_of_pos hτ huv_pos
  have ht2 : t ≤ τ + (u + v - 2 * u * v) :=
    (Real.rpow_le_rpow_iff ht0.le hτm_hi.le hq0).mp (htq ▸ hR.2)
  rw [← htq]
  exact coupling_pencilUV_pos hv0 hv1 hτ hu0 hu1 hτu hτ1u ht0 ht1 ht2 hq0 hq2

private lemma couplingMetricSpace_partialCorr {v τ u m q : ℝ}
    (hv0 : 0 < v) (hv1 : v < 1) (hτ : 0 ≤ τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm1 : |u - v| ≤ m) (hm2 : m ≤ u + v - 2 * u * v)
    (hτu : 0 < τ + u) (hτ1u : 0 < τ + 1 - u) (hτm : 0 < τ + m)
    (hq0 : 0 < q) (hq2 : q < 2) :
    let inst := couplingMetricSpace v τ u m hv0 hv1 hτ hu0 hu1 hm1 hm2 hτu hτ1u hτm
    @partialCorr (Fin 4) (@dist (Fin 4) inst.toDist) q 0 2 1 3 =
      pencilChi (v ^ q) ((1 - v) ^ q) ((τ + u) ^ q) ((τ + 1 - u) ^ q) 1 ((τ + m) ^ q) := by
  intro inst
  have hUV := coupling_pencilUV_pos hv0 hv1 hτ hu0 hu1 hτu hτ1u hτm
    (by linarith) (by linarith) hq0 hq2
  have h13 : 0 < @dist (Fin 4) inst.toDist 1 3 := by simpa [inst] using hτm
  have hU : 0 ≤ pencilU (@dist (Fin 4) inst.toDist 1 0 ^ q) (@dist (Fin 4) inst.toDist 3 0 ^ q)
      (@dist (Fin 4) inst.toDist 1 3 ^ q) := by
    simpa [inst] using hUV.1.le
  have hV : 0 ≤ pencilV (@dist (Fin 4) inst.toDist 1 2 ^ q) (@dist (Fin 4) inst.toDist 3 2 ^ q)
      (@dist (Fin 4) inst.toDist 1 3 ^ q) := by
    simpa [inst] using hUV.2.le
  rw [@partialCorr_eq_pencilChi (Fin 4) inst.toPseudoMetricSpace 0 2 1 3 q hq0.ne' h13 hU hV]
  simp [inst, Real.one_rpow]

private lemma exists_couplingParams {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X]
    {A B P O : X} (hAB : A ≠ B) (hAP : A ≠ P) (hAO : A ≠ O)
    (hBP : B ≠ P) (hBO : B ≠ O) (hPO : P ≠ O)
    (hgeoP : dist A B = dist A P + dist P B) :
    ∃ v τ u m : ℝ,
      0 < v ∧ v < 1 ∧ 0 ≤ τ ∧ 0 ≤ u ∧ u ≤ 1 ∧ |u - v| ≤ m ∧ m ≤ u + v - 2 * u * v ∧
      0 < τ + u ∧ 0 < τ + 1 - u ∧ 0 < τ + m ∧
      dist A P = dist A B * v ∧ dist P B = dist A B * (1 - v) ∧
      dist O A = dist A B * (τ + u) ∧ dist O B = dist A B * (τ + 1 - u) ∧
      dist O P = dist A B * (τ + m) ∧
      (∀ q : ℝ, 0 < q → q < 2 →
        partialCorr dist q A B P O =
          pencilChi (v ^ q) ((1 - v) ^ q) ((τ + u) ^ q) ((τ + 1 - u) ^ q) 1 ((τ + m) ^ q)) := by
  have hs : 0 < dist A B := dist_pos.mpr hAB
  have hdAP : 0 < dist A P := dist_pos.mpr hAP
  have hdPB : 0 < dist P B := dist_pos.mpr hBP.symm
  have hdOA : 0 < dist O A := dist_pos.mpr hAO.symm
  have hdOB : 0 < dist O B := dist_pos.mpr hBO.symm
  have hdOP : 0 < dist O P := dist_pos.mpr hPO.symm
  let v := dist A P / dist A B
  have hv0 : 0 < v := div_pos hdAP hs
  have hv1 : v < 1 := (div_lt_one hs).mpr (by linarith)
  have hchart : ∃ τ u m : ℝ,
      0 ≤ τ ∧ u ∈ Set.Icc (0 : ℝ) 1 ∧ |u - v| ≤ m ∧ m ≤ u + v - 2 * u * v ∧
      dist O A / dist A B = τ + u ∧ dist O B / dist A B = τ + 1 - u ∧
      dist O P / dist A B = τ + m := by
    let d0 : X → X → ℝ := dist
    let s0 : ℝ := d0 A B
    have hs0 : s0 ≠ 0 := hs.ne'
    have hPB0 : d0 P B / s0 = 1 - d0 A P / s0 := by field_simp [hs0]; linarith
    let instS := scaledPseudoMetricSpace (inferInstance : PseudoMetricSpace X) hs
    have hptS : @Metric.IsPtolemaic X instS :=
      scaledPseudoMetricSpace_isPtolemaic _ inferInstance hs
    have hAB1 : @dist X instS.toDist A B = 1 := div_self hs.ne'
    have hAPv : @dist X instS.toDist A P = v := rfl
    have hPBv : @dist X instS.toDist P B = 1 - v := hPB0
    obtain ⟨⟨τ, u, m⟩, hprop, _⟩ :=
      @couplingChart_of_isPtolemaic X instS hptS A P B O v hAB1 hAPv hPBv
    exact ⟨τ, u, m, hprop⟩
  obtain ⟨τ, u, m, hτ, hu, hm1, hm2, hOA, hOB, hOP⟩ := hchart
  have hOA' : dist O A = dist A B * (τ + u) := (div_eq_iff hs.ne').mp hOA |>.trans (mul_comm _ _)
  have hOB' : dist O B = dist A B * (τ + 1 - u) :=
    (div_eq_iff hs.ne').mp hOB |>.trans (mul_comm _ _)
  have hOP' : dist O P = dist A B * (τ + m) := (div_eq_iff hs.ne').mp hOP |>.trans (mul_comm _ _)
  have hτu : 0 < τ + u := (mul_pos_iff_of_pos_left hs).mp (hOA' ▸ hdOA)
  have hτ1u : 0 < τ + 1 - u := (mul_pos_iff_of_pos_left hs).mp (hOB' ▸ hdOB)
  have hτm : 0 < τ + m := (mul_pos_iff_of_pos_left hs).mp (hOP' ▸ hdOP)
  have hAP' : dist A P = dist A B * v := by simp only [v]; field_simp [hs.ne']
  have hPB' : dist P B = dist A B * (1 - v) := by simp only [v]; field_simp [hs.ne']; linarith
  refine ⟨v, τ, u, m, hv0, hv1, hτ, hu.1, hu.2, hm1, hm2, hτu, hτ1u, hτm,
    hAP', hPB', hOA', hOB', hOP', fun q hq0 hq2 ↦ ?_⟩
  have hUV := coupling_pencilUV_pos hv0 hv1 hτ hu.1 hu.2 hτu hτ1u hτm
    (by linarith) (by linarith) hq0 hq2
  have hscale := pencilChi_scale (dist A B ^ q)
    (v ^ q) ((1 - v) ^ q) ((τ + u) ^ q) ((τ + 1 - u) ^ q) 1 ((τ + m) ^ q)
    (Real.rpow_pos_of_pos hs q)
  have hmul (x : ℝ) (hx : 0 ≤ x) : dist A B ^ q * x ^ q = (dist A B * x) ^ q := by
    rw [Real.mul_rpow hs.le hx]
  have hU' : 0 ≤ pencilU (dist P A ^ q) (dist O A ^ q) (dist P O ^ q) := by
    rw [dist_comm P A, dist_comm P O, hAP', hOA', hOP',
      ← hmul v hv0.le, ← hmul (τ + u) hτu.le, ← hmul (τ + m) hτm.le]
    have h4 : pencilU (dist A B ^ q * v ^ q) (dist A B ^ q * (τ + u) ^ q)
          (dist A B ^ q * (τ + m) ^ q) =
        (dist A B ^ q) ^ 2 * pencilU (v ^ q) ((τ + u) ^ q) ((τ + m) ^ q) := by
      rw [pencilU_def, pencilU_def]; ring
    rw [h4]; exact mul_nonneg (sq_nonneg _) hUV.1.le
  have hV' : 0 ≤ pencilV (dist P B ^ q) (dist O B ^ q) (dist P O ^ q) := by
    rw [dist_comm P O, hPB', hOB', hOP',
      ← hmul (1 - v) (sub_pos.mpr hv1).le, ← hmul (τ + 1 - u) hτ1u.le, ← hmul (τ + m) hτm.le]
    have h4 : pencilV (dist A B ^ q * (1 - v) ^ q) (dist A B ^ q * (τ + 1 - u) ^ q)
          (dist A B ^ q * (τ + m) ^ q) =
        (dist A B ^ q) ^ 2 * pencilV ((1 - v) ^ q) ((τ + 1 - u) ^ q) ((τ + m) ^ q) := by
      rw [pencilV_def, pencilV_def]; ring
    rw [h4]; exact mul_nonneg (sq_nonneg _) hUV.2.le
  rw [partialCorr_eq_pencilChi hq0.ne' (dist_pos.mpr hPO) hU' hV', ← hscale,
    dist_comm P A, dist_comm P O, hAP', hPB', hOA', hOB', hOP',
    ← hmul v hv0.le, ← hmul (1 - v) (sub_pos.mpr hv1).le, ← hmul (τ + u) hτu.le,
    ← hmul (τ + 1 - u) hτ1u.le, ← hmul (τ + m) hτm.le, mul_one]

private lemma fullDoubleGeodesic_pencilChi_qstar_eq_neg_half_imp {v u m : ℝ}
    (hv0 : 0 < v) (hv1 : v < 1) (hu0 : 0 < u) (hu1 : u < 1) (hm0 : 0 < m)
    (hm1 : |u - v| ≤ m) (hm2 : m ≤ u + v - 2 * u * v)
    (heq : pencilChi (v ^ qstar) ((1 - v) ^ qstar) (u ^ qstar) ((1 - u) ^ qstar) 1 (m ^ qstar) =
      -(1 / 2 : ℝ)) :
    m = u + v - 2 * u * v := by
  by_contra hm_ne
  have hm_lt : m < u + v - 2 * u * v := lt_of_le_of_ne hm2 hm_ne
  set m_hi := u + v - 2 * u * v
  have hm_hi_pos : 0 < m_hi := lt_trans hm0 hm_lt
  have hq0 : 0 < qstar := lt_trans zero_lt_one one_lt_qstar
  have hq2 : qstar < 2 := lt_trans qstar_lt_log2_three log2_three_lt_two
  have hq1 : 1 ≤ qstar := one_lt_qstar.le
  have hq3 : qstar ≤ Real.logb 2 3 := qstar_lt_log2_three.le
  have hhi_bd : -(1 / 2 : ℝ) ≤
      pencilChi (v ^ qstar) ((1 - v) ^ qstar) (u ^ qstar) ((1 - u) ^ qstar) 1 (m_hi ^ qstar) := by
    let inst := crossingFaceMetricSpace v u hv0 hv1 hu0 hu1
    have hdg := (@crossing_qstar_boundary (Fin 4) inst 0 1 2 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [inst]) (by simp [inst]) (by simp [inst]; ring)).1.1
    have h1 : 0 ≤ 2 * u * (1 - v) := mul_nonneg (by positivity) (sub_nonneg.mpr hv1.le)
    have h2 : 0 ≤ 2 * v * (1 - u) := mul_nonneg (by positivity) (sub_nonneg.mpr hu1.le)
    have hm_hi_eq : v + u - 2 * v * u = m_hi := by dsimp [m_hi]; ring
    have hUV := coupling_pencilUV_pos hv0 hv1 le_rfl hu0.le hu1.le (by linarith) (by linarith)
      hm_hi_pos (by simp [abs_le]; constructor <;> linarith) (by simp [m_hi]) hq0 hq2
    have hpc := @partialCorr_eq_pencilChi (Fin 4) inst.toPseudoMetricSpace 0 1 2 3 qstar
      hq0.ne' (by simpa [inst, hm_hi_eq] using hm_hi_pos)
      (by simpa [inst, hm_hi_eq] using hUV.1.le)
      (by simpa [inst, hm_hi_eq] using hUV.2.le)
    rw [hpc] at hdg
    simpa [inst, hm_hi_eq] using hdg
  have hneg : pencilChi (v ^ qstar) ((1 - v) ^ qstar) (u ^ qstar) ((1 - u) ^ qstar) 1
      (m ^ qstar) < 0 := by rw [heq]; norm_num
  by_cases huv : u = v
  · rw [huv] at heq hneg hhi_bd
    obtain ⟨ht1, _, hlt⟩ := coalescing_doubleGeodesic_tendsto hv0 hv1 hq1 hq3
    rw [kappaQ_qstar] at hlt
    have hev : ∀ᶠ R in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        -(1 / 2 : ℝ) <
          pencilChi (v ^ qstar) ((1 - v) ^ qstar) (v ^ qstar) ((1 - v) ^ qstar) 1 R :=
      ht1.eventually (Ioi_mem_nhds hlt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_prop⟩ := hev
    set rMin := min (m ^ qstar / 2) (δ / 2)
    have hrMin_pos : 0 < rMin := lt_min (half_pos (Real.rpow_pos_of_pos hm0 qstar)) (half_pos hδ)
    have hrMin_lt_m : rMin < m ^ qstar :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self (Real.rpow_pos_of_pos hm0 qstar))
    have hm_lt_hi : m ^ qstar < m_hi ^ qstar := Real.rpow_lt_rpow hm0.le hm_lt hq0
    have hlo_bd : -(1 / 2 : ℝ) <
        pencilChi (v ^ qstar) ((1 - v) ^ qstar) (v ^ qstar) ((1 - v) ^ qstar) 1 rMin := by
      have hd : dist rMin 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hrMin_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
      exact hδ_prop hd hrMin_pos
    have hUV := coupling_pencilUV_Icc hv0 hv1 le_rfl hv0.le hv1.le (by linarith) (by linarith)
      hrMin_pos (by simp [Real.zero_rpow hq0.ne', hrMin_pos.le]) hq0 hq2
    have hUV' : ∀ R ∈ Set.Icc rMin (m_hi ^ qstar),
        0 < pencilU (v ^ qstar) (v ^ qstar) R ∧
          0 < pencilV ((1 - v) ^ qstar) ((1 - v) ^ qstar) R := by
      simpa [m_hi, huv] using hUV
    have hstrict := endpoint_principle_strict_interior hrMin_pos
      (lt_trans hrMin_lt_m hm_lt_hi) hUV' ⟨hrMin_lt_m, hm_lt_hi⟩ hneg
    linarith [le_min hlo_bd.le hhi_bd]
  · set m_lo := |u - v|
    have hm_lo_pos : 0 < m_lo := abs_pos.mpr (sub_ne_zero.mpr huv)
    have hlo_gt : -(1 / 2 : ℝ) <
        pencilChi (v ^ qstar) ((1 - v) ^ qstar) (u ^ qstar) ((1 - u) ^ qstar) 1
          (m_lo ^ qstar) := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · have hval : m_lo = v - u := (abs_of_neg (sub_neg.mpr hlt)).trans (by ring)
        have hlb := line_pencilChi_bounds hu0 (sub_pos.mpr hlt) (sub_pos.mpr hv1) hq1 hq3
        rw [show u + (v - u) = v by ring, show v - u + (1 - v) = 1 - u by ring,
          show v + (1 - v) = 1 by ring, Real.one_rpow] at hlb
        rw [hval]
        exact lt_of_lt_of_le line_const_qstar_gt_neg_half hlb.2.2.1
      · have hval : m_lo = u - v := abs_of_pos (sub_pos.mpr hgt)
        have hlb := line_pencilChi_bounds (sub_pos.mpr hu1) (sub_pos.mpr hgt) hv0 hq1 hq3
        rw [show 1 - u + (u - v) = 1 - v by ring, show u - v + v = u by ring,
          show 1 - v + v = 1 by ring, Real.one_rpow] at hlb
        rw [pencilChi_swap, hval]
        exact lt_of_lt_of_le line_const_qstar_gt_neg_half hlb.2.2.1
    rcases eq_or_lt_of_le hm1 with hmeq | hmlt
    · rw [← hmeq] at heq; linarith
    · have hr_pos : 0 < m_lo ^ qstar := Real.rpow_pos_of_pos hm_lo_pos qstar
      have hr_lt_m : m_lo ^ qstar < m ^ qstar := Real.rpow_lt_rpow hm_lo_pos.le hmlt hq0
      have hm_lt_hi : m ^ qstar < m_hi ^ qstar := Real.rpow_lt_rpow hm0.le hm_lt hq0
      have hUV := coupling_pencilUV_Icc hv0 hv1 le_rfl hu0.le hu1.le (by linarith) (by linarith)
        hr_pos (by simp [m_lo]) hq0 hq2
      have hstrict := endpoint_principle_strict_interior hr_pos (lt_trans hr_lt_m hm_lt_hi)
        (by simpa [m_hi] using hUV) ⟨hr_lt_m, hm_lt_hi⟩ hneg
      linarith [le_min hlo_gt.le hhi_bd]

/-! ### Main geodesic-insertion theorems (`thm:geodesic-insertion`, `thm:geodesic-section`) -/

/-- The balanced crossing face `(1 / 2, 1 / 2)` satisfies the geodesic condition
`d(0, 1) = d(0, 2) + d(2, 1)` and attains `χ_q = -κ_q` for all `1 ≤ q ≤ log_2 3`. -/
theorem crossingFace_half_partialCorr_eq_neg_kappaQ {q : ℝ} (hq1 : 1 ≤ q)
    (hq3 : q ≤ Real.logb 2 3) :
    let inst := crossingFaceMetricSpace (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    @dist (Fin 4) inst.toDist 0 1 =
        @dist (Fin 4) inst.toDist 0 2 + @dist (Fin 4) inst.toDist 2 1 ∧
      @partialCorr (Fin 4) (@dist (Fin 4) inst.toDist) q 0 1 2 3 = -kappaQ q := by
  intro inst
  have hgeoP : @dist (Fin 4) inst.toDist 0 1 =
      @dist (Fin 4) inst.toDist 0 2 + @dist (Fin 4) inst.toDist 2 1 := by
    simp [inst]
  have hgeoO : @dist (Fin 4) inst.toDist 0 1 =
      @dist (Fin 4) inst.toDist 0 3 + @dist (Fin 4) inst.toDist 3 1 := by
    simp [inst]
  have hptol : @dist (Fin 4) inst.toDist 0 1 * @dist (Fin 4) inst.toDist 2 3 =
      @dist (Fin 4) inst.toDist 0 2 * @dist (Fin 4) inst.toDist 1 3 +
        @dist (Fin 4) inst.toDist 0 3 * @dist (Fin 4) inst.toDist 2 1 := by
    simp [inst]; norm_num
  have hdg := (@double_geodesic_partialCorr (Fin 4) inst 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hgeoP hgeoO hptol q hq1 hq3).2.mpr ⟨by simp [inst]; norm_num, by simp [inst]; norm_num⟩
  exact ⟨hgeoP, hdg⟩

/-- Rigidity at `q = q_*` on the complete double-geodesic face (`thm:full-double-geodesic`,
`thm:geodesic-insertion`): equality `-1 / 2` forces both midpoints and Ptolemy equality. -/
theorem fullDoubleGeodesic_qstar_eq_neg_half_imp {X : Type*} [MetricSpace X]
    [Metric.IsPtolemaic X] {A B P O : X} (hAB : A ≠ B) (hAP : A ≠ P) (hAO : A ≠ O)
    (hBP : B ≠ P) (hBO : B ≠ O) (hPO : P ≠ O)
    (hgeoP : dist A B = dist A P + dist P B)
    (hgeoO : dist A B = dist A O + dist O B)
    (heq : partialCorr dist qstar A B P O = -(1 / 2 : ℝ)) :
    dist A P = dist P B ∧ dist A O = dist O B ∧
      dist A B * dist P O = dist A P * dist B O + dist A O * dist P B := by
  obtain ⟨v, τ, u, m, hv0, hv1, _, hu0, hu1, hm1, hm2, hτu, hτ1u, hτm,
      hAP', hPB', hOA', hOB', hOP', hpc⟩ :=
    exists_couplingParams hAB hAP hAO hBP hBO hPO hgeoP
  have hs : 0 < dist A B := dist_pos.mpr hAB
  have hτ0 : τ = 0 := by
    have hsum : dist A B * 1 = dist A B * (1 + 2 * τ) := by
      calc dist A B * 1 = dist A O + dist O B := by rw [mul_one, hgeoO]
        _ = dist O A + dist O B := by rw [dist_comm A O]
        _ = dist A B * (1 + 2 * τ) := by rw [hOA', hOB']; ring
    linarith [mul_left_cancel₀ hs.ne' hsum]
  simp only [hτ0, zero_add] at hτu hτ1u hτm hOA' hOB' hOP'
  have hu1' : u < 1 := by linarith
  have hq0 : 0 < qstar := lt_trans zero_lt_one one_lt_qstar
  have hq2 : qstar < 2 := lt_trans qstar_lt_log2_three log2_three_lt_two
  have hpc' := hpc qstar hq0 hq2
  simp only [heq, hτ0, zero_add] at hpc'
  have hm_eq := fullDoubleGeodesic_pencilChi_qstar_eq_neg_half_imp hv0 hv1 hτu hu1' hτm hm1 hm2
    hpc'.symm
  have hm_mul : dist A B ^ 2 * m = dist A B ^ 2 * (u + v - 2 * u * v) :=
    congrArg (dist A B ^ 2 * ·) hm_eq
  have hptol : dist A B * dist P O = dist A P * dist B O + dist A O * dist P B := by
    rw [dist_comm P O, dist_comm B O]
    have h1 : dist A B ^ 2 * m = dist A B * dist O P := by rw [hOP']; ring
    have h2 : dist A B ^ 2 * (u + v - 2 * u * v) =
        dist A P * dist O B + dist A O * dist P B := by
      rw [dist_comm A O, hAP', hPB', hOA', hOB']; ring
    rw [h1, h2] at hm_mul
    exact hm_mul
  obtain ⟨hmidP, hmidO⟩ :=
    (crossing_qstar_boundary hAB hAP hAO hBP hBO hPO hgeoP hgeoO hptol).2.mp heq
  exact ⟨hmidP, hmidO, hptol⟩

private lemma coupling_tau_pos_lo_bounds {v τ u q : ℝ}
    (hv0 : 0 < v) (hv1 : v < 1) (hτ : 0 < τ) (hu0 : 0 < u) (hu1 : u < 1)
    (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) :
    let m_lo := |u - v|;
    -kappaQ q ≤ pencilChi (v ^ q) ((1 - v) ^ q) ((τ + u) ^ q) ((τ + 1 - u) ^ q) 1
        ((τ + m_lo) ^ q) ∧
      (q = qstar → -(1 / 2 : ℝ) < pencilChi (v ^ q) ((1 - v) ^ q) ((τ + u) ^ q)
        ((τ + 1 - u) ^ q) 1 ((τ + m_lo) ^ q)) := by
  intro m_lo
  have hτu : 0 < τ + u := add_pos hτ hu0
  have hτ1u : 0 < τ + 1 - u := by linarith
  have hτlo : 0 < τ + m_lo := add_pos_of_pos_of_nonneg hτ (abs_nonneg _)
  rcases le_total u v with huv | hvu
  · have hml : m_lo = v - u := (abs_of_nonpos (by linarith)).trans (by ring)
    set c := τ + (v - u)
    have hc : 0 < c := by simpa [c, ← hml] using hτlo
    have hlo : |v - c| ≤ τ + u := abs_le.mpr ⟨by simp [c]; linarith, by simp [c]; linarith⟩
    have hhi : τ + u ≤ v + c := by simp [c]; linarith
    have hcb : c + (1 - v) = τ + 1 - u := by simp [c]; ring
    have hxb : v + (1 - v) = 1 := by ring
    refine ⟨?_, fun hq ↦ ?_⟩
    · have hseg := (sharedSegment_pencilChi_bounds hv0 (sub_pos.mpr hv1) hc hτu hlo hhi hq1
        hq3).2.2.1
      rw [hcb, hxb, Real.one_rpow] at hseg
      rwa [hml]
    · subst hq
      have hseg := sharedSegment_pencilChi_qstar_gt_neg_half hv0 (sub_pos.mpr hv1) hc hτu hlo hhi
      rw [hcb, hxb, Real.one_rpow] at hseg
      rwa [hml]
  · have hml : m_lo = u - v := abs_of_nonneg (by linarith)
    set c := τ + (u - v)
    have hc : 0 < c := by simpa [c, ← hml] using hτlo
    have hlo : |(1 - v) - c| ≤ τ + 1 - u :=
      abs_le.mpr ⟨by simp [c]; linarith, by simp [c]; linarith⟩
    have hhi : τ + 1 - u ≤ (1 - v) + c := by simp [c]; linarith
    have hcb : c + v = τ + u := by simp [c]; ring
    have hxb : (1 - v) + v = 1 := by ring
    refine ⟨?_, fun hq ↦ ?_⟩
    · have hseg := (sharedSegment_pencilChi_bounds (sub_pos.mpr hv1) hv0 hc hτ1u hlo hhi hq1
        hq3).2.2.1
      rw [hcb, hxb, Real.one_rpow] at hseg
      rwa [pencilChi_swap, hml]
    · subst hq
      have hseg := sharedSegment_pencilChi_qstar_gt_neg_half (sub_pos.mpr hv1) hv0 hc hτ1u hlo hhi
      rw [hcb, hxb, Real.one_rpow] at hseg
      rwa [pencilChi_swap, hml]

private lemma coupling_tau_pos_hi_bounds {v τ u q : ℝ}
    (hv0 : 0 < v) (hv1 : v < 1) (hτ : 0 < τ) (hu0 : 0 < u) (hu1 : u < 1)
    (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) :
    let m_hi := u + v - 2 * u * v;
    -kappaQ q ≤ pencilChi (v ^ q) ((1 - v) ^ q) ((τ + u) ^ q) ((τ + 1 - u) ^ q) 1
        ((τ + m_hi) ^ q) ∧
      (q = qstar → -(1 / 2 : ℝ) < pencilChi (v ^ q) ((1 - v) ^ q) ((τ + u) ^ q)
        ((τ + 1 - u) ^ q) 1 ((τ + m_hi) ^ q)) := by
  intro m_hi
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hq2 : q < 2 := lt_of_le_of_lt hq3 log2_three_lt_two
  have hτu : 0 < τ + u := add_pos hτ hu0
  have hτ1u : 0 < τ + 1 - u := by linarith
  have hm1_hi : |u - v| ≤ m_hi := by
    have h1 : 0 ≤ 2 * u * (1 - v) := mul_nonneg (by positivity) (sub_pos.mpr hv1).le
    have h2 : 0 ≤ 2 * v * (1 - u) := mul_nonneg (by positivity) (sub_pos.mpr hu1).le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hm_hi_pos : 0 < m_hi := by
    have h1 : 0 < u * (1 - v) := mul_pos hu0 (sub_pos.mpr hv1)
    have h2 : 0 < v * (1 - u) := mul_pos hv0 (sub_pos.mpr hu1)
    dsimp [m_hi]; linarith
  have hτhi : 0 < τ + m_hi := add_pos hτ hm_hi_pos
  let inst := couplingMetricSpace v τ u m_hi hv0 hv1 hτ.le hu0.le hu1.le hm1_hi le_rfl
    hτu hτ1u hτhi
  have hpt_inst : @Metric.IsPtolemaic (Fin 4) inst.toPseudoMetricSpace :=
    couplingPseudoMetricSpace_isPtolemaic v τ u m_hi hv0.le hv1.le hτ.le hu0.le hu1.le
      hm1_hi le_rfl
  have hgeoP : @dist (Fin 4) inst.toDist 0 2 =
      @dist (Fin 4) inst.toDist 0 1 + @dist (Fin 4) inst.toDist 1 2 := by
    simp [inst]
  have hptol : @dist (Fin 4) inst.toDist 0 2 * @dist (Fin 4) inst.toDist 3 1 =
      @dist (Fin 4) inst.toDist 0 1 * @dist (Fin 4) inst.toDist 3 2 +
        @dist (Fin 4) inst.toDist 3 0 * @dist (Fin 4) inst.toDist 1 2 := by
    simp [inst, m_hi]; ring
  have hinv := @ptolemyInversion_partialCorr_and_geodesics (Fin 4) inst hpt_inst
    0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hgeoP hptol q hq0 hq2
  have hpc_hi := couplingMetricSpace_partialCorr hv0 hv1 hτ.le hu0.le hu1.le hm1_hi le_rfl
    hτu hτ1u hτhi hq0 hq2
  let instInv := @Metric.instMetricSpacePtolemyInversion (Fin 4) inst hpt_inst 1
  let hptInv := @Metric.instIsPtolemaicPtolemyInversion (Fin 4) inst hpt_inst 1
  have hbd := @fullDoubleGeodesic_partialCorr_bounds (Metric.PtolemyInversion (Fin 4) 1)
    instInv hptInv (Metric.PtolemyInversion.of 0) (Metric.PtolemyInversion.of 2)
    (Metric.PtolemyInversion.of 1) (Metric.PtolemyInversion.of 3)
    (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
    (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
    hinv.2.2.1 hinv.2.2.2 q hq1 hq3
  have hinv_eq : @partialCorr (Metric.PtolemyInversion (Fin 4) 1) (@dist _ instInv.toDist) q
      (Metric.PtolemyInversion.of 0) (Metric.PtolemyInversion.of 2)
      (Metric.PtolemyInversion.of 1) (Metric.PtolemyInversion.of 3) =
      @partialCorr (Fin 4) (@dist (Fin 4) inst.toDist) q 0 2 1 3 := hinv.2.1
  have hge : -kappaQ q ≤ pencilChi (v ^ q) ((1 - v) ^ q) ((τ + u) ^ q) ((τ + 1 - u) ^ q) 1
      ((τ + m_hi) ^ q) := by
    linarith [hbd.1, hinv_eq, hpc_hi]
  refine ⟨hge, fun hq ↦ ?_⟩
  subst hq
  rw [kappaQ_qstar] at hge
  refine lt_of_le_of_ne hge fun h_eq ↦ ?_
  have hpc_inv : @partialCorr (Metric.PtolemyInversion (Fin 4) 1) (@dist _ instInv.toDist) qstar
      (Metric.PtolemyInversion.of 0) (Metric.PtolemyInversion.of 2)
      (Metric.PtolemyInversion.of 1) (Metric.PtolemyInversion.of 3) = -(1 / 2 : ℝ) := by
    have heq1 := hinv.2.1
    rw [hpc_hi] at heq1
    exact heq1.trans h_eq.symm
  have himp := @fullDoubleGeodesic_qstar_eq_neg_half_imp (Metric.PtolemyInversion (Fin 4) 1)
    instInv hptInv (Metric.PtolemyInversion.of 0) (Metric.PtolemyInversion.of 2)
    (Metric.PtolemyInversion.of 1) (Metric.PtolemyInversion.of 3)
    (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
    (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
    hinv.2.2.1 hinv.2.2.2 hpc_inv
  have hptol_inv := himp.2.2
  simp only [instInv, Metric.dist_ptolemyInversion,
    Metric.ptolemyInversionDist_of_ne, Metric.ptolemyInversionDist_base_left,
    Metric.ptolemyInversionDist_base_right, ne_eq, Fin.reduceEq, not_false_eq_true,
    inst, couplingMetricSpace_dist, couplingDist_zero_two, couplingDist_zero_one,
    couplingDist_two_one, couplingDist_two_three, couplingDist_zero_three,
    couplingDist_one_two, couplingDist_one_three, couplingDist_three_one, one_div] at hptol_inv
  have hv_ne : v ≠ 0 := hv0.ne'
  have h1v_ne : 1 - v ≠ 0 := (sub_pos.mpr hv1).ne'
  have hτhi_ne : τ + m_hi ≠ 0 := hτhi.ne'
  field_simp [hv_ne, h1v_ne, hτhi_ne] at hptol_inv
  nlinarith

/-- Sharp normalized coupling-chamber correlation bounds and `q = q_*` equality characterization
(`thm:geodesic-insertion` / `thm:geodesic-section`). -/
theorem geodesicInsertion_pencilChi_bounds_and_qstar_eq {v τ u m q : ℝ}
    (hv0 : 0 < v) (hv1 : v < 1) (hτ : 0 ≤ τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm1 : |u - v| ≤ m) (hm2 : m ≤ u + v - 2 * u * v)
    (hτu : 0 < τ + u) (hτ1u : 0 < τ + 1 - u) (hτm : 0 < τ + m)
    (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) :
    -kappaQ q ≤
        pencilChi (v ^ q) ((1 - v) ^ q) ((τ + u) ^ q) ((τ + 1 - u) ^ q) 1 ((τ + m) ^ q) ∧
      pencilChi (v ^ q) ((1 - v) ^ q) ((τ + u) ^ q) ((τ + 1 - u) ^ q) 1 ((τ + m) ^ q) ≤
        lambdaQ q ∧
      (q = qstar →
        pencilChi (v ^ q) ((1 - v) ^ q) ((τ + u) ^ q) ((τ + 1 - u) ^ q) 1 ((τ + m) ^ q) =
          -(1 / 2 : ℝ) →
        τ = 0 ∧ u = 1 / 2 ∧ v = 1 / 2 ∧ m = 1 / 2) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hq2 : q < 2 := lt_of_le_of_lt hq3 log2_three_lt_two
  set pc := pencilChi (v ^ q) ((1 - v) ^ q) ((τ + u) ^ q) ((τ + 1 - u) ^ q) 1 ((τ + m) ^ q)
  have hup : pc ≤ lambdaQ q := by
    rcases le_or_gt pc 0 with hle | hpos
    · exact le_trans hle (lambdaQ_nonneg hq1 hq3)
    · let inst := couplingMetricSpace v τ u m hv0 hv1 hτ hu0 hu1 hm1 hm2 hτu hτ1u hτm
      have hpc := couplingMetricSpace_partialCorr hv0 hv1 hτ hu0 hu1 hm1 hm2 hτu hτ1u hτm
        hq0 hq2
      have hgeoP : @dist (Fin 4) inst.toDist 0 2 =
          @dist (Fin 4) inst.toDist 0 1 + @dist (Fin 4) inst.toDist 1 2 := by
        simp [inst]
      have hpos' : 0 < @partialCorr (Fin 4) (@dist (Fin 4) inst.toDist) q 0 2 1 3 := by
        simpa [hpc] using hpos
      have hle := @positiveToLine_partialCorr_le (Fin 4) inst 0 2 1 3
        (by decide) (by decide) (by decide) (by decide) (by decide) hgeoP q hq1 hq3 hpos'
      simpa [hpc] using hle
  refine ⟨?_, hup, ?_⟩
  · rcases eq_or_lt_of_le hu0 with rfl | hu0'
    · have hτ_pos : 0 < τ := by linarith
      have hm_eq : m = v := by
        have : |0 - v| = v := by rw [zero_sub, abs_neg, abs_of_pos hv0]
        linarith
      have hlb := line_pencilChi_bounds_OAPB hτ_pos hv0 (sub_pos.mpr hv1) hq1 hq3
      rw [show τ + v + (1 - v) = τ + 1 by ring, show v + (1 - v) = 1 by ring,
        Real.one_rpow] at hlb
      exact neg_kappaQ_le_of_line_bound hq1 hq3 (by simpa [pc, hm_eq] using hlb.2.2.1)
    · rcases eq_or_lt_of_le hu1 with rfl | hu1'
      · have hτ_pos : 0 < τ := by linarith
        have hm_eq : m = 1 - v := by
          have : |1 - v| = 1 - v := abs_of_pos (sub_pos.mpr hv1)
          linarith
        have hlb := line_pencilChi_bounds_OAPB hτ_pos (sub_pos.mpr hv1) hv0 hq1 hq3
        rw [show τ + (1 - v) + v = τ + 1 by ring, show 1 - v + v = 1 by ring,
          Real.one_rpow] at hlb
        have hbd := neg_kappaQ_le_of_line_bound hq1 hq3 hlb.2.2.1
        rw [← pencilChi_swap] at hbd
        simpa [pc, hm_eq] using hbd
      · rcases eq_or_lt_of_le hτ with rfl | hτ_pos
        · simp only [pc, zero_add]
          exact fullDoubleGeodesic_pencilChi_lower_bound hv0 hv1 hu0' hu1' (by linarith) hm1 hm2
            hq1 hq3
        · by_cases hnonneg : 0 ≤ pc
          · exact le_trans (neg_nonpos.mpr (kappaQ_nonneg hq1)) hnonneg
          have hneg : pc < 0 := lt_of_not_ge hnonneg
          set m_lo := |u - v|
          set m_hi := u + v - 2 * u * v
          have hm_lo_lt : m_lo < m_hi := by
            by_cases huv : u ≤ v
            · have : 0 < 2 * u * (1 - v) := mul_pos (by positivity) (sub_pos.mpr hv1)
              have : m_lo = v - u := (abs_of_nonpos (by linarith)).trans (by ring)
              linarith
            · have : 0 < 2 * v * (1 - u) := mul_pos (by positivity) (sub_pos.mpr hu1')
              have : m_lo = u - v := abs_of_nonneg (by linarith)
              linarith
          have hτlo : 0 < τ + m_lo := add_pos_of_pos_of_nonneg hτ_pos (abs_nonneg _)
          have hlo_bd := (coupling_tau_pos_lo_bounds hv0 hv1 hτ_pos hu0' hu1' hq1 hq3).1
          have hhi_bd := (coupling_tau_pos_hi_bounds hv0 hv1 hτ_pos hu0' hu1' hq1 hq3).1
          have hr_pos : 0 < (τ + m_lo) ^ q := Real.rpow_pos_of_pos hτlo q
          have hr_lt : (τ + m_lo) ^ q < (τ + m_hi) ^ q :=
            Real.rpow_lt_rpow hτlo.le (by linarith) hq0
          have hm_mem : (τ + m) ^ q ∈ Set.Icc ((τ + m_lo) ^ q) ((τ + m_hi) ^ q) :=
            ⟨Real.rpow_le_rpow hτlo.le (by linarith) hq0.le,
              Real.rpow_le_rpow hτm.le (by linarith) hq0.le⟩
          have hUV := coupling_pencilUV_Icc hv0 hv1 hτ hu0 hu1 hτu hτ1u hr_pos le_rfl hq0 hq2
          exact le_trans (le_min hlo_bd hhi_bd)
            (endpoint_principle_min_attained hr_pos hr_lt hUV hm_mem hneg)
  · rintro rfl heq
    rcases eq_or_lt_of_le hu0 with rfl | hu0'
    · have hτ_pos : 0 < τ := by linarith
      have hm_eq : m = v := by
        have : |0 - v| = v := by rw [zero_sub, abs_neg, abs_of_pos hv0]
        linarith
      have hlb := line_pencilChi_bounds_OAPB hτ_pos hv0 (sub_pos.mpr hv1) one_lt_qstar.le
        qstar_lt_log2_three.le
      rw [show τ + v + (1 - v) = τ + 1 by ring, show v + (1 - v) = 1 by ring,
        Real.one_rpow] at hlb
      have hlt := lt_of_lt_of_le line_const_qstar_gt_neg_half hlb.2.2.1
      exfalso; dsimp only [pc] at heq
      simp only [add_zero, sub_zero, hm_eq] at heq; linarith
    · rcases eq_or_lt_of_le hu1 with rfl | hu1'
      · have hτ_pos : 0 < τ := by linarith
        have hm_eq : m = 1 - v := by
          have : |1 - v| = 1 - v := abs_of_pos (sub_pos.mpr hv1)
          linarith
        have hlb := line_pencilChi_bounds_OAPB hτ_pos (sub_pos.mpr hv1) hv0 one_lt_qstar.le
          qstar_lt_log2_three.le
        rw [show τ + (1 - v) + v = τ + 1 by ring, show 1 - v + v = 1 by ring,
          Real.one_rpow] at hlb
        have hlt := lt_of_lt_of_le line_const_qstar_gt_neg_half hlb.2.2.1
        rw [← pencilChi_swap] at hlt
        exfalso; dsimp only [pc] at heq
        simp only [show τ + 1 - 1 = τ by ring, hm_eq] at heq; linarith
      · rcases eq_or_lt_of_le hτ with rfl | hτ_pos
        · simp only [pc, zero_add] at heq
          have hm_hi : m = u + v - 2 * u * v :=
            fullDoubleGeodesic_pencilChi_qstar_eq_neg_half_imp hv0 hv1 hu0' hu1' (by linarith)
              hm1 hm2 heq
          let inst := crossingFaceMetricSpace v u hv0 hv1 hu0' hu1'
          have hm_hi_pos : 0 < v + u - 2 * v * u := by linarith
          have h1 : 0 ≤ 2 * u * (1 - v) := mul_nonneg (by positivity) (sub_nonneg.mpr hv1.le)
          have h2 : 0 ≤ 2 * v * (1 - u) := mul_nonneg (by positivity) (sub_nonneg.mpr hu1'.le)
          have hUV := coupling_pencilUV_pos hv0 hv1 le_rfl hu0 hu1 (by linarith) (by linarith)
            hm_hi_pos (by simp [abs_le]; constructor <;> linarith) (by simp; linarith) hq0 hq2
          have hpc : @partialCorr (Fin 4) (@dist (Fin 4) inst.toDist) qstar 0 1 2 3 =
              pencilChi (v ^ qstar) ((1 - v) ^ qstar) (u ^ qstar) ((1 - u) ^ qstar) 1
                ((u + v - 2 * u * v) ^ qstar) := by
            rw [@partialCorr_eq_pencilChi (Fin 4) inst.toPseudoMetricSpace 0 1 2 3 qstar
              hq0.ne' (by simpa [inst] using hm_hi_pos)
              (by simpa [inst] using hUV.1.le) (by simpa [inst] using hUV.2.le)]
            simp [inst, show v + u - 2 * v * u = u + v - 2 * u * v by ring]
          have hcb := (@crossing_qstar_boundary (Fin 4) inst 0 1 2 3
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by simp [inst]) (by simp [inst]) (by simp [inst]; ring)).2.mp
            (hpc.trans (hm_hi ▸ heq))
          simp only [inst, crossingFaceMetricSpace_dist, crossingFaceDist_zero_two,
            crossingFaceDist_two_one, crossingFaceDist_zero_three,
            crossingFaceDist_three_one] at hcb
          have hv_half : v = 1 / 2 := by linarith [hcb.1]
          have hu_half : u = 1 / 2 := by linarith [hcb.2]
          exact ⟨rfl, hu_half, hv_half, by rw [hm_hi, hu_half, hv_half]; norm_num⟩
        · exfalso
          set m_lo := |u - v|
          set m_hi := u + v - 2 * u * v
          have hτlo : 0 < τ + m_lo := add_pos_of_pos_of_nonneg hτ_pos (abs_nonneg _)
          have hlo_gt := (coupling_tau_pos_lo_bounds hv0 hv1 hτ_pos hu0' hu1' hq1 hq3).2 rfl
          have hhi_gt := (coupling_tau_pos_hi_bounds hv0 hv1 hτ_pos hu0' hu1' hq1 hq3).2 rfl
          dsimp only [pc] at heq
          rcases eq_or_lt_of_le hm1 with hm_eq_lo | hm_gt_lo
          · rw [← hm_eq_lo] at heq; linarith
          rcases eq_or_lt_of_le hm2 with hm_eq_hi | hm_lt_hi
          · rw [hm_eq_hi] at heq; linarith
          have hr_pos : 0 < (τ + m_lo) ^ qstar := Real.rpow_pos_of_pos hτlo qstar
          have hr_lt_m : (τ + m_lo) ^ qstar < (τ + m) ^ qstar :=
            Real.rpow_lt_rpow hτlo.le (by linarith) hq0
          have hm_lt_hi' : (τ + m) ^ qstar < (τ + m_hi) ^ qstar :=
            Real.rpow_lt_rpow hτm.le (by linarith) hq0
          have hUV := coupling_pencilUV_Icc hv0 hv1 hτ hu0 hu1 hτu hτ1u hr_pos le_rfl hq0 hq2
          have hstrict := endpoint_principle_strict_interior hr_pos (lt_trans hr_lt_m hm_lt_hi')
            hUV ⟨hr_lt_m, hm_lt_hi'⟩ (by rw [heq]; norm_num)
          linarith [lt_min hlo_gt hhi_gt]

/-- Partial correlation for a geodesic insertion (`thm:geodesic-insertion`,
`thm:geodesic-section`): for any four distinct points `A, P, B, O` in a Ptolemaic metric space
with `d(A, B) = d(A, P) + d(P, B)` and `1 ≤ q ≤ log_2 3`, `-κ_q ≤ χ_q(A, B | P; O) ≤ λ_q`. -/
theorem geodesicInsertion_partialCorr_bounds {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X]
    {A B P O : X} (hAB : A ≠ B) (hAP : A ≠ P) (hAO : A ≠ O)
    (hBP : B ≠ P) (hBO : B ≠ O) (hPO : P ≠ O)
    (hgeoP : dist A B = dist A P + dist P B) {q : ℝ} (hq1 : 1 ≤ q)
    (hq3 : q ≤ Real.logb 2 3) :
    -kappaQ q ≤ partialCorr dist q A B P O ∧ partialCorr dist q A B P O ≤ lambdaQ q := by
  obtain ⟨v, τ, u, m, hv0, hv1, hτ, hu0, hu1, hm1, hm2, hτu, hτ1u, hτm, _, _, _, _, _, hpc⟩ :=
    exists_couplingParams hAB hAP hAO hBP hBO hPO hgeoP
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hq2 : q < 2 := lt_of_le_of_lt hq3 log2_three_lt_two
  rw [hpc q hq0 hq2]
  have hbd := geodesicInsertion_pencilChi_bounds_and_qstar_eq hv0 hv1 hτ hu0 hu1 hm1 hm2
    hτu hτ1u hτm hq1 hq3
  exact ⟨hbd.1, hbd.2.1⟩

/-- Sharpness of the lower geodesic-insertion bound `-κ_q` for all `1 ≤ q ≤ log_2 3`
(`thm:geodesic-insertion`, `thm:geodesic-section`), witnessed by `crossingFaceMetricSpace
(1 / 2) (1 / 2)`. -/
theorem geodesicInsertion_sharp {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) :
    ∃ (X : Type) (hfin : Fintype X) (inst : MetricSpace X),
      @Metric.IsPtolemaic X inst.toPseudoMetricSpace ∧
      @Fintype.card X hfin = 4 ∧
      ∃ A B P O : X, A ≠ B ∧ A ≠ P ∧ A ≠ O ∧ B ≠ P ∧ B ≠ O ∧ P ≠ O ∧
        @dist X inst.toDist A B = @dist X inst.toDist A P + @dist X inst.toDist P B ∧
        @partialCorr X (@dist X inst.toDist) q A B P O = -kappaQ q := by
  let inst := crossingFaceMetricSpace (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hgeoP, hcorr⟩ := crossingFace_half_partialCorr_eq_neg_kappaQ hq1 hq3
  exact ⟨Fin 4, inferInstance, inst,
    crossingFace_isPtolemaic (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    Fintype.card_fin 4, 0, 1, 2, 3,
    by decide, by decide, by decide, by decide, by decide, by decide, hgeoP, hcorr⟩

/-- Geodesic-insertion correlation bounds at `q = q_* = log_2(9 / 4)` (`\eqref{eq:qstar-main}`):
`-1 / 2 ≤ χ_{q_*}(A, B | P; O) ≤ 1 / 63`. -/
theorem geodesicInsertion_qstar_bounds {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X]
    {A B P O : X} (hAB : A ≠ B) (hAP : A ≠ P) (hAO : A ≠ O)
    (hBP : B ≠ P) (hBO : B ≠ O) (hPO : P ≠ O)
    (hgeoP : dist A B = dist A P + dist P B) :
    -(1 / 2 : ℝ) ≤ partialCorr dist qstar A B P O ∧
      partialCorr dist qstar A B P O ≤ 1 / 63 := by
  have h := geodesicInsertion_partialCorr_bounds hAB hAP hAO hBP hBO hPO hgeoP
    one_lt_qstar.le qstar_lt_log2_three.le
  rwa [kappaQ_qstar, lambdaQ_qstar] at h

/-- Exact characterization of left-endpoint equality `-1 / 2` in `\eqref{eq:qstar-main}`
(`thm:geodesic-insertion`). -/
theorem geodesicInsertion_qstar_eq_neg_half_iff {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X]
    {A B P O : X} (hAB : A ≠ B) (hAP : A ≠ P) (hAO : A ≠ O)
    (hBP : B ≠ P) (hBO : B ≠ O) (hPO : P ≠ O)
    (hgeoP : dist A B = dist A P + dist P B) :
    partialCorr dist qstar A B P O = -(1 / 2 : ℝ) ↔
      dist A P = dist P B ∧ dist A O = dist O B ∧ dist A B = dist A O + dist O B ∧
        dist A B * dist P O = dist A P * dist B O + dist A O * dist P B := by
  constructor
  · intro heq
    obtain ⟨v, τ, u, m, hv0, hv1, hτ, hu0, hu1, hm1, hm2, hτu, hτ1u, hτm,
        hAP', hPB', hOA', hOB', hOP', hpc⟩ :=
      exists_couplingParams hAB hAP hAO hBP hBO hPO hgeoP
    have hq0 : 0 < qstar := lt_trans zero_lt_one one_lt_qstar
    have hq2 : qstar < 2 := lt_trans qstar_lt_log2_three log2_three_lt_two
    have heq' : pencilChi (v ^ qstar) ((1 - v) ^ qstar) ((τ + u) ^ qstar) ((τ + 1 - u) ^ qstar)
        1 ((τ + m) ^ qstar) = -(1 / 2 : ℝ) := by
      rw [← hpc qstar hq0 hq2, heq]
    obtain ⟨hτ0, hu_half, hv_half, hm_half⟩ :=
      (geodesicInsertion_pencilChi_bounds_and_qstar_eq hv0 hv1 hτ hu0 hu1 hm1 hm2
        hτu hτ1u hτm one_lt_qstar.le qstar_lt_log2_three.le).2.2 rfl heq'
    rw [hv_half] at hAP' hPB'
    rw [hτ0, hu_half] at hOA' hOB'
    rw [hτ0, hm_half] at hOP'
    rw [dist_comm O A] at hOA'
    rw [dist_comm O P] at hOP'
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [dist_comm B O, hAP', hPB', hOA', hOB', hOP']; ring
  · rintro ⟨hmidP, hmidO, hgeoO, hptol⟩
    exact (crossing_qstar_boundary hAB hAP hAO hBP hBO hPO hgeoP hgeoO hptol).2.mpr
      ⟨hmidP, hmidO⟩

/-- Metric-inversion form of the `-1 / 2` equality characterization (`thm:geodesic-insertion`):
if `χ_{q_*}(A, B | P; O) = -1 / 2`, then inverting at `P` produces a balanced crossing
double-geodesic configuration. -/
theorem geodesicInsertion_qstar_eq_neg_half_inversion {X : Type*} [MetricSpace X]
    [Metric.IsPtolemaic X] {A B P O : X} (hAB : A ≠ B) (hAP : A ≠ P) (hAO : A ≠ O)
    (hBP : B ≠ P) (hBO : B ≠ O) (hPO : P ≠ O)
    (hgeoP : dist A B = dist A P + dist P B)
    (heq : partialCorr dist qstar A B P O = -(1 / 2 : ℝ)) :
    let A' : Metric.PtolemyInversion X P := Metric.PtolemyInversion.of A
    let B' : Metric.PtolemyInversion X P := Metric.PtolemyInversion.of B
    let P' : Metric.PtolemyInversion X P := Metric.PtolemyInversion.of P
    let O' : Metric.PtolemyInversion X P := Metric.PtolemyInversion.of O
    dist A' B' = dist A' P' + dist P' B' ∧
      dist A' B' = dist A' O' + dist O' B' ∧
      dist A' B' * dist P' O' = dist A' P' * dist B' O' + dist A' O' * dist P' B' ∧
      dist A' P' = dist P' B' ∧
      dist A' O' = dist O' B' := by
  intro A' B' P' O'
  obtain ⟨_, _, _, hptol⟩ :=
    (geodesicInsertion_qstar_eq_neg_half_iff hAB hAP hAO hBP hBO hPO hgeoP).mp heq
  rw [dist_comm P O, dist_comm B O] at hptol
  have hptol' : dist A B * dist O P = dist A P * dist O B + dist O A * dist P B := by
    rw [dist_comm O A]; exact hptol
  have hq0 : 0 < qstar := lt_trans zero_lt_one one_lt_qstar
  have hq2 : qstar < 2 := lt_trans qstar_lt_log2_three log2_three_lt_two
  obtain ⟨_, hcorr', hgeoP', hgeoO'⟩ :=
    ptolemyInversion_partialCorr_and_geodesics hAB hAP hAO hBP hBO hPO hgeoP hptol' hq0 hq2
  have hne {Y Z : X} (h : Y ≠ Z) :
      Metric.PtolemyInversion.of (p := P) Y ≠ Metric.PtolemyInversion.of Z :=
    fun he ↦ h (congrArg Metric.PtolemyInversion.val he)
  obtain ⟨hmidP', hmidO', hptol_inv⟩ :=
    fullDoubleGeodesic_qstar_eq_neg_half_imp (hne hAB) (hne hAP) (hne hAO) (hne hBP)
      (hne hBO) (hne hPO) hgeoP' hgeoO' (hcorr'.trans heq)
  exact ⟨hgeoP', hgeoO', hptol_inv, hmidP', hmidO'⟩

end Papers.arxiv_2608_20606
