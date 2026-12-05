module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matvey Smirnov, "Any six points on the Riemann sphere can be split into three pairs by a triple
of disjoint discs", arXiv:2604.00351 (2026-04-01), https://arxiv.org/abs/2604.00351. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_00351.Defs
import Papers.arxiv_2604_00351.DiameterDiscs
import Papers.arxiv_2604_00351.IntersectingDiscs

/-!
# Deformed Unit Discs Avoiding Diameter Discs

Formalizes the deformed unit discs `discFPlus` and `discFMinus` tangent to `±1` and `±√3 * I`,
their membership and `closedBall 0 √3` containment properties, and the disjointness theorem
showing that any diameter disc of an approximately collinear pair outside `omegaSet` meeting the
closed unit disc avoids at least one of `discFPlus` or `discFMinus`.

## Main declarations

- `Papers.arxiv_2604_00351.discFPlus`, `Papers.arxiv_2604_00351.discFPlus_def`,
  `Papers.arxiv_2604_00351.mem_discFPlus`
- `Papers.arxiv_2604_00351.discFMinus`, `Papers.arxiv_2604_00351.discFMinus_def`,
  `Papers.arxiv_2604_00351.mem_discFMinus`
- `Papers.arxiv_2604_00351.one_mem_discFPlus`, `Papers.arxiv_2604_00351.neg_one_mem_discFPlus`
- `Papers.arxiv_2604_00351.one_mem_discFMinus`,
  `Papers.arxiv_2604_00351.neg_one_mem_discFMinus`
- `Papers.arxiv_2604_00351.discFPlus_subset_closedBall_sqrt_three`
- `Papers.arxiv_2604_00351.discFMinus_subset_closedBall_sqrt_three`
- `Papers.arxiv_2604_00351.lemDeformedUnitCircle`

## Source correspondence

Formalizes Section 5 Lemma 5.4 (`\label{lemDeformedUnitCircle}`, lines 723–760) and the boundary /
containment properties (lines 701 and 762) of `Kukumber_4.tex`
(`arXiv:2604.00351`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00351

noncomputable section

open Complex Metric Set
open scoped ComplexConjugate

/-! ### Deformed Unit Discs `discFPlus` and `discFMinus` -/

/-- Closed disc centered at `(1 / √3) * I` of radius `2 / √3`, containing `±1` and `√3 * I` on
its boundary. -/
def discFPlus : Set ℂ := Metric.closedBall (((1 / √3 : ℝ) : ℂ) * Complex.I) (2 / √3)

theorem discFPlus_def :
    discFPlus = Metric.closedBall (((1 / √3 : ℝ) : ℂ) * Complex.I) (2 / √3) := (rfl)

@[simp] theorem mem_discFPlus {z : ℂ} :
    z ∈ discFPlus ↔ ‖z - (((1 / √3 : ℝ) : ℂ) * Complex.I)‖ ≤ 2 / √3 := by
  simp [discFPlus_def, Metric.mem_closedBall, dist_eq_norm]

/-- Closed disc centered at `-(1 / √3) * I` of radius `2 / √3`, containing `±1` and `-√3 * I` on
its boundary. -/
def discFMinus : Set ℂ := Metric.closedBall (((-(1 / √3) : ℝ) : ℂ) * Complex.I) (2 / √3)

theorem discFMinus_def :
    discFMinus = Metric.closedBall (((-(1 / √3) : ℝ) : ℂ) * Complex.I) (2 / √3) := (rfl)

@[simp] theorem mem_discFMinus {z : ℂ} :
    z ∈ discFMinus ↔ ‖z - (((-(1 / √3) : ℝ) : ℂ) * Complex.I)‖ ≤ 2 / √3 := by
  simp [discFMinus_def, Metric.mem_closedBall, dist_eq_norm]

private theorem norm_pm_one_sub_im_sqrt3 (s₁ s₂ : ℝ) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
    ‖(s₁ : ℂ) - (((s₂ / √3 : ℝ) : ℂ) * Complex.I)‖ ≤ 2 / √3 := by
  have hz : (s₁ : ℂ) - (((s₂ / √3 : ℝ) : ℂ) * Complex.I) = ⟨s₁, -(s₂ / √3)⟩ := by
    apply Complex.ext <;> simp
  have hsq : ‖(s₁ : ℂ) - (((s₂ / √3 : ℝ) : ℂ) * Complex.I)‖ ^ 2 = (2 / √3) ^ 2 := by
    rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change s₁ * s₁ + (-(s₂ / √3)) * (-(s₂ / √3)) = (2 / √3) ^ 2
    rw [← sq, neg_mul_neg, ← sq, hs₁, div_pow, hs₂, Real.sq_sqrt (by norm_num), div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq.le

/-- `1` belongs to `discFPlus`. -/
theorem one_mem_discFPlus : (1 : ℂ) ∈ discFPlus := by
  rw [mem_discFPlus]
  simpa using norm_pm_one_sub_im_sqrt3 1 1 (by norm_num) (by norm_num)

/-- `-1` belongs to `discFPlus`. -/
theorem neg_one_mem_discFPlus : (-1 : ℂ) ∈ discFPlus := by
  rw [mem_discFPlus]
  simpa using norm_pm_one_sub_im_sqrt3 (-1) 1 (by norm_num) (by norm_num)

/-- `1` belongs to `discFMinus`. -/
theorem one_mem_discFMinus : (1 : ℂ) ∈ discFMinus := by
  rw [mem_discFMinus]
  simpa [neg_div] using norm_pm_one_sub_im_sqrt3 1 (-1) (by norm_num) (by norm_num)

/-- `-1` belongs to `discFMinus`. -/
theorem neg_one_mem_discFMinus : (-1 : ℂ) ∈ discFMinus := by
  rw [mem_discFMinus]
  simpa [neg_div] using norm_pm_one_sub_im_sqrt3 (-1) (-1) (by norm_num) (by norm_num)

private theorem norm_le_sqrt_three_of_sub_im_le {z : ℂ} {y : ℝ} (hy : |y| = 1 / √3)
    (hz : ‖z - ((y : ℂ) * Complex.I)‖ ≤ 2 / √3) : ‖z‖ ≤ √3 := by
  have hc : ‖(y : ℂ) * Complex.I‖ = 1 / √3 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hy, Complex.norm_I, mul_one]
  have htri : ‖z‖ ≤ ‖z - ((y : ℂ) * Complex.I)‖ + ‖(y : ℂ) * Complex.I‖ := by
    simpa [sub_add_cancel] using norm_add_le (z - ((y : ℂ) * Complex.I)) ((y : ℂ) * Complex.I)
  have hsum : 2 / √3 + 1 / √3 = √3 := by
    have h3 : √3 ≠ 0 := by positivity
    rw [← add_div, show (2 : ℝ) + 1 = √3 ^ 2 by rw [Real.sq_sqrt (by norm_num)]; norm_num]
    field_simp [h3]
  linarith

/-- `discFPlus` is contained in the closed ball of radius `√3` around `0`. -/
theorem discFPlus_subset_closedBall_sqrt_three : discFPlus ⊆ Metric.closedBall (0 : ℂ) √3 := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_sqrt_three_of_sub_im_le (abs_of_pos (by positivity)) (mem_discFPlus.mp hz)

/-- `discFMinus` is contained in the closed ball of radius `√3` around `0`. -/
theorem discFMinus_subset_closedBall_sqrt_three : discFMinus ⊆ Metric.closedBall (0 : ℂ) √3 := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  refine norm_le_sqrt_three_of_sub_im_le ?_ (mem_discFMinus.mp hz)
  rw [abs_neg, abs_of_pos (by positivity)]

/-! ### Algebraic Monotonicity and Gap Estimates -/

private def phiAux (t : ℝ) : ℝ :=
  (√(t - 1) + √(9 - t) - √(12 - 2 * √((t - 1) * (9 - t)))) / 2

private def psiAux (t : ℝ) : ℝ :=
  (5 * t - 3 - (t - 1) * √(9 - t)) / (2 * t * √3)

private theorem phiAux_mono {t₁ t₂ : ℝ} (h3 : 3 ≤ t₁) (h12 : t₁ ≤ t₂) (h5 : t₂ ≤ 5) :
    phiAux t₁ ≤ phiAux t₂ := by
  let p₁ : ℝ := √((t₁ - 1) * (9 - t₁))
  let p₂ : ℝ := √((t₂ - 1) * (9 - t₂))
  have hp_le : p₁ ≤ p₂ := by
    refine Real.sqrt_le_sqrt ?_
    have hsq : (t₂ - 5) ^ 2 ≤ (t₁ - 5) ^ 2 := by nlinarith
    linarith [show (t₁ - 1) * (9 - t₁) = 16 - (t₁ - 5) ^ 2 by ring,
      show (t₂ - 1) * (9 - t₂) = 16 - (t₂ - 5) ^ 2 by ring]
  have hsum_eq : ∀ t : ℝ, 3 ≤ t → t ≤ 5 →
      √(t - 1) + √(9 - t) = √(8 + 2 * √((t - 1) * (9 - t))) := fun t ht3 ht5 ↦ by
    have h1 : 0 ≤ t - 1 := by linarith
    have h9 : 0 ≤ 9 - t := by linarith
    have hsq : (√(t - 1) + √(9 - t)) ^ 2 = 8 + 2 * √((t - 1) * (9 - t)) := by
      rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h9, Real.sqrt_mul h1]
      ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ √(t - 1) + √(9 - t)), hsq]
  have hsum_le : √(t₁ - 1) + √(9 - t₁) ≤ √(t₂ - 1) + √(9 - t₂) := by
    rw [hsum_eq t₁ h3 (h12.trans h5), hsum_eq t₂ (h3.trans h12) h5]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrad_le : √(12 - 2 * p₂) ≤ √(12 - 2 * p₁) := Real.sqrt_le_sqrt (by linarith)
  dsimp [phiAux, p₁, p₂] at *
  linarith

private theorem psiAux_mono {t₁ t₂ : ℝ} (h3 : 3 ≤ t₁) (h12 : t₁ ≤ t₂) :
    psiAux t₁ ≤ psiAux t₂ := by
  have ht₁ : 0 < t₁ := by linarith
  have ht₂ : 0 < t₂ := by linarith
  have hs_le : √(9 - t₂) ≤ √(9 - t₁) := Real.sqrt_le_sqrt (by linarith)
  have hs3 : √(9 - t₁) ≤ 3 := by
    calc √(9 - t₁) ≤ √9 := Real.sqrt_le_sqrt (by linarith)
      _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hinv_le : 1 / t₂ ≤ 1 / t₁ := one_div_le_one_div_of_le ht₁ h12
  have h1t₂ : 0 ≤ 1 - 1 / t₂ := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) ht₂.le)
  have hdiff : 2 * √3 * (psiAux t₂ - psiAux t₁) =
      (3 - √(9 - t₁)) * (1 / t₁ - 1 / t₂) + (1 - 1 / t₂) * (√(9 - t₁) - √(9 - t₂)) := by
    dsimp [psiAux]
    have hsqrt3 : √3 ≠ 0 := by positivity
    field_simp [ht₁.ne', ht₂.ne', hsqrt3]
    ring
  have hpos_diff : 0 ≤ 2 * √3 * (psiAux t₂ - psiAux t₁) := by
    rw [hdiff]
    exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg h1t₂ (by linarith))
  have hc : 0 < 2 * √3 := by positivity
  nlinarith

private theorem sqrt3_gt_173 : (173 / 100 : ℝ) < √3 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

private theorem sqrt5_gt_223 : (223 / 100 : ℝ) < √5 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

private theorem psiAux_four_lt_phiAux_three : psiAux 4 < phiAux 3 := by
  have hs3 := sqrt3_gt_173
  have hs5 := sqrt5_gt_223
  have hpsi : psiAux 4 < 3 / 4 := by
    dsimp [psiAux]
    rw [show (9 - 4 : ℝ) = 5 by norm_num, div_lt_iff₀ (by positivity)]
    nlinarith
  have hs2 : (1414 / 1000 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs6 : (2449 / 1000 : ℝ) < √6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs12 : (3464 / 1000 : ℝ) < √12 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hrad : √(12 - 2 * √12) < 226 / 100 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
  have hphi : 4 / 5 < phiAux 3 := by
    dsimp [phiAux]
    rw [show (3 - 1 : ℝ) = 2 by norm_num, show (9 - 3 : ℝ) = 6 by norm_num,
      show (2 * 6 : ℝ) = 12 by norm_num]
    linarith
  linarith

private theorem psiAux_five_lt_phiAux_four : psiAux 5 < phiAux 4 := by
  have hs3 := sqrt3_gt_173
  have hs5 := sqrt5_gt_223
  have hpsi : psiAux 5 < 81 / 100 := by
    dsimp [psiAux]
    rw [show (9 - 5 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      div_lt_iff₀ (by positivity)]
    nlinarith
  have hs15 : (387 / 100 : ℝ) < √15 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hrad : √(12 - 2 * √15) < 207 / 100 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
  have hphi : 94 / 100 < phiAux 4 := by
    dsimp [phiAux]
    rw [show (4 - 1 : ℝ) = 3 by norm_num, show (9 - 4 : ℝ) = 5 by norm_num,
      show (3 * 5 : ℝ) = 15 by norm_num]
    linarith
  linarith

private theorem psiAux_lt_phiAux {t : ℝ} (h3 : 3 ≤ t) (h5 : t ≤ 5) : psiAux t < phiAux t := by
  rcases le_total t 4 with hle4 | hge4
  · calc psiAux t ≤ psiAux 4 := psiAux_mono h3 hle4
      _ < phiAux 3 := psiAux_four_lt_phiAux_three
      _ ≤ phiAux t := phiAux_mono (by norm_num) h3 (hle4.trans (by norm_num))
  · calc psiAux t ≤ psiAux 5 := psiAux_mono h3 h5
      _ < phiAux 4 := psiAux_five_lt_phiAux_four
      _ ≤ phiAux t := phiAux_mono (by norm_num) hge4 h5

/-! ### Conjugation Symmetry and Rotation Bounds -/

private theorem complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private theorem notMem_omegaSet_conj {z : ℂ} (hz : z ∉ omegaSet) : conj z ∉ omegaSet := by
  intro hOm; apply hz; rw [mem_omegaSet] at hOm ⊢
  rcases hOm with h1 | hm1
  · left; have heq : conj z - 1 = conj (z - 1) := by simp
    rwa [dist_eq_norm, heq, Complex.norm_conj, ← dist_eq_norm] at h1
  · right; have heq : conj z - (-1) = conj (z - (-1)) := by simp
    rwa [dist_eq_norm, heq, Complex.norm_conj, ← dist_eq_norm] at hm1

private theorem approxCollinear_conj {p q : ℂ} (h : ApproxCollinear p q) :
    ApproxCollinear (conj p) (conj q) := by
  rw [approxCollinear_def] at h ⊢; obtain ⟨b, hp, hq⟩ := h; rw [mem_halfStrip] at hp hq
  have hb' : conj (b : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  let b' : Circle := ⟨conj (b : ℂ), hb'⟩
  have hdiv : ∀ w : ℂ, conj w / (b' : ℂ) = conj (w / (b : ℂ)) := fun w ↦ by
    change conj w / conj (b : ℂ) = conj (w / (b : ℂ)); rw [← map_div₀]
  exact ⟨b', by rw [hdiv, mem_halfStrip, Complex.conj_re, Complex.conj_im, abs_neg]; exact hp,
    by rw [hdiv, mem_halfStrip, Complex.conj_re, Complex.conj_im, abs_neg]; exact hq⟩

private theorem diamDisc_conj_inter_nonempty {z₁ z₂ : ℂ}
    (h : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty) :
    (diamDisc (conj z₁) (conj z₂) ∩ Metric.closedBall (0 : ℂ) 1).Nonempty := by
  obtain ⟨w, hwD, hwB⟩ := h; refine ⟨conj w, ?_, ?_⟩
  · rw [mem_diamDisc] at hwD ⊢
    have h1 : conj w - (conj z₁ + conj z₂) / 2 = conj (w - (z₁ + z₂) / 2) := by
      rw [map_sub, map_div₀, map_add, map_ofNat]
    have h2 : conj z₁ - conj z₂ = conj (z₁ - z₂) := by simp
    rwa [h1, h2, Complex.norm_conj, Complex.norm_conj]
  · simpa [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj] using hwB

private theorem conj_mem_diamDisc {z₁ z₂ w : ℂ} (hw : w ∈ diamDisc z₁ z₂) :
    conj w ∈ diamDisc (conj z₁) (conj z₂) := by
  rw [mem_diamDisc] at hw ⊢
  have h1 : conj w - (conj z₁ + conj z₂) / 2 = conj (w - (z₁ + z₂) / 2) := by
    rw [map_sub, map_div₀, map_add, map_ofNat]
  have h2 : conj z₁ - conj z₂ = conj (z₁ - z₂) := by simp
  rwa [h1, h2, Complex.norm_conj, Complex.norm_conj]

private theorem conj_mem_discFMinus_of_mem_discFPlus {w : ℂ} (hw : w ∈ discFPlus) :
    conj w ∈ discFMinus := by
  rw [mem_discFPlus] at hw
  rw [mem_discFMinus]
  have h1 : conj w - (((-(1 / √3) : ℝ) : ℂ) * Complex.I) =
      conj (w - (((1 / √3 : ℝ) : ℂ) * Complex.I)) := by
    simp [map_sub, map_mul]
  rwa [h1, Complex.norm_conj]

private theorem re_div_circle_discFMinus_le {a : Circle} {w : ℂ} (hw : w ∈ discFMinus) :
    (w / (a : ℂ)).re ≤ (2 - (a : ℂ).im) / √3 := by
  let c₀ : ℂ := (((-(1 / √3) : ℝ) : ℂ) * Complex.I)
  have hnorm : ‖w / (a : ℂ) - c₀ / (a : ℂ)‖ ≤ 2 / √3 := by
    rw [← sub_div, norm_div, Circle.norm_coe, div_one]
    exact mem_discFMinus.mp hw
  have hre_sub : (w / (a : ℂ)).re - (c₀ / (a : ℂ)).re ≤ 2 / √3 := by
    calc (w / (a : ℂ)).re - (c₀ / (a : ℂ)).re = (w / (a : ℂ) - c₀ / (a : ℂ)).re := by simp
      _ ≤ ‖w / (a : ℂ) - c₀ / (a : ℂ)‖ := Complex.re_le_norm _
      _ ≤ 2 / √3 := hnorm
  have hc0_div : (c₀ / (a : ℂ)).re = -(a : ℂ).im / √3 := by
    have hre0 : c₀.re = 0 := by simp [c₀]
    have him0 : c₀.im = -(1 / √3) := by
      simp only [c₀, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    rw [Complex.div_re, Circle.normSq_coe, div_one, div_one, hre0, him0]
    ring
  linarith [show (2 - (a : ℂ).im) / √3 = -(a : ℂ).im / √3 + 2 / √3 by ring]

private theorem circle_im_lower_bound {z₁ : ℂ} (hz₁ : z₁ ∉ omegaSet) (him : 0 < z₁.im)
    (hr5 : ‖z₁‖ ^ 2 ≤ 5) {a : Circle} (ha : z₁ / (a : ℂ) ∈ halfStrip) :
    ((‖z₁‖ ^ 2 - 1) * √(9 - ‖z₁‖ ^ 2) - (‖z₁‖ ^ 2 - 3)) / (2 * ‖z₁‖ ^ 2) ≤ (a : ℂ).im := by
  set r : ℝ := ‖z₁‖
  have hr_sqrt3 : √3 ≤ r := sqrt_three_le_norm_of_notMem_omegaSet hz₁
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hr_sqrt3
  have hr_sq3 : 3 ≤ r ^ 2 := by
    calc (3 : ℝ) = √3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ ≤ r ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg 3) hr_pos.le).mpr hr_sqrt3
  have hre_bd : |z₁.re| ≤ (r ^ 2 - 3) / 2 := by
    rw [mem_omegaSet, not_or, not_lt, not_lt, dist_eq_norm, dist_eq_norm] at hz₁
    have h41 : 4 ≤ ‖z₁ - 1‖ ^ 2 := by nlinarith [hz₁.1]
    have h42 : 4 ≤ ‖z₁ - (-1)‖ ^ 2 := by nlinarith [hz₁.2]
    have hid1 : ‖z₁ - 1‖ ^ 2 = r ^ 2 - 2 * z₁.re + 1 := by
      rw [complex_norm_sq_eq, complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]; simp; ring
    have hid2 : ‖z₁ - (-1)‖ ^ 2 = r ^ 2 + 2 * z₁.re + 1 := by
      rw [complex_norm_sq_eq, complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]; simp; ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let u₁ : ℂ := z₁ / (r : ℂ)
  have hu₁_norm : ‖u₁‖ = 1 := by
    dsimp [u₁]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  have hu₁_sq : u₁.re ^ 2 + u₁.im ^ 2 = 1 := by
    rw [← complex_norm_sq_eq, hu₁_norm, one_pow]
  have hu₁_im_pos : 0 < u₁.im := by
    have heq : u₁.im = z₁.im / r := by simp [u₁, Complex.div_ofReal_im]
    exact heq ▸ div_pos him hr_pos
  have hu₁_re_abs : |u₁.re| ≤ (r ^ 2 - 3) / (2 * r) := by
    have heq : u₁.re = z₁.re / r := by simp [u₁, Complex.div_ofReal_re]
    rw [heq, abs_div, abs_of_pos hr_pos]
    calc |z₁.re| / r ≤ ((r ^ 2 - 3) / 2) / r := div_le_div_of_nonneg_right hre_bd hr_pos.le
      _ = (r ^ 2 - 3) / (2 * r) := by ring
  have hu₁_im_lb : √((r ^ 2 - 1) * (9 - r ^ 2)) / (2 * r) ≤ u₁.im := by
    have hre_sq : u₁.re ^ 2 ≤ ((r ^ 2 - 3) / (2 * r)) ^ 2 := by
      rw [← sq_abs u₁.re]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hu₁_re_abs
    have hid : ((r ^ 2 - 1) * (9 - r ^ 2)) / (2 * r) ^ 2 =
        1 - ((r ^ 2 - 3) / (2 * r)) ^ 2 := by
      field_simp [hr_pos.ne']; ring
    have hsq_le : ((r ^ 2 - 1) * (9 - r ^ 2)) / (2 * r) ^ 2 ≤ u₁.im ^ 2 := by linarith
    calc √((r ^ 2 - 1) * (9 - r ^ 2)) / (2 * r)
        = √(((r ^ 2 - 1) * (9 - r ^ 2)) / (2 * r) ^ 2) := by
            rw [Real.sqrt_div (by nlinarith), Real.sqrt_sq (by positivity)]
      _ ≤ √(u₁.im ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = u₁.im := Real.sqrt_sq hu₁_im_pos.le
  let c : ℂ := u₁ / (a : ℂ)
  have hz₁_eq : z₁ / (a : ℂ) = (r : ℂ) * c := by
    dsimp [c, u₁]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    field_simp [hrC, a.coe_ne_zero]
  have hc_re_nn : 0 ≤ c.re := by
    have hre := (mem_halfStrip.mp ha).1
    rw [hz₁_eq, Complex.re_ofReal_mul] at hre
    exact nonneg_of_mul_nonneg_right hre hr_pos
  have hc_im_abs : |c.im| ≤ 1 / r := by
    have him' := (mem_halfStrip.mp ha).2
    rw [hz₁_eq, Complex.im_ofReal_mul, abs_mul, abs_of_pos hr_pos] at him'
    exact (le_div_iff₀' hr_pos).mpr him'
  have hc_norm : ‖c‖ = 1 := by dsimp [c]; rw [norm_div, hu₁_norm, Circle.norm_coe, div_one]
  have hc_sq : c.re ^ 2 + c.im ^ 2 = 1 := by rw [← complex_norm_sq_eq, hc_norm, one_pow]
  have hc_re_lb : √(r ^ 2 - 1) / r ≤ c.re := by
    have him_sq : c.im ^ 2 ≤ (1 / r) ^ 2 := by
      rw [← sq_abs c.im]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hc_im_abs
    have hid : (r ^ 2 - 1) / r ^ 2 = 1 - (1 / r) ^ 2 := by field_simp [hr_pos.ne']
    have hsq_le : (r ^ 2 - 1) / r ^ 2 ≤ c.re ^ 2 := by linarith
    calc √(r ^ 2 - 1) / r = √((r ^ 2 - 1) / r ^ 2) := by
            rw [Real.sqrt_div (by linarith), Real.sqrt_sq hr_pos.le]
      _ ≤ √(c.re ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = c.re := Real.sqrt_sq hc_re_nn
  have ha_eq : (a : ℂ) = u₁ * conj c := by
    have hc_mul_conj : c * conj c = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm, one_pow, Complex.ofReal_one]
    calc (a : ℂ) = (a : ℂ) * (c * conj c) := by rw [hc_mul_conj, mul_one]
      _ = ((a : ℂ) * c) * conj c := by ring
      _ = u₁ * conj c := by dsimp [c]; rw [mul_div_cancel₀ _ a.coe_ne_zero]
  have ha_im : (a : ℂ).im = u₁.im * c.re - u₁.re * c.im := by
    rw [ha_eq]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hprod1 : ((r ^ 2 - 1) * √(9 - r ^ 2)) / (2 * r ^ 2) ≤ u₁.im * c.re := by
    have hmul : (√((r ^ 2 - 1) * (9 - r ^ 2)) / (2 * r)) * (√(r ^ 2 - 1) / r) ≤ u₁.im * c.re :=
      mul_le_mul hu₁_im_lb hc_re_lb (by positivity) hu₁_im_pos.le
    have hsqrt_id : (√((r ^ 2 - 1) * (9 - r ^ 2)) / (2 * r)) * (√(r ^ 2 - 1) / r) =
        ((r ^ 2 - 1) * √(9 - r ^ 2)) / (2 * r ^ 2) := by
      rw [Real.sqrt_mul (by linarith)]
      have hsq1 : √(r ^ 2 - 1) * √(r ^ 2 - 1) = r ^ 2 - 1 := Real.mul_self_sqrt (by linarith)
      calc (√(r ^ 2 - 1) * √(9 - r ^ 2) / (2 * r)) * (√(r ^ 2 - 1) / r)
          = (√(r ^ 2 - 1) * √(r ^ 2 - 1)) * √(9 - r ^ 2) / (2 * r ^ 2) := by ring
        _ = ((r ^ 2 - 1) * √(9 - r ^ 2)) / (2 * r ^ 2) := by rw [hsq1]
    linarith
  have hprod2 : u₁.re * c.im ≤ (r ^ 2 - 3) / (2 * r ^ 2) := by
    have hmul : |u₁.re| * |c.im| ≤ ((r ^ 2 - 3) / (2 * r)) * (1 / r) :=
      mul_le_mul hu₁_re_abs hc_im_abs (abs_nonneg _) (by positivity)
    have hid : ((r ^ 2 - 3) / (2 * r)) * (1 / r) = (r ^ 2 - 3) / (2 * r ^ 2) := by ring
    calc u₁.re * c.im ≤ |u₁.re * c.im| := le_abs_self _
      _ = |u₁.re| * |c.im| := abs_mul _ _
      _ ≤ (r ^ 2 - 3) / (2 * r ^ 2) := hid ▸ hmul
  rw [ha_im]
  calc ((r ^ 2 - 1) * √(9 - r ^ 2) - (r ^ 2 - 3)) / (2 * r ^ 2)
      = ((r ^ 2 - 1) * √(9 - r ^ 2)) / (2 * r ^ 2) - (r ^ 2 - 3) / (2 * r ^ 2) := by ring
    _ ≤ u₁.im * c.re - u₁.re * c.im := sub_le_sub hprod1 hprod2

/-! ### Main Disjointness Lemma -/

private theorem lemDeformedUnitCircle_pos_norm_le {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ omegaSet)
    (hz₂ : z₂ ∉ omegaSet) (hApprox : ApproxCollinear z₁ z₂)
    (hInter : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hNorm : ‖z₁‖ ≤ ‖z₂‖) (hSep : 2 ≤ ‖z₁ - z₂‖) (him1 : 0 < z₁.im) :
    Disjoint (diamDisc z₁ z₂) discFMinus := by
  have hr_sqrt3 : √3 ≤ ‖z₁‖ := sqrt_three_le_norm_of_notMem_omegaSet hz₁
  have hρ_sqrt3 : √3 ≤ ‖z₂‖ := sqrt_three_le_norm_of_notMem_omegaSet hz₂
  have h1_lt : 1 < ‖z₁‖ := lt_of_lt_of_le (Real.lt_sqrt_of_sq_lt (by norm_num)) hr_sqrt3
  have h2_lt : 1 < ‖z₂‖ := lt_of_lt_of_le (Real.lt_sqrt_of_sq_lt (by norm_num)) hρ_sqrt3
  have hr_le_sqrt5 : ‖z₁‖ ≤ √5 :=
    lemPropertiesOfIntersectingCirclesBasic_i hz₁ hz₂ hApprox hInter hNorm
  have hr_sq3 : 3 ≤ ‖z₁‖ ^ 2 := by
    calc (3 : ℝ) = √3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ ≤ ‖z₁‖ ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg 3) (norm_nonneg z₁)).mpr hr_sqrt3
  have hr_sq5 : ‖z₁‖ ^ 2 ≤ 5 := by
    calc ‖z₁‖ ^ 2 ≤ √5 ^ 2 := (sq_le_sq₀ (norm_nonneg z₁) (Real.sqrt_nonneg 5)).mpr hr_le_sqrt5
      _ = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨a, ha₁, ha₂, hIm⟩ := lemEqualImagPartsInStrip hApprox h1_lt h2_lt
  have ha_im := circle_im_lower_bound hz₁ him1 hr_sq5 ha₁
  rw [Set.disjoint_left]
  intro w hwD hwF
  have hre_lo : phiAux (‖z₁‖ ^ 2) ≤ (w / (a : ℂ)).re :=
    lemPropertiesOfIntersectingCirclesInvolved_re_bound hz₁ hz₂ hApprox hInter hNorm hSep
      ha₁ ha₂ hIm w hwD
  have hre_hi : (w / (a : ℂ)).re ≤ psiAux (‖z₁‖ ^ 2) := by
    have h1 := re_div_circle_discFMinus_le (a := a) hwF
    have hr_pos : 0 < ‖z₁‖ := lt_trans zero_lt_one h1_lt
    have h2 : (2 - (a : ℂ).im) / √3 ≤ psiAux (‖z₁‖ ^ 2) := by
      have hsub : 2 - (a : ℂ).im ≤
          (5 * ‖z₁‖ ^ 2 - 3 - (‖z₁‖ ^ 2 - 1) * √(9 - ‖z₁‖ ^ 2)) / (2 * ‖z₁‖ ^ 2) := by
        have hid : 2 - ((‖z₁‖ ^ 2 - 1) * √(9 - ‖z₁‖ ^ 2) - (‖z₁‖ ^ 2 - 3)) / (2 * ‖z₁‖ ^ 2) =
            (5 * ‖z₁‖ ^ 2 - 3 - (‖z₁‖ ^ 2 - 1) * √(9 - ‖z₁‖ ^ 2)) / (2 * ‖z₁‖ ^ 2) := by
          field_simp [hr_pos.ne']; ring
        linarith
      calc (2 - (a : ℂ).im) / √3
          ≤ ((5 * ‖z₁‖ ^ 2 - 3 - (‖z₁‖ ^ 2 - 1) * √(9 - ‖z₁‖ ^ 2)) / (2 * ‖z₁‖ ^ 2)) / √3 :=
            div_le_div_of_nonneg_right hsub (Real.sqrt_nonneg 3)
        _ = psiAux (‖z₁‖ ^ 2) := by dsimp [psiAux]; ring
    exact h1.trans h2
  have hgap := psiAux_lt_phiAux hr_sq3 hr_sq5
  linarith

private theorem lemDeformedUnitCircle_norm_le {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ omegaSet)
    (hz₂ : z₂ ∉ omegaSet) (hApprox : ApproxCollinear z₁ z₂)
    (hInter : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hNorm : ‖z₁‖ ≤ ‖z₂‖) (hSep : 2 ≤ ‖z₁ - z₂‖) :
    Disjoint (diamDisc z₁ z₂) discFPlus ∨ Disjoint (diamDisc z₁ z₂) discFMinus := by
  rcases lemPropertiesOfIntersectingCirclesBasic_iv hz₁ hz₂ hApprox hInter hNorm with
      ⟨him1, _⟩ | ⟨him1, _⟩
  · exact Or.inr (lemDeformedUnitCircle_pos_norm_le hz₁ hz₂ hApprox hInter hNorm hSep him1)
  · left
    have hconj_disj : Disjoint (diamDisc (conj z₁) (conj z₂)) discFMinus :=
      lemDeformedUnitCircle_pos_norm_le (notMem_omegaSet_conj hz₁) (notMem_omegaSet_conj hz₂)
        (approxCollinear_conj hApprox) (diamDisc_conj_inter_nonempty hInter)
        (by simpa [Complex.norm_conj] using hNorm)
        (by rwa [← map_sub, Complex.norm_conj]) (by simpa [Complex.conj_im] using him1)
    rw [Set.disjoint_left]
    intro w hwD hwF
    exact Set.disjoint_left.mp hconj_disj (conj_mem_diamDisc hwD)
      (conj_mem_discFMinus_of_mem_discFPlus hwF)

/-- Any diameter disc of an approximately collinear pair outside `omegaSet` at distance at least
`2` that intersects the closed unit disc is disjoint from at least one of `discFPlus` or
`discFMinus`. -/
theorem lemDeformedUnitCircle {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ omegaSet) (hz₂ : z₂ ∉ omegaSet)
    (hApprox : ApproxCollinear z₁ z₂)
    (hInter : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hSep : 2 ≤ ‖z₁ - z₂‖) :
    Disjoint (diamDisc z₁ z₂) discFPlus ∨ Disjoint (diamDisc z₁ z₂) discFMinus := by
  rcases le_total ‖z₁‖ ‖z₂‖ with hNorm | hNorm
  · exact lemDeformedUnitCircle_norm_le hz₁ hz₂ hApprox hInter hNorm hSep
  · rw [diamDisc_symm] at hInter ⊢
    rw [norm_sub_rev] at hSep
    exact lemDeformedUnitCircle_norm_le hz₂ hz₁ hApprox.symm hInter hNorm hSep

end

end Papers.arxiv_2604_00351

end
