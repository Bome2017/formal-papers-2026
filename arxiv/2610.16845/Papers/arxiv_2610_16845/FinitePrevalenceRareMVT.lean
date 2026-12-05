module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.FinitePrevalenceInterval
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential

/-!
# Rare-Signal Mean-Value Interval Certification (`Δ_R`)

Exact derivative enclosures, MVT box-margin evaluators (`checkRareLeaf`, `checkRareFloorBox`),
and soundness theorem `verifyRare_deltaRare_box` for the rare-dominant gap `Δ_R(q, τ)` in
`arXiv:2610.16845v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16845.checkRareFloorBox`: fixed-point lower check for the large-rate floor.
* `Papers.arxiv_2610_16845.checkRareLeaf`: MVT-certified box evaluator for smooth rare cells.
* `Papers.arxiv_2610_16845.verifyRare_deltaRare_box`: soundness theorem linking certificate trees
  verified by `decide` to lower bounds on `deltaRare q τ`.

## Source correspondence

* Appendix A.3 (`sec:predictive-finite-bounds`, `main.tex:930-984`) and Appendix A.5
  (`sec:predictive-certification`, `main.tex:1043-1120`) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

/-! ### Rare-Signal Interval & MVT Certification (`Δ_R`) -/

private lemma rareLowerTerm_eq_min_smooth {q τ a0 a1 : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 16) (hτ0 : 0 ≤ τ) (ha1_0 : 0 ≤ a1) (ha1_1 : a1 ≤ 1) :
    rareLowerTerm q τ a0 a1 = min (rareWeight q / 2) (rareSmoothLowerTerm q τ a0 a1) := by
  have hz := rareExpBound_le_one hq0 hq1 hτ0 ha1_0 ha1_1
  rw [rareLowerTerm_def, rareSmoothLowerTerm_def, cappedRareNoiseCoeff_def]
  rcases le_total (rareWeight q) (rareNoiseCoeff q a0) with hw | hr
  · rw [min_eq_left hw, min_eq_left (by nlinarith)]; ring
  · rw [min_eq_right hr, min_eq_right (by nlinarith)]

private lemma rareLargeRateFloor_anti {q q1 : ℝ} (hq0 : 0 ≤ q) (hqq1 : q ≤ q1)
    (hq1 : q1 ≤ 1 / 16) : rareLargeRateFloor q1 ≤ rareLargeRateFloor q := by
  have hw := rareWeight_anti_Icc hqq1 (hq1.trans (by norm_num))
  have hb := rareVar_mono_Icc hqq1 (hq1.trans (by norm_num))
  have hb0 : 0 ≤ rareVar q := by rw [rareVar_def]; nlinarith
  have hd0 : 0 < 2 * (1 + 3 * rareVar q) := by linarith
  have hd1 : 0 < 2 * (1 + 3 * rareVar q1) := by linarith
  rw [rareLargeRateFloor_def, rareLargeRateFloor_def, div_le_div_iff₀ hd1 hd0]
  exact mul_le_mul hw (by linarith) (by positivity) (rareWeight_nonneg q)

private lemma rareLargeRateFloor_le_half_weight {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 16) :
    rareLargeRateFloor q ≤ rareWeight q / 2 := by
  have hb0 : 0 ≤ rareVar q := by rw [rareVar_def]; nlinarith
  rw [rareLargeRateFloor_def]
  exact div_le_div_of_nonneg_left (rareWeight_nonneg q) zero_lt_two (by linarith)

private noncomputable def upperSBoundReal (q τ : ℝ) : ℝ :=
  ((1 - q) / (τ + 3 + q) + (rareWeight q + 1 / 400 - (1 - q) / (τ + 3 + q)) *
    Real.exp (-(4 * τ * (τ + 3 + q) / (τ + 4) ^ 2))) / 2

private lemma finiteUpperS_eq {q τ : ℝ} (hq0 : 0 ≤ q) (hτ0 : 0 ≤ τ) :
    finiteUpperS q τ = upperSBoundReal q τ := by
  rw [finiteUpperS_def, plateauS_def, alphaS_def, upperSBoundReal]
  have hd : 2 - (1 - q) * (2 / (τ + 4)) = 2 * (τ + 3 + q) / (τ + 4) := by field_simp; ring
  have hp : 2 / (τ + 4) * (1 - q) / (2 - (1 - q) * (2 / (τ + 4))) = (1 - q) / (τ + 3 + q) := by
    rw [hd]; field_simp
  have he : -τ * (2 / (τ + 4)) * (2 - (1 - q) * (2 / (τ + 4))) =
      -(4 * τ * (τ + 3 + q) / (τ + 4) ^ 2) := by field_simp; ring
  rw [hp, he]

private lemma finiteUpperS_anti {q0 q t0 τ : ℝ}
    (hq0 : 0 ≤ q0) (hqq0 : q0 ≤ q) (hq1 : q ≤ 1 / 16) (ht0 : 0 ≤ t0) (ht0τ : t0 ≤ τ) :
    finiteUpperS q τ ≤ finiteUpperS q0 t0 := by
  have hq_nn : 0 ≤ q := hq0.trans hqq0; have hτ_nn : 0 ≤ τ := ht0.trans ht0τ
  rw [finiteUpperS_eq hq_nn hτ_nn, finiteUpperS_eq hq0 ht0, upperSBoundReal, upperSBoundReal]
  set p0 := (1 - q0) / (t0 + 3 + q0); set p1 := (1 - q) / (τ + 3 + q)
  set e0 := 4 * t0 * (t0 + 3 + q0) / (t0 + 4) ^ 2; set e1 := 4 * τ * (τ + 3 + q) / (τ + 4) ^ 2
  have hp_le : p1 ≤ p0 := div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  have hp0_le : p0 ≤ rareWeight q0 + 1 / 400 := by
    have hw0 : 225 / 256 ≤ rareWeight q0 := by rw [rareWeight_def]; nlinarith
    have : p0 ≤ 1 / 3 := by dsimp only [p0]; rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have he_le : e0 ≤ e1 := by
    have he0_eq : e0 = 4 * (1 - 4 / (t0 + 4)) * (1 - (1 - q0) / (t0 + 4)) := by
      dsimp only [e0]; field_simp; ring
    have he1_eq : e1 = 4 * (1 - 4 / (τ + 4)) * (1 - (1 - q) / (τ + 4)) := by
      dsimp only [e1]; field_simp; ring
    rw [he0_eq, he1_eq]
    have h1 : 4 / (τ + 4) ≤ 4 / (t0 + 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have h2 : (1 - q) / (τ + 4) ≤ (1 - q0) / (t0 + 4) :=
      div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    have hfa : 0 ≤ 1 - 4 / (t0 + 4) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hfb : 0 ≤ 1 - (1 - q0) / (t0 + 4) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
      (by linarith) hfb (mul_nonneg (by norm_num) (by linarith))
  have hz1_le_z0 := Real.exp_le_exp.mpr (neg_le_neg he_le)
  have hz1_le1 : Real.exp (-e1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by dsimp only [e1]; positivity))
  have hw_le : rareWeight q ≤ rareWeight q0 := rareWeight_anti_Icc hqq0 (hq1.trans (by norm_num))
  have h1 : p1 + (rareWeight q + 1 / 400 - p1) * Real.exp (-e1) ≤
      p0 + (rareWeight q0 + 1 / 400 - p0) * Real.exp (-e1) := by
    have hz_nn : 0 ≤ Real.exp (-e1) := (Real.exp_pos _).le; nlinarith
  have h2 := mul_le_mul_of_nonneg_left hz1_le_z0 (sub_nonneg.mpr hp0_le)
  linarith

/-- Fixed-point enclosure for the standardized upper bound `V_S(q0, t0)`. -/
@[expose] def evalUpperS? (q0 t0 : ℤ) : Option IVal :=
  let qI := some (IVal.pt q0); let tI := some (IVal.pt t0)
  let one_m_q := oSub (ip 1) qI; let t3q := oAdd (oAdd tI (ip 3)) qI
  let pS := oDiv one_m_q t3q; let t4 := oAdd tI (ip 4)
  let zS := oExp (oDiv (oMul (oMul (ip 4) tI) t3q) (oMul t4 t4))
  let w0 := oMul one_m_q one_m_q
  oDiv (oAdd pS (oMul (oSub (oAdd w0 (some (IVal.pt (S / 400)))) pS) zS)) (ip 2)

private lemma evalUpperS?_mem (q0 t0 : ℤ) :
    OMem (evalUpperS? q0 t0) (upperSBoundReal ((q0 : ℝ) / Sr) ((t0 : ℝ) / Sr)) := by
  have m1q := oSub_mem om1 (OMem.of_some (IVal.pt_mem q0))
  have mt3q := oAdd_mem (oAdd_mem (OMem.of_some (IVal.pt_mem t0)) om3)
    (OMem.of_some (IVal.pt_mem q0))
  have mpS := oDiv_mem m1q mt3q; have mt4 := oAdd_mem (OMem.of_some (IVal.pt_mem t0)) om4
  have mzS := oExp_mem (oDiv_mem (oMul_mem (oMul_mem om4
    (OMem.of_some (IVal.pt_mem t0))) mt3q) (oMul_mem mt4 mt4))
  have mp400 : OMem (some (IVal.pt (S / 400))) (1 / 400) := OMem.of_some
    (by have hm := IVal.pt_mem (S / 400)
        rwa [show ((S / 400 : ℤ) : ℝ) / Sr = 1 / 400 by norm_num] at hm)
  have mfin := oDiv_mem (oAdd_mem mpS
    (oMul_mem (oSub_mem (oAdd_mem (oMul_mem m1q m1q) mp400) mpS) mzS)) om2
  rw [evalUpperS?, upperSBoundReal, rareWeight_def, sq, sq]; exact mfin

/-- Fixed-point enclosure for the large-rate rare-signal floor minus `V_S`. -/
@[expose] def evalRareFloor? (q0 q1 t0 : ℤ) : Option IVal :=
  let b1 := oMul (some (IVal.pt q1)) (some (IVal.pt (S - q1)))
  let w1 := oMul (some (IVal.pt (S - q1))) (some (IVal.pt (S - q1)))
  oSub (oDiv w1 (oMul (ip 2) (oAdd (ip 1) (oMul (ip 3) b1)))) (evalUpperS? q0 t0)

/-- Certifies `gap / 10^16 ≤ w / (2 (1 + 3 b)) - V_S(q, τ)` across `[q0, q1] × [t0, ∞)`. -/
@[expose] def checkRareFloorBox (q0 q1 t0 gap : ℤ) : Bool :=
  checkOptLo (evalRareFloor? q0 q1 t0) gap

private lemma checkRareFloorBox_sound {q0 q1 t0 gap : ℤ}
    (hq0 : 0 ≤ q0) (hq1 : q1 ≤ S / 16) (ht0 : 0 ≤ t0)
    (hchk : checkRareFloorBox q0 q1 t0 gap = true) :
    ∀ {q τ : ℝ}, (⟨q0, q1⟩ : IVal).mem q → (t0 : ℝ) / Sr ≤ τ →
      (gap : ℝ) / Sr ≤ rareLargeRateFloor q - finiteUpperS q τ ∧
        (gap : ℝ) / Sr ≤ rareWeight q / 2 - finiteUpperS q τ := by
  intro q τ hq hτ
  have mb1 := oMul_mem (OMem.of_some (IVal.pt_mem q1)) (OMem.of_some (pt_sub_one_mem q1))
  have mw1 := oMul_mem (OMem.of_some (pt_sub_one_mem q1)) (OMem.of_some (pt_sub_one_mem q1))
  rw [← rareVar_def] at mb1; rw [← pow_two, ← rareWeight_def] at mw1
  have mfl := oDiv_mem mw1 (oMul_mem om2 (oAdd_mem om1 (oMul_mem om3 mb1)))
  rw [← rareLargeRateFloor_def] at mfl
  have hgap_le := checkOptLo_sound (oSub_mem mfl (evalUpperS?_mem q0 t0)) hchk
  have hq0_nn : 0 ≤ (q0 : ℝ) / Sr := div_nonneg (by exact_mod_cast hq0) Sr_pos.le
  have hq_nn : 0 ≤ q := hq0_nn.trans hq.1
  have hq_16 : q ≤ 1 / 16 := hq.2.trans (div_Sr_le_sixteenth hq1)
  have ht0_nn : 0 ≤ (t0 : ℝ) / Sr := div_nonneg (by exact_mod_cast ht0) Sr_pos.le
  have hfl_le := rareLargeRateFloor_anti hq_nn hq.2 (div_Sr_le_sixteenth hq1)
  have hvs_le := finiteUpperS_anti hq0_nn hq.1 hq_16 ht0_nn hτ
  rw [finiteUpperS_eq hq0_nn ht0_nn] at hvs_le
  have h1 := hgap_le.trans (sub_le_sub hfl_le hvs_le)
  exact ⟨h1, h1.trans (sub_le_sub_right (rareLargeRateFloor_le_half_weight hq_nn hq_16) _)⟩

private lemma abs_sub_le_of_deriv_Icc {f f' : ℝ → ℝ} {a b C : ℝ}
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Icc a b, |f' x| ≤ C) {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : |f x - f y| ≤ C * |x - y| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (hderiv z hz).differentiableAt)
    (fun z hz ↦ by simpa only [Real.norm_eq_abs, (hderiv z hz).deriv] using hbound z hz)
    (convex_Icc a b) hy hx

private lemma rareDecayPoly_box_bounds {b y : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 16)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ rareDecayPoly b y ∧ b * rareDecayPoly b y ≤ 19 / 256 := by
  rw [rareDecayPoly_def]
  have h2 : 0 ≤ 2 - y + 3 * b * y := by nlinarith
  have h4 : y * (2 - y + 3 * b * y) ≤ 1 + 3 * b := by nlinarith [sq_nonneg (1 - y), sq_nonneg y]
  exact ⟨mul_nonneg hy0 h2, by nlinarith [mul_le_mul_of_nonneg_left h4 hb0]⟩

private noncomputable def psiR (q τ a0 a1 : ℝ) : ℝ :=
  rareSmoothLowerTerm q τ a0 a1 - upperSBoundReal q τ

private noncomputable def derivRareABox (q τ x y : ℝ) : ℝ :=
  let b := rareVar q; let w := rareWeight q
  let dr := 2 * w / (2 - x + 3 * b * x) ^ 2 + 8 / (8 - x) ^ 2
  let dz := -(rareExpBound q τ y * τ * (2 * (1 - y + 3 * b * y)) /
    (1 - b * rareDecayPoly b y) ^ 2)
  ((1 - rareExpBound q τ y) * dr + (w - rareNoiseCoeff q x) * dz) / 2

private noncomputable def derivRareSmoothQ (q τ a0 a1 : ℝ) : ℝ :=
  let b := rareVar q; let w := rareWeight q; let bp := 1 - 2 * q; let wp := -2 * (1 - q)
  let den_r := 2 - a0 + 3 * b * a0; let d := rareDecayPoly b a1; let z := rareExpBound q τ a1
  let dr := (wp * a0 * den_r - w * a0 * (3 * bp * a0)) / den_r ^ 2
  let dz := -(z * τ * bp * (3 * a1 ^ 2 + d ^ 2) / (1 - b * d) ^ 2)
  ((1 - z) * dr + wp * z + (w - rareNoiseCoeff q a0) * dz) / 2

private noncomputable def derivUpperSQ (q τ : ℝ) : ℝ :=
  let pS := (1 - q) / (τ + 3 + q); let zS := Real.exp (-(4 * τ * (τ + 3 + q) / (τ + 4) ^ 2))
  ((1 - zS) * (-((τ + 4) / (τ + 3 + q) ^ 2)) + (-2 * (1 - q)) * zS +
    (rareWeight q + 1 / 400 - pS) * (-(zS * 4 * τ / (τ + 4) ^ 2))) / 2

private noncomputable def derivRareSmoothT (q τ a0 a1 : ℝ) : ℝ :=
  let b := rareVar q; let d := rareDecayPoly b a1
  (rareWeight q - rareNoiseCoeff q a0) * (-(rareExpBound q τ a1 * d / (1 - b * d))) / 2

private noncomputable def derivUpperST (q τ : ℝ) : ℝ :=
  let pS := (1 - q) / (τ + 3 + q); let zS := Real.exp (-(4 * τ * (τ + 3 + q) / (τ + 4) ^ 2))
  let deS := 4 * ((5 - q) * τ + 4 * (3 + q)) / (τ + 4) ^ 3
  ((1 - zS) * (-((1 - q) / (τ + 3 + q) ^ 2)) +
    (rareWeight q + 1 / 400 - pS) * (-(zS * deS))) / 2

private lemma hasDerivAt_rareVar (q : ℝ) : HasDerivAt rareVar (1 - 2 * q) q := by
  rw [show rareVar = fun t ↦ t * (1 - t) from funext rareVar_def]
  exact ((hasDerivAt_id' q).fun_mul
    ((hasDerivAt_const q 1).fun_sub (hasDerivAt_id' q))).congr_deriv (by ring)

private lemma hasDerivAt_rareWeight (q : ℝ) : HasDerivAt rareWeight (-2 * (1 - q)) q := by
  rw [show rareWeight = fun t ↦ (1 - t) ^ 2 from funext rareWeight_def]
  exact (((hasDerivAt_const q 1).fun_sub (hasDerivAt_id' q)).fun_pow 2).congr_deriv (by ring)

private lemma hasDerivAt_rareNoiseCoeff_a {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 16)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : HasDerivAt (fun t ↦ rareNoiseCoeff q t)
      (2 * rareWeight q / (2 - x + 3 * rareVar q * x) ^ 2 + 8 / (8 - x) ^ 2) x := by
  have hb0 : 0 ≤ rareVar q := by rw [rareVar_def]; nlinarith
  have hd1 : 2 - x + 3 * rareVar q * x ≠ 0 := by nlinarith
  have hd2 : 8 - x ≠ 0 := by linarith
  rw [show (fun t ↦ rareNoiseCoeff q t) =
    fun t ↦ rareWeight q * t / (2 - t + 3 * rareVar q * t) + t / (8 - t) from
    funext (rareNoiseCoeff_def q)]
  have h1 := ((hasDerivAt_id' x).const_mul (rareWeight q)).fun_div
    (((hasDerivAt_const x 2).fun_sub (hasDerivAt_id' x)).fun_add
      ((hasDerivAt_id' x).const_mul (3 * rareVar q))) hd1
  have h2 := (hasDerivAt_id' x).fun_div ((hasDerivAt_const x 8).fun_sub (hasDerivAt_id' x)) hd2
  exact (h1.fun_add h2).congr_deriv (by field_simp [hd1, hd2]; ring)

private lemma hasDerivAt_rareExpBound_a {q τ y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 16)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : HasDerivAt (fun t ↦ rareExpBound q τ t)
      (-(rareExpBound q τ y * τ * (2 * (1 - y + 3 * rareVar q * y)) /
        (1 - rareVar q * rareDecayPoly (rareVar q) y) ^ 2)) y := by
  have hb0 : 0 ≤ rareVar q := by rw [rareVar_def]; nlinarith
  have hb1 : rareVar q ≤ 1 / 16 := by rw [rareVar_def]; nlinarith
  have hdz : 1 - rareVar q * rareDecayPoly (rareVar q) y ≠ 0 := by
    linarith [(rareDecayPoly_box_bounds hb0 hb1 hy0 hy1).2]
  have hdp : HasDerivAt (fun t ↦ rareDecayPoly (rareVar q) t)
      (2 * (1 - y + 3 * rareVar q * y)) y := by
    rw [show (fun t ↦ rareDecayPoly (rareVar q) t) = fun t ↦ t * (2 - t + 3 * rareVar q * t) from
      funext (rareDecayPoly_def (rareVar q))]
    exact ((hasDerivAt_id' y).fun_mul (((hasDerivAt_const y 2).fun_sub (hasDerivAt_id' y)).fun_add
      ((hasDerivAt_id' y).const_mul (3 * rareVar q)))).congr_deriv (by ring)
  rw [show (fun t ↦ rareExpBound q τ t) = fun t ↦ Real.exp (-(τ * rareDecayPoly (rareVar q) t /
    (1 - rareVar q * rareDecayPoly (rareVar q) t))) from funext (rareExpBound_def q τ)]
  have hdiv := ((hdp.const_mul τ).fun_div ((hasDerivAt_const y 1).fun_sub
    (hdp.const_mul (rareVar q))) hdz).fun_neg.exp
  rw [← rareExpBound_def] at hdiv; exact hdiv.congr_deriv (by field_simp [hdz]; ring)

private lemma hasDerivAt_rareSmooth_a {q τ x : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 16)
    (hx0 : 0 ≤ x) (hx1 : x + 1 / 4096 ≤ 1) :
    HasDerivAt (fun α ↦ rareSmoothLowerTerm q τ α (α + 1 / 4096))
      (derivRareABox q τ x (x + 1 / 4096)) x := by
  rw [show (fun α ↦ rareSmoothLowerTerm q τ α (α + 1 / 4096)) = fun α ↦ (rareNoiseCoeff q α +
    (rareWeight q - rareNoiseCoeff q α) * rareExpBound q τ (α + 1 / 4096)) / 2 from
    funext fun α ↦ rareSmoothLowerTerm_def q τ α (α + 1 / 4096), derivRareABox]
  have hr := hasDerivAt_rareNoiseCoeff_a hq0 hq1 hx0 (by linarith)
  have hz := (hasDerivAt_rareExpBound_a (τ := τ) hq0 hq1 (by linarith) hx1).comp x
    ((hasDerivAt_id' x).add_const (1 / 4096))
  exact ((hr.fun_add (((hasDerivAt_const x (rareWeight q)).fun_sub hr).fun_mul hz)).div_const
    2).congr_deriv (by dsimp [Function.comp_def]; ring)

private lemma hasDerivAt_psiR_q {q τ a0 a1 : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 16) (hτ0 : 0 ≤ τ)
    (ha0_0 : 0 ≤ a0) (ha0_1 : a0 ≤ 1) (ha1_0 : 0 ≤ a1) (ha1_1 : a1 ≤ 1) :
    HasDerivAt (fun t ↦ psiR t τ a0 a1) (derivRareSmoothQ q τ a0 a1 - derivUpperSQ q τ) q := by
  have hb0 : 0 ≤ rareVar q := by rw [rareVar_def]; nlinarith
  have hb1 : rareVar q ≤ 1 / 16 := by rw [rareVar_def]; nlinarith
  have hdr : 2 - a0 + 3 * rareVar q * a0 ≠ 0 := by nlinarith
  have hdz : 1 - rareVar q * rareDecayPoly (rareVar q) a1 ≠ 0 := by
    linarith [(rareDecayPoly_box_bounds hb0 hb1 ha1_0 ha1_1).2]
  have ht3q : τ + 3 + q ≠ 0 := by linarith
  have ht4 : τ + 4 ≠ 0 := by linarith
  have hbv := hasDerivAt_rareVar q; have hwv := hasDerivAt_rareWeight q
  have hr_q : HasDerivAt (fun t ↦ rareNoiseCoeff t a0)
      (((-2 * (1 - q)) * a0 * (2 - a0 + 3 * rareVar q * a0) - rareWeight q * a0 *
        (3 * (1 - 2 * q) * a0)) / (2 - a0 + 3 * rareVar q * a0) ^ 2) q := by
    rw [show (fun t ↦ rareNoiseCoeff t a0) = fun t ↦ rareWeight t * a0 /
      (2 - a0 + 3 * rareVar t * a0) + a0 / (8 - a0) from funext fun t ↦ rareNoiseCoeff_def t a0]
    exact (((hwv.mul_const a0).fun_div ((hasDerivAt_const q (2 - a0)).fun_add
      ((hbv.const_mul 3).mul_const a0)) hdr).add_const (a0 / (8 - a0))).congr_deriv
      (by field_simp [hdr]; ring)
  have hd_q : HasDerivAt (fun t ↦ rareDecayPoly (rareVar t) a1) (3 * (1 - 2 * q) * a1 ^ 2) q := by
    rw [show (fun t ↦ rareDecayPoly (rareVar t) a1) = fun t ↦ a1 * (2 - a1 + 3 * rareVar t * a1)
      from funext fun t ↦ rareDecayPoly_def (rareVar t) a1]
    exact (((hasDerivAt_const q (2 - a1)).fun_add
      ((hbv.const_mul 3).mul_const a1)).const_mul a1).congr_deriv (by ring)
  have hz_q : HasDerivAt (fun t ↦ rareExpBound t τ a1)
      (-(rareExpBound q τ a1 * τ * (1 - 2 * q) * (3 * a1 ^ 2 + rareDecayPoly (rareVar q) a1 ^ 2) /
        (1 - rareVar q * rareDecayPoly (rareVar q) a1) ^ 2)) q := by
    rw [show (fun t ↦ rareExpBound t τ a1) = fun t ↦ Real.exp (-(τ * rareDecayPoly (rareVar t) a1 /
      (1 - rareVar t * rareDecayPoly (rareVar t) a1))) from funext fun t ↦ rareExpBound_def t τ a1]
    have h := ((hd_q.const_mul τ).fun_div ((hasDerivAt_const q 1).fun_sub
      (hbv.fun_mul hd_q)) hdz).fun_neg.exp
    rw [← rareExpBound_def] at h; exact h.congr_deriv (by field_simp [hdz]; ring)
  have hsm_q : HasDerivAt (fun t ↦ rareSmoothLowerTerm t τ a0 a1)
      (derivRareSmoothQ q τ a0 a1) q := by
    rw [show (fun t ↦ rareSmoothLowerTerm t τ a0 a1) = fun t ↦ (rareNoiseCoeff t a0 +
      (rareWeight t - rareNoiseCoeff t a0) * rareExpBound t τ a1) / 2 from
      funext fun t ↦ rareSmoothLowerTerm_def t τ a0 a1, derivRareSmoothQ]
    exact ((hr_q.fun_add ((hwv.fun_sub hr_q).fun_mul hz_q)).div_const 2).congr_deriv (by ring)
  have hus_q : HasDerivAt (fun t ↦ upperSBoundReal t τ) (derivUpperSQ q τ) q := by
    rw [show (fun t ↦ upperSBoundReal t τ) = fun t ↦ ((1 - t) / (τ + 3 + t) +
      (rareWeight t + 1 / 400 - (1 - t) / (τ + 3 + t)) *
        Real.exp (-(4 * τ * (τ + 3 + t) / (τ + 4) ^ 2))) / 2 from funext fun _ ↦ rfl, derivUpperSQ]
    have hp := ((hasDerivAt_const q 1).fun_sub (hasDerivAt_id' q)).fun_div
      ((hasDerivAt_const q (τ + 3)).fun_add (hasDerivAt_id' q)) ht3q
    have hzS := ((((hasDerivAt_const q (τ + 3)).fun_add (hasDerivAt_id' q)).const_mul
      (4 * τ)).div_const ((τ + 4) ^ 2)).fun_neg.exp
    exact ((hp.fun_add (((hwv.add_const (1 / 400)).fun_sub hp).fun_mul hzS)).div_const
      2).congr_deriv (by field_simp [ht3q, ht4]; ring)
  exact hsm_q.fun_sub hus_q

private lemma hasDerivAt_psiR_t {q τ a0 a1 : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 16) (hτ1 : 1 ≤ τ)
    (ha1_0 : 0 ≤ a1) (ha1_1 : a1 ≤ 1) :
    HasDerivAt (fun t ↦ psiR q t a0 a1) (derivRareSmoothT q τ a0 a1 - derivUpperST q τ) τ := by
  have hb0 : 0 ≤ rareVar q := by rw [rareVar_def]; nlinarith
  have hb1 : rareVar q ≤ 1 / 16 := by rw [rareVar_def]; nlinarith
  have hdz : 1 - rareVar q * rareDecayPoly (rareVar q) a1 ≠ 0 := by
    linarith [(rareDecayPoly_box_bounds hb0 hb1 ha1_0 ha1_1).2]
  have ht3q : τ + 3 + q ≠ 0 := by linarith
  have ht4 : τ + 4 ≠ 0 := by linarith
  have hz_t : HasDerivAt (fun t ↦ rareExpBound q t a1) (-(rareExpBound q τ a1 *
      rareDecayPoly (rareVar q) a1 / (1 - rareVar q * rareDecayPoly (rareVar q) a1))) τ := by
    rw [show (fun t ↦ rareExpBound q t a1) = fun t ↦ Real.exp (-(t * rareDecayPoly (rareVar q) a1 /
      (1 - rareVar q * rareDecayPoly (rareVar q) a1))) from funext fun t ↦ rareExpBound_def q t a1]
    have h := (((hasDerivAt_id' τ).mul_const (rareDecayPoly (rareVar q) a1)).div_const
      (1 - rareVar q * rareDecayPoly (rareVar q) a1)).fun_neg.exp
    rw [← rareExpBound_def] at h; exact h.congr_deriv (by ring)
  have hsm_t : HasDerivAt (fun t ↦ rareSmoothLowerTerm q t a0 a1)
      (derivRareSmoothT q τ a0 a1) τ := by
    rw [show (fun t ↦ rareSmoothLowerTerm q t a0 a1) = fun t ↦ (rareNoiseCoeff q a0 +
      (rareWeight q - rareNoiseCoeff q a0) * rareExpBound q t a1) / 2 from
      funext fun t ↦ rareSmoothLowerTerm_def q t a0 a1, derivRareSmoothT]
    exact (((hasDerivAt_const τ (rareNoiseCoeff q a0)).fun_add
      (hz_t.const_mul (rareWeight q - rareNoiseCoeff q a0))).div_const 2).congr_deriv (by ring)
  have hus_t : HasDerivAt (fun t ↦ upperSBoundReal q t) (derivUpperST q τ) τ := by
    rw [show (fun t ↦ upperSBoundReal q t) = fun t ↦ ((1 - q) / (t + 3 + q) +
      (rareWeight q + 1 / 400 - (1 - q) / (t + 3 + q)) *
        Real.exp (-(4 * t * (t + 3 + q) / (t + 4) ^ 2))) / 2 from funext fun _ ↦ rfl, derivUpperST]
    have hp := (hasDerivAt_const τ (1 - q)).fun_div
      (((hasDerivAt_id' τ).add_const 3).add_const q) ht3q
    have hnum := ((hasDerivAt_id' τ).const_mul 4).fun_mul
      (((hasDerivAt_id' τ).add_const 3).add_const q)
    have hzS := (hnum.fun_div (((hasDerivAt_id' τ).add_const 4).fun_pow 2)
      (pow_ne_zero 2 ht4)).fun_neg.exp
    exact ((hp.fun_add (((hasDerivAt_const τ (rareWeight q + 1 / 400)).fun_sub hp).fun_mul
      hzS)).div_const 2).congr_deriv (by field_simp [ht3q, ht4]; ring)
  exact hsm_t.fun_sub hus_t

/-- Point enclosure of `rareSmoothLowerTerm - V_S` over small interval enclosures `[a0, a1]`. -/
@[expose] def evalRarePt? (a0 a1 : IVal) (q t : ℤ) : Option IVal :=
  let b := oMul (some (IVal.pt q)) (some (IVal.pt (S - q)))
  let w := oMul (some (IVal.pt (S - q))) (some (IVal.pt (S - q)))
  let r := oAdd (oDiv (oMul w (some a0))
    (oAdd (oSub (ip 2) (some a0)) (oMul (oMul (ip 3) b) (some a0))))
    (oDiv (some a0) (oSub (ip 8) (some a0)))
  let d := oMul (some a1) (oAdd (oSub (ip 2) (some a1)) (oMul (oMul (ip 3) b) (some a1)))
  let z := oExp (oDiv (oMul (some (IVal.pt t)) d) (oSub (ip 1) (oMul b d)))
  oSub (oDiv (oAdd r (oMul (oSub w r) z)) (ip 2)) (evalUpperS? q t)

private lemma evalRarePt?_mem {a0 a1 : IVal} {q t : ℤ} {a0r a1r : ℝ}
    (ha0 : a0.mem a0r) (ha1 : a1.mem a1r) :
    OMem (evalRarePt? a0 a1 q t) (psiR ((q : ℝ) / Sr) ((t : ℝ) / Sr) a0r a1r) := by
  have mb := oMul_mem (OMem.of_some (IVal.pt_mem q)) (OMem.of_some (pt_sub_one_mem q))
  have mw := oMul_mem (OMem.of_some (pt_sub_one_mem q)) (OMem.of_some (pt_sub_one_mem q))
  rw [← rareVar_def] at mb; rw [← pow_two, ← rareWeight_def] at mw
  have mr := oAdd_mem (oDiv_mem (oMul_mem mw (OMem.of_some ha0)) (oAdd_mem (oSub_mem om2
    (OMem.of_some ha0)) (oMul_mem (oMul_mem om3 mb) (OMem.of_some ha0))))
    (oDiv_mem (OMem.of_some ha0) (oSub_mem om8 (OMem.of_some ha0)))
  rw [← rareNoiseCoeff_def] at mr
  have md := oMul_mem (OMem.of_some ha1) (oAdd_mem (oSub_mem om2 (OMem.of_some ha1))
    (oMul_mem (oMul_mem om3 mb) (OMem.of_some ha1)))
  rw [← rareDecayPoly_def] at md
  have mz := oExp_mem (oDiv_mem (oMul_mem (OMem.of_some (IVal.pt_mem t)) md)
    (oSub_mem om1 (oMul_mem mb md)))
  rw [← rareExpBound_def] at mz
  have msm := oDiv_mem (oAdd_mem mr (oMul_mem (oSub_mem mw mr) mz)) om2
  rw [← rareSmoothLowerTerm_def] at msm; exact oSub_mem msm (evalUpperS?_mem q t)

/-- Fixed-point interval enclosure of `(∂_q V_S, ∂_τ V_S)` on `qI × tI`. -/
@[expose] def evalUpperSDerivs? (qI tI : IVal) : Option (IVal × IVal) :=
  let wBox := some (rareWeightBox qI); let wP := oScale (-2) (oSub (ip 1) (some qI))
  let one_m_q := oSub (ip 1) (some qI); let t3q := oAdd (oAdd (some tI) (ip 3)) (some qI)
  let t3q2 := oMul t3q t3q; let t4 := oAdd (some tI) (ip 4); let t4_2 := oMul t4 t4
  Option.bind (oExp (oDiv (oMul (oScale 4 (some tI)) t3q) t4_2)) fun zS ↦
    let pS := oDiv one_m_q t3q
    let dpSq := oDiv (oNeg t4) t3q2
    let dzSq := oNeg (oDiv (oMul (oScale 4 (some zS)) (some tI)) t4_2)
    let dpSt := oDiv (oNeg one_m_q) t3q2
    let deSt := oDiv (oScale 4 (oAdd (oMul (oSub (ip 5) (some qI)) (some tI))
      (oScale 4 (oAdd (ip 3) (some qI))))) (oMul t4_2 t4)
    let wmp := oSub (oAdd wBox (some (IVal.pt (S / 400)))) pS; let omz := oSub (ip 1) (some zS)
    Option.bind (oHalf (oAdd (oAdd (oMul omz dpSq) (oMul (some zS) wP)) (oMul wmp dzSq)))
      fun dq ↦
      Option.bind (oHalf (oAdd (oMul omz dpSt) (oMul wmp (oNeg (oMul (some zS) deSt)))))
        fun dt ↦ some (dq, dt)

private lemma evalUpperSDerivs?_mem {q0 q1 t0 t1 : ℤ} {dq dt : IVal}
    (hq1 : q1 ≤ S / 16) (h : evalUpperSDerivs? ⟨q0, q1⟩ ⟨t0, t1⟩ = some (dq, dt)) :
    ∀ {q τ : ℝ}, (⟨q0, q1⟩ : IVal).mem q → (⟨t0, t1⟩ : IVal).mem τ →
      dq.mem (derivUpperSQ q τ) ∧ dt.mem (derivUpperST q τ) := by
  intro q τ hq hτ; rw [evalUpperSDerivs?] at h
  obtain ⟨zS, hzS, h⟩ := Option.bind_eq_some_iff.mp h
  have mw := OMem.of_some (rareWeightBox_mem hq1 hq).1
  have mq := OMem.of_some hq; have mt := OMem.of_some hτ
  have mwP := oScale_mem (-2) (oSub_mem om1 mq); have m1q := oSub_mem om1 mq
  have mt3q := oAdd_mem (oAdd_mem mt om3) mq; have mt3q2 := oMul_mem mt3q mt3q
  have mt4 := oAdd_mem mt om4; have mt4_2 := oMul_mem mt4 mt4
  have mzS := OMem.of_some (oExp_mem (oDiv_mem (oMul_mem (oScale_mem 4 mt) mt3q) mt4_2) zS hzS)
  have mpS := oDiv_mem m1q mt3q
  have mp400 : OMem (some (IVal.pt (S / 400))) (1 / 400) := OMem.of_some
    (by have hm := IVal.pt_mem (S / 400)
        rwa [show ((S / 400 : ℤ) : ℝ) / Sr = 1 / 400 by norm_num] at hm)
  have mwmp := oSub_mem (oAdd_mem mw mp400) mpS; have momz := oSub_mem om1 mzS
  have mdVSq := oHalf_mem (oAdd_mem (oAdd_mem (oMul_mem momz (oDiv_mem (oNeg_mem mt4) mt3q2))
    (oMul_mem mzS mwP)) (oMul_mem mwmp (oNeg_mem (oDiv_mem (oMul_mem (oScale_mem 4 mzS) mt)
      mt4_2))))
  have mdVSt := oHalf_mem (oAdd_mem (oMul_mem momz (oDiv_mem (oNeg_mem m1q) mt3q2))
    (oMul_mem mwmp (oNeg_mem (oMul_mem mzS (oDiv_mem (oScale_mem 4 (oAdd_mem
      (oMul_mem (oSub_mem om5 mq) mt) (oScale_mem 4 (oAdd_mem om3 mq))))
      (oMul_mem mt4_2 mt4))))))
  obtain ⟨dq', hdq', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨dt', hdt', h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  rw [derivUpperSQ, derivUpperST]
  exact ⟨by simpa only [Int.cast_ofNat, Int.cast_neg, sq, show (τ + 4) ^ 3 = (τ + 4) * (τ + 4) *
      (τ + 4) from by ring, neg_div, mul_comm (Real.exp _) _] using mdVSq dq' hdq',
    by simpa only [Int.cast_ofNat, sq, show (τ + 4) ^ 3 = (τ + 4) * (τ + 4) * (τ + 4) from by ring,
      neg_div] using mdVSt dt' hdt'⟩

/-- Fixed-point interval enclosure of `(∂_α, ∂_q, ∂_τ)` for `rareSmoothLowerTerm`. -/
@[expose] def evalRareSmoothDerivs? (a0 a1 qI tI : IVal) (needA : Bool) :
    Option (IVal × IVal × IVal) :=
  let bBox := some (rareVarBox qI); let wBox := some (rareWeightBox qI)
  let bP := oSub (ip 1) (oScale 2 (some qI)); let wP := oScale (-2) (oSub (ip 1) (some qI))
  let den_r := oAdd (oSub (ip 2) (some a0)) (oMul (oScale 3 bBox) (some a0))
  let den_r2 := oMul den_r den_r; let e8 := oSub (ip 8) (some a0)
  Option.bind (oAdd (oDiv (oMul wBox (some a0)) den_r) (oDiv (some a0) e8)) fun rBox ↦
    let dBox := oMul (some a1) (oAdd (oSub (ip 2) (some a1)) (oMul (oScale 3 bBox) (some a1)))
    let den_z := oSub (ip 1) (oMul bBox dBox); let den_z2 := oMul den_z den_z
    Option.bind (oExp (oDiv (oMul (some tI) dBox) den_z)) fun zBox ↦
      let omz := oSub (ip 1) (some zBox); let wmr := oSub wBox (some rBox)
      let dr_dq := oDiv (oSub (oMul (oMul wP (some a0)) den_r)
        (oMul (oMul wBox (some a0)) (oMul (oScale 3 bP) (some a0)))) den_r2
      let dz_dq := oNeg (oDiv (oMul (oMul (oMul (some zBox) (some tI)) bP)
        (oAdd (oScale 3 (oMul (some a1) (some a1))) (oMul dBox dBox))) den_z2)
      Option.bind (oHalf (oAdd (oAdd (oMul omz dr_dq) (oMul (some zBox) wP))
        (oMul wmr dz_dq))) fun dsm_dq ↦
        Option.bind (oHalf (oMul wmr (oNeg (oDiv (oMul (some zBox) dBox) den_z)))) fun dsm_dt ↦
          if !needA then some (IVal.pt 0, dsm_dq, dsm_dt)
          else
            let dr0 := oAdd (oDiv (oScale 2 wBox) den_r2) (oDiv (ip 8) (oMul e8 e8))
            let dd := oScale 2 (oAdd (oSub (ip 1) (some a1)) (oMul (oScale 3 bBox) (some a1)))
            let dz_da := oNeg (oDiv (oMul (oMul (some zBox) (some tI)) dd) den_z2)
            Option.bind (oHalf (oAdd (oMul omz dr0) (oMul wmr dz_da))) fun da ↦
              some (da, dsm_dq, dsm_dt)

private lemma evalRareSmoothDerivs?_mem {a0 a1 : IVal} {q0 q1 t0 t1 : ℤ} {needA : Bool}
    {da dq dt : IVal} (hq0 : 0 ≤ q0) (hq1 : q1 ≤ S / 16)
    (h : evalRareSmoothDerivs? a0 a1 ⟨q0, q1⟩ ⟨t0, t1⟩ needA = some (da, dq, dt)) :
    ∀ {x y q τ : ℝ}, a0.mem x → a1.mem y → (⟨q0, q1⟩ : IVal).mem q →
      (⟨t0, t1⟩ : IVal).mem τ →
      dq.mem (derivRareSmoothQ q τ x y) ∧ dt.mem (derivRareSmoothT q τ x y) ∧
        (needA = true → da.mem (derivRareABox q τ x y)) := by
  intro x y q τ hx hy hq hτ; rw [evalRareSmoothDerivs?] at h
  obtain ⟨rBox, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨zBox, hz, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨dsmq, hdsmq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨dsmt, hdsmt, h⟩ := Option.bind_eq_some_iff.mp h
  have mb := OMem.of_some (rareVarBox_mem hq0 hq1 hq).1
  have mw := OMem.of_some (rareWeightBox_mem hq1 hq).1
  have mq := OMem.of_some hq; have mt := OMem.of_some hτ
  have mx := OMem.of_some hx; have my := OMem.of_some hy
  have mbP := oSub_mem om1 (oScale_mem 2 mq); have mwP := oScale_mem (-2) (oSub_mem om1 mq)
  have mden_r := oAdd_mem (oSub_mem om2 mx) (oMul_mem (oScale_mem 3 mb) mx)
  have mden_r2 := oMul_mem mden_r mden_r; have me8 := oSub_mem om8 mx
  have mr := OMem.of_some (oAdd_mem (oDiv_mem (oMul_mem mw mx) mden_r) (oDiv_mem mx me8) rBox hr)
  have md := oMul_mem my (oAdd_mem (oSub_mem om2 my) (oMul_mem (oScale_mem 3 mb) my))
  simp only [Int.cast_ofNat] at mbP mden_r mr md
  rw [← rareNoiseCoeff_def] at mr; rw [← rareDecayPoly_def] at md
  have mden_z := oSub_mem om1 (oMul_mem mb md); have mden_z2 := oMul_mem mden_z mden_z
  have mz := OMem.of_some (oExp_mem (oDiv_mem (oMul_mem mt md) mden_z) zBox hz)
  rw [← rareExpBound_def] at mz
  have momz := oSub_mem om1 mz; have mwmr := oSub_mem mw mr
  have mdsm_dq : dsmq.mem (derivRareSmoothQ q τ x y) := by
    have m := oHalf_mem (oAdd_mem (oAdd_mem (oMul_mem momz (oDiv_mem (oSub_mem
      (oMul_mem (oMul_mem mwP mx) mden_r) (oMul_mem (oMul_mem mw mx)
        (oMul_mem (oScale_mem 3 mbP) mx))) mden_r2)) (oMul_mem mz mwP))
      (oMul_mem mwmr (oNeg_mem (oDiv_mem (oMul_mem (oMul_mem (oMul_mem mz mt) mbP)
        (oAdd_mem (oScale_mem 3 (oMul_mem my my)) (oMul_mem md md))) mden_z2)))) dsmq hdsmq
    rw [derivRareSmoothQ]
    simpa only [Int.cast_ofNat, Int.cast_neg, sq, neg_div, mul_comm (rareExpBound q τ y) _] using m
  have mdsm_dt : dsmt.mem (derivRareSmoothT q τ x y) := by
    have m := oHalf_mem (oMul_mem mwmr (oNeg_mem (oDiv_mem (oMul_mem mz md) mden_z))) dsmt hdsmt
    rw [derivRareSmoothT]; simpa only [neg_div] using m
  cases needA with
  | false =>
      simp only [Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨mdsm_dq, mdsm_dt, fun h ↦ Bool.noConfusion h⟩
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨da_iv, hda, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      have mda := oHalf_mem (oAdd_mem (oMul_mem momz (oAdd_mem (oDiv_mem (oScale_mem 2 mw) mden_r2)
        (oDiv_mem om8 (oMul_mem me8 me8)))) (oMul_mem mwmr (oNeg_mem (oDiv_mem (oMul_mem
          (oMul_mem mz mt) (oScale_mem 2 (oAdd_mem (oSub_mem om1 my)
            (oMul_mem (oScale_mem 3 mb) my)))) mden_z2)))) da_iv hda
      rw [derivRareABox]
      exact ⟨mdsm_dq, mdsm_dt, fun _ ↦ by simpa only [Int.cast_ofNat, sq, neg_div] using mda⟩

/-- Fixed-point upper bounds on `(|∂_α|, |∂_q|, |∂_τ|)` of `psiR` over a box. -/
@[expose] def evalRareBoxDerivs? (a0 a1 qI tI : IVal) (needA : Bool) : Option (ℤ × ℤ × ℤ) :=
  Option.bind (evalRareSmoothDerivs? a0 a1 qI tI needA) fun (da, dq_sm, dt_sm) ↦
    Option.bind (evalUpperSDerivs? qI tI) fun (dq_us, dt_us) ↦
      some (da.absHi, (dq_sm.sub dq_us).absHi, (dt_sm.sub dt_us).absHi)

private lemma evalRareBoxDerivs?_mem {a0 a1 : IVal} {q0 q1 t0 t1 : ℤ} {needA : Bool}
    {da_b dq_b dt_b : ℤ} (hq0 : 0 ≤ q0) (hq1 : q1 ≤ S / 16)
    (h : evalRareBoxDerivs? a0 a1 ⟨q0, q1⟩ ⟨t0, t1⟩ needA = some (da_b, dq_b, dt_b)) :
    ∀ {x y q τ : ℝ}, a0.mem x → a1.mem y → (⟨q0, q1⟩ : IVal).mem q →
      (⟨t0, t1⟩ : IVal).mem τ →
      |derivRareSmoothQ q τ x y - derivUpperSQ q τ| ≤ (dq_b : ℝ) / Sr ∧
        |derivRareSmoothT q τ x y - derivUpperST q τ| ≤ (dt_b : ℝ) / Sr ∧
        (needA = true → |derivRareABox q τ x y| ≤ (da_b : ℝ) / Sr) := by
  intro x y q τ hx hy hq hτ; rw [evalRareBoxDerivs?] at h
  obtain ⟨⟨da, dq_sm, dt_sm⟩, hsm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨dq_us, dt_us⟩, hus, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨mdq, mdt, mda⟩ := evalRareSmoothDerivs?_mem hq0 hq1 hsm hx hy hq hτ
  obtain ⟨udq, udt⟩ := evalUpperSDerivs?_mem hq1 hus hq hτ
  exact ⟨IVal.absHi_le (IVal.sub_mem mdq udq), IVal.absHi_le (IVal.sub_mem mdt udt),
    fun hna ↦ IVal.absHi_le (mda hna)⟩

/-- Lower-bound margin for `psiR` over a box via midpoint evaluation plus MVT derivative remainders.
-/
@[expose] def rareMargin? (a0 a1 a0B a1B : IVal) (q0 q1 t0 t1 : ℤ) (needA : Bool) (da : IVal) :
    Option ℤ :=
  let qm := (q0 + q1).ediv 2; let tm := (t0 + t1).ediv 2
  let dq := max (qm - q0) (q1 - qm); let dt := max (tm - t0) (t1 - tm)
  Option.bind (evalRarePt? a0 a1 qm tm) fun pt ↦
    if !needA && dq == 0 && dt == 0 then some pt.lo
    else
      Option.bind (evalRareBoxDerivs? a0B a1B ⟨q0, q1⟩ ⟨t0, t1⟩ needA) fun (da_b, dq_b, dt_b) ↦
        let errA := if needA then ((IVal.pt da_b).mul da).hi else 0
        some (pt.lo - (errA + ((IVal.pt dq_b).mul (IVal.pt dq)).hi +
          ((IVal.pt dt_b).mul (IVal.pt dt)).hi))

/-- Leaf checker for smooth rare-signal branch-and-bound certificates. -/
@[expose] def checkRareLeaf (j0 j1 : ℕ) (q0 q1 t0 t1 gap : ℤ) : Bool :=
  if j1 ≤ j0 then false
  else
    let res :=
      if j1 - j0 == 1 then
        let a0 := IVal.rat (j0 : ℤ) 4096; let a1 := IVal.rat (j1 : ℤ) 4096
        rareMargin? a0 a1 a0 a1 q0 q1 t0 t1 false (IVal.pt 0)
      else
        let am0 := IVal.rat ((j0 + j1 - 1 : ℕ) : ℤ) 8192
        let am1 := IVal.rat ((j0 + j1 + 1 : ℕ) : ℤ) 8192
        let a0B : IVal := ⟨(IVal.rat (j0 : ℤ) 4096).lo, (IVal.rat ((j1 - 1 : ℕ) : ℤ) 4096).hi⟩
        let a1B : IVal := ⟨(IVal.rat ((j0 + 1 : ℕ) : ℤ) 4096).lo, (IVal.rat (j1 : ℤ) 4096).hi⟩
        rareMargin? am0 am1 a0B a1B q0 q1 t0 t1 true (IVal.rat ((j1 - j0 - 1 : ℕ) : ℤ) 8192)
    match res with | some m => decide (gap ≤ m) | none => false

private lemma half_dist_le {x : ℝ} {z0 z1 : ℤ} (hz : z0 ≤ z1) (hx : (⟨z0, z1⟩ : IVal).mem x) :
    let zm := (z0 + z1).ediv 2
    (⟨z0, z1⟩ : IVal).mem ((zm : ℝ) / Sr) ∧
      |x - (zm : ℝ) / Sr| ≤ (max (zm - z0) (z1 - zm) : ℝ) / Sr := by
  have hed : z0 ≤ (z0 + z1).ediv 2 ∧ (z0 + z1).ediv 2 ≤ z1 := by
    rw [show (z0 + z1).ediv 2 = (z0 + z1) / 2 from rfl]; constructor <;> omega
  obtain ⟨hlo, hhi⟩ := hed; set zm := (z0 + z1).ediv 2
  refine ⟨⟨div_le_div_of_nonneg_right (by exact_mod_cast hlo) Sr_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hhi) Sr_pos.le⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · have : (zm : ℝ) - z0 ≤ max ((zm : ℝ) - z0) (z1 - zm) := le_max_left _ _
    have := div_le_div_of_nonneg_right this Sr_pos.le; rw [sub_div] at this; linarith [hx.1]
  · have : (z1 : ℝ) - zm ≤ max ((zm : ℝ) - z0) (z1 - zm) := le_max_right _ _
    have := div_le_div_of_nonneg_right this Sr_pos.le; rw [sub_div] at this; linarith [hx.2]

private lemma mvt_IVal_bound {f f' : ℝ → ℝ} {a b d_r x y : ℝ} {db : ℤ} {dv : IVal}
    (hderiv : ∀ z ∈ Set.Icc a b, HasDerivAt f (f' z) z)
    (hbound : ∀ z ∈ Set.Icc a b, |f' z| ≤ (db : ℝ) / Sr)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hd : dv.mem d_r) (hdist : |x - y| ≤ d_r) :
    |f x - f y| ≤ (((IVal.pt db).mul dv).hi : ℝ) / Sr :=
  (abs_sub_le_of_deriv_Icc hderiv hbound hx hy).trans
    ((mul_le_mul_of_nonneg_left hdist ((abs_nonneg _).trans (hbound x hx))).trans
      (IVal.mul_mem (IVal.pt_mem db) hd).2)

private lemma rareMargin?_sound {a0 a1 a0B a1B da : IVal} {q0 q1 t0 t1 m : ℤ}
    {needA : Bool} {c0 c1 x0 xm da_r : ℝ}
    (hq0 : 0 ≤ q0) (hq01 : q0 ≤ q1) (hq1 : q1 ≤ S / 16) (ht01 : S ≤ t0) (ht0t1 : t0 ≤ t1)
    (hc0 : 0 ≤ c0) (hc1 : c1 + 1 / 4096 ≤ 1)
    (hIcc : ∀ α ∈ Set.Icc c0 c1, a0B.mem α ∧ a1B.mem (α + 1 / 4096))
    (hx0 : x0 ∈ Set.Icc c0 c1) (hxm : xm ∈ Set.Icc c0 c1)
    (ha0 : a0.mem xm) (ha1 : a1.mem (xm + 1 / 4096)) (hda : da.mem da_r)
    (hx_dist : |x0 - xm| ≤ da_r) (hnoA : needA = false → x0 = xm)
    (hmar : rareMargin? a0 a1 a0B a1B q0 q1 t0 t1 needA da = some m) :
    ∀ {q τ : ℝ}, (⟨q0, q1⟩ : IVal).mem q → (⟨t0, t1⟩ : IVal).mem τ →
      (m : ℝ) / Sr ≤ psiR q τ x0 (x0 + 1 / 4096) := by
  intro q τ hq hτ; rw [rareMargin?] at hmar
  set qm := (q0 + q1).ediv 2; set tm := (t0 + t1).ediv 2
  set dq := max (qm - q0) (q1 - qm); set dt := max (tm - t0) (t1 - tm)
  obtain ⟨pt, hpt, hmar⟩ := Option.bind_eq_some_iff.mp hmar
  have hpt_le := (evalRarePt?_mem ha0 ha1 pt hpt).1
  obtain ⟨hq_range, hq_dist⟩ := half_dist_le hq01 hq
  obtain ⟨ht_range, ht_dist⟩ := half_dist_le ht0t1 hτ
  have hq0_nn : 0 ≤ (q0 : ℝ) / Sr := div_nonneg (by exact_mod_cast hq0) Sr_pos.le
  have hq1_16 : (q1 : ℝ) / Sr ≤ 1 / 16 := div_Sr_le_sixteenth hq1
  by_cases hfast : (!needA && dq == 0 && dt == 0) = true
  · simp only [hfast, ↓reduceIte, Option.some.injEq] at hmar
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hfast
    have hqd : (dq : ℝ) = 0 := by exact_mod_cast hfast.1.2
    have htd : (dt : ℝ) = 0 := by exact_mod_cast hfast.2
    have hq_d : max ((qm : ℝ) - q0) (q1 - qm) = 0 := by
      have : (dq : ℝ) = max ((qm : ℝ) - q0) (q1 - qm) := by simp [dq]
      linarith
    have ht_d : max ((tm : ℝ) - t0) (t1 - tm) = 0 := by
      have : (dt : ℝ) = max ((tm : ℝ) - t0) (t1 - tm) := by simp [dt]
      linarith
    have hq_le0 : |q - (qm : ℝ) / Sr| ≤ 0 := by
      have h1 : |q - (qm : ℝ) / Sr| ≤ max ((qm : ℝ) - q0) (q1 - qm) / Sr := hq_dist
      rwa [hq_d, zero_div] at h1
    have ht_le0 : |τ - (tm : ℝ) / Sr| ≤ 0 := by
      have h1 : |τ - (tm : ℝ) / Sr| ≤ max ((tm : ℝ) - t0) (t1 - tm) / Sr := ht_dist
      rwa [ht_d, zero_div] at h1
    have hq_eq : q = (qm : ℝ) / Sr := sub_eq_zero.mp (abs_nonpos_iff.mp hq_le0)
    have ht_eq : τ = (tm : ℝ) / Sr := sub_eq_zero.mp (abs_nonpos_iff.mp ht_le0)
    rw [← hmar, hnoA hfast.1.1, hq_eq, ht_eq]; exact hpt_le
  · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hmar
    obtain ⟨⟨da_b, dq_b, dt_b⟩, hder, hmar⟩ := Option.bind_eq_some_iff.mp hmar
    simp only [Option.some.injEq] at hmar
    have hdb := fun {x y q' τ'} hx' hy' hq' hτ' ↦
      evalRareBoxDerivs?_mem (x := x) (y := y) (q := q') (τ := τ') hq0 hq1 hder hx' hy' hq' hτ'
    have hq_nn : 0 ≤ q := hq0_nn.trans hq.1; have hq_16 : q ≤ 1 / 16 := hq.2.trans hq1_16
    have ht0_ge1 : 1 ≤ (t0 : ℝ) / Sr := one_le_div_Sr ht01
    have hxm_0 : 0 ≤ xm := hc0.trans hxm.1; have hxm_1 : xm ≤ 1 := hxm.2.trans (by linarith)
    have hxm1_0 : 0 ≤ xm + 1 / 4096 := by linarith
    have hxm1_1 : xm + 1 / 4096 ≤ 1 := by linarith [hxm.2]
    have hstepA : |psiR q τ x0 (x0 + 1 / 4096) - psiR q τ xm (xm + 1 / 4096)| ≤
        ((if needA then ((IVal.pt da_b).mul da).hi else 0 : ℤ) : ℝ) / Sr := by
      cases needA with
      | false => simp [hnoA rfl]
      | true =>
          simp only [↓reduceIte, psiR, sub_sub_sub_cancel_right]
          exact mvt_IVal_bound (fun α hα ↦ hasDerivAt_rareSmooth_a hq_nn hq_16 (hc0.trans hα.1)
              (by linarith [hα.2]))
            (fun α hα ↦ (hdb (hIcc α hα).1 (hIcc α hα).2 hq hτ).2.2 rfl) hx0 hxm hda hx_dist
    have hstepQ := mvt_IVal_bound (fun t ht ↦ hasDerivAt_psiR_q (hq0_nn.trans ht.1)
        (ht.2.trans hq1_16) (zero_le_one.trans (ht0_ge1.trans hτ.1)) hxm_0 hxm_1 hxm1_0 hxm1_1)
      (fun t ht ↦ (hdb (hIcc xm hxm).1 (hIcc xm hxm).2 ht hτ).1) hq hq_range (IVal.pt_mem dq)
      (by simpa [qm, dq] using hq_dist)
    have hstepT := mvt_IVal_bound (fun t ht ↦ hasDerivAt_psiR_t (hq0_nn.trans hq_range.1)
        (hq_range.2.trans hq1_16) (ht0_ge1.trans ht.1) hxm1_0 hxm1_1)
      (fun t ht ↦ (hdb (hIcc xm hxm).1 (hIcc xm hxm).2 hq_range ht).2.1) hτ ht_range
      (IVal.pt_mem dt) (by simpa [tm, dt] using ht_dist)
    have h1 := abs_sub_le (psiR q τ x0 (x0 + 1 / 4096))
      (psiR ((qm : ℝ) / Sr) τ xm (xm + 1 / 4096))
      (psiR ((qm : ℝ) / Sr) ((tm : ℝ) / Sr) xm (xm + 1 / 4096))
    have h2 := abs_sub_le (psiR q τ x0 (x0 + 1 / 4096)) (psiR q τ xm (xm + 1 / 4096))
      (psiR ((qm : ℝ) / Sr) τ xm (xm + 1 / 4096))
    rw [apply_ite (Int.cast (R := ℝ)), Int.cast_zero] at hstepA
    have htri : |psiR q τ x0 (x0 + 1 / 4096) -
        psiR ((qm : ℝ) / Sr) ((tm : ℝ) / Sr) xm (xm + 1 / 4096)| ≤
        (((if needA then ((IVal.pt da_b).mul da).hi else 0 : ℤ) +
          ((IVal.pt dq_b).mul (IVal.pt dq)).hi + ((IVal.pt dt_b).mul (IVal.pt dt)).hi : ℤ) : ℝ) /
          Sr := by push_cast; rw [add_div, add_div]; linarith
    rw [← hmar, Int.cast_sub, sub_div]; linarith [(abs_le.mp htri).1, hpt_le]

private lemma rat_mem_nat (j : ℕ) {d : ℤ} (hd : 0 < d) :
    (IVal.rat (j : ℤ) d).mem ((j : ℝ) / (d : ℝ)) := by
  simpa using IVal.rat_mem (num := (j : ℤ)) hd

private lemma checkRareLeaf_sound {j0 j1 : ℕ} {q0 q1 t0 t1 gap : ℤ}
    (hj01 : j0 + 1 ≤ j1) (hj1 : j1 ≤ 4096) (hq0 : 0 ≤ q0) (hq01 : q0 ≤ q1) (hq1 : q1 ≤ S / 16)
    (ht01 : S ≤ t0) (ht0t1 : t0 ≤ t1) (hchk : checkRareLeaf j0 j1 q0 q1 t0 t1 gap = true) :
    ∀ {q τ : ℝ} {j : Fin 4096},
      (⟨q0, q1⟩ : IVal).mem q → (⟨t0, t1⟩ : IVal).mem τ → j0 ≤ j.1 → j.1 + 1 ≤ j1 →
      (gap : ℝ) / Sr ≤
        rareSmoothLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096) -
          finiteUpperS q τ := by
  intro q τ j hq hτ hj_lo hj_hi
  have hq0_nn : 0 ≤ (q0 : ℝ) / Sr := div_nonneg (by exact_mod_cast hq0) Sr_pos.le
  have ht0_ge1 : 1 ≤ (t0 : ℝ) / Sr := one_le_div_Sr ht01
  have hj1_pos : 1 ≤ j1 := Nat.le_trans (Nat.le_add_left 1 j0) hj01
  have hc0 : 0 ≤ (j0 : ℝ) / 4096 := by positivity
  have hc1 : ((j1 - 1 : ℕ) : ℝ) / 4096 + 1 / 4096 ≤ 1 := by
    have : ((j1 - 1 : ℕ) : ℝ) + 1 = (j1 : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj1_pos
    have : (j1 : ℝ) ≤ 4096 := by exact_mod_cast hj1
    linarith
  have hx0 : (j.1 : ℝ) / 4096 ∈ Set.Icc ((j0 : ℝ) / 4096) (((j1 - 1 : ℕ) : ℝ) / 4096) :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast hj_lo) (by norm_num),
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j.1 ≤ j1 - 1)) (by norm_num)⟩
  have hpsi_eq : psiR q τ ((j.1 : ℝ) / 4096) ((j.1 : ℝ) / 4096 + 1 / 4096) =
      rareSmoothLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096) - finiteUpperS q τ := by
    rw [psiR, show (j.1 : ℝ) / 4096 + 1 / 4096 = ((j.1 : ℝ) + 1) / 4096 by ring,
      finiteUpperS_eq (hq0_nn.trans hq.1) (zero_le_one.trans (ht0_ge1.trans hτ.1))]
  rw [← hpsi_eq]; rw [checkRareLeaf] at hchk
  simp only [show ¬ j1 ≤ j0 by omega, ↓reduceIte] at hchk
  have match_ge : ∀ {o : Option ℤ},
      (match o with | some m => decide (gap ≤ m) | none => false) = true →
      ∃ m, o = some m ∧ (gap : ℝ) / Sr ≤ (m : ℝ) / Sr := by
    rintro (_ | m) hm; · cases hm
    exact ⟨m, rfl, div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true hm) Sr_pos.le⟩
  have h4096 : (0 : ℤ) < 4096 := by norm_num
  have h8192 : (0 : ℤ) < 8192 := by norm_num
  by_cases hcell : j1 - j0 = 1
  · simp only [beq_iff_eq.mpr hcell, ↓reduceIte] at hchk
    obtain ⟨m, hres, hm_le⟩ := match_ge hchk
    have hj_eq : j.1 = j0 := by omega
    have ha0 := rat_mem_nat j0 h4096
    have ha1 : (IVal.rat (j1 : ℤ) 4096).mem ((j0 : ℝ) / 4096 + 1 / 4096) := by
      have : (j1 : ℝ) / 4096 = (j0 : ℝ) / 4096 + 1 / 4096 := by
        rw [show j1 = j0 + 1 by omega]; push_cast; ring
      simpa [this] using rat_mem_nat j1 h4096
    have hxm : (j0 : ℝ) / 4096 ∈ Set.Icc ((j0 : ℝ) / 4096) (((j1 - 1 : ℕ) : ℝ) / 4096) :=
      ⟨le_rfl,
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j0 ≤ j1 - 1)) (by norm_num)⟩
    have hIcc : ∀ α ∈ Set.Icc ((j0 : ℝ) / 4096) (((j1 - 1 : ℕ) : ℝ) / 4096),
        (IVal.rat (j0 : ℤ) 4096).mem α ∧ (IVal.rat (j1 : ℤ) 4096).mem (α + 1 / 4096) := by
      intro α hα; have hup : ((j1 - 1 : ℕ) : ℝ) / 4096 = (j0 : ℝ) / 4096 := by
        rw [show j1 - 1 = j0 by omega]
      rw [show α = (j0 : ℝ) / 4096 by linarith [hα.1, hα.2]]; exact ⟨ha0, ha1⟩
    exact hm_le.trans (rareMargin?_sound hq0 hq01 hq1 ht01 ht0t1 hc0 hc1 hIcc hx0 hxm ha0 ha1
      (IVal.pt_mem 0) (by simp [hj_eq]) (fun _ ↦ by rw [hj_eq]) hres hq hτ)
  · simp only [beq_false_of_ne hcell, Bool.false_eq_true, ↓reduceIte] at hchk
    obtain ⟨m, hres, hm_le⟩ := match_ge hchk
    have ham0 := rat_mem_nat (j0 + j1 - 1) h8192
    have ham1 : (IVal.rat ((j0 + j1 + 1 : ℕ) : ℤ) 8192).mem
        (((j0 + j1 - 1 : ℕ) : ℝ) / 8192 + 1 / 4096) := by
      have hcast : ((j0 + j1 - 1 : ℕ) : ℝ) + 2 = ((j0 + j1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j0 + j1 - 1 + 2 = j0 + j1 + 1)
      have heq : ((j0 + j1 + 1 : ℕ) : ℝ) / 8192 = ((j0 + j1 - 1 : ℕ) : ℝ) / 8192 + 1 / 4096 := by
        linarith
      have hm := rat_mem_nat (j0 + j1 + 1) h8192; rwa [← heq]
    have hda := rat_mem_nat (j1 - j0 - 1) h8192
    have hxm : ((j0 + j1 - 1 : ℕ) : ℝ) / 8192 ∈
        Set.Icc ((j0 : ℝ) / 4096) (((j1 - 1 : ℕ) : ℝ) / 4096) := by
      have : 2 * (j0 : ℝ) ≤ ((j0 + j1 - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * j0 ≤ j0 + j1 - 1)
      have : ((j0 + j1 - 1 : ℕ) : ℝ) ≤ 2 * ((j1 - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j0 + j1 - 1 ≤ 2 * (j1 - 1))
      constructor <;> linarith
    have hdist : |(j.1 : ℝ) / 4096 - ((j0 + j1 - 1 : ℕ) : ℝ) / 8192| ≤
        ((j1 - j0 - 1 : ℕ) : ℝ) / 8192 := by
      have : ((j0 + j1 - 1 : ℕ) : ℝ) ≤ 2 * (j.1 : ℝ) + ((j1 - j0 - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j0 + j1 - 1 ≤ 2 * j.1 + (j1 - j0 - 1))
      have : 2 * (j.1 : ℝ) ≤ ((j0 + j1 - 1 : ℕ) : ℝ) + ((j1 - j0 - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * j.1 ≤ j0 + j1 - 1 + (j1 - j0 - 1))
      rw [abs_le]; constructor <;> linarith
    have hIcc : ∀ α ∈ Set.Icc ((j0 : ℝ) / 4096) (((j1 - 1 : ℕ) : ℝ) / 4096),
        (⟨(IVal.rat (j0 : ℤ) 4096).lo, (IVal.rat ((j1 - 1 : ℕ) : ℤ) 4096).hi⟩ : IVal).mem α ∧
        (⟨(IVal.rat ((j0 + 1 : ℕ) : ℤ) 4096).lo, (IVal.rat (j1 : ℤ) 4096).hi⟩ : IVal).mem
          (α + 1 / 4096) := by
      intro α hα; have r0 := rat_mem_nat j0 h4096; have r1 := rat_mem_nat (j1 - 1) h4096
      have r2 := rat_mem_nat (j0 + 1) h4096; have r3 := rat_mem_nat j1 h4096
      have h2a : ((j0 + 1 : ℕ) : ℝ) / 4096 = (j0 : ℝ) / 4096 + 1 / 4096 := by push_cast; ring
      have hcast : ((j1 - 1 : ℕ) : ℝ) + 1 = (j1 : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hj1_pos
      have h3a : (j1 : ℝ) / 4096 = ((j1 - 1 : ℕ) : ℝ) / 4096 + 1 / 4096 := by linarith
      exact ⟨⟨r0.1.trans hα.1, hα.2.trans r1.2⟩,
        ⟨r2.1.trans (by linarith [hα.1, h2a]),
          (by linarith [hα.2, h3a] : α + 1 / 4096 ≤ (j1 : ℝ) / 4096).trans r3.2⟩⟩
    exact hm_le.trans (rareMargin?_sound hq0 hq01 hq1 ht01 ht0t1 hc0 hc1 hIcc hx0 hxm ham0 ham1
      hda hdist (fun htf ↦ Bool.noConfusion htf) hres hq hτ)

/-- Soundness theorem connecting a `decide`-verified certificate tree for `checkRareLeaf` and a
large-rate floor check `checkRareFloorBox` to a uniform lower bound on `deltaRare q τ`. -/
lemma verifyRare_deltaRare_box {q0 q1 t0 t1 gap : ℤ} (tree : CertTree)
    (hq0 : 0 ≤ q0) (hq01 : q0 ≤ q1) (hq1 : q1 ≤ S / 16) (ht0 : S ≤ t0) (ht01 : t0 ≤ t1)
    (hfl : checkRareFloorBox q0 q1 t0 gap = true)
    (hchk : verifyTree checkRareLeaf 0 4096 q0 q1 t0 t1 gap tree = true) :
    ∀ {q τ : ℝ}, (⟨q0, q1⟩ : IVal).mem q → (⟨t0, t1⟩ : IVal).mem τ →
      (gap : ℝ) / Sr ≤ deltaRare q τ := by
  intro q τ hq hτ; rw [deltaRare_def, finiteLowerR_def]
  have hq_nn : 0 ≤ q := (div_nonneg (by exact_mod_cast hq0) Sr_pos.le).trans hq.1
  have hq_16 : q ≤ 1 / 16 := hq.2.trans (div_Sr_le_sixteenth hq1)
  have hτ_nn : 0 ≤ τ := zero_le_one.trans ((one_le_div_Sr ht0).trans hτ.1)
  have hfl_b := checkRareFloorBox_sound hq0 hq1 (by norm_num at ht0; omega) hfl hq hτ.1
  have hinf : (gap : ℝ) / Sr + finiteUpperS q τ ≤ (Finset.univ : Finset (Fin 4096)).inf'
      Finset.univ_nonempty fun j ↦ rareLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096) :=
    Finset.le_inf' _ _ fun j _ ↦ by
      have : ((j.1 : ℝ) + 1) / 4096 ≤ 1 := by
        have : (j.1 : ℝ) + 1 ≤ 4096 := by exact_mod_cast j.isLt
        linarith
      rw [rareLowerTerm_eq_min_smooth hq_nn hq_16 hτ_nn (by positivity) this]
      have hsm := verifyTree_sound checkRareLeaf (fun g q τ j ↦ (g : ℝ) / Sr ≤
          rareSmoothLowerTerm q τ ((j.1 : ℝ) / 4096) (((j.1 : ℝ) + 1) / 4096) - finiteUpperS q τ)
        (fun h1 h2 h3 h4 h5 h6 h7 h8 ↦ checkRareLeaf_sound h1 h2 h3 h4 h5 h6 h7 h8)
        tree (by norm_num) le_rfl hq0 hq01 hq1 ht0 ht01 hchk hq hτ (Nat.zero_le j.1) j.isLt
      exact le_min (by linarith only [hfl_b.2]) (by linarith only [hsm])
  linarith only [le_min (by linarith only [hfl_b.1] : (gap : ℝ) / Sr + finiteUpperS q τ ≤
    rareLargeRateFloor q) hinf]

end Papers.arxiv_2610_16845
