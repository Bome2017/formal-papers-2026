module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Milanian, Alex Dytso, Martina
   Cardone, "$\alpha$-Mutual Information for the Gaussian Noise Channel", arXiv:2604.10922 (v3),
   https://arxiv.org/abs/2604.10922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10922.RenyiEntropyBounds

import PaperLib.Data.EReal.Scaling
import Mathlib.MeasureTheory.Function.Floor

/-!
# Uniform-Quantizer Characterization of Rényi Information Dimension (`arXiv:2604.10922v3`)

Equivalence between the $\ell_\infty$-ball definition of Rényi information dimension
$d_\alpha(\mathsf{X})$ and the uniform-quantizer limit $\lim_{m \to \infty}
H_\alpha(\langle \mathsf{X} \rangle_m) / \log m$, together with nonnegativity and $[0, 1]$ range
bounds for all $\alpha > 0$, formalizing `ArXiv_Revision_v2.tex:238-244` of Milanian, Dytso, and
Cardone, *"$\alpha$-Mutual Information for the Gaussian Noise Channel"* (`arXiv:2604.10922v3`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_10922.lowerRenyiInfoDim_eq_liminf_uniformQuantizer`,
  `Papers.arxiv_2604_10922.upperRenyiInfoDim_eq_limsup_uniformQuantizer`,
  `Papers.arxiv_2604_10922.hasRenyiInfoDim_iff_tendsto_uniformQuantizer`:
  uniform-quantizer characterizations of $\underline{d}_\alpha(\mathsf{X})$,
  $\overline{d}_\alpha(\mathsf{X})$, and $d_\alpha(\mathsf{X})$ for every $\alpha > 0$.
- `Papers.arxiv_2604_10922.lowerRenyiInfoDim_nonneg`,
  `Papers.arxiv_2604_10922.upperRenyiInfoDim_le_one_of_floor_lt_top`,
  `Papers.arxiv_2604_10922.renyiEntropyRV_floor_lt_top_of_lowerRenyiInfoDim_lt_top`:
  nonnegativity $0 \le \underline{d}_\alpha(\mathsf{X})$ and equivalence between
  $H_\alpha(\lfloor \mathsf{X} \rfloor) < \infty$ and $\overline{d}_\alpha(\mathsf{X}) \le 1$.

## Source correspondence

- `ArXiv_Revision_v2.tex:238-244` (uniform-quantizer characterization of $d_\alpha(\mathsf{X})$):
  `lowerRenyiInfoDim_eq_liminf_uniformQuantizer`, `upperRenyiInfoDim_eq_limsup_uniformQuantizer`,
  `hasRenyiInfoDim_iff_tendsto_uniformQuantizer`, `lowerRenyiInfoDim_nonneg`,
  `upperRenyiInfoDim_le_one_of_floor_lt_top`,
  `renyiEntropyRV_floor_lt_top_of_lowerRenyiInfoDim_lt_top`.
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

private lemma ofReal_ne_zero_of_pos {α : ℝ} (hα : 0 < α) : ENNReal.ofReal α ≠ 0 :=
  (ENNReal.ofReal_pos.mpr hα).ne'

private lemma ofReal_ne_one_of_ne_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    ENNReal.ofReal α ≠ 1 :=
  fun h ↦ hα1 (by simpa [hα0.le] using congrArg ENNReal.toReal h)

private lemma pmf_tsum_rpow_pos {ι : Type*} (p : PMF ι) (α : ℝ) : 0 < ∑' i : ι, (p i) ^ α := by
  obtain ⟨i0, hi0⟩ := p.support_nonempty
  exact (ENNReal.rpow_pos ((p.apply_pos_iff i0).mpr hi0) (p.apply_ne_top i0)).trans_le
    (le_tsum (fun i ↦ (p i) ^ α) i0)

private lemma pmf_neg_mul_log_nonneg {α : Type*} (p : PMF α) (a : α) :
    0 ≤ -(p a).toReal * Real.log (p a).toReal := by
  nlinarith [ENNReal.toReal_nonneg (a := p a),
    Real.log_nonpos (ENNReal.toReal_nonneg (a := p a))
      (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a))]

private lemma pmf_one_le_tsum_rpow {ι : Type*} (p : PMF ι) {α : ℝ} (hα : α ≤ 1) :
    1 ≤ ∑' i : ι, (p i) ^ α :=
  p.tsum_coe ▸ tsum_le_tsum fun i ↦ by
    simpa using ENNReal.rpow_le_rpow_of_exponent_ge (p.coe_le_one i) hα

/-! ### Uniform-Quantizer Characterization of Rényi Information Dimension -/

private def ballRenyiEntropy (α : ℝ) (P : Measure ℝ) (ε : ℝ) : ℝ≥0∞ :=
  if α = 1 then ∫⁻ x, (-ENNReal.log (P (closedBallInf x ε))).toENNReal ∂P
  else ((((1 - α)⁻¹ : ℝ) : EReal) *
    ENNReal.log (∫⁻ x, (P (closedBallInf x ε)) ^ (α - 1) ∂P)).toENNReal

private lemma ennreal_rpow_anti_of_nonpos {u v : ℝ≥0∞} (huv : u ≤ v) {p : ℝ} (hp : p ≤ 0) :
    v ^ p ≤ u ^ p := by
  conv_lhs => rw [← neg_neg p, ENNReal.rpow_neg]
  conv_rhs => rw [← neg_neg p, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow huv (neg_nonneg.mpr hp))

private lemma renyiBallRatio_eq_ballRenyiEntropy_div (P : Measure ℝ) [IsProbabilityMeasure P]
    {α ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    renyiBallRatio α P ε = (ballRenyiEntropy α P ε : EReal) / ((-Real.log ε : ℝ) : EReal) := by
  have hlog : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
  by_cases hα1 : α = 1
  · subst hα1; simp only [renyiBallRatio_one hε0 hε1.ne P, ballRenyiEntropy, ↓reduceIte]
    rw [div_eq_mul_inv, ← EReal.coe_inv, mul_comm]
  · simp only [renyiBallRatio_of_ne_one hα1 hε0 hε1.ne P, ballRenyiEntropy, hα1, ↓reduceIte]
    set B : ℝ≥0∞ := ∫⁻ x, (P (closedBallInf x ε)) ^ (α - 1) ∂P
    have hnn : 0 ≤ (((1 - α)⁻¹ : ℝ) : EReal) * ENNReal.log B := by
      rcases lt_or_gt_of_ne hα1 with hlt | hgt
      · have h1B : 1 ≤ B := (by simp : (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂P).trans_le
          (lintegral_mono fun _ ↦ by
            simpa using ennreal_rpow_anti_of_nonpos (prob_le_one (μ := P)) (sub_nonpos.mpr hlt.le))
        exact EReal.mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_nonneg.mpr hlt.le)))
          (ENNReal.zero_le_log_iff.mpr h1B)
      · have hB1 : B ≤ 1 := (lintegral_mono fun _ ↦ by
          simpa using ENNReal.rpow_le_rpow (prob_le_one (μ := P))
            (sub_nonneg.mpr hgt.le)).trans_eq (by simp)
        rw [show (0 : EReal) = (((1 - α)⁻¹ : ℝ) : EReal) * 0 by simp,
          EReal.coe_mul_le_coe_mul_iff_of_neg (inv_lt_zero.mpr (sub_neg.mpr hgt))]
        simpa using ENNReal.log_monotone hB1
    rw [EReal.coe_toENNReal hnn, div_eq_mul_inv, ← EReal.coe_inv,
      mul_comm _ (((-Real.log ε)⁻¹ : ℝ) : EReal), ← mul_assoc, ← EReal.coe_mul]
    congr 2; have hsub : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
    field_simp [hlog.ne', hsub]; ring

private lemma ballRenyiEntropy_anti (P : Measure ℝ) {α ε₁ ε₂ : ℝ} (h12 : ε₁ ≤ ε₂) :
    ballRenyiEntropy α P ε₂ ≤ ballRenyiEntropy α P ε₁ := by
  have hball : ∀ x : ℝ, P (closedBallInf x ε₁) ≤ P (closedBallInf x ε₂) := fun x ↦
    measure_mono fun y hy ↦ by rw [mem_closedBallInf_iff_abs_le] at hy ⊢; exact hy.trans h12
  by_cases hα1 : α = 1
  · subst hα1; simp only [ballRenyiEntropy, ↓reduceIte]
    exact lintegral_mono fun x ↦ EReal.toENNReal_le_toENNReal
      (EReal.neg_le_neg_iff.mpr (ENNReal.log_monotone (hball x)))
  · simp only [ballRenyiEntropy, hα1, ↓reduceIte]
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · exact EReal.toENNReal_le_toENNReal (mul_le_mul_of_nonneg_left (ENNReal.log_monotone
        (lintegral_mono fun x ↦ ennreal_rpow_anti_of_nonpos (hball x) (sub_nonpos.mpr hlt.le)))
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))))
    · exact EReal.toENNReal_le_toENNReal ((EReal.coe_mul_le_coe_mul_iff_of_neg
        (inv_lt_zero.mpr (sub_neg.mpr hgt))).mpr (ENNReal.log_monotone
          (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hball x) (sub_nonneg.mpr hgt.le))))

private lemma lintegral_eq_tsum_quantizer (m : ℕ) (P : Measure ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂P = ∑' l : ℤ, ∫⁻ x in {x : ℝ | ⌊(m : ℝ) * x⌋ = l}, f x ∂P := by
  let cell : ℤ → Set ℝ := fun l ↦ {x : ℝ | ⌊(m : ℝ) * x⌋ = l}
  have hmeas : ∀ l : ℤ, MeasurableSet (cell l) := fun l ↦
    (Int.measurable_floor.comp (measurable_const.mul measurable_id)) (measurableSet_singleton l)
  have hP : P = Measure.sum (fun l : ℤ ↦ P.restrict (cell l)) := by
    ext s hs; rw [Measure.sum_apply _ hs]; simp_rw [Measure.restrict_apply hs]
    rw [← measure_iUnion (f := fun l : ℤ ↦ s ∩ cell l) (fun i j hij ↦
      Set.disjoint_left.mpr fun x hi hj ↦ hij (hi.2.symm.trans hj.2)) fun l ↦ hs.inter (hmeas l)]
    congr 1; ext x; simp [cell]
  conv_lhs => rw [hP]
  exact lintegral_sum_measure f _

private lemma measure_quantizer_le_closedBallInf_and_le_sum {m : ℕ} (hm : 0 < m) (P : Measure ℝ)
    {l : ℤ} {x : ℝ} (hx : ⌊(m : ℝ) * x⌋ = l) :
    P {y : ℝ | ⌊(m : ℝ) * y⌋ = l} ≤ P (closedBallInf x (1 / (m : ℝ))) ∧
      P (closedBallInf x (1 / (m : ℝ))) ≤
        P {y : ℝ | ⌊(m : ℝ) * y⌋ = l - 1} + P {y : ℝ | ⌊(m : ℝ) * y⌋ = l} +
          P {y : ℝ | ⌊(m : ℝ) * y⌋ = l + 1} := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨hx1, hx2⟩ := Int.floor_eq_iff.mp hx
  constructor
  · refine measure_mono fun y hy ↦ ?_
    obtain ⟨hy1, hy2⟩ := Int.floor_eq_iff.mp hy; rw [mem_closedBallInf]
    refine ⟨(mul_le_mul_iff_of_pos_left hmR).mp ?_, (mul_le_mul_iff_of_pos_left hmR).mp ?_⟩
    · rw [mul_sub, mul_one_div_cancel hmR.ne']; linarith
    · rw [mul_add, mul_one_div_cancel hmR.ne']; linarith
  · have hsub : closedBallInf x (1 / (m : ℝ)) ⊆
        {y : ℝ | ⌊(m : ℝ) * y⌋ = l - 1} ∪ {y : ℝ | ⌊(m : ℝ) * y⌋ = l} ∪
          {y : ℝ | ⌊(m : ℝ) * y⌋ = l + 1} := fun y hy ↦ by
      rw [mem_closedBallInf] at hy
      have hlo := mul_le_mul_of_nonneg_left hy.1 hmR.le
      have hhi := mul_le_mul_of_nonneg_left hy.2 hmR.le
      rw [mul_sub, mul_one_div_cancel hmR.ne'] at hlo
      rw [mul_add, mul_one_div_cancel hmR.ne'] at hhi
      have hz1 : l - 1 ≤ ⌊(m : ℝ) * y⌋ := Int.le_floor.mpr (by push_cast; linarith)
      have hz2 : ⌊(m : ℝ) * y⌋ < l + 2 := by
        by_contra hge; push Not at hge
        have hgeR : ((l + 2 : ℤ) : ℝ) ≤ (⌊(m : ℝ) * y⌋ : ℝ) := by exact_mod_cast hge
        linarith [Int.floor_le ((m : ℝ) * y),
          show ((l + 2 : ℤ) : ℝ) = (l : ℝ) + 2 by push_cast; ring]
      simp only [Set.mem_union, Set.mem_ofPred_eq]; omega
    exact (measure_mono hsub).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))

private lemma ennreal_neg_log_mul_eq {u v : ℝ≥0∞} (hu0 : u ≠ 0) (hu1 : u ≤ 1) (hv : v ≠ ∞) :
    (-ENNReal.log u).toENNReal * v = ENNReal.ofReal (-v.toReal * Real.log u.toReal) := by
  have hv_eq : v = ENNReal.ofReal v.toReal := (ENNReal.ofReal_toReal hv).symm
  nth_rw 1 [hv_eq]
  rw [ENNReal.log_pos_real hu0 (hu1.trans_lt ENNReal.one_lt_top).ne, ← EReal.coe_neg,
    EReal.real_coe_toENNReal, ← ENNReal.ofReal_mul (neg_nonneg.mpr (Real.log_nonpos
      ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top hu1)))]
  ring_nf

private lemma exists_add_const_ballRenyiEntropy_uniformQuantizer (P : Measure ℝ)
    [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ m : ℕ, 0 < m →
      ballRenyiEntropy α P (1 / (m : ℝ)) ≤
        renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P + ENNReal.ofReal c₀ ∧
      renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P ≤
        ballRenyiEntropy α P (1 / (m : ℝ)) + ENNReal.ofReal c₀ := by
  let c : ℝ≥0∞ := ENNReal.ofReal ((4 : ℝ) ^ (-(1 / α)))
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
  let M : ℝ≥0∞ := (1 + 2 * c⁻¹) ^ (1 - α)
  let K : ℝ≥0∞ := 2 * M + 1
  let c₀ : ℝ := if α < 1 then (1 - α)⁻¹ * Real.log K.toReal
    else if α = 1 then Real.log 3 else ((α + 1) / (α - 1)) * Real.log 3
  have h1K : 1 ≤ K := le_add_self
  have hK_lt : α < 1 → K < ∞ := fun hlt ↦ ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by simp) (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hlt.le)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
        ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr hc_pos.ne')⟩)), ENNReal.one_lt_top⟩
  have hc₀_nn : 0 ≤ c₀ := by
    dsimp only [c₀]; split_ifs with hlt heq
    · exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))
        (Real.log_nonneg (by simpa using ENNReal.toReal_mono (hK_lt hlt).ne h1K))
    · exact Real.log_nonneg (by norm_num)
    · have hgt : 1 < α := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      exact mul_nonneg (div_nonneg (by linarith) (sub_nonneg.mpr hgt.le))
        (Real.log_nonneg (by norm_num))
  refine ⟨c₀, hc₀_nn, fun m hm ↦ ?_⟩
  rw [renyiEntropyRV_uniformQuantizer_eq hm]
  have hq_sum : HasSum (fun l : ℤ ↦ P {x : ℝ | ⌊(m : ℝ) * x⌋ = l}) 1 :=
    hasSum_fiber_of_countable (Int.measurable_floor.comp (measurable_const.mul measurable_id)) P
  let q : PMF ℤ := ⟨fun l ↦ P {x : ℝ | ⌊(m : ℝ) * x⌋ = l}, hq_sum⟩
  have hrv_q : renyiEntropyRV (ENNReal.ofReal α) (fun x : ℝ ↦ ⌊(m : ℝ) * x⌋) P =
      pmfRenyiEntropy (ENNReal.ofReal α) q := renyiEntropyRV_of_hasSum _ hq_sum
  rw [hrv_q]
  let S : ℤ → ℝ≥0∞ := fun l ↦ q (l - 1) + q l + q (l + 1)
  have hsh3 : ∀ f : ℤ → ℝ≥0∞,
      (∑' l : ℤ, (f (l - 1) + f l + f (l + 1))) = 3 * ∑' l : ℤ, f l := fun f ↦ by
    have hm1 : (∑' l : ℤ, f (l - 1)) = ∑' l : ℤ, f l := (Equiv.subRight (1 : ℤ)).tsum_eq f
    have hp1 : (∑' l : ℤ, f (l + 1)) = ∑' l : ℤ, f l := (Equiv.addRight (1 : ℤ)).tsum_eq f
    rw [tsum_add, tsum_add, hm1, hp1]; ring
  have hcell_meas : ∀ l : ℤ, MeasurableSet {x : ℝ | ⌊(m : ℝ) * x⌋ = l} := fun l ↦
    (Int.measurable_floor.comp (measurable_const.mul measurable_id)) (measurableSet_singleton l)
  have hdisj : ∀ a b : ℤ, a ≠ b →
      Disjoint {x : ℝ | ⌊(m : ℝ) * x⌋ = a} {x : ℝ | ⌊(m : ℝ) * x⌋ = b} :=
    fun _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.symm.trans hb)
  have hS_le1 : ∀ l : ℤ, S l ≤ 1 := fun l ↦ by
    change P {x : ℝ | ⌊(m : ℝ) * x⌋ = l - 1} + P {x : ℝ | ⌊(m : ℝ) * x⌋ = l} +
        P {x : ℝ | ⌊(m : ℝ) * x⌋ = l + 1} ≤ 1
    rw [← measure_union (hdisj _ _ (by omega)) (hcell_meas l),
      ← measure_union ((hdisj _ _ (by omega)).union_left (hdisj _ _ (by omega)))
        (hcell_meas (l + 1))]
    exact prob_le_one
  have hSl0 : ∀ l : ℤ, q l ≠ 0 → S l ≠ 0 := fun l hql0 h0 ↦ by
    simp only [S, add_eq_zero] at h0; exact hql0 h0.1.2
  have hSl_top : ∀ l : ℤ, S l ≠ ∞ := fun l ↦ ((hS_le1 l).trans_lt ENNReal.one_lt_top).ne
  rcases lt_trichotomy α 1 with hα_lt | rfl | hα_gt
  · simp only [c₀, hα_lt, hα_lt.ne, ballRenyiEntropy, ↓reduceIte]
    rw [pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hα)
      (ofReal_ne_one_of_ne_one hα hα_lt.ne) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hα.le]
    let B : ℝ≥0∞ := ∫⁻ x, (P (closedBallInf x (1 / (m : ℝ)))) ^ (α - 1) ∂P
    let Q : ℝ≥0∞ := ∑' l : ℤ, (q l) ^ α
    have hc_pow : c ^ α = 4⁻¹ := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by positivity), neg_mul,
        one_div_mul_cancel hα.ne', Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos (by positivity)]
      norm_num
    have hB_le_Q : B ≤ Q := by
      dsimp only [B, Q]; rw [lintegral_eq_tsum_quantizer m P]; refine tsum_le_tsum fun l ↦ ?_
      by_cases hql0 : q l = 0
      · have h0 : P.restrict {x : ℝ | ⌊(m : ℝ) * x⌋ = l} = 0 :=
          Measure.measure_univ_eq_zero.mp (by rw [Measure.restrict_apply_univ]; exact hql0)
        simp [h0, hql0, ENNReal.zero_rpow_of_pos hα]
      · refine (lintegral_mono_ae ((ae_restrict_mem (hcell_meas l)).mono fun x hx ↦
          ennreal_rpow_anti_of_nonpos (measure_quantizer_le_closedBallInf_and_le_sum hm P hx).1
            (sub_nonpos.mpr hα_lt.le))).trans_eq ?_
        rw [lintegral_const, Measure.restrict_apply_univ]; change (q l) ^ (α - 1) * q l = (q l) ^ α
        nth_rw 2 [← ENNReal.rpow_one (q l)]
        rw [← ENNReal.rpow_add _ _ hql0 (q.apply_ne_top l)]; ring_nf
    refine ⟨(EReal.toENNReal_le_toENNReal (mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone hB_le_Q)
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_nonneg.mpr hα_lt.le))))).trans le_self_add, ?_⟩
    have hsum_le_B : (∑' l : ℤ, q l * (S l) ^ (α - 1)) ≤ B := by
      dsimp only [B]; rw [lintegral_eq_tsum_quantizer m P]; refine tsum_le_tsum fun l ↦ ?_
      by_cases hql0 : q l = 0
      · simp [hql0]
      · refine (by rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]; rfl :
          q l * (S l) ^ (α - 1) = _).trans_le (lintegral_mono_ae
          ((ae_restrict_mem (hcell_meas l)).mono fun x hx ↦ ennreal_rpow_anti_of_nonpos
            (measure_quantizer_le_closedBallInf_and_le_sum hm P hx).2 (sub_nonpos.mpr hα_lt.le)))
    have h1B : 1 ≤ B := (q.tsum_coe.symm.trans_le (tsum_le_tsum fun l ↦ by
      simpa using mul_le_mul_of_nonneg_left
        (ennreal_rpow_anti_of_nonpos (hS_le1 l) (sub_nonpos.mpr hα_lt.le)) zero_le)).trans
      hsum_le_B
    have hpt : ∀ l : ℤ, (q l) ^ α ≤
        M * (q l * (S l) ^ (α - 1)) + 4⁻¹ * ((q (l - 1)) ^ α + (q (l + 1)) ^ α) := fun l ↦ by
      by_cases hql0 : q l = 0
      · simp [hql0, ENNReal.zero_rpow_of_pos hα]
      · let u := max (q (l - 1)) (q (l + 1))
        by_cases hcu : c * u ≤ q l
        · have hu_le : u ≤ c⁻¹ * q l := by
            simpa [← mul_assoc, ENNReal.inv_mul_cancel hc_pos.ne' ENNReal.ofReal_ne_top] using
              mul_le_mul_of_nonneg_left hcu (zero_le (a := c⁻¹))
          have hSl_le : S l ≤ (1 + 2 * c⁻¹) * q l := calc
            S l ≤ u + q l + u := add_le_add (add_le_add (le_max_left _ _) le_rfl) (le_max_right _ _)
            _ = q l + 2 * u := by ring
            _ ≤ q l + 2 * (c⁻¹ * q l) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hu_le zero_le)
            _ = (1 + 2 * c⁻¹) * q l := by ring
          have h1 : (S l) ^ (1 - α) ≤ M * (q l) ^ (1 - α) :=
            (ENNReal.rpow_le_rpow hSl_le (sub_nonneg.mpr hα_lt.le)).trans_eq
              (ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hα_lt.le))
          have h2 : 1 ≤ M * (q l) ^ (1 - α) * (S l) ^ (α - 1) := calc
            (1 : ℝ≥0∞) = (S l) ^ ((1 - α) + (α - 1)) := by norm_num
            _ = (S l) ^ (1 - α) * (S l) ^ (α - 1) := ENNReal.rpow_add _ _ (hSl0 l hql0) (hSl_top l)
            _ ≤ M * (q l) ^ (1 - α) * (S l) ^ (α - 1) := mul_le_mul_of_nonneg_right h1 zero_le
          refine (?_ : (q l) ^ α ≤ M * (q l * (S l) ^ (α - 1))).trans le_self_add
          calc (q l) ^ α = (q l) ^ α * 1 := (mul_one _).symm
            _ ≤ (q l) ^ α * (M * (q l) ^ (1 - α) * (S l) ^ (α - 1)) :=
              mul_le_mul_of_nonneg_left h2 zero_le
            _ = M * ((q l) ^ α * (q l) ^ (1 - α)) * (S l) ^ (α - 1) := by ring
            _ = M * (q l * (S l) ^ (α - 1)) := by
              rw [← ENNReal.rpow_add _ _ hql0 (q.apply_ne_top l),
                show α + (1 - α) = 1 by ring, ENNReal.rpow_one, mul_assoc]
        · have hu_pow : u ^ α ≤ (q (l - 1)) ^ α + (q (l + 1)) ^ α := by
            dsimp only [u]
            rcases max_cases (q (l - 1)) (q (l + 1)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
            · exact le_self_add
            · exact le_add_self
          refine ((ENNReal.rpow_le_rpow (le_of_not_ge hcu) hα.le).trans ?_).trans le_add_self
          rw [ENNReal.mul_rpow_of_nonneg _ _ hα.le, hc_pow]
          exact mul_le_mul_of_nonneg_left hu_pow zero_le
    have hQ_le_KB : Q ≤ K * B := by
      have hIcc : ∀ N : ℕ, (∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (q l) ^ α) ≤ K * B := fun N ↦ by
        let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
        let A := ∑ l ∈ I, (q l) ^ α
        have hA_ne_top : A ≠ ∞ := (ENNReal.sum_lt_top.mpr fun l _ ↦
          ENNReal.rpow_lt_top_of_nonneg hα.le (q.apply_ne_top l)).ne
        have hq_le1 : ∀ k : ℤ, (q k) ^ α ≤ 1 := fun k ↦ by
          simpa using ENNReal.rpow_le_rpow (q.coe_le_one k) hα.le
        have hsh : ∀ d : ℤ, d = -1 ∨ d = 1 → ∑ l ∈ I, (q (l + d)) ^ α ≤ A + 1 := fun d hd ↦ by
          let b : ℤ := if d = -1 then -(N : ℤ) - 1 else (N : ℤ) + 1
          have hb : b ∉ I := by simp only [b, I, Finset.mem_Icc]; rcases hd with rfl | rfl <;> simp
          have hsub : I.image (· + d) ⊆ insert b I := fun k hk ↦ by
            rcases Finset.mem_image.mp hk with ⟨l, hl, rfl⟩
            rw [Finset.mem_Icc] at hl; simp only [b, I, Finset.mem_insert, Finset.mem_Icc]
            rcases hd with rfl | rfl <;> simp <;> omega
          rw [← Finset.sum_image (f := fun k ↦ (q k) ^ α) fun _ _ _ _ h ↦ add_left_injective d h]
          exact (Finset.sum_le_sum_of_subset hsub).trans (by
            rw [Finset.sum_insert hb, add_comm]; exact add_le_add le_rfl (hq_le1 b))
        have hsum_I_le_B : ∑ l ∈ I, q l * (S l) ^ (α - 1) ≤ B := by
          refine (?_ : _ ≤ ∑' l : ℤ, q l * (S l) ^ (α - 1)).trans hsum_le_B
          rw [tsum_eq_iSup_sum]; exact le_iSup (fun u : Finset ℤ ↦ ∑ l ∈ u, q l * (S l) ^ (α - 1)) I
        have hsum_I : A ≤ M * B + 4⁻¹ * ((A + 1) + (A + 1)) := by
          calc A ≤ ∑ l ∈ I, (M * (q l * (S l) ^ (α - 1)) +
                4⁻¹ * ((q (l - 1)) ^ α + (q (l + 1)) ^ α)) := Finset.sum_le_sum fun l _ ↦ hpt l
            _ = M * (∑ l ∈ I, q l * (S l) ^ (α - 1)) +
                4⁻¹ * ((∑ l ∈ I, (q (l + -1)) ^ α) + ∑ l ∈ I, (q (l + 1)) ^ α) := by
              simp_rw [sub_eq_add_neg]; rw [Finset.sum_add_distrib, ← Finset.mul_sum,
                ← Finset.mul_sum, Finset.sum_add_distrib]
            _ ≤ M * B + 4⁻¹ * ((A + 1) + (A + 1)) := add_le_add
              (mul_le_mul_of_nonneg_left hsum_I_le_B zero_le)
              (mul_le_mul_of_nonneg_left (add_le_add (hsh (-1) (Or.inl rfl))
                (hsh 1 (Or.inr rfl))) zero_le)
        have h2A : A + A ≤ (2 * M * B + 1) + A := by
          have hmul := mul_le_mul_of_nonneg_left hsum_I zero_le (a := (2 : ℝ≥0∞))
          have h24 : (2 : ℝ≥0∞) * 4⁻¹ * 2 = 1 := by
            rw [mul_comm _ (2 : ℝ≥0∞), ← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
          have hrhs : (2 : ℝ≥0∞) * (M * B + 4⁻¹ * ((A + 1) + (A + 1))) = (2 * M * B + 1) + A := by
            calc (2 : ℝ≥0∞) * (M * B + 4⁻¹ * ((A + 1) + (A + 1)))
                = 2 * M * B + (2 * 4⁻¹ * 2) * (A + 1) := by ring
              _ = (2 * M * B + 1) + A := by rw [h24, one_mul]; ring
          rwa [two_mul, hrhs] at hmul
        exact ((ENNReal.add_le_add_iff_right hA_ne_top).mp h2A).trans
          ((add_le_add le_rfl h1B).trans_eq (by simp only [K]; ring))
      dsimp only [Q]; rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
      exact (Finset.sum_le_sum_of_subset fun l hl ↦ by
        have hle := Finset.le_sup (f := Int.natAbs) hl
        rw [Finset.mem_Icc]; exact ⟨by omega, by omega⟩).trans (hIcc (s.sup Int.natAbs))
    by_cases hB_top : B = ∞
    · change _ ≤ ((((1 - α)⁻¹ : ℝ) : EReal) * ENNReal.log B).toENNReal + _
      rw [hB_top, ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr (sub_pos.mpr hα_lt)),
        EReal.toENNReal_top, top_add]; exact le_top
    · have h1Q : 1 ≤ Q := pmf_one_le_tsum_rpow q hα_lt.le
      have hKlt := hK_lt hα_lt
      have hQ_lt : Q < ∞ :=
        hQ_le_KB.trans_lt (ENNReal.mul_lt_top hKlt (lt_top_iff_ne_top.mpr hB_top))
      have hB_pos : 0 < B := zero_lt_one.trans_le h1B
      have hQ_pos : 0 < Q := zero_lt_one.trans_le h1Q
      change ((((1 - α)⁻¹ : ℝ) : EReal) * ENNReal.log Q).toENNReal ≤
        ((((1 - α)⁻¹ : ℝ) : EReal) * ENNReal.log B).toENNReal + _
      rw [ENNReal.log_pos_real hQ_pos.ne' hQ_lt.ne, ENNReal.log_pos_real hB_pos.ne' hB_top,
        ← EReal.coe_mul, ← EReal.coe_mul, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
        ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hα_lt.le))
          (Real.log_nonneg (by simpa using ENNReal.toReal_mono hB_top h1B)))
          (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hα_lt.le))
            (Real.log_nonneg (by simpa using ENNReal.toReal_mono hKlt.ne h1K)))]
      refine ENNReal.ofReal_le_ofReal ?_
      have htoReal : Q.toReal ≤ K.toReal * B.toReal := by
        simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono
          (ENNReal.mul_lt_top hKlt (lt_top_iff_ne_top.mpr hB_top)).ne hQ_le_KB
      have hlog : Real.log Q.toReal ≤ Real.log K.toReal + Real.log B.toReal :=
        (Real.log_le_log (ENNReal.toReal_pos hQ_pos.ne' hQ_lt.ne) htoReal).trans_eq
          (Real.log_mul (ENNReal.toReal_pos (zero_lt_one.trans_le h1K).ne' hKlt.ne).ne'
            (ENNReal.toReal_pos hB_pos.ne' hB_top).ne')
      exact (mul_le_mul_of_nonneg_left hlog
        (inv_nonneg.mpr (sub_nonneg.mpr hα_lt.le))).trans_eq (by ring)
  · simp only [c₀, lt_irrefl, ENNReal.ofReal_one, pmfRenyiEntropy_one, pmfShannonEntropy_def,
      ballRenyiEntropy, ↓reduceIte]
    have hS_tsum : ∑' l : ℤ, S l = 3 := by simpa [S, q.tsum_coe] using hsh3 q
    have hleft : (∫⁻ x, (-ENNReal.log (P (closedBallInf x (1 / (m : ℝ))))).toENNReal ∂P) ≤
        ∑' l : ℤ, ENNReal.ofReal (-(q l).toReal * Real.log (q l).toReal) := by
      rw [lintegral_eq_tsum_quantizer m P]; refine tsum_le_tsum fun l ↦ ?_
      by_cases hql0 : q l = 0
      · have h0 : P.restrict {x : ℝ | ⌊(m : ℝ) * x⌋ = l} = 0 :=
          Measure.measure_univ_eq_zero.mp (by rw [Measure.restrict_apply_univ]; exact hql0)
        simp [h0, hql0]
      · refine (lintegral_mono_ae ((ae_restrict_mem (hcell_meas l)).mono fun x hx ↦
          EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (ENNReal.log_monotone
            (measure_quantizer_le_closedBallInf_and_le_sum hm P hx).1)))).trans_eq ?_
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ennreal_neg_log_mul_eq hql0 (q.coe_le_one l) (q.apply_ne_top l)
    refine ⟨hleft.trans le_self_add, ?_⟩
    have hlow_B : (∑' l : ℤ, ENNReal.ofReal (-(q l).toReal * Real.log (S l).toReal)) ≤
        ∫⁻ x, (-ENNReal.log (P (closedBallInf x (1 / (m : ℝ))))).toENNReal ∂P := by
      rw [lintegral_eq_tsum_quantizer m P]; refine tsum_le_tsum fun l ↦ ?_
      by_cases hql0 : q l = 0
      · simp [hql0]
      · refine (?_ : _ = ∫⁻ _ in {x : ℝ | ⌊(m : ℝ) * x⌋ = l},
          (-ENNReal.log (S l)).toENNReal ∂P).trans_le (lintegral_mono_ae
          ((ae_restrict_mem (hcell_meas l)).mono fun x hx ↦ EReal.toENNReal_le_toENNReal
            (EReal.neg_le_neg_iff.mpr (ENNReal.log_monotone
              (measure_quantizer_le_closedBallInf_and_le_sum hm P hx).2))))
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact (ennreal_neg_log_mul_eq (hSl0 l hql0) (hS_le1 l) (q.apply_ne_top l)).symm
    have hpt1 : ∀ l : ℤ, ENNReal.ofReal (-(q l).toReal * Real.log (q l).toReal) + q l ≤
        ENNReal.ofReal (-(q l).toReal * Real.log (S l).toReal) +
          q l * ENNReal.ofReal (Real.log 3) + S l * 3⁻¹ := fun l ↦ by
      by_cases hql0 : q l = 0
      · simp [hql0]
      · have hq_pos : 0 < (q l).toReal := ENNReal.toReal_pos hql0 (q.apply_ne_top l)
        have hS_pos : 0 < (S l).toReal := ENNReal.toReal_pos (hSl0 l hql0) (hSl_top l)
        have hr_pos : 0 < (S l).toReal / 3 := div_pos hS_pos (by positivity)
        have hreal : -(q l).toReal * Real.log (q l).toReal + (q l).toReal ≤
            -(q l).toReal * Real.log (S l).toReal + (q l).toReal * Real.log 3 +
              (S l).toReal / 3 := by
          have hmul := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos hr_pos hq_pos)) hq_pos.le
          have hrhs : (q l).toReal * ((S l).toReal / 3 / (q l).toReal - 1) =
              (S l).toReal / 3 - (q l).toReal := by field_simp [hq_pos.ne']
          rw [Real.log_div hr_pos.ne' hq_pos.ne', Real.log_div hS_pos.ne' (by positivity),
            mul_sub, mul_sub, hrhs] at hmul
          linarith
        have hnn2 : 0 ≤ -(q l).toReal * Real.log (S l).toReal := by
          nlinarith [Real.log_nonpos hS_pos.le (ENNReal.toReal_mono ENNReal.one_ne_top (hS_le1 l))]
        have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        have hof := ENNReal.ofReal_le_ofReal hreal
        rw [ENNReal.ofReal_add (pmf_neg_mul_log_nonneg q l) hq_pos.le,
          ENNReal.ofReal_add (add_nonneg hnn2 (mul_nonneg hq_pos.le hlog3)) hr_pos.le,
          ENNReal.ofReal_add hnn2 (mul_nonneg hq_pos.le hlog3), ENNReal.ofReal_mul hq_pos.le,
          div_eq_mul_inv, ENNReal.ofReal_mul hS_pos.le, ENNReal.ofReal_toReal (q.apply_ne_top l),
          ENNReal.ofReal_toReal (hSl_top l), ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_ofNat] at hof
        exact hof
    refine (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp ?_
    calc (∑' l : ℤ, ENNReal.ofReal (-(q l).toReal * Real.log (q l).toReal)) + 1
        = ∑' l : ℤ, (ENNReal.ofReal (-(q l).toReal * Real.log (q l).toReal) + q l) := by
          rw [tsum_add, q.tsum_coe]
      _ ≤ ∑' l : ℤ, (ENNReal.ofReal (-(q l).toReal * Real.log (S l).toReal) +
            q l * ENNReal.ofReal (Real.log 3) + S l * 3⁻¹) := tsum_le_tsum hpt1
      _ = ((∑' l : ℤ, ENNReal.ofReal (-(q l).toReal * Real.log (S l).toReal)) +
            ENNReal.ofReal (Real.log 3)) + 1 := by
          rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
            q.tsum_coe, one_mul, hS_tsum, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      _ ≤ ((∫⁻ x, (-ENNReal.log (P (closedBallInf x (1 / (m : ℝ))))).toENNReal ∂P) +
            ENNReal.ofReal (Real.log 3)) + 1 := add_le_add (add_le_add hlow_B le_rfl) le_rfl
  · simp only [c₀, not_lt.mpr hα_gt.le, hα_gt.ne', ballRenyiEntropy, ↓reduceIte]
    rw [pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hα)
      (ofReal_ne_one_of_ne_one hα hα_gt.ne') ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hα.le]
    let B : ℝ≥0∞ := ∫⁻ x, (P (closedBallInf x (1 / (m : ℝ)))) ^ (α - 1) ∂P
    let Q : ℝ≥0∞ := ∑' l : ℤ, (q l) ^ α
    have hQ_pos : 0 < Q := pmf_tsum_rpow_pos q α
    have hB_le1 : B ≤ 1 := (lintegral_mono fun _ ↦ by
      simpa using ENNReal.rpow_le_rpow (prob_le_one (μ := P))
        (sub_nonneg.mpr hα_gt.le)).trans_eq (by simp)
    have hQ_le_B : Q ≤ B := by
      dsimp only [B, Q]; rw [lintegral_eq_tsum_quantizer m P]; refine tsum_le_tsum fun l ↦ ?_
      by_cases hql0 : q l = 0
      · simp [hql0, ENNReal.zero_rpow_of_pos hα]
      · refine (?_ : (q l) ^ α = ∫⁻ _ in {x : ℝ | ⌊(m : ℝ) * x⌋ = l}, (q l) ^ (α - 1) ∂P).trans_le
          (lintegral_mono_ae ((ae_restrict_mem (hcell_meas l)).mono fun x hx ↦
            ENNReal.rpow_le_rpow (measure_quantizer_le_closedBallInf_and_le_sum hm P hx).1
              (sub_nonneg.mpr hα_gt.le)))
        rw [lintegral_const, Measure.restrict_apply_univ]; change (q l) ^ α = (q l) ^ (α - 1) * q l
        nth_rw 3 [← ENNReal.rpow_one (q l)]
        rw [← ENNReal.rpow_add _ _ hql0 (q.apply_ne_top l)]; ring_nf
    have hB_le_3Q : B ≤ (3 : ℝ≥0∞) ^ (α + 1) * Q := by
      have h1 : B ≤ ∑' l : ℤ, (S l) ^ α := by
        dsimp only [B]; rw [lintegral_eq_tsum_quantizer m P]; refine tsum_le_tsum fun l ↦ ?_
        by_cases hql0 : q l = 0
        · have h0 : P.restrict {x : ℝ | ⌊(m : ℝ) * x⌋ = l} = 0 :=
            Measure.measure_univ_eq_zero.mp (by rw [Measure.restrict_apply_univ]; exact hql0)
          simp [h0]
        · refine (lintegral_mono_ae ((ae_restrict_mem (hcell_meas l)).mono fun x hx ↦
            ENNReal.rpow_le_rpow (measure_quantizer_le_closedBallInf_and_le_sum hm P hx).2
              (sub_nonneg.mpr hα_gt.le))).trans ?_
          rw [lintegral_const, Measure.restrict_apply_univ]
          refine (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
            (le_add_of_nonneg_left zero_le) zero_le : q l ≤ S l) zero_le).trans_eq ?_
          change (S l) ^ (α - 1) * S l = (S l) ^ α
          nth_rw 2 [← ENNReal.rpow_one (S l)]
          rw [← ENNReal.rpow_add _ _ (hSl0 l hql0) (hSl_top l)]; ring_nf
      have h2 : ∀ l : ℤ,
          (S l) ^ α ≤ (3 : ℝ≥0∞) ^ α * ((q (l - 1)) ^ α + (q l) ^ α + (q (l + 1)) ^ α) := fun l ↦ by
        let u := max (q (l - 1)) (max (q l) (q (l + 1)))
        have hSu : S l ≤ 3 * u := (add_le_add (add_le_add (le_max_left _ _)
          ((le_max_left _ _).trans (le_max_right _ _)))
          ((le_max_right _ _).trans (le_max_right _ _))).trans_eq (by ring)
        have hu_pow : u ^ α ≤ (q (l - 1)) ^ α + (q l) ^ α + (q (l + 1)) ^ α := by
          dsimp only [u]
          rcases max_cases (q (l - 1)) (max (q l) (q (l + 1))) with ⟨hu, _⟩ | ⟨hu, _⟩
          · rw [hu]; exact le_self_add.trans le_self_add
          · rw [hu]; rcases max_cases (q l) (q (l + 1)) with ⟨hv, _⟩ | ⟨hv, _⟩ <;> rw [hv]
            · exact le_add_self.trans le_self_add
            · exact le_add_self
        exact (ENNReal.rpow_le_rpow hSu hα.le).trans
          ((ENNReal.mul_rpow_of_nonneg _ _ hα.le).trans_le
            (mul_le_mul_of_nonneg_left hu_pow zero_le))
      calc B ≤ ∑' l : ℤ, (3 : ℝ≥0∞) ^ α * ((q (l - 1)) ^ α + (q l) ^ α + (q (l + 1)) ^ α) :=
            h1.trans (tsum_le_tsum h2)
        _ = (3 : ℝ≥0∞) ^ α * (3 * Q) := by rw [ENNReal.tsum_mul_left, hsh3 (fun l ↦ (q l) ^ α)]
        _ = (3 : ℝ≥0∞) ^ (α + 1) * Q := by
            rw [← mul_assoc, ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ENNReal.rpow_one]
    have hB_pos : 0 < B := hQ_pos.trans_le hQ_le_B
    have hB_ne_top : B ≠ ∞ := (hB_le1.trans_lt ENNReal.one_lt_top).ne
    have hQ_ne_top : Q ≠ ∞ := ((hQ_le_B.trans hB_le1).trans_lt ENNReal.one_lt_top).ne
    have hneg : ((1 - α)⁻¹ : ℝ) < 0 := inv_lt_zero.mpr (sub_neg.mpr hα_gt)
    refine ⟨(EReal.toENNReal_le_toENNReal ((EReal.coe_mul_le_coe_mul_iff_of_neg hneg).mpr
      (ENNReal.log_monotone hQ_le_B))).trans le_self_add, ?_⟩
    change ((((1 - α)⁻¹ : ℝ) : EReal) * ENNReal.log Q).toENNReal ≤
      ((((1 - α)⁻¹ : ℝ) : EReal) * ENNReal.log B).toENNReal + _
    rw [ENNReal.log_pos_real hQ_pos.ne' hQ_ne_top, ENNReal.log_pos_real hB_pos.ne' hB_ne_top,
      ← EReal.coe_mul, ← EReal.coe_mul, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
      ← ENNReal.ofReal_add (mul_nonneg_of_nonpos_of_nonpos hneg.le
        (Real.log_nonpos ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top hB_le1)))
        (mul_nonneg (div_nonneg (by linarith) (sub_nonneg.mpr hα_gt.le))
          (Real.log_nonneg (by norm_num)))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3_lt : (3 : ℝ≥0∞) ^ (α + 1) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg (by linarith) (by norm_num)
    have htoReal : B.toReal ≤ (3 : ℝ) ^ (α + 1) * Q.toReal := by
      have h := ENNReal.toReal_mono
        (ENNReal.mul_lt_top h3_lt (lt_top_iff_ne_top.mpr hQ_ne_top)).ne hB_le_3Q
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat] at h
    have hlog : Real.log B.toReal ≤ (α + 1) * Real.log 3 + Real.log Q.toReal :=
      (Real.log_le_log (ENNReal.toReal_pos hB_pos.ne' hB_ne_top) htoReal).trans_eq (by
        rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
          (ENNReal.toReal_pos hQ_pos.ne' hQ_ne_top).ne', Real.log_rpow (by positivity)])
    calc (1 - α)⁻¹ * Real.log Q.toReal
        = (1 - α)⁻¹ * ((α + 1) * Real.log 3 + Real.log Q.toReal) +
            ((α + 1) / (α - 1)) * Real.log 3 := by
          field_simp [sub_ne_zero.mpr hα_gt.ne, sub_ne_zero.mpr hα_gt.ne']; ring
      _ ≤ (1 - α)⁻¹ * Real.log B.toReal + ((α + 1) / (α - 1)) * Real.log 3 :=
          add_le_add (mul_le_mul_of_nonpos_left hlog hneg.le) le_rfl

private lemma ereal_le_of_forall_pos_le {x y : EReal}
    (h : ∀ δ : ℝ, 0 < δ → x ≤ y + (δ : EReal)) : x ≤ y := by
  induction y with
  | bot => simpa using h 1 one_pos
  | top => exact le_top
  | coe r =>
    induction x with
    | bot => exact bot_le
    | top =>
      have h1 := h 1 one_pos
      rw [← EReal.coe_add] at h1
      exact (EReal.coe_ne_top _ (top_unique h1)).elim
    | coe s =>
      exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun δ hδ ↦
        EReal.coe_le_coe_iff.mp (by simpa [← EReal.coe_add] using h δ hδ))

private lemma ereal_le_of_forall_pos_one_add_mul {x y : EReal} (hy : 0 ≤ y)
    (h : ∀ δ : ℝ, 0 < δ → x ≤ ((1 + δ : ℝ) : EReal) * y) : x ≤ y := by
  induction y with
  | bot => exact absurd hy (by simp)
  | top => exact le_top
  | coe r =>
    rcases eq_or_lt_of_le (EReal.coe_nonneg.mp hy) with rfl | hr
    · simpa using h 1 one_pos
    · refine ereal_le_of_forall_pos_le fun ε hε ↦ (h (ε / r) (div_pos hε hr)).trans ?_
      rw [← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (by field_simp [hr.ne']; linarith)

private lemma ennreal_div_coe_le_div_coe {A B : ℝ≥0∞} (hAB : A ≤ B) {u v : ℝ} (hu : 0 < u)
    (huv : u ≤ v) : (A : EReal) / (v : EReal) ≤ (B : EReal) / (u : EReal) := by
  refine ((EReal.div_coe_le_div_coe_iff (hu.trans_le huv)).mpr
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hAB)).trans ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, ← EReal.coe_inv, ← EReal.coe_inv]
  exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mpr (inv_anti₀ hu huv))
    (EReal.coe_ennreal_nonneg B)

private lemma coe_mul_div_coe_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (x : EReal) :
    (a : EReal) * (x / (b : EReal)) = x / ((b / a : ℝ) : EReal) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← EReal.coe_inv, ← EReal.coe_inv, mul_comm (a : EReal),
    mul_assoc, ← EReal.coe_mul]
  congr 2; field_simp [ha, hb]

private lemma orderIso_limsup (e : EReal ≃o EReal) {ι : Type*} (u : ι → EReal) (l : Filter ι) :
    Filter.limsup (fun x ↦ e (u x)) l = e (Filter.limsup u l) :=
  (e.limsup_apply (f := l) (u := u)).symm

private lemma orderIso_liminf (e : EReal ≃o EReal) {ι : Type*} (u : ι → EReal) (l : Filter ι) :
    Filter.liminf (fun x ↦ e (u x)) l = e (Filter.liminf u l) :=
  (e.liminf_apply (f := l) (u := u)).symm

private lemma eventually_atTop_renyiBallRatio_sandwich (P : Measure ℝ) [IsProbabilityMeasure P]
    {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      renyiBallRatio α P (1 / (m : ℝ)) ≤
        (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P : EReal) /
          (Real.log (m : ℝ) : EReal) + (δ : EReal) ∧
      (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P : EReal) /
          (Real.log (m : ℝ) : EReal) ≤
        renyiBallRatio α P (1 / (m : ℝ)) + (δ : EReal) := by
  obtain ⟨c₀, hc₀_nn, hc₀⟩ := exists_add_const_ballRenyiEntropy_uniformQuantizer P hα
  refine (eventually_ge_atTop (max 2 ⌈Real.exp (c₀ / δ)⌉₊)).mono fun m hm ↦ ?_
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm2)
  have hexp : Real.exp (c₀ / δ) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have hc₀_div : c₀ / Real.log (m : ℝ) ≤ δ := (div_le_iff₀ hlogm).mpr
    (((div_le_iff₀ hδ).mp (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp)
      ).trans_eq (mul_comm _ _))
  have hinv_eq : renyiBallRatio α P (1 / (m : ℝ)) =
      (ballRenyiEntropy α P (1 / (m : ℝ)) : EReal) / (Real.log (m : ℝ) : EReal) := by
    rw [renyiBallRatio_eq_ballRenyiEntropy_div P (one_div_pos.mpr hmR)
      ((div_lt_one hmR).mpr (by exact_mod_cast hm2)), one_div, Real.log_inv, neg_neg]
  have hstep : ∀ (X Y : ℝ≥0∞), X ≤ Y + ENNReal.ofReal c₀ →
      (X : EReal) / (Real.log (m : ℝ) : EReal) ≤
        (Y : EReal) / (Real.log (m : ℝ) : EReal) + (δ : EReal) := fun X Y hXY ↦ by
    have h1 : (X : EReal) ≤ (Y : EReal) + (c₀ : EReal) := by
      simpa [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hc₀_nn] using
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr hXY
    refine ((EReal.div_coe_le_div_coe_iff hlogm).mpr h1).trans ?_
    rw [div_eq_mul_inv, ← EReal.coe_inv, mul_comm _ (((Real.log (m : ℝ))⁻¹ : ℝ) : EReal),
      EReal.coe_mul_add_coe_of_pos (inv_pos.mpr hlogm), mul_comm _ (Y : EReal), EReal.coe_inv,
      ← div_eq_mul_inv, ← div_eq_inv_mul]
    exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hc₀_div)
  rw [hinv_eq]; exact ⟨hstep _ _ (hc₀ m (by omega)).1, hstep _ _ (hc₀ m (by omega)).2⟩

private lemma eventually_nhdsGT_renyiBallRatio_sandwich (P : Measure ℝ) [IsProbabilityMeasure P]
    (α : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (((1 + δ)⁻¹ : ℝ) : EReal) * renyiBallRatio α P (1 / ((⌊1 / ε⌋₊ : ℕ) : ℝ)) ≤
        renyiBallRatio α P ε ∧
      renyiBallRatio α P ε ≤
        ((1 + δ : ℝ) : EReal) * renyiBallRatio α P (1 / ((⌊1 / ε⌋₊ + 1 : ℕ) : ℝ)) := by
  let E : ℝ := Real.exp (Real.log 2 / δ) + 2
  have hE : 0 < E := by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by positivity : (0 : ℝ) < 1 / 2)
    (one_div_pos.mpr hE))] with ε ⟨hε_pos, hε_lt⟩
  let m : ℕ := ⌊1 / ε⌋₊
  have hε_half : ε < 1 / 2 := hε_lt.trans_le (min_le_left _ _)
  have hE_lt : E < 1 / ε := (lt_div_iff₀ hε_pos).mpr
    ((mul_lt_mul_of_pos_left (hε_lt.trans_le (min_le_right _ _)) hE).trans_eq
      (mul_one_div_cancel hE.ne'))
  have hm2 : 2 ≤ m :=
    Nat.le_floor (by exact_mod_cast (by linarith [Real.exp_pos (Real.log 2 / δ)] : (2 : ℝ) ≤ 1 / ε))
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1R : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlt_fl : 1 / ε < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (1 / ε)
  have hε_le : ε ≤ 1 / (m : ℝ) := (le_div_iff₀ hmR).mpr
    (by rw [mul_comm]; exact (le_div_iff₀ hε_pos).mp (Nat.floor_le (by positivity)))
  have h_lt_ε : 1 / ((m + 1 : ℕ) : ℝ) < ε :=
    (div_lt_iff₀ hm1R).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε_pos).mp hlt_fl)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm2)
  have hlogm1 : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
  have hneg_log : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε_pos (by linarith))
  have hlog_lo : Real.log (m : ℝ) ≤ -Real.log ε := by
    simpa [one_div, Real.log_inv] using neg_le_neg (Real.log_le_log hε_pos hε_le)
  have hlog_hi : -Real.log ε ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
    simpa [one_div, Real.log_inv] using
      neg_le_neg (Real.log_le_log (one_div_pos.mpr hm1R) h_lt_ε.le)
  have hlog_ratio : Real.log ((m + 1 : ℕ) : ℝ) ≤ (1 + δ) * Real.log (m : ℝ) := by
    have hexp_le : Real.exp (Real.log 2 / δ) ≤ (m : ℝ) := by
      have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      linarith [show E = Real.exp (Real.log 2 / δ) + 2 from rfl]
    have h2_le : Real.log 2 ≤ δ * Real.log (m : ℝ) :=
      ((div_le_iff₀ hδ).mp
        (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le)).trans_eq
        (mul_comm _ _)
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast (by omega : 1 ≤ m)]
    exact (Real.log_le_log hm1R hm1_le).trans (by rw [Real.log_mul two_pos.ne' hmR.ne']; linarith)
  have hBm : renyiBallRatio α P (1 / (m : ℝ)) =
      (ballRenyiEntropy α P (1 / (m : ℝ)) : EReal) / (Real.log (m : ℝ) : EReal) := by
    rw [renyiBallRatio_eq_ballRenyiEntropy_div P (one_div_pos.mpr hmR)
      ((div_lt_one hmR).mpr (by exact_mod_cast hm2)), one_div, Real.log_inv, neg_neg]
  have hBm1 : renyiBallRatio α P (1 / ((m + 1 : ℕ) : ℝ)) =
      (ballRenyiEntropy α P (1 / ((m + 1 : ℕ) : ℝ)) : EReal) /
        (Real.log ((m + 1 : ℕ) : ℝ) : EReal) := by
    rw [renyiBallRatio_eq_ballRenyiEntropy_div P (one_div_pos.mpr hm1R)
      ((div_lt_one hm1R).mpr (by exact_mod_cast (by omega : 1 < m + 1))),
      one_div, Real.log_inv, neg_neg]
  change (((1 + δ)⁻¹ : ℝ) : EReal) * renyiBallRatio α P (1 / (m : ℝ)) ≤ renyiBallRatio α P ε ∧
    renyiBallRatio α P ε ≤ ((1 + δ : ℝ) : EReal) * renyiBallRatio α P (1 / ((m + 1 : ℕ) : ℝ))
  rw [renyiBallRatio_eq_ballRenyiEntropy_div P hε_pos (by linarith), hBm, hBm1,
    coe_mul_div_coe_eq (inv_ne_zero (by positivity)) hlogm.ne',
    coe_mul_div_coe_eq (by positivity) hlogm1.ne']
  exact ⟨ennreal_div_coe_le_div_coe (ballRenyiEntropy_anti P hε_le) hneg_log
      (by rw [div_inv_eq_mul, mul_comm]; exact hlog_hi.trans hlog_ratio),
    ennreal_div_coe_le_div_coe (ballRenyiEntropy_anti P h_lt_ε.le)
      (div_pos hlogm1 (by positivity))
      (((div_le_iff₀ (by positivity)).mpr (by linarith [hlog_ratio])).trans hlog_lo)⟩

private lemma tendsto_inv_nat_nhdsGT : Tendsto (fun m : ℕ ↦ 1 / (m : ℝ)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat,
    (eventually_ge_atTop 1).mono fun _ hm ↦ one_div_pos.mpr (Nat.cast_pos.mpr hm)⟩

private lemma tendsto_floor_inv_atTop : Tendsto (fun ε : ℝ ↦ ⌊1 / ε⌋₊) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun N ↦ ?_
  have hN : (0 : ℝ) < (N : ℝ) + 1 := Nat.cast_add_one_pos N
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hN)] with ε ⟨hε0, hεN⟩
  exact Nat.le_floor ((le_add_of_nonneg_right zero_le_one).trans
    ((lt_div_iff₀ hε0).mpr ((mul_lt_mul_of_pos_left hεN hN).trans_eq
      (mul_one_div_cancel hN.ne'))).le)

/-- Uniform-quantizer characterization of lower Rényi information dimension
$\underline{d}_\alpha(\mathsf{X}) = \liminf_{m \to \infty} H_\alpha(\langle \mathsf{X} \rangle_m) /
\log m$ for every `α > 0`. -/
theorem lowerRenyiInfoDim_eq_liminf_uniformQuantizer (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 < α) :
    lowerRenyiInfoDim α P =
      Filter.liminf
        (fun m : ℕ ↦
          (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P : EReal) /
            (Real.log (m : ℝ) : EReal))
        atTop := by
  let qRatio : ℕ → EReal := fun m ↦
    (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P : EReal) / (Real.log (m : ℝ) : EReal)
  have h_seq : Filter.liminf (fun m : ℕ ↦ renyiBallRatio α P (1 / (m : ℝ))) atTop =
      Filter.liminf qRatio atTop := by
    have hshift : ∀ (u : ℕ → EReal) (δ : ℝ),
        Filter.liminf u atTop + (δ : EReal) = Filter.liminf (fun m ↦ u m + (δ : EReal)) atTop :=
      fun u δ ↦ by
        simpa using (orderIso_liminf (EReal.affineCoeOrderIso 1 one_pos δ) u atTop).symm
    refine le_antisymm (ereal_le_of_forall_pos_le fun δ hδ ↦ ?_)
      (ereal_le_of_forall_pos_le fun δ hδ ↦ ?_)
    · rw [hshift]; exact liminf_le_liminf
        ((eventually_atTop_renyiBallRatio_sandwich P hα hδ).mono fun _ h ↦ h.1)
    · rw [hshift]; exact liminf_le_liminf
        ((eventually_atTop_renyiBallRatio_sandwich P hα hδ).mono fun _ h ↦ h.2)
  rw [← h_seq, lowerRenyiInfoDim_def]
  refine le_antisymm (tendsto_inv_nat_nhdsGT.liminf_le_liminf_comp (u := renyiBallRatio α P)) ?_
  have hlo_nn : 0 ≤ Filter.liminf (renyiBallRatio α P) (𝓝[>] 0) := by
    rw [← Filter.liminf_const (f := 𝓝[>] (0 : ℝ)) (0 : EReal)]
    refine liminf_le_liminf ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    rw [renyiBallRatio_eq_ballRenyiEntropy_div P hε.1 hε.2, div_eq_mul_inv, ← EReal.coe_inv]
    exact EReal.mul_nonneg (EReal.coe_ennreal_nonneg _)
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr (neg_nonneg.mpr (Real.log_nonpos hε.1.le hε.2.le))))
  refine ereal_le_of_forall_pos_one_add_mul hlo_nn fun δ hδ ↦ ?_
  have h1 : (((1 + δ)⁻¹ : ℝ) : EReal) *
      Filter.liminf (fun m : ℕ ↦ renyiBallRatio α P (1 / (m : ℝ))) atTop ≤
      Filter.liminf (renyiBallRatio α P) (𝓝[>] 0) := by
    calc (((1 + δ)⁻¹ : ℝ) : EReal) *
          Filter.liminf (fun m : ℕ ↦ renyiBallRatio α P (1 / (m : ℝ))) atTop
        ≤ (((1 + δ)⁻¹ : ℝ) : EReal) *
          Filter.liminf (fun ε : ℝ ↦ renyiBallRatio α P (1 / ((⌊1 / ε⌋₊ : ℕ) : ℝ))) (𝓝[>] 0) :=
          mul_le_mul_of_nonneg_left
            (tendsto_floor_inv_atTop.liminf_le_liminf_comp
              (u := fun m : ℕ ↦ renyiBallRatio α P (1 / (m : ℝ))))
            (EReal.coe_nonneg.mpr (by positivity))
      _ = Filter.liminf (fun ε : ℝ ↦
            (((1 + δ)⁻¹ : ℝ) : EReal) * renyiBallRatio α P (1 / ((⌊1 / ε⌋₊ : ℕ) : ℝ))) (𝓝[>] 0) :=
          (orderIso_liminf (EReal.mulLeftCoeOrderIso (1 + δ)⁻¹ (by positivity)) _ _).symm
      _ ≤ Filter.liminf (renyiBallRatio α P) (𝓝[>] 0) :=
          liminf_le_liminf ((eventually_nhdsGT_renyiBallRatio_sandwich P α hδ).mono fun _ h ↦ h.1)
  have hmul := mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.mpr (by positivity : 0 ≤ 1 + δ))
  rwa [EReal.coe_mul_inv_cancel_left (by positivity)] at hmul

/-- Uniform-quantizer characterization of upper Rényi information dimension
$\overline{d}_\alpha(\mathsf{X}) = \limsup_{m \to \infty} H_\alpha(\langle \mathsf{X} \rangle_m) /
\log m$ for every `α > 0`. -/
theorem upperRenyiInfoDim_eq_limsup_uniformQuantizer (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 < α) :
    upperRenyiInfoDim α P =
      Filter.limsup
        (fun m : ℕ ↦
          (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P : EReal) /
            (Real.log (m : ℝ) : EReal))
        atTop := by
  let qRatio : ℕ → EReal := fun m ↦
    (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P : EReal) / (Real.log (m : ℝ) : EReal)
  have h_seq : Filter.limsup (fun m : ℕ ↦ renyiBallRatio α P (1 / (m : ℝ))) atTop =
      Filter.limsup qRatio atTop := by
    have hshift : ∀ (u : ℕ → EReal) (δ : ℝ),
        Filter.limsup u atTop + (δ : EReal) = Filter.limsup (fun m ↦ u m + (δ : EReal)) atTop :=
      fun u δ ↦ by
        simpa using (orderIso_limsup (EReal.affineCoeOrderIso 1 one_pos δ) u atTop).symm
    refine le_antisymm (ereal_le_of_forall_pos_le fun δ hδ ↦ ?_)
      (ereal_le_of_forall_pos_le fun δ hδ ↦ ?_)
    · rw [hshift]; exact limsup_le_limsup
        ((eventually_atTop_renyiBallRatio_sandwich P hα hδ).mono fun _ h ↦ h.1)
    · rw [hshift]; exact limsup_le_limsup
        ((eventually_atTop_renyiBallRatio_sandwich P hα hδ).mono fun _ h ↦ h.2)
  rw [← h_seq, upperRenyiInfoDim_def]
  refine le_antisymm ?_ (tendsto_inv_nat_nhdsGT.limsup_comp_le_limsup (u := renyiBallRatio α P))
  have hup_nn : 0 ≤ Filter.limsup (fun m : ℕ ↦ renyiBallRatio α P (1 / (m : ℝ))) atTop := by
    rw [h_seq, ← Filter.limsup_const (f := (atTop : Filter ℕ)) (0 : EReal)]
    refine limsup_le_limsup ((eventually_ge_atTop 2).mono fun m hm ↦ ?_)
    dsimp only [qRatio]
    rw [div_eq_mul_inv, ← EReal.coe_inv]
    exact EReal.mul_nonneg (EReal.coe_ennreal_nonneg _)
      (EReal.coe_nonneg.mpr
        (inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m)))))
  refine ereal_le_of_forall_pos_one_add_mul hup_nn fun δ hδ ↦ ?_
  calc Filter.limsup (renyiBallRatio α P) (𝓝[>] 0)
      ≤ Filter.limsup (fun ε : ℝ ↦
          ((1 + δ : ℝ) : EReal) * renyiBallRatio α P (1 / ((⌊1 / ε⌋₊ + 1 : ℕ) : ℝ))) (𝓝[>] 0) :=
        limsup_le_limsup ((eventually_nhdsGT_renyiBallRatio_sandwich P α hδ).mono fun _ h ↦ h.2)
    _ = ((1 + δ : ℝ) : EReal) * Filter.limsup
          (fun ε : ℝ ↦ renyiBallRatio α P (1 / ((⌊1 / ε⌋₊ + 1 : ℕ) : ℝ))) (𝓝[>] 0) :=
        orderIso_limsup (EReal.mulLeftCoeOrderIso (1 + δ) (by positivity)) _ _
    _ ≤ ((1 + δ : ℝ) : EReal) *
          Filter.limsup (fun m : ℕ ↦ renyiBallRatio α P (1 / ((m + 1 : ℕ) : ℝ))) atTop :=
        mul_le_mul_of_nonneg_left
          (tendsto_floor_inv_atTop.limsup_comp_le_limsup
            (u := fun m : ℕ ↦ renyiBallRatio α P (1 / ((m + 1 : ℕ) : ℝ))))
          (EReal.coe_nonneg.mpr (by positivity))
    _ = ((1 + δ : ℝ) : EReal) *
          Filter.limsup (fun m : ℕ ↦ renyiBallRatio α P (1 / (m : ℝ))) atTop := by
        rw [limsup_nat_add (fun m : ℕ ↦ renyiBallRatio α P (1 / (m : ℝ))) 1]

/-- Existence of finite Rényi information dimension `HasRenyiInfoDim α P d` (`α > 0`) is equivalent
to convergence of `H_α(⟨X⟩_m) / log m` to `d` as `m → ∞`. -/
theorem hasRenyiInfoDim_iff_tendsto_uniformQuantizer (P : Measure ℝ) [IsProbabilityMeasure P]
    {α d : ℝ} (hα : 0 < α) :
    HasRenyiInfoDim α P d ↔
      Tendsto
        (fun m : ℕ ↦
          (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P : EReal) /
            (Real.log (m : ℝ) : EReal))
        atTop (𝓝 (d : EReal)) := by
  rw [hasRenyiInfoDim_iff]
  exact ⟨fun h ↦ tendsto_of_liminf_eq_limsup
      ((lowerRenyiInfoDim_eq_liminf_uniformQuantizer P hα).symm.trans h.liminf_eq)
      ((upperRenyiInfoDim_eq_limsup_uniformQuantizer P hα).symm.trans h.limsup_eq),
    fun h ↦ tendsto_of_liminf_eq_limsup
      ((lowerRenyiInfoDim_eq_liminf_uniformQuantizer P hα).trans h.liminf_eq)
      ((upperRenyiInfoDim_eq_limsup_uniformQuantizer P hα).trans h.limsup_eq)⟩

/-- Lower Rényi information dimension is nonnegative for every `α > 0`. -/
theorem lowerRenyiInfoDim_nonneg (P : Measure ℝ) [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) :
    0 ≤ lowerRenyiInfoDim α P := by
  rw [lowerRenyiInfoDim_eq_liminf_uniformQuantizer P hα,
    ← Filter.liminf_const (f := (atTop : Filter ℕ)) (0 : EReal)]
  refine liminf_le_liminf ((eventually_ge_atTop 2).mono fun m hm ↦ ?_)
  rw [div_eq_mul_inv, ← EReal.coe_inv]
  exact EReal.mul_nonneg (EReal.coe_ennreal_nonneg _)
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m)))))

/-- Whenever `H_α(⌊X⌋) < ∞` (`α > 0`), the upper Rényi information dimension satisfies
`upperRenyiInfoDim α P ≤ 1`. -/
theorem upperRenyiInfoDim_le_one_of_floor_lt_top (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 < α)
    (hfl : renyiEntropyRV (ENNReal.ofReal α) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞) :
    upperRenyiInfoDim α P ≤ 1 := by
  have hfl' : renyiEntropyRV (ENNReal.ofReal α) Int.floor P < ∞ := by
    change renyiEntropyRV (ENNReal.ofReal α) ((Int.cast : ℤ → ℝ) ∘ Int.floor) P < ∞ at hfl
    rwa [renyiEntropyRV_comp_of_injective Int.cast_injective] at hfl
  let c : ℝ := (renyiEntropyRV (ENNReal.ofReal α) Int.floor P).toReal
  have hc_nn : 0 ≤ c := ENNReal.toReal_nonneg
  rw [upperRenyiInfoDim_eq_limsup_uniformQuantizer P hα]
  refine ereal_le_of_forall_pos_le fun δ hδ ↦ ?_
  rw [← Filter.limsup_const (f := (atTop : Filter ℕ)) ((1 : EReal) + (δ : EReal))]
  refine limsup_le_limsup ((eventually_ge_atTop (max 2 ⌈Real.exp (c / δ)⌉₊)).mono fun m hm ↦ ?_)
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm2)
  have hexp : Real.exp (c / δ) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have hc_div : c / Real.log (m : ℝ) ≤ δ := (div_le_iff₀ hlogm).mpr
    (((div_le_iff₀ hδ).mp (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp)
      ).trans_eq (mul_comm _ _))
  have hub : renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P ≤
      ENNReal.ofReal (c + Real.log (m : ℝ)) := by
    rw [ENNReal.ofReal_add hc_nn hlogm.le, ENNReal.ofReal_toReal hfl'.ne]
    exact renyiEntropyRV_uniformQuantizer_le_floor_add_log (by omega) hα P
  have h1 : (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P : EReal) ≤
      ((c + Real.log (m : ℝ) : ℝ) : EReal) := by
    simpa [EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg hc_nn hlogm.le)] using
      EReal.coe_ennreal_le_coe_ennreal_iff.mpr hub
  refine ((EReal.div_coe_le_div_coe_iff hlogm).mpr h1).trans ?_
  rw [div_eq_mul_inv, ← EReal.coe_inv, ← EReal.coe_mul,
    show (c + Real.log (m : ℝ)) * (Real.log (m : ℝ))⁻¹ = 1 + c / Real.log (m : ℝ) by
      field_simp [hlogm.ne']; ring,
    EReal.coe_add, EReal.coe_one]
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hc_div)

/-- If `lowerRenyiInfoDim α P < ⊤` (`α > 0`), then `H_α(⌊X⌋) < ∞`. -/
theorem renyiEntropyRV_floor_lt_top_of_lowerRenyiInfoDim_lt_top (P : Measure ℝ)
    [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) (hlo : lowerRenyiInfoDim α P < ⊤) :
    renyiEntropyRV (ENNReal.ofReal α) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞ := by
  change renyiEntropyRV (ENNReal.ofReal α) ((Int.cast : ℤ → ℝ) ∘ Int.floor) P < ∞
  rw [renyiEntropyRV_comp_of_injective Int.cast_injective]
  by_contra htop; rw [not_lt, top_le_iff] at htop
  refine hlo.ne ?_
  rw [lowerRenyiInfoDim_eq_liminf_uniformQuantizer P hα]
  refine (liminf_congr ((eventually_ge_atTop 2).mono fun m hm ↦ ?_)).trans liminf_const_top
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  have hm_top : renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P = ∞ :=
    top_unique (htop ▸ renyiEntropyRV_floor_le_uniformQuantizer (by omega) hα P)
  rw [hm_top, EReal.coe_ennreal_top]
  exact (EReal.divRightCoeOrderIso (Real.log (m : ℝ)) hlogm).map_top

end

end Papers.arxiv_2604_10922
