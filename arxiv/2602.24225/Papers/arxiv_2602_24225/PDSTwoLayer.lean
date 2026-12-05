module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24225.PDSBellman

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Two-Layer PDS Solution, Tie-Locus Counterexample, and Theorem 4

Formalizes Remark 2, Lemma 16, and Lemmas 17 and 18 (Appendices L and M),
the exact critical-point cardinality of $\tilde{w}$, the rational-logarithmic tie-locus
counterexample, and the complete sharp characterization of all two-layer optimal PDS power splits
(Theorem 4) from Section III and Appendices I, L, and M of Adeel Mahmood, *"Weighted Unequal Error
Protection over a Rayleigh Fading Channel"* (`arXiv:2602.24225v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_24225.pdsQMinus`, `pdsQPlus`, `pdsTwoLayerXi`, `pdsTwoLayerTieFactor`:
  stationary points $q_\pm$, threshold $\xi$, and interior-vs-boundary tie factor $\Lambda(q_0)$.
* `Papers.arxiv_2602_24225.strictAntiOn_pdsTwoLayerEqLHS_Ioo` (Remark 2),
  `isOptPDSUnmaxedSplit_twoLayer_single_of_ge` (Lemma 16),
  `pdsTwoLayerH_qMinus_ge` (Lemma 17), `pdsTwoLayerH_qPlus_gt_one_iff` (Lemma 18),
  `ncard_pdsTwoLayerSmoothObj_critPoints` (exact critical-point count).
* `Papers.arxiv_2602_24225.pdsTwoLayer_tieLocus_counterexample` (exact two-maximizer tie-locus
  witness) and `pdsTwoLayer_theorem4` (complete sharp Theorem 4).

## Source correspondence

* `main.tex` (`arXiv:2602.24225v2`): Theorem 4, Remark 2 (`main.tex:882--884`), Appendix I
  (Lemma 16 `main.tex:2996--2998`, Lemma 17 `\label{hq->1}`, critical-point count
  `main.tex:3009--3016`, Lemma 18 `\label{rcond}`), Appendix L, and
  Appendix M.

## Formalization Notes

* In the third bullet of Theorem 4 (`\label{K=2theorem}`, `main.tex:874--876`), on the exact tie
  locus $\exp(-\theta 2^R / q_0)(1 + 2^R / q_0^2) = 1$, both the interior root $\alpha(q_0)$ and the
  boundary point $\alpha = 1$ attain the global maximum (`pdsTwoLayer_tieLocus_counterexample` at
  $R = 2$, $q_0 = 4$, $\theta = \ln(5/4)$, $d = (16384, 15625) / 32009$). `pdsTwoLayer_theorem4`
  characterizes all global maximizers across `< 1`, `> 1`, and `= 1`.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_24225

open Filter Real Set
open scoped BigOperators Topology

/-! ### 3. Critical points $q_\pm$, Remark 2, Lemmas 17 & 18, and root counts -/

section CriticalPointsAndLemmas

/-- Lower stationary point $q_- = \frac{1}{\theta} - \sqrt{\frac{1}{\theta^2} - 2^R}$
(`main.tex:3000`). -/
def pdsQMinus (R θ : ℝ) : ℝ := 1 / θ - Real.sqrt (1 / θ ^ 2 - (2 : ℝ) ^ R)

theorem pdsQMinus_def (R θ : ℝ) : pdsQMinus R θ = 1 / θ - Real.sqrt (1 / θ ^ 2 - (2 : ℝ) ^ R) :=
  by rfl

/-- Upper stationary point $q_+ = \frac{1}{\theta} + \sqrt{\frac{1}{\theta^2} - 2^R}$
(`main.tex:3000`). -/
def pdsQPlus (R θ : ℝ) : ℝ := 1 / θ + Real.sqrt (1 / θ ^ 2 - (2 : ℝ) ^ R)

theorem pdsQPlus_def (R θ : ℝ) : pdsQPlus R θ = 1 / θ + Real.sqrt (1 / θ ^ 2 - (2 : ℝ) ^ R) :=
  by rfl

/-- Threshold parameter $\xi(P, \sigma^2, R)$ (`main.tex:857, 3020`). -/
def pdsTwoLayerXi (R θ : ℝ) : ℝ :=
  (θ * (2 : ℝ) ^ (R / 2) / (1 + Real.sqrt (1 - (2 : ℝ) ^ R * θ ^ 2))) ^ 2 *
    Real.exp (θ * ((2 : ℝ) ^ R - 1) + 2 * Real.sqrt (1 - (2 : ℝ) ^ R * θ ^ 2))

theorem pdsTwoLayerXi_def (R θ : ℝ) :
    pdsTwoLayerXi R θ =
      (θ * (2 : ℝ) ^ (R / 2) / (1 + Real.sqrt (1 - (2 : ℝ) ^ R * θ ^ 2))) ^ 2 *
        Real.exp (θ * ((2 : ℝ) ^ R - 1) + 2 * Real.sqrt (1 - (2 : ℝ) ^ R * θ ^ 2)) := by rfl

/-- Interior-vs-boundary tie factor $\Lambda(q_0) = \exp(-\theta 2^R / q_0)(1 + 2^R / q_0^2)$
(`main.tex:874, 3044`). -/
def pdsTwoLayerTieFactor (R θ q : ℝ) : ℝ :=
  Real.exp (-θ * (2 : ℝ) ^ R / q) * (1 + (2 : ℝ) ^ R / q ^ 2)

@[simp] theorem pdsTwoLayerTieFactor_apply (R θ q : ℝ) :
    pdsTwoLayerTieFactor R θ q =
      Real.exp (-θ * (2 : ℝ) ^ R / q) * (1 + (2 : ℝ) ^ R / q ^ 2) := by rfl

private lemma two_rpow_half_sq (R : ℝ) : ((2 : ℝ) ^ (R / 2)) ^ 2 = (2 : ℝ) ^ R := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  congr 1; push_cast; ring

private lemma two_rpow_mul_sq_lt_one {R θ : ℝ} (hθ : 0 < θ) (hθlt : θ < (2 : ℝ) ^ (-R / 2)) :
    (2 : ℝ) ^ R * θ ^ 2 < 1 := by
  have hsq : ((2 : ℝ) ^ (-R / 2)) ^ 2 = ((2 : ℝ) ^ R)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      show (-R / 2) * (2 : ℕ) = -R by push_cast; ring, Real.rpow_neg two_pos.le]
  have h2R : (0 : ℝ) < (2 : ℝ) ^ R := Real.rpow_pos_of_pos two_pos R
  have := mul_lt_mul_of_pos_left (by rw [← hsq]; nlinarith : θ ^ 2 < ((2 : ℝ) ^ R)⁻¹) h2R
  rwa [mul_inv_cancel₀ h2R.ne'] at this

private lemma two_rpow_mul_sq_ge_one {R θ : ℝ} (hθ : 0 < θ) (hθge : (2 : ℝ) ^ (-R / 2) ≤ θ) :
    1 ≤ (2 : ℝ) ^ R * θ ^ 2 := by
  have hsq : ((2 : ℝ) ^ (-R / 2)) ^ 2 = ((2 : ℝ) ^ R)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      show (-R / 2) * (2 : ℕ) = -R by push_cast; ring, Real.rpow_neg two_pos.le]
  have h2R : (0 : ℝ) < (2 : ℝ) ^ R := Real.rpow_pos_of_pos two_pos R
  have := mul_le_mul_of_nonneg_left
    (by rw [← hsq]; nlinarith [Real.rpow_pos_of_pos two_pos (-R / 2)] : ((2 : ℝ) ^ R)⁻¹ ≤ θ ^ 2)
    h2R.le
  rwa [mul_inv_cancel₀ h2R.ne'] at this

theorem pdsQMinus_pos_and_lt_pdsQPlus {R θ : ℝ} (hθ : 0 < θ) (hθlt : θ < (2 : ℝ) ^ (-R / 2)) :
    0 < pdsQMinus R θ ∧ pdsQMinus R θ < pdsQPlus R θ := by
  have h2R : (0 : ℝ) < (2 : ℝ) ^ R := Real.rpow_pos_of_pos two_pos R
  have hdisc : 0 < 1 / θ ^ 2 - (2 : ℝ) ^ R := by
    rw [sub_pos, lt_div_iff₀ (sq_pos_of_pos hθ)]; linarith [two_rpow_mul_sq_lt_one hθ hθlt]
  have hlt1 : Real.sqrt (1 / θ ^ 2 - (2 : ℝ) ^ R) < 1 / θ := by
    rw [← Real.sqrt_sq (div_pos zero_lt_one hθ).le, show (1 / θ) ^ 2 = 1 / θ ^ 2 by ring]
    exact Real.sqrt_lt_sqrt hdisc.le (by linarith)
  rw [pdsQMinus, pdsQPlus]; exact ⟨by linarith, by linarith [Real.sqrt_pos.mpr hdisc]⟩

theorem pdsQMinus_mul_pdsQPlus {R θ : ℝ} (hθ : 0 < θ) (hθlt : θ < (2 : ℝ) ^ (-R / 2)) :
    pdsQMinus R θ * pdsQPlus R θ = (2 : ℝ) ^ R := by
  have hdisc : 0 ≤ 1 / θ ^ 2 - (2 : ℝ) ^ R := by
    rw [sub_nonneg, le_div_iff₀ (sq_pos_of_pos hθ)]; linarith [two_rpow_mul_sq_lt_one hθ hθlt]
  rw [pdsQMinus, pdsQPlus,
    show (1 / θ - Real.sqrt (1 / θ ^ 2 - (2 : ℝ) ^ R)) *
        (1 / θ + Real.sqrt (1 / θ ^ 2 - (2 : ℝ) ^ R)) =
      (1 / θ) ^ 2 - (Real.sqrt (1 / θ ^ 2 - (2 : ℝ) ^ R)) ^ 2 by ring,
    Real.sq_sqrt hdisc]; ring

theorem pdsQMinus_add_pdsQPlus (R θ : ℝ) : pdsQMinus R θ + pdsQPlus R θ = 2 / θ := by
  rw [pdsQMinus, pdsQPlus]; ring

private lemma quad_factor {R θ : ℝ} (hθ : 0 < θ) (hθlt : θ < (2 : ℝ) ^ (-R / 2)) (q : ℝ) :
    q ^ 2 - (2 / θ) * q + (2 : ℝ) ^ R = (q - pdsQMinus R θ) * (q - pdsQPlus R θ) := by
  rw [← pdsQMinus_add_pdsQPlus R θ, ← pdsQMinus_mul_pdsQPlus hθ hθlt]; ring

/-- **Remark 2** (`main.tex:882--884`) and piecewise monotonicity of $L(q)$ on $(0, \infty)$. -/
theorem strictAntiOn_pdsTwoLayerEqLHS_Icc {R θ : ℝ} (hθ : 0 < θ) (hθlt : θ < (2 : ℝ) ^ (-R / 2)) :
    StrictAntiOn (pdsTwoLayerEqLHS R θ) (Icc (pdsQMinus R θ) (pdsQPlus R θ)) := by
  obtain ⟨hqm_pos, _⟩ := pdsQMinus_pos_and_lt_pdsQPlus hθ hθlt
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((continuousOn_pdsTwoLayerEqLHS hθ).mono fun q hq ↦ hqm_pos.trans_le hq.1) fun q hq ↦ ?_
  rw [interior_Icc] at hq
  have hq_pos : 0 < q := hqm_pos.trans hq.1
  rw [(hasDerivAt_pdsTwoLayerEqLHS hθ hq_pos).deriv, quad_factor hθ hθlt]
  exact mul_neg_of_pos_of_neg (mul_pos (pdsTwoLayerEqLHS_pos hq_pos) hθ)
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hq.1) (sub_neg.mpr hq.2))
      (sq_pos_of_pos hq_pos))

theorem strictAntiOn_pdsTwoLayerEqLHS_Ioo {R θ : ℝ} (hθ : 0 < θ) (hθlt : θ < (2 : ℝ) ^ (-R / 2)) :
    StrictAntiOn (pdsTwoLayerEqLHS R θ) (Ioo (pdsQMinus R θ) (pdsQPlus R θ)) :=
  (strictAntiOn_pdsTwoLayerEqLHS_Icc hθ hθlt).mono Ioo_subset_Icc_self

theorem strictMonoOn_pdsTwoLayerEqLHS_Ioc {R θ : ℝ} (hθ : 0 < θ) (hθlt : θ < (2 : ℝ) ^ (-R / 2)) :
    StrictMonoOn (pdsTwoLayerEqLHS R θ) (Ioc 0 (pdsQMinus R θ)) := by
  obtain ⟨_, hlt⟩ := pdsQMinus_pos_and_lt_pdsQPlus hθ hθlt
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    ((continuousOn_pdsTwoLayerEqLHS hθ).mono fun q hq ↦ hq.1) fun q hq ↦ ?_
  rw [interior_Ioc] at hq
  rw [(hasDerivAt_pdsTwoLayerEqLHS hθ hq.1).deriv, quad_factor hθ hθlt]
  exact mul_pos (mul_pos (pdsTwoLayerEqLHS_pos hq.1) hθ)
    (div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hq.2) (sub_neg.mpr (hq.2.trans hlt)))
      (sq_pos_of_pos hq.1))

theorem strictMonoOn_pdsTwoLayerEqLHS_Ici {R θ : ℝ} (hθ : 0 < θ) (hθlt : θ < (2 : ℝ) ^ (-R / 2)) :
    StrictMonoOn (pdsTwoLayerEqLHS R θ) (Ici (pdsQPlus R θ)) := by
  obtain ⟨hqm_pos, hlt⟩ := pdsQMinus_pos_and_lt_pdsQPlus hθ hθlt
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    ((continuousOn_pdsTwoLayerEqLHS hθ).mono fun q hq ↦ (hqm_pos.trans hlt).trans_le hq)
    fun q hq ↦ ?_
  rw [interior_Ici] at hq; have hq_pos : 0 < q := (hqm_pos.trans hlt).trans hq
  rw [(hasDerivAt_pdsTwoLayerEqLHS hθ hq_pos).deriv, quad_factor hθ hθlt]
  exact mul_pos (mul_pos (pdsTwoLayerEqLHS_pos hq_pos) hθ)
    (div_pos (mul_pos (sub_pos.mpr (hlt.trans hq)) (sub_pos.mpr hq)) (sq_pos_of_pos hq_pos))

/-- Strict monotonicity of $L(q)$ on $(0, \infty)$ when $\theta \ge 2^{-R/2}$
(`main.tex:2985--2995`). -/
theorem strictMonoOn_pdsTwoLayerEqLHS_of_ge {R θ : ℝ} (hθ : 0 < θ)
    (hθge : (2 : ℝ) ^ (-R / 2) ≤ θ) : StrictMonoOn (pdsTwoLayerEqLHS R θ) (Ioi 0) := by
  have h1 : 1 / θ ^ 2 ≤ (2 : ℝ) ^ R :=
    (div_le_iff₀ (sq_pos_of_pos hθ)).mpr (by linarith [two_rpow_mul_sq_ge_one hθ hθge])
  have hquad : ∀ q : ℝ, q ^ 2 - (2 / θ) * q + (2 : ℝ) ^ R =
      (q - 1 / θ) ^ 2 + ((2 : ℝ) ^ R - 1 / θ ^ 2) := fun q ↦ by ring
  have hmono : MonotoneOn (pdsTwoLayerEqLHS R θ) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (continuousOn_pdsTwoLayerEqLHS hθ)
      (fun q hq ↦ ?_) fun q hq ↦ ?_
    · rw [interior_Ioi] at hq
      exact (hasDerivAt_pdsTwoLayerEqLHS hθ hq).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at hq; rw [(hasDerivAt_pdsTwoLayerEqLHS hθ hq).deriv, hquad]
      exact mul_nonneg (mul_nonneg (pdsTwoLayerEqLHS_pos hq).le hθ.le)
        (div_nonneg (by linarith [sq_nonneg (q - 1 / θ)]) (sq_nonneg q))
  intro a ha b hb hab
  refine lt_of_le_of_ne (hmono ha hb hab.le) fun heq ↦ ?_
  have hconst : ∀ q ∈ Icc a b, pdsTwoLayerEqLHS R θ q = pdsTwoLayerEqLHS R θ a := fun q hq ↦
    le_antisymm ((hmono (ha.trans_le hq.1) hb hq.2).trans_eq heq.symm)
      (hmono ha (ha.trans_le hq.1) hq.1)
  obtain ⟨c, hc_mem, hc_ne⟩ : ∃ c ∈ Ioo a b, c ≠ 1 / θ := by
    by_cases hm : (a + b) / 2 = 1 / θ
    · exact ⟨(a + (a + b) / 2) / 2, ⟨by linarith, by linarith⟩, by linarith⟩
    · exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hm⟩
  have hderiv0 : deriv (pdsTwoLayerEqLHS R θ) c = 0 := by
    have hloc : pdsTwoLayerEqLHS R θ =ᶠ[𝓝 c] fun _ ↦ pdsTwoLayerEqLHS R θ a :=
      Filter.eventually_of_mem (Ioo_mem_nhds hc_mem.1 hc_mem.2)
        fun q hq ↦ hconst q ⟨hq.1.le, hq.2.le⟩
    rw [hloc.deriv_eq, deriv_const]
  have hc_pos : 0 < c := ha.trans hc_mem.1
  rw [(hasDerivAt_pdsTwoLayerEqLHS hθ hc_pos).deriv, hquad] at hderiv0
  have hpos : 0 < pdsTwoLayerEqLHS R θ c * θ *
      (((c - 1 / θ) ^ 2 + ((2 : ℝ) ^ R - 1 / θ ^ 2)) / c ^ 2) :=
    mul_pos (mul_pos (pdsTwoLayerEqLHS_pos hc_pos) hθ)
      (div_pos (by linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hc_ne)]) (sq_pos_of_pos hc_pos))
  linarith

/-- **Lemma 17** (`\label{hq->1}`, Appendix L `main.tex:3166--3175`):
for $R > 0$, $0 < \theta < 2^{-R/2}$, and $r \in (0, 1)$, $h(q_-) \ge 2^R / r > 1$. -/
theorem pdsTwoLayerH_qMinus_ge {R θ r : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθlt : θ < (2 : ℝ) ^ (-R / 2)) (hr0 : 0 < r) (hr1 : r < 1) :
    (2 : ℝ) ^ R / r ≤ pdsTwoLayerH R θ r (pdsQMinus R θ) ∧
      1 < pdsTwoLayerH R θ r (pdsQMinus R θ) := by
  set t := pdsQMinus R θ
  obtain ⟨ht_pos, ht_lt⟩ := pdsQMinus_pos_and_lt_pdsQPlus hθ hθlt
  have h2R_gt : (1 : ℝ) < (2 : ℝ) ^ R := Real.one_lt_rpow (by norm_num) hR
  have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ R := zero_lt_one.trans h2R_gt
  have hθ_eq : θ = 2 * t / (t ^ 2 + (2 : ℝ) ^ R) := by
    have hquad0 : t ^ 2 - (2 / θ) * t + (2 : ℝ) ^ R = 0 := by rw [quad_factor hθ hθlt]; simp [t]
    have hden : t ^ 2 + (2 : ℝ) ^ R ≠ 0 := (add_pos (sq_pos_of_pos ht_pos) h2R_pos).ne'
    rw [eq_div_iff hden]; field_simp [hθ.ne'] at hquad0; linarith
  have ht_lt_sqrt : t ^ 2 < (2 : ℝ) ^ R := by
    have : t * t < t * pdsQPlus R θ := mul_lt_mul_of_pos_left ht_lt ht_pos
    nlinarith [pdsQMinus_mul_pdsQPlus hθ hθlt]
  let φ : ℝ → ℝ := fun u ↦
    (2 * u / (u ^ 2 + (2 : ℝ) ^ R)) * (u + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / u) - 2 * Real.log u
  have hφ_eq : ∀ u > 0, φ u = 2 * ((u - 1) * (u + (2 : ℝ) ^ R) / (u ^ 2 + (2 : ℝ) ^ R)) -
      2 * Real.log u := fun u hu ↦ by
    dsimp [φ]
    have hden : u ^ 2 + (2 : ℝ) ^ R ≠ 0 := (add_pos (sq_pos_of_pos hu) h2R_pos).ne'
    field_simp [hu.ne', hden]; ring
  have hφ_deriv : ∀ u ∈ Ioo (0 : ℝ) ((2 : ℝ) ^ (R / 2)),
      HasDerivAt φ (2 * (u - 1) * ((2 : ℝ) ^ R - u ^ 2) * (u + (2 : ℝ) ^ R) /
        (u * (u ^ 2 + (2 : ℝ) ^ R) ^ 2)) u := by
    intro u hu; have hu_pos : 0 < u := hu.1
    have hden : 0 < u ^ 2 + (2 : ℝ) ^ R := add_pos (sq_pos_of_pos hu_pos) h2R_pos
    have hnum : HasDerivAt (fun x : ℝ ↦ (x - 1) * (x + (2 : ℝ) ^ R))
        (2 * u + (2 : ℝ) ^ R - 1) u := by
      convert ((hasDerivAt_id' u).sub_const 1).mul ((hasDerivAt_id' u).add_const ((2 : ℝ) ^ R))
        using 1; ring
    have hden_d : HasDerivAt (fun x : ℝ ↦ x ^ 2 + (2 : ℝ) ^ R) (2 * u) u := by
      convert ((hasDerivAt_id' u).pow 2).add_const ((2 : ℝ) ^ R) using 1; ring
    have hsub := ((hnum.div hden_d hden.ne').const_mul 2).sub
      ((Real.hasDerivAt_log hu_pos.ne').const_mul 2)
    refine (hsub.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hu_pos)
      fun x hx ↦ hφ_eq x hx)).congr_deriv ?_
    field_simp [hu_pos.ne', hden.ne']; ring
  have hφ_cont : ContinuousOn φ (Ioi 0) := fun u hu ↦ by
    have hden : u ^ 2 + (2 : ℝ) ^ R ≠ 0 := (add_pos (sq_pos_of_pos hu) h2R_pos).ne'
    have h1 : ContinuousAt (fun x : ℝ ↦
        2 * ((x - 1) * (x + (2 : ℝ) ^ R) / (x ^ 2 + (2 : ℝ) ^ R)) - 2 * Real.log x) u :=
      (continuousAt_const.mul (((continuousAt_id.sub continuousAt_const).mul
        (continuousAt_id.add continuousAt_const)).div
        ((continuousAt_id.pow 2).add continuousAt_const) hden)).sub
        (continuousAt_const.mul (Real.continuousAt_log hu.ne'))
    exact (h1.congr (Filter.eventually_of_mem (Ioi_mem_nhds hu)
      fun x hx ↦ (hφ_eq x hx).symm)).continuousWithinAt
  have hsqrt_gt_one : (1 : ℝ) < (2 : ℝ) ^ (R / 2) := Real.one_lt_rpow (by norm_num) (half_pos hR)
  have ht_lt_rpow : t < (2 : ℝ) ^ (R / 2) := by
    have : t ^ 2 < ((2 : ℝ) ^ (R / 2)) ^ 2 := by rwa [two_rpow_half_sq]
    nlinarith [Real.rpow_pos_of_pos two_pos (R / 2)]
  have hφ_anti : AntitoneOn φ (Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) (hφ_cont.mono fun _ h ↦ h.1)
      (fun u hu ↦ ?_) fun u hu ↦ ?_
    · rw [interior_Ioc] at hu
      exact (hφ_deriv u ⟨hu.1, hu.2.trans hsqrt_gt_one⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hu; rw [(hφ_deriv u ⟨hu.1, hu.2.trans hsqrt_gt_one⟩).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg hu.1.le (sq_nonneg _))
      have hu2 : u ^ 2 < (2 : ℝ) ^ R := by nlinarith [hu.1, hu.2]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) (by linarith)) (by linarith [hu.1])
  have hφ_mono : MonotoneOn φ (Ico 1 ((2 : ℝ) ^ (R / 2))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 1 _)
      (hφ_cont.mono fun _ h ↦ zero_lt_one.trans_le h.1) (fun u hu ↦ ?_) fun u hu ↦ ?_
    · rw [interior_Ico] at hu
      exact (hφ_deriv u ⟨zero_lt_one.trans hu.1, hu.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ico] at hu; rw [(hφ_deriv u ⟨zero_lt_one.trans hu.1, hu.2⟩).deriv]
      refine div_nonneg ?_ (mul_nonneg (zero_lt_one.trans hu.1).le (sq_nonneg _))
      have hu2 : u ^ 2 < (2 : ℝ) ^ R := by
        have : u ^ 2 < ((2 : ℝ) ^ (R / 2)) ^ 2 := by nlinarith [hu.1, hu.2]
        rwa [two_rpow_half_sq] at this
      exact mul_nonneg (mul_nonneg (by linarith [hu.1]) (by linarith)) (by linarith [hu.1])
  have hφt_nn : 0 ≤ φ t := by
    have hφ1 : φ 1 = 0 := by rw [hφ_eq 1 zero_lt_one]; simp
    rw [← hφ1]
    rcases le_or_gt t 1 with ht1 | ht1
    · exact hφ_anti ⟨ht_pos, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
    · exact hφ_mono ⟨le_rfl, hsqrt_gt_one⟩ ⟨ht1.le, ht_lt_rpow⟩ ht1.le
  have hF_ge_one : 1 ≤ (1 / t ^ 2) * Real.exp (θ * (t + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / t)) := by
    have hexp : Real.exp (φ t) =
        (1 / t ^ 2) * Real.exp (θ * (t + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / t)) := by
      dsimp [φ]; rw [← hθ_eq, Real.exp_sub, show 2 * Real.log t = Real.log (t ^ 2) by
        rw [Real.log_pow]; ring, Real.exp_log (sq_pos_of_pos ht_pos)]; ring
    rw [← hexp]; exact Real.one_le_exp hφt_nn
  have hge : (2 : ℝ) ^ R / r ≤ pdsTwoLayerH R θ r t := by
    rw [pdsTwoLayerH_apply, pdsTwoLayerEqLHS_apply, show ((2 : ℝ) ^ R / t ^ 2) *
        Real.exp (θ * (t + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / t)) / r =
      ((2 : ℝ) ^ R / r) * ((1 / t ^ 2) *
        Real.exp (θ * (t + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / t))) by ring]
    exact le_mul_of_one_le_right (div_pos h2R_pos hr0).le hF_ge_one
  exact ⟨hge, lt_of_lt_of_le ((one_lt_div hr0).mpr (hr1.trans h2R_gt)) hge⟩

/-- **Lemma 18** (`\label{rcond}`, Appendix M `main.tex:3176--3195`): exact formula
$L(q_+) = \xi$ and equivalence $h(q_+) > 1 \iff d_2 / d_1 < \xi$. -/
theorem pdsTwoLayerEqLHS_qPlus {R θ : ℝ} (hθ : 0 < θ) (hθlt : θ < (2 : ℝ) ^ (-R / 2)) :
    pdsTwoLayerEqLHS R θ (pdsQPlus R θ) = pdsTwoLayerXi R θ := by
  have h1m : 0 < 1 - (2 : ℝ) ^ R * θ ^ 2 := sub_pos.mpr (two_rpow_mul_sq_lt_one hθ hθlt)
  have hsqrt_eq : Real.sqrt (1 / θ ^ 2 - (2 : ℝ) ^ R) =
      Real.sqrt (1 - (2 : ℝ) ^ R * θ ^ 2) / θ := by
    rw [show 1 / θ ^ 2 - (2 : ℝ) ^ R = (1 - (2 : ℝ) ^ R * θ ^ 2) / θ ^ 2 by
      field_simp [hθ.ne'], Real.sqrt_div h1m.le, Real.sqrt_sq hθ.le]
  have hqp_eq : pdsQPlus R θ = (1 + Real.sqrt (1 - (2 : ℝ) ^ R * θ ^ 2)) / θ := by
    rw [pdsQPlus, hsqrt_eq]; ring
  have hden_pos : 0 < 1 + Real.sqrt (1 - (2 : ℝ) ^ R * θ ^ 2) :=
    add_pos zero_lt_one (Real.sqrt_pos.mpr h1m)
  have hqp_pos : 0 < pdsQPlus R θ := by rw [hqp_eq]; exact div_pos hden_pos hθ
  have hfac1 : (2 : ℝ) ^ R / (pdsQPlus R θ) ^ 2 =
      (θ * (2 : ℝ) ^ (R / 2) / (1 + Real.sqrt (1 - (2 : ℝ) ^ R * θ ^ 2))) ^ 2 := by
    rw [hqp_eq, ← two_rpow_half_sq R]; field_simp [hθ.ne', hden_pos.ne']
  have hfac2 : θ * (pdsQPlus R θ - (2 : ℝ) ^ R / pdsQPlus R θ) =
      2 * Real.sqrt (1 - (2 : ℝ) ^ R * θ ^ 2) := by
    have hqm_eq : pdsQMinus R θ = (1 - Real.sqrt (1 - (2 : ℝ) ^ R * θ ^ 2)) / θ := by
      rw [pdsQMinus, hsqrt_eq]; ring
    have hdiv_eq : (2 : ℝ) ^ R / pdsQPlus R θ = pdsQMinus R θ := by
      rw [eq_comm, ← pdsQMinus_mul_pdsQPlus hθ hθlt, mul_div_cancel_right₀ _ hqp_pos.ne']
    rw [hdiv_eq, hqp_eq, hqm_eq]; field_simp [hθ.ne']; ring
  rw [pdsTwoLayerEqLHS_apply, pdsTwoLayerXi, hfac1]; congr 2; linarith

theorem pdsTwoLayerH_qPlus_eq {R θ r : ℝ} (hθ : 0 < θ) (hθlt : θ < (2 : ℝ) ^ (-R / 2)) :
    pdsTwoLayerH R θ r (pdsQPlus R θ) = pdsTwoLayerXi R θ / r := by
  rw [pdsTwoLayerH_apply, pdsTwoLayerEqLHS_qPlus hθ hθlt]

theorem pdsTwoLayerH_qPlus_gt_one_iff {R θ : ℝ} (hθ : 0 < θ) (hθlt : θ < (2 : ℝ) ^ (-R / 2))
    {d : Fin 2 → ℝ} (hd : IsImportanceVec d) :
    1 < pdsTwoLayerH R θ (d 1 / d 0) (pdsQPlus R θ) ↔ d 1 / d 0 < pdsTwoLayerXi R θ := by
  rw [pdsTwoLayerH_qPlus_eq hθ hθlt, one_lt_div (div_pos (hd.pos 1) (hd.pos 0))]

theorem pdsTwoLayerH_qPlus_lt_one_iff {R θ : ℝ} (hθ : 0 < θ) (hθlt : θ < (2 : ℝ) ^ (-R / 2))
    {d : Fin 2 → ℝ} (hd : IsImportanceVec d) :
    pdsTwoLayerH R θ (d 1 / d 0) (pdsQPlus R θ) < 1 ↔ pdsTwoLayerXi R θ < d 1 / d 0 := by
  rw [pdsTwoLayerH_qPlus_eq hθ hθlt, div_lt_one (div_pos (hd.pos 1) (hd.pos 0))]

private lemma existsUnique_pdsTwoLayerH_eq_one_on_Ioo_left {R θ r : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθlt : θ < (2 : ℝ) ^ (-R / 2)) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃! q : ℝ, q ∈ Ioo 0 (pdsQMinus R θ) ∧ pdsTwoLayerH R θ r q = 1 := by
  obtain ⟨hqm_pos, _⟩ := pdsQMinus_pos_and_lt_pdsQPlus hθ hθlt
  have hqm_gt := (pdsTwoLayerH_qMinus_ge hR hθ hθlt hr0 hr1).2
  have hlt1 : ∀ᶠ q in 𝓝[>] (0 : ℝ), pdsTwoLayerH R θ r q < 1 :=
    (tendsto_pdsTwoLayerH_nhdsGT_zero (R := R) (r := r) hθ).eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hlt1)
  let a := min (δ / 2) (pdsQMinus R θ / 2)
  have ha_pos : 0 < a := lt_min (half_pos hδ_pos) (half_pos hqm_pos)
  have ha_lt_qm : a < pdsQMinus R θ := (min_le_right _ _).trans_lt (half_lt_self hqm_pos)
  have ha_lt1 : pdsTwoLayerH R θ r a < 1 := hδ (by
    rw [Real.dist_0_eq_abs, abs_of_pos ha_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)) ha_pos
  obtain ⟨q₁, hq₁_mem, hq₁_eq⟩ := intermediate_value_Icc ha_lt_qm.le
    ((continuousOn_pdsTwoLayerH hθ r).mono fun x hx ↦ ha_pos.trans_le hx.1) ⟨ha_lt1.le, hqm_gt.le⟩
  have hq₁_Ioo : q₁ ∈ Ioo 0 (pdsQMinus R θ) :=
    ⟨ha_pos.trans_le hq₁_mem.1, lt_of_le_of_ne hq₁_mem.2 fun e ↦ by linarith [e ▸ hq₁_eq]⟩
  refine ⟨q₁, ⟨hq₁_Ioo, hq₁_eq⟩, fun q ⟨hq_mem, hq_eq⟩ ↦ ?_⟩
  have hsm : StrictMonoOn (pdsTwoLayerH R θ r) (Ioc 0 (pdsQMinus R θ)) := fun x hx y hy hxy ↦
    div_lt_div_of_pos_right (strictMonoOn_pdsTwoLayerEqLHS_Ioc hθ hθlt hx hy hxy) hr0
  exact hsm.injOn ⟨hq_mem.1, hq_mem.2.le⟩ ⟨hq₁_Ioo.1, hq₁_Ioo.2.le⟩ (hq_eq.trans hq₁_eq.symm)

private lemma existsUnique_pdsTwoLayerH_eq_one_of_ge {R θ r : ℝ} (hθ : 0 < θ)
    (hθge : (2 : ℝ) ^ (-R / 2) ≤ θ) (hr0 : 0 < r) :
    ∃! q : ℝ, q ∈ Ioi (0 : ℝ) ∧ pdsTwoLayerH R θ r q = 1 := by
  have hlt1 : ∀ᶠ q in 𝓝[>] (0 : ℝ), pdsTwoLayerH R θ r q < 1 :=
    (tendsto_pdsTwoLayerH_nhdsGT_zero (R := R) (r := r) hθ).eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hlt1)
  have ha_pos : 0 < δ / 2 := half_pos hδ_pos
  have ha_lt1 : pdsTwoLayerH R θ r (δ / 2) < 1 := hδ (by
    rw [Real.dist_0_eq_abs, abs_of_pos ha_pos]; exact half_lt_self hδ_pos) ha_pos
  obtain ⟨b, hb_gt, hb_ge1⟩ : ∃ b, δ / 2 < b ∧ 1 < pdsTwoLayerH R θ r b := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((tendsto_pdsTwoLayerH_atTop (R := R) hθ hr0).eventually (eventually_gt_atTop (1 : ℝ)))
    exact ⟨max M (δ / 2 + 1), by linarith [le_max_right M (δ / 2 + 1)], hM _ (le_max_left _ _)⟩
  obtain ⟨q₁, hq₁_mem, hq₁_eq⟩ := intermediate_value_Icc hb_gt.le
    ((continuousOn_pdsTwoLayerH hθ r).mono fun x hx ↦ ha_pos.trans_le hx.1) ⟨ha_lt1.le, hb_ge1.le⟩
  refine ⟨q₁, ⟨ha_pos.trans_le hq₁_mem.1, hq₁_eq⟩, fun q ⟨hq_pos, hq_eq⟩ ↦ ?_⟩
  have hsm : StrictMonoOn (pdsTwoLayerH R θ r) (Ioi 0) := fun x hx y hy hxy ↦
    div_lt_div_of_pos_right (strictMonoOn_pdsTwoLayerEqLHS_of_ge hθ hθge hx hy hxy) hr0
  exact hsm.injOn hq_pos (ha_pos.trans_le hq₁_mem.1) (hq_eq.trans hq₁_eq.symm)

private lemma existsUnique_pdsTwoLayerH_eq_one_middle_and_right {R θ r : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) (hθlt : θ < (2 : ℝ) ^ (-R / 2)) (hr0 : 0 < r) (hr1 : r < 1)
    (hqp_lt1 : pdsTwoLayerH R θ r (pdsQPlus R θ) < 1) :
    (∃! q : ℝ, q ∈ Ioo (pdsQMinus R θ) (pdsQPlus R θ) ∧ pdsTwoLayerH R θ r q = 1) ∧
    (∃! q : ℝ, q ∈ Ioi (pdsQPlus R θ) ∧ pdsTwoLayerH R θ r q = 1) := by
  obtain ⟨hqm_pos, hqm_lt_qp⟩ := pdsQMinus_pos_and_lt_pdsQPlus hθ hθlt
  have hqm_gt := (pdsTwoLayerH_qMinus_ge hR hθ hθlt hr0 hr1).2
  constructor
  · obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ := intermediate_value_Icc' hqm_lt_qp.le
      ((continuousOn_pdsTwoLayerH hθ r).mono fun x hx ↦ hqm_pos.trans_le hx.1)
      ⟨hqp_lt1.le, hqm_gt.le⟩
    have hq₀_Ioo : q₀ ∈ Ioo (pdsQMinus R θ) (pdsQPlus R θ) :=
      ⟨lt_of_le_of_ne hq₀_mem.1 fun e ↦ by linarith [e ▸ hq₀_eq],
        lt_of_le_of_ne hq₀_mem.2 fun e ↦ by linarith [e ▸ hq₀_eq]⟩
    refine ⟨q₀, ⟨hq₀_Ioo, hq₀_eq⟩, fun q ⟨hq_mem, hq_eq⟩ ↦ ?_⟩
    have hsa : StrictAntiOn (pdsTwoLayerH R θ r) (Ioo (pdsQMinus R θ) (pdsQPlus R θ)) :=
      fun x hx y hy hxy ↦ div_lt_div_of_pos_right
        (strictAntiOn_pdsTwoLayerEqLHS_Ioo hθ hθlt hx hy hxy) hr0
    exact hsa.injOn hq_mem hq₀_Ioo (hq_eq.trans hq₀_eq.symm)
  · obtain ⟨b, hb_gt, hb_gt1⟩ : ∃ b, pdsQPlus R θ < b ∧ 1 < pdsTwoLayerH R θ r b := by
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        ((tendsto_pdsTwoLayerH_atTop (R := R) hθ hr0).eventually (eventually_gt_atTop (1 : ℝ)))
      exact ⟨max M (pdsQPlus R θ + 1), by linarith [le_max_right M (pdsQPlus R θ + 1)],
        hM _ (le_max_left _ _)⟩
    obtain ⟨q₃, hq₃_mem, hq₃_eq⟩ := intermediate_value_Icc hb_gt.le
      ((continuousOn_pdsTwoLayerH hθ r).mono fun x hx ↦ (hqm_pos.trans hqm_lt_qp).trans_le hx.1)
      ⟨hqp_lt1.le, hb_gt1.le⟩
    have hq₃_gt : pdsQPlus R θ < q₃ := lt_of_le_of_ne hq₃_mem.1 fun e ↦ by linarith [e ▸ hq₃_eq]
    refine ⟨q₃, ⟨hq₃_gt, hq₃_eq⟩, fun q ⟨hq_gt, hq_eq⟩ ↦ ?_⟩
    have hsm : StrictMonoOn (pdsTwoLayerH R θ r) (Ici (pdsQPlus R θ)) := fun x hx y hy hxy ↦
      div_lt_div_of_pos_right (strictMonoOn_pdsTwoLayerEqLHS_Ici hθ hθlt hx hy hxy) hr0
    exact hsm.injOn hq_gt.le hq₃_gt.le (hq_eq.trans hq₃_eq.symm)

private lemma h_gt_qPlus_of_mem_right {R θ r q : ℝ} (hθ : 0 < θ) (hlt : θ < (2 : ℝ) ^ (-R / 2))
    (hr0 : 0 < r) (hq_gt : pdsQMinus R θ < q) (hq_ne : q ≠ pdsQPlus R θ) :
    pdsTwoLayerH R θ r (pdsQPlus R θ) < pdsTwoLayerH R θ r q := by
  obtain ⟨_, hqm_lt_qp⟩ := pdsQMinus_pos_and_lt_pdsQPlus hθ hlt
  rcases lt_or_gt_of_ne hq_ne with hq_m | hq_u
  · exact div_lt_div_of_pos_right (strictAntiOn_pdsTwoLayerEqLHS_Icc hθ hlt
      ⟨hq_gt.le, hq_m.le⟩ ⟨hqm_lt_qp.le, le_rfl⟩ hq_m) hr0
  · exact div_lt_div_of_pos_right (strictMonoOn_pdsTwoLayerEqLHS_Ici hθ hlt le_rfl hq_u.le hq_u) hr0

/-- Exact critical-point cardinality of $\tilde{w}$ on $(\alpha', 1)$ (`main.tex:3009--3016`). -/
theorem ncard_pdsTwoLayerSmoothObj_critPoints {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin 2 → ℝ} (hd : IsImportanceVec d) :
    let S := {α ∈ Ioo (pdsTwoLayerCutoff R) 1 | deriv (pdsTwoLayerSmoothObj R θ d) α = 0}
    ((2 : ℝ) ^ (-R / 2) ≤ θ → S.ncard = 1) ∧
    (θ < (2 : ℝ) ^ (-R / 2) → 1 < pdsTwoLayerH R θ (d 1 / d 0) (pdsQPlus R θ) → S.ncard = 1) ∧
    (θ < (2 : ℝ) ^ (-R / 2) → pdsTwoLayerH R θ (d 1 / d 0) (pdsQPlus R θ) = 1 → S.ncard = 2) ∧
    (θ < (2 : ℝ) ^ (-R / 2) → pdsTwoLayerH R θ (d 1 / d 0) (pdsQPlus R θ) < 1 → S.ncard = 3) := by
  intro S; set r := d 1 / d 0
  have hr0 : 0 < r := div_pos (hd.pos 1) (hd.pos 0)
  have hr1 : r < 1 := (div_lt_one (hd.pos 0)).mpr (hd.strictAnti (by decide : (0 : Fin 2) < 1))
  let Q := {q ∈ Ioi (0 : ℝ) | pdsTwoLayerH R θ r q = 1}
  have hbij : BijOn (pdsAlphaToQ R) S Q :=
    ⟨fun α hα ↦ ⟨pdsAlphaToQ_pos hα.1, (pdsTwoLayerSmoothDeriv_eq_zero_iff hθ hd hα.1).mp
        ((hasDerivAt_pdsTwoLayerSmoothObj d hα.1).deriv ▸ hα.2)⟩,
      (strictMonoOn_pdsAlphaToQ R).injOn.mono fun _ h ↦ h.1, fun q hq ↦
        ⟨pdsQToAlpha R q, ⟨pdsQToAlpha_mem_Ioo hq.1, by
          rw [(hasDerivAt_pdsTwoLayerSmoothObj d (pdsQToAlpha_mem_Ioo hq.1)).deriv,
            pdsTwoLayerSmoothDeriv_eq_zero_iff hθ hd (pdsQToAlpha_mem_Ioo hq.1),
            pdsAlphaToQ_pdsQToAlpha hq.1]; exact hq.2⟩,
          pdsAlphaToQ_pdsQToAlpha hq.1⟩⟩
  rw [hbij.ncard_eq]
  refine ⟨fun hge ↦ ?_, fun hlt hgt1 ↦ ?_, fun hlt heq1 ↦ ?_, fun hlt hlt1 ↦ ?_⟩
  · obtain ⟨q₁, hq₁, hunq⟩ := existsUnique_pdsTwoLayerH_eq_one_of_ge (R := R) hθ hge hr0
    rw [show Q = {q₁} from Set.ext fun q ↦ ⟨hunq q, (· ▸ hq₁)⟩, Set.ncard_singleton]
  · obtain ⟨q₁, hq₁, hunq₁⟩ := existsUnique_pdsTwoLayerH_eq_one_on_Ioo_left hR hθ hlt hr0 hr1
    have hQ : Q = {q₁} := Set.ext fun q ↦ ⟨fun hq ↦ by
      rcases lt_trichotomy q (pdsQMinus R θ) with hq_l | rfl | hq_r
      · exact hunq₁ q ⟨⟨hq.1, hq_l⟩, hq.2⟩
      · linarith [(pdsTwoLayerH_qMinus_ge hR hθ hlt hr0 hr1).2, hq.2]
      · by_cases hne : q = pdsQPlus R θ
        · linarith [hne ▸ hq.2]
        · linarith [h_gt_qPlus_of_mem_right hθ hlt hr0 hq_r hne, hq.2],
      (· ▸ ⟨hq₁.1.1, hq₁.2⟩)⟩
    rw [hQ, Set.ncard_singleton]
  · obtain ⟨q₁, hq₁, hunq₁⟩ := existsUnique_pdsTwoLayerH_eq_one_on_Ioo_left hR hθ hlt hr0 hr1
    obtain ⟨hqm_pos, hqm_lt_qp⟩ := pdsQMinus_pos_and_lt_pdsQPlus hθ hlt
    have hQ : Q = {q₁, pdsQPlus R θ} := Set.ext fun q ↦ ⟨fun hq ↦ by
      rcases lt_trichotomy q (pdsQMinus R θ) with hq_l | rfl | hq_r
      · exact Or.inl (hunq₁ q ⟨⟨hq.1, hq_l⟩, hq.2⟩)
      · linarith [(pdsTwoLayerH_qMinus_ge hR hθ hlt hr0 hr1).2, hq.2]
      · by_cases hne : q = pdsQPlus R θ
        · exact Or.inr hne
        · linarith [h_gt_qPlus_of_mem_right hθ hlt hr0 hq_r hne, hq.2],
      by rintro (rfl | rfl); exacts [⟨hq₁.1.1, hq₁.2⟩, ⟨hqm_pos.trans hqm_lt_qp, heq1⟩]⟩
    rw [hQ, Set.ncard_pair (hq₁.1.2.trans hqm_lt_qp).ne]
  · obtain ⟨q₁, hq₁, hunq₁⟩ := existsUnique_pdsTwoLayerH_eq_one_on_Ioo_left hR hθ hlt hr0 hr1
    obtain ⟨⟨q₀, hq₀, hunq₀⟩, ⟨q₃, hq₃, hunq₃⟩⟩ :=
      existsUnique_pdsTwoLayerH_eq_one_middle_and_right hR hθ hlt hr0 hr1 hlt1
    obtain ⟨hqm_pos, hqm_lt_qp⟩ := pdsQMinus_pos_and_lt_pdsQPlus hθ hlt
    have hQ : Q = {q₁, q₀, q₃} := Set.ext fun q ↦ ⟨fun hq ↦ by
      rcases lt_trichotomy q (pdsQMinus R θ) with hq_l | rfl | hq_r
      · exact Or.inl (hunq₁ q ⟨⟨hq.1, hq_l⟩, hq.2⟩)
      · linarith [(pdsTwoLayerH_qMinus_ge hR hθ hlt hr0 hr1).2, hq.2]
      · rcases lt_trichotomy q (pdsQPlus R θ) with hq_m | rfl | hq_u
        · exact Or.inr (Or.inl (hunq₀ q ⟨⟨hq_r, hq_m⟩, hq.2⟩))
        · linarith [hq.2]
        · exact Or.inr (Or.inr (hunq₃ q ⟨hq_u, hq.2⟩)),
      by rintro (rfl | rfl | rfl); exacts [⟨hq₁.1.1, hq₁.2⟩, ⟨hqm_pos.trans hq₀.1.1, hq₀.2⟩,
        ⟨(hqm_pos.trans hqm_lt_qp).trans hq₃.1, hq₃.2⟩]⟩
    rw [hQ, Set.ncard_insert_of_notMem (by simp [(hq₁.1.2.trans hq₀.1.1).ne,
      ((hq₁.1.2.trans hqm_lt_qp).trans hq₃.1).ne]), Set.ncard_pair (hq₀.1.2.trans hq₃.1).ne]

end CriticalPointsAndLemmas

/-! ### 4. Complete sharp Theorem 4 and Tie-Locus Counterexample -/

section Theorem4AndCounterexample

private lemma pdsTwoLayerSmoothObj_ratio_at_crit {R θ : ℝ} {d : Fin 2 → ℝ} (hd : IsImportanceVec d)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (heq : pdsTwoLayerEqLHS R θ q₀ = d 1 / d 0) :
    pdsTwoLayerSmoothObj R θ d (pdsQToAlpha R q₀) =
      Real.exp (-θ) * d 0 * pdsTwoLayerTieFactor R θ q₀ := by
  have hden : q₀ + (2 : ℝ) ^ R ≠ 0 := (add_pos hq₀ (Real.rpow_pos_of_pos two_pos R)).ne'
  have h1a : 1 - pdsQToAlpha R q₀ = 1 / (q₀ + (2 : ℝ) ^ R) := by
    rw [pdsQToAlpha_apply]; field_simp [hden]; ring
  have hlin : (2 : ℝ) ^ R * (pdsQToAlpha R q₀ - 1) + 1 = q₀ / (q₀ + (2 : ℝ) ^ R) := by
    rw [pdsQToAlpha_apply]; field_simp [hden]; ring
  have hd1 : d 1 = d 0 * pdsTwoLayerEqLHS R θ q₀ := by rw [heq, mul_div_cancel₀ _ (hd.pos 0).ne']
  rw [pdsTwoLayerSmoothObj_apply, h1a, hlin, hd1, pdsTwoLayerEqLHS_apply, pdsTwoLayerTieFactor]
  have hterm1 : Real.exp (-θ / (q₀ / (q₀ + (2 : ℝ) ^ R))) =
      Real.exp (-θ) * Real.exp (-θ * (2 : ℝ) ^ R / q₀) := by
    rw [← Real.exp_add]; congr 1; field_simp [hq₀.ne', hden]; ring
  have hterm2 : Real.exp (-θ / (1 / (q₀ + (2 : ℝ) ^ R))) *
      Real.exp (θ * (q₀ + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / q₀)) =
      Real.exp (-θ) * Real.exp (-θ * (2 : ℝ) ^ R / q₀) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hq₀.ne', hden]; ring
  rw [hterm1]
  calc Real.exp (-θ) * Real.exp (-θ * (2 : ℝ) ^ R / q₀) * d 0 +
        Real.exp (-θ / (1 / (q₀ + (2 : ℝ) ^ R))) *
          (d 0 * (((2 : ℝ) ^ R / q₀ ^ 2) *
            Real.exp (θ * (q₀ + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / q₀))))
      = Real.exp (-θ) * Real.exp (-θ * (2 : ℝ) ^ R / q₀) * d 0 +
          d 0 * ((2 : ℝ) ^ R / q₀ ^ 2) *
            (Real.exp (-θ / (1 / (q₀ + (2 : ℝ) ^ R))) *
              Real.exp (θ * (q₀ + (2 : ℝ) ^ R - 1 - (2 : ℝ) ^ R / q₀))) := by ring
    _ = Real.exp (-θ) * d 0 * (Real.exp (-θ * (2 : ℝ) ^ R / q₀) * (1 + (2 : ℝ) ^ R / q₀ ^ 2)) := by
        rw [hterm2]; ring

private lemma deriv_pdsTwoLayerObj_eq {P R σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq) (d : Fin 2 → ℝ)
    {x : ℝ} (hx : x ∈ Ioo (pdsTwoLayerCutoff R) 1) :
    HasDerivAt (pdsTwoLayerObj P R σSq d)
      (pdsTwoLayerSmoothDeriv R (snrRatio R P σSq) d x) x :=
  (hasDerivAt_pdsTwoLayerSmoothObj d hx).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2)
      fun _ hy ↦ pdsTwoLayerObj_eq_smoothObj hP hσ d hy)

private lemma pdsTwoLayerObj_lt_one_of_h_ge_one_on_right {P R σSq : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hσ : 0 < σSq) {d : Fin 2 → ℝ} (hd : IsImportanceVec d) {α₁ : ℝ}
    (hα₁ : α₁ ∈ Ioo (pdsTwoLayerCutoff R) 1)
    (hneg : ∀ α ∈ Ioo (pdsTwoLayerCutoff R) α₁,
      pdsTwoLayerSmoothDeriv R (snrRatio R P σSq) d α < 0)
    (hpos : ∀ α ∈ Ioo α₁ 1, 0 ≤ pdsTwoLayerSmoothDeriv R (snrRatio R P σSq) d α)
    (hpos_some : ∀ a b, α₁ ≤ a → a < b → b ≤ 1 →
      ∃ c ∈ Ioo a b, 0 < pdsTwoLayerSmoothDeriv R (snrRatio R P σSq) d c) :
    ∀ α ∈ Ico (0 : ℝ) 1, pdsTwoLayerObj P R σSq d α < pdsTwoLayerObj P R σSq d 1 := by
  have hcont := continuous_pdsTwoLayerObj hP hR hσ d
  have hanti_L : StrictAntiOn (pdsTwoLayerObj P R σSq d) (Icc (pdsTwoLayerCutoff R) α₁) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun α hα ↦ by
      rw [interior_Icc] at hα
      rw [(deriv_pdsTwoLayerObj_eq hP hσ d ⟨hα.1, hα.2.trans hα₁.2⟩).deriv]; exact hneg α hα
  have hmono_R : MonotoneOn (pdsTwoLayerObj P R σSq d) (Icc α₁ 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
      (fun α hα ↦ by
        rw [interior_Icc] at hα
        exact (deriv_pdsTwoLayerObj_eq hP hσ d
          ⟨hα₁.1.trans hα.1, hα.2⟩).differentiableAt.differentiableWithinAt)
      fun α hα ↦ by
        rw [interior_Icc] at hα
        rw [(deriv_pdsTwoLayerObj_eq hP hσ d ⟨hα₁.1.trans hα.1, hα.2⟩).deriv]; exact hpos α hα
  have hstrict_R : StrictMonoOn (pdsTwoLayerObj P R σSq d) (Icc α₁ 1) := fun a ha b hb hab ↦
    lt_of_le_of_ne (hmono_R ha hb hab.le) fun heq ↦ by
      obtain ⟨c, hc_mem, hc_pos⟩ := hpos_some a b ha.1 hab hb.2
      have hloc : pdsTwoLayerObj P R σSq d =ᶠ[𝓝 c] fun _ ↦ pdsTwoLayerObj P R σSq d a :=
        Filter.eventually_of_mem (Ioo_mem_nhds hc_mem.1 hc_mem.2) fun x hx ↦ le_antisymm
          ((hmono_R ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩ hb hx.2.le).trans_eq heq.symm)
          (hmono_R ha ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩ hx.1.le)
      have h0 : deriv (pdsTwoLayerObj P R σSq d) c = 0 := by rw [hloc.deriv_eq, deriv_const]
      rw [(deriv_pdsTwoLayerObj_eq hP hσ d
        ⟨hα₁.1.trans (ha.1.trans_lt hc_mem.1), hc_mem.2.trans_le hb.2⟩).deriv] at h0; linarith
  intro α hα
  rcases le_or_gt α (pdsTwoLayerCutoff R) with hle | hgt
  · exact pdsTwoLayerObj_lt_one_of_le_cutoff hP hR hσ hd ⟨hα.1, hle⟩
  · rcases le_or_gt α α₁ with hle1 | hgt1
    · exact (hanti_L ⟨le_rfl, hα₁.1.le⟩ ⟨hgt.le, hle1⟩ hgt).trans
        (pdsTwoLayerObj_lt_one_of_le_cutoff hP hR hσ hd
          ⟨(pdsTwoLayerCutoff_mem_Ioo hR).1.le, le_rfl⟩)
    · exact hstrict_R ⟨hgt1.le, hα.2.le⟩ ⟨hα₁.2.le, le_rfl⟩ hα.2

private lemma isOpt_single_of_strict_lt_one {P R σSq : ℝ} {d : Fin 2 → ℝ}
    (hstrict_lt : ∀ x ∈ Ico (0 : ℝ) 1, pdsTwoLayerObj P R σSq d x < pdsTwoLayerObj P R σSq d 1)
    (α : Fin 2 → ℝ) : IsOptPDSUnmaxedSplit P R σSq d α ↔ α = ![1, 0] := by
  have h1_opt : IsOptPDSUnmaxedSplit P R σSq d ![1, 0] := by
    rw [show (![1, 0] : Fin 2 → ℝ) = ![1, 1 - 1] by ext i; fin_cases i <;> simp,
      isOptPDSUnmaxedSplit_twoLayer_iff]
    exact ⟨⟨zero_le_one, le_rfl⟩, isMaxOn_iff.mpr fun x hx ↦
      (eq_or_lt_of_le hx.2).elim (· ▸ le_rfl) fun hlt ↦ (hstrict_lt x ⟨hx.1, hlt⟩).le⟩
  refine ⟨fun hopt ↦ ?_, (· ▸ h1_opt)⟩
  obtain ⟨hα_eq, hα0⟩ := eq_vec_two_of_mem_probSimplex hopt.1
  rcases eq_or_lt_of_le hα0.2 with h1 | hlt
  · rw [hα_eq, h1]; ext i; fin_cases i <;> simp
  · have hmax := (isOptPDSUnmaxedSplit_twoLayer_iff d (α 0)).mp (hα_eq ▸ hopt)
    linarith [hstrict_lt (α 0) ⟨hα0.1, hlt⟩, isMaxOn_iff.mp hmax.2 1 ⟨zero_le_one, le_rfl⟩]

private lemma isOpt_of_dom_two {P R σSq : ℝ} {d : Fin 2 → ℝ} {α₀ : ℝ}
    (hα₀_Icc : α₀ ∈ Icc (0 : ℝ) 1)
    (hdom : ∀ x ∈ Icc (0 : ℝ) 1, x ≠ α₀ → x ≠ 1 → pdsTwoLayerObj P R σSq d x <
      max (pdsTwoLayerObj P R σSq d α₀) (pdsTwoLayerObj P R σSq d 1)) :
    (pdsTwoLayerObj P R σSq d 1 < pdsTwoLayerObj P R σSq d α₀ →
      ∀ α, IsOptPDSUnmaxedSplit P R σSq d α ↔ α = ![α₀, 1 - α₀]) ∧
    (pdsTwoLayerObj P R σSq d α₀ < pdsTwoLayerObj P R σSq d 1 →
      ∀ α, IsOptPDSUnmaxedSplit P R σSq d α ↔ α = ![1, 0]) ∧
    (pdsTwoLayerObj P R σSq d α₀ = pdsTwoLayerObj P R σSq d 1 →
      ∀ α, IsOptPDSUnmaxedSplit P R σSq d α ↔ α = ![α₀, 1 - α₀] ∨ α = ![1, 0]) := by
  have h10 : (![1, 0] : Fin 2 → ℝ) = ![1, 1 - 1] := by ext i; fin_cases i <;> simp
  have hle_max : ∀ x ∈ Icc (0 : ℝ) 1, pdsTwoLayerObj P R σSq d x ≤
      max (pdsTwoLayerObj P R σSq d α₀) (pdsTwoLayerObj P R σSq d 1) := fun x hx ↦ by
    by_cases hx0 : x = α₀; · exact hx0 ▸ le_max_left _ _
    by_cases hx1 : x = 1; · exact hx1 ▸ le_max_right _ _
    exact (hdom x hx hx0 hx1).le
  refine ⟨fun hw_gt α ↦ ?_, fun hw_lt α ↦
      isOpt_single_of_strict_lt_one (fun x hx ↦ ?_) α, fun hw_eq α ↦ ?_⟩
  · have hmax_eq := max_eq_left hw_gt.le
    have hα₀_opt : IsOptPDSUnmaxedSplit P R σSq d ![α₀, 1 - α₀] :=
      (isOptPDSUnmaxedSplit_twoLayer_iff d α₀).mpr
        ⟨hα₀_Icc, isMaxOn_iff.mpr fun x hx ↦ hmax_eq ▸ hle_max x hx⟩
    refine ⟨fun hopt ↦ ?_, (· ▸ hα₀_opt)⟩
    obtain ⟨hα_eq, hx⟩ := eq_vec_two_of_mem_probSimplex hopt.1
    have hge := isMaxOn_iff.mp ((isOptPDSUnmaxedSplit_twoLayer_iff d (α 0)).mp (hα_eq ▸ hopt)).2
      α₀ hα₀_Icc
    by_cases hx0 : α 0 = α₀; · rw [hα_eq, hx0]
    by_cases hx1 : α 0 = 1; · linarith [hx1 ▸ hw_gt]
    linarith [hmax_eq ▸ hdom (α 0) hx hx0 hx1]
  · by_cases hx0 : x = α₀; · exact hx0 ▸ hw_lt
    exact (max_eq_right hw_lt.le) ▸ hdom x ⟨hx.1, hx.2.le⟩ hx0 hx.2.ne
  · have hmax_eq : max (pdsTwoLayerObj P R σSq d α₀) (pdsTwoLayerObj P R σSq d 1) =
        pdsTwoLayerObj P R σSq d 1 := by rw [hw_eq, max_self]
    have h1_opt : IsOptPDSUnmaxedSplit P R σSq d ![1, 0] := by
      rw [h10, isOptPDSUnmaxedSplit_twoLayer_iff]
      exact ⟨⟨zero_le_one, le_rfl⟩, isMaxOn_iff.mpr fun x hx ↦ hmax_eq ▸ hle_max x hx⟩
    have hα₀_opt : IsOptPDSUnmaxedSplit P R σSq d ![α₀, 1 - α₀] :=
      (isOptPDSUnmaxedSplit_twoLayer_iff d α₀).mpr
        ⟨hα₀_Icc, isMaxOn_iff.mpr fun x hx ↦ hw_eq.symm ▸ hmax_eq ▸ hle_max x hx⟩
    refine ⟨fun hopt ↦ ?_, fun h ↦ h.elim (· ▸ hα₀_opt) (· ▸ h1_opt)⟩
    obtain ⟨hα_eq, hx⟩ := eq_vec_two_of_mem_probSimplex hopt.1
    have hge := isMaxOn_iff.mp ((isOptPDSUnmaxedSplit_twoLayer_iff d (α 0)).mp (hα_eq ▸ hopt)).2
      1 ⟨zero_le_one, le_rfl⟩
    by_cases hx0 : α 0 = α₀; · exact Or.inl (by rw [hα_eq, hx0])
    by_cases hx1 : α 0 = 1; · exact Or.inr (by rw [hα_eq, hx1]; exact h10.symm)
    linarith [hmax_eq ▸ hdom (α 0) hx hx0 hx1]

/-- **Lemma 16** (`main.tex:2996--2998`): if $\theta \ge 2^{-R/2}$, then
$![1, 0]$ is the unique optimal solution in `(31)` (and `(30)`) for all $d_1 > d_2 > 0$. -/
theorem isOptPDSUnmaxedSplit_twoLayer_single_of_ge {P R σSq : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hσ : 0 < σSq) {d : Fin 2 → ℝ} (hd : IsImportanceVec d)
    (hθge : (2 : ℝ) ^ (-R / 2) ≤ snrRatio R P σSq) (α : Fin 2 → ℝ) :
    IsOptPDSUnmaxedSplit P R σSq d α ↔ α = ![1, 0] := by
  set θ := snrRatio R P σSq; have hθ : 0 < θ := snrRatio_pos hR hP hσ
  have hr0 : 0 < d 1 / d 0 := div_pos (hd.pos 1) (hd.pos 0)
  obtain ⟨q₁, ⟨hq₁_pos, hq₁_eq⟩, _⟩ := existsUnique_pdsTwoLayerH_eq_one_of_ge (R := R) hθ hθge hr0
  set α₁ := pdsQToAlpha R q₁
  have hα₁ : α₁ ∈ Ioo (pdsTwoLayerCutoff R) 1 := pdsQToAlpha_mem_Ioo hq₁_pos
  have hsm : StrictMonoOn (pdsTwoLayerH R θ (d 1 / d 0)) (Ioi 0) := fun x hx y hy hxy ↦
    div_lt_div_of_pos_right (strictMonoOn_pdsTwoLayerEqLHS_of_ge hθ hθge hx hy hxy) hr0
  refine isOpt_single_of_strict_lt_one
    (pdsTwoLayerObj_lt_one_of_h_ge_one_on_right hP hR hσ hd hα₁ ?_ ?_ ?_) α
  · intro x hx; have hx_Ioo : x ∈ Ioo (pdsTwoLayerCutoff R) 1 := ⟨hx.1, hx.2.trans hα₁.2⟩
    rw [pdsTwoLayerSmoothDeriv_neg_iff hθ hd hx_Ioo, ← hq₁_eq]
    exact hsm (pdsAlphaToQ_pos hx_Ioo) hq₁_pos
      (pdsAlphaToQ_pdsQToAlpha (R := R) hq₁_pos ▸ strictMonoOn_pdsAlphaToQ R hx_Ioo hα₁ hx.2)
  · intro x hx; have hx_Ioo : x ∈ Ioo (pdsTwoLayerCutoff R) 1 := ⟨hα₁.1.trans hx.1, hx.2⟩
    exact ((pdsTwoLayerSmoothDeriv_pos_iff hθ hd hx_Ioo).mpr (hq₁_eq ▸
      hsm hq₁_pos (pdsAlphaToQ_pos hx_Ioo)
        (pdsAlphaToQ_pdsQToAlpha (R := R) hq₁_pos ▸ strictMonoOn_pdsAlphaToQ R hα₁ hx_Ioo hx.1))).le
  · intro a b ha hab hb; have hc : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hc_Ioo : (a + b) / 2 ∈ Ioo (pdsTwoLayerCutoff R) 1 :=
      ⟨hα₁.1.trans (ha.trans_lt hc.1), hc.2.trans_le hb⟩
    exact ⟨(a + b) / 2, hc, (pdsTwoLayerSmoothDeriv_pos_iff hθ hd hc_Ioo).mpr (hq₁_eq ▸
      hsm hq₁_pos (pdsAlphaToQ_pos hc_Ioo) (pdsAlphaToQ_pdsQToAlpha (R := R) hq₁_pos ▸
        strictMonoOn_pdsAlphaToQ R hα₁ hc_Ioo (ha.trans_lt hc.1)))⟩

/-- Unique optimality of $![1, 0]$ when $0 < \theta < 2^{-R/2}$ and $d_2 / d_1 \le \xi$
(Theorem 4, bullet 2). -/
theorem isOptPDSUnmaxedSplit_twoLayer_single_of_le_xi {P R σSq : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hσ : 0 < σSq) {d : Fin 2 → ℝ} (hd : IsImportanceVec d)
    (hθlt : snrRatio R P σSq < (2 : ℝ) ^ (-R / 2))
    (hxi : d 1 / d 0 ≤ pdsTwoLayerXi R (snrRatio R P σSq)) (α : Fin 2 → ℝ) :
    IsOptPDSUnmaxedSplit P R σSq d α ↔ α = ![1, 0] := by
  set θ := snrRatio R P σSq; have hθ : 0 < θ := snrRatio_pos hR hP hσ
  have hr0 : 0 < d 1 / d 0 := div_pos (hd.pos 1) (hd.pos 0)
  have hr1 : d 1 / d 0 < 1 :=
    (div_lt_one (hd.pos 0)).mpr (hd.strictAnti (by decide : (0 : Fin 2) < 1))
  obtain ⟨q₁, ⟨hq₁_mem, hq₁_eq⟩, _⟩ :=
    existsUnique_pdsTwoLayerH_eq_one_on_Ioo_left hR hθ hθlt hr0 hr1
  have hqp_ge1 : 1 ≤ pdsTwoLayerH R θ (d 1 / d 0) (pdsQPlus R θ) := by
    rw [pdsTwoLayerH_qPlus_eq hθ hθlt]; exact (one_le_div hr0).mpr hxi
  set α₁ := pdsQToAlpha R q₁
  have hα₁ : α₁ ∈ Ioo (pdsTwoLayerCutoff R) 1 := pdsQToAlpha_mem_Ioo hq₁_mem.1
  have h_gt1_of_gt : ∀ q, q₁ < q → q ≠ pdsQPlus R θ → 1 < pdsTwoLayerH R θ (d 1 / d 0) q :=
    fun q hq hne ↦ (le_or_gt q (pdsQMinus R θ)).elim
      (fun hle ↦ hq₁_eq ▸ div_lt_div_of_pos_right (strictMonoOn_pdsTwoLayerEqLHS_Ioc hθ hθlt
        ⟨hq₁_mem.1, hq₁_mem.2.le⟩ ⟨hq₁_mem.1.trans hq, hle⟩ hq) hr0)
      fun hgt ↦ hqp_ge1.trans_lt (h_gt_qPlus_of_mem_right hθ hθlt hr0 hgt hne)
  refine isOpt_single_of_strict_lt_one
    (pdsTwoLayerObj_lt_one_of_h_ge_one_on_right hP hR hσ hd hα₁ ?_ ?_ ?_) α
  · intro x hx; have hx_Ioo : x ∈ Ioo (pdsTwoLayerCutoff R) 1 := ⟨hx.1, hx.2.trans hα₁.2⟩
    rw [pdsTwoLayerSmoothDeriv_neg_iff hθ hd hx_Ioo, ← hq₁_eq]
    have hq_lt : pdsAlphaToQ R x < q₁ :=
      pdsAlphaToQ_pdsQToAlpha (R := R) hq₁_mem.1 ▸ strictMonoOn_pdsAlphaToQ R hx_Ioo hα₁ hx.2
    exact div_lt_div_of_pos_right (strictMonoOn_pdsTwoLayerEqLHS_Ioc hθ hθlt
      ⟨pdsAlphaToQ_pos hx_Ioo, hq_lt.le.trans hq₁_mem.2.le⟩ ⟨hq₁_mem.1, hq₁_mem.2.le⟩ hq_lt) hr0
  · intro x hx; have hx_Ioo : x ∈ Ioo (pdsTwoLayerCutoff R) 1 := ⟨hα₁.1.trans hx.1, hx.2⟩
    have hq_gt : q₁ < pdsAlphaToQ R x :=
      pdsAlphaToQ_pdsQToAlpha (R := R) hq₁_mem.1 ▸ strictMonoOn_pdsAlphaToQ R hα₁ hx_Ioo hx.1
    by_cases hne : pdsAlphaToQ R x = pdsQPlus R θ
    · rw [pdsTwoLayerSmoothDeriv_eq_mul_sub_one d (hd.pos 1).ne' hx_Ioo, hne]
      exact mul_nonneg (mul_nonneg (div_pos (mul_pos hθ (hd.pos 1))
        (sq_pos_of_pos (sub_pos.mpr hx_Ioo.2))).le (Real.exp_pos _).le) (sub_nonneg.mpr hqp_ge1)
    · exact ((pdsTwoLayerSmoothDeriv_pos_iff hθ hd hx_Ioo).mpr (h_gt1_of_gt _ hq_gt hne)).le
  · intro a b ha hab hb
    obtain ⟨c, hc_mem, hc_ne⟩ : ∃ c ∈ Ioo a b, c ≠ pdsQToAlpha R (pdsQPlus R θ) := by
      by_cases hm : (a + b) / 2 = pdsQToAlpha R (pdsQPlus R θ)
      · exact ⟨(a + (a + b) / 2) / 2, ⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hm⟩
    have hc_Ioo : c ∈ Ioo (pdsTwoLayerCutoff R) 1 :=
      ⟨hα₁.1.trans (ha.trans_lt hc_mem.1), hc_mem.2.trans_le hb⟩
    have hq_gt : q₁ < pdsAlphaToQ R c := pdsAlphaToQ_pdsQToAlpha (R := R) hq₁_mem.1 ▸
      strictMonoOn_pdsAlphaToQ R hα₁ hc_Ioo (ha.trans_lt hc_mem.1)
    exact ⟨c, hc_mem, (pdsTwoLayerSmoothDeriv_pos_iff hθ hd hc_Ioo).mpr
      (h_gt1_of_gt _ hq_gt fun h ↦ hc_ne (by rw [← h, pdsQToAlpha_pdsAlphaToQ hc_Ioo.2]))⟩

/-- **Complete sharp Theorem 4** (`\label{K=2theorem}`, `main.tex:854--880`, with the exact
tie-locus characterization for $\Lambda = 1$): characterizes every global maximizer in `(31)`
(and `(30)` by Corollary 1) across all three parameter regimes. -/
theorem pdsTwoLayer_theorem4 {P R σSq : ℝ} (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    {d : Fin 2 → ℝ} (hd : IsImportanceVec d) :
    let θ := snrRatio R P σSq
    let ξ := pdsTwoLayerXi R θ
    ((2 : ℝ) ^ (-R / 2) ≤ θ →
      ∀ α, IsOptPDSUnmaxedSplit P R σSq d α ↔ α = ![1, 0]) ∧
    (θ < (2 : ℝ) ^ (-R / 2) → d 1 / d 0 ≤ ξ →
      ∀ α, IsOptPDSUnmaxedSplit P R σSq d α ↔ α = ![1, 0]) ∧
    (θ < (2 : ℝ) ^ (-R / 2) → ξ < d 1 / d 0 →
      ∃! q₀ : ℝ, q₀ ∈ Ioo (pdsQMinus R θ) (pdsQPlus R θ) ∧
        pdsTwoLayerEqLHS R θ q₀ = d 1 / d 0 ∧
        let α₀ := pdsQToAlpha R q₀
        let Λ := pdsTwoLayerTieFactor R θ q₀
        (1 < Λ → ∀ α, IsOptPDSUnmaxedSplit P R σSq d α ↔ α = ![α₀, 1 - α₀]) ∧
        (Λ < 1 → ∀ α, IsOptPDSUnmaxedSplit P R σSq d α ↔ α = ![1, 0]) ∧
        (Λ = 1 → ∀ α, IsOptPDSUnmaxedSplit P R σSq d α ↔ α = ![α₀, 1 - α₀] ∨ α = ![1, 0])) := by
  intro θ ξ
  have hθ : 0 < θ := snrRatio_pos hR hP hσ
  have hr0 : 0 < d 1 / d 0 := div_pos (hd.pos 1) (hd.pos 0)
  have hr1 : d 1 / d 0 < 1 :=
    (div_lt_one (hd.pos 0)).mpr (hd.strictAnti (by decide : (0 : Fin 2) < 1))
  refine ⟨fun hge ↦ isOptPDSUnmaxedSplit_twoLayer_single_of_ge hP hR hσ hd hge,
    fun hlt hle ↦ isOptPDSUnmaxedSplit_twoLayer_single_of_le_xi hP hR hσ hd hlt hle,
    fun hlt hgt ↦ ?_⟩
  obtain ⟨q₁, ⟨hq₁_mem, hq₁_eq⟩, _⟩ :=
    existsUnique_pdsTwoLayerH_eq_one_on_Ioo_left hR hθ hlt hr0 hr1
  obtain ⟨⟨q₀, ⟨hq₀_mem, hq₀_eq⟩, hunq₀⟩, ⟨q₃, ⟨hq₃_gt, hq₃_eq⟩, _⟩⟩ :=
    existsUnique_pdsTwoLayerH_eq_one_middle_and_right hR hθ hlt hr0 hr1
      ((pdsTwoLayerH_qPlus_lt_one_iff hθ hlt hd).mpr hgt)
  obtain ⟨hqm_pos, hqm_lt_qp⟩ := pdsQMinus_pos_and_lt_pdsQPlus hθ hlt
  have hq₀_pos : 0 < q₀ := hqm_pos.trans hq₀_mem.1
  have hq₃_pos : 0 < q₃ := (hqm_pos.trans hqm_lt_qp).trans hq₃_gt
  set α₁ := pdsQToAlpha R q₁; set α₀ := pdsQToAlpha R q₀; set α₃ := pdsQToAlpha R q₃
  have hα₁ : α₁ ∈ Ioo (pdsTwoLayerCutoff R) 1 := pdsQToAlpha_mem_Ioo hq₁_mem.1
  have hα₀ : α₀ ∈ Ioo (pdsTwoLayerCutoff R) 1 := pdsQToAlpha_mem_Ioo hq₀_pos
  have hα₃ : α₃ ∈ Ioo (pdsTwoLayerCutoff R) 1 := pdsQToAlpha_mem_Ioo hq₃_pos
  have hα₁_lt_α₀ : α₁ < α₀ :=
    strictMonoOn_pdsQToAlpha R hq₁_mem.1 hq₀_pos (hq₁_mem.2.trans hq₀_mem.1)
  have hα₀_lt_α₃ : α₀ < α₃ := strictMonoOn_pdsQToAlpha R hq₀_pos hq₃_pos (hq₀_mem.2.trans hq₃_gt)
  have hcont := continuous_pdsTwoLayerObj hP hR hσ d
  have hanti1 : StrictAntiOn (pdsTwoLayerObj P R σSq d) (Icc (pdsTwoLayerCutoff R) α₁) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx
      have hx_Ioo : x ∈ Ioo (pdsTwoLayerCutoff R) 1 := ⟨hx.1, hx.2.trans hα₁.2⟩
      rw [(deriv_pdsTwoLayerObj_eq hP hσ d hx_Ioo).deriv,
        pdsTwoLayerSmoothDeriv_neg_iff hθ hd hx_Ioo, ← hq₁_eq]
      have hq_lt : pdsAlphaToQ R x < q₁ :=
        pdsAlphaToQ_pdsQToAlpha (R := R) hq₁_mem.1 ▸ strictMonoOn_pdsAlphaToQ R hx_Ioo hα₁ hx.2
      exact div_lt_div_of_pos_right (strictMonoOn_pdsTwoLayerEqLHS_Ioc hθ hlt
        ⟨pdsAlphaToQ_pos hx_Ioo, hq_lt.le.trans hq₁_mem.2.le⟩ ⟨hq₁_mem.1, hq₁_mem.2.le⟩ hq_lt) hr0
  have hmono2 : StrictMonoOn (pdsTwoLayerObj P R σSq d) (Icc α₁ α₀) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx
      have hx_Ioo : x ∈ Ioo (pdsTwoLayerCutoff R) 1 := ⟨hα₁.1.trans hx.1, hx.2.trans hα₀.2⟩
      rw [(deriv_pdsTwoLayerObj_eq hP hσ d hx_Ioo).deriv,
        pdsTwoLayerSmoothDeriv_pos_iff hθ hd hx_Ioo]
      have hq_gt : q₁ < pdsAlphaToQ R x :=
        pdsAlphaToQ_pdsQToAlpha (R := R) hq₁_mem.1 ▸ strictMonoOn_pdsAlphaToQ R hα₁ hx_Ioo hx.1
      have hq_lt : pdsAlphaToQ R x < q₀ :=
        pdsAlphaToQ_pdsQToAlpha (R := R) hq₀_pos ▸ strictMonoOn_pdsAlphaToQ R hx_Ioo hα₀ hx.2
      exact (le_or_gt (pdsAlphaToQ R x) (pdsQMinus R θ)).elim
        (fun hle ↦ hq₁_eq ▸ div_lt_div_of_pos_right (strictMonoOn_pdsTwoLayerEqLHS_Ioc hθ hlt
          ⟨hq₁_mem.1, hq₁_mem.2.le⟩ ⟨hq₁_mem.1.trans hq_gt, hle⟩ hq_gt) hr0)
        fun hgt' ↦ hq₀_eq ▸ div_lt_div_of_pos_right (strictAntiOn_pdsTwoLayerEqLHS_Ioo hθ hlt
          ⟨hgt', hq_lt.trans hq₀_mem.2⟩ hq₀_mem hq_lt) hr0
  have hanti3 : StrictAntiOn (pdsTwoLayerObj P R σSq d) (Icc α₀ α₃) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx
      have hx_Ioo : x ∈ Ioo (pdsTwoLayerCutoff R) 1 := ⟨hα₀.1.trans hx.1, hx.2.trans hα₃.2⟩
      rw [(deriv_pdsTwoLayerObj_eq hP hσ d hx_Ioo).deriv,
        pdsTwoLayerSmoothDeriv_neg_iff hθ hd hx_Ioo]
      have hq_gt : q₀ < pdsAlphaToQ R x :=
        pdsAlphaToQ_pdsQToAlpha (R := R) hq₀_pos ▸ strictMonoOn_pdsAlphaToQ R hα₀ hx_Ioo hx.1
      have hq_lt : pdsAlphaToQ R x < q₃ :=
        pdsAlphaToQ_pdsQToAlpha (R := R) hq₃_pos ▸ strictMonoOn_pdsAlphaToQ R hx_Ioo hα₃ hx.2
      exact (le_or_gt (pdsAlphaToQ R x) (pdsQPlus R θ)).elim
        (fun hle ↦ hq₀_eq ▸ div_lt_div_of_pos_right (strictAntiOn_pdsTwoLayerEqLHS_Icc hθ hlt
          ⟨hq₀_mem.1.le, hq₀_mem.2.le⟩ ⟨hq₀_mem.1.le.trans hq_gt.le, hle⟩ hq_gt) hr0)
        fun hgt' ↦ hq₃_eq ▸ div_lt_div_of_pos_right
          (strictMonoOn_pdsTwoLayerEqLHS_Ici hθ hlt hgt'.le hq₃_gt.le hq_lt) hr0
  have hmono4 : StrictMonoOn (pdsTwoLayerObj P R σSq d) (Icc α₃ 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx
      have hx_Ioo : x ∈ Ioo (pdsTwoLayerCutoff R) 1 := ⟨hα₃.1.trans hx.1, hx.2⟩
      rw [(deriv_pdsTwoLayerObj_eq hP hσ d hx_Ioo).deriv,
        pdsTwoLayerSmoothDeriv_pos_iff hθ hd hx_Ioo, ← hq₃_eq]
      have hq_gt : q₃ < pdsAlphaToQ R x :=
        pdsAlphaToQ_pdsQToAlpha (R := R) hq₃_pos ▸ strictMonoOn_pdsAlphaToQ R hα₃ hx_Ioo hx.1
      exact div_lt_div_of_pos_right
        (strictMonoOn_pdsTwoLayerEqLHS_Ici hθ hlt hq₃_gt.le (hq₃_gt.le.trans hq_gt.le) hq_gt) hr0
  have hdom : ∀ x ∈ Icc (0 : ℝ) 1, x ≠ α₀ → x ≠ 1 → pdsTwoLayerObj P R σSq d x <
      max (pdsTwoLayerObj P R σSq d α₀) (pdsTwoLayerObj P R σSq d 1) := fun x hx hne0 hne1 ↦ by
    rcases le_or_gt x (pdsTwoLayerCutoff R) with hle | hgt
    · exact (pdsTwoLayerObj_lt_one_of_le_cutoff hP hR hσ hd ⟨hx.1, hle⟩).trans_le (le_max_right _ _)
    · rcases le_or_gt x α₁ with hle1 | hgt1
      · exact ((hanti1 ⟨le_rfl, hα₁.1.le⟩ ⟨hgt.le, hle1⟩ hgt).trans
          (pdsTwoLayerObj_lt_one_of_le_cutoff hP hR hσ hd
            ⟨(pdsTwoLayerCutoff_mem_Ioo hR).1.le, le_rfl⟩)).trans_le (le_max_right _ _)
      · rcases lt_or_gt_of_ne hne0 with hlt0 | hgt0
        · exact (hmono2 ⟨hgt1.le, hlt0.le⟩ ⟨hα₁_lt_α₀.le, le_rfl⟩ hlt0).trans_le (le_max_left _ _)
        · rcases le_or_gt x α₃ with hle3 | hgt3
          · exact (hanti3 ⟨le_rfl, hα₀_lt_α₃.le⟩ ⟨hgt0.le, hle3⟩ hgt0).trans_le (le_max_left _ _)
          · exact (hmono4 ⟨hgt3.le, hx.2⟩ ⟨hα₃.2.le, le_rfl⟩ (lt_of_le_of_ne hx.2 hne1)).trans_le
              (le_max_right _ _)
  have hL_eq : pdsTwoLayerEqLHS R θ q₀ = d 1 / d 0 :=
    (div_eq_one_iff_eq hr0.ne').mp (pdsTwoLayerH_apply R θ (d 1 / d 0) q₀ ▸ hq₀_eq)
  have hw_ratio : pdsTwoLayerObj P R σSq d α₀ =
      pdsTwoLayerObj P R σSq d 1 * pdsTwoLayerTieFactor R θ q₀ := by
    rw [pdsTwoLayerObj_eq_smoothObj hP hσ d hα₀, pdsTwoLayerObj_one hP hσ]
    exact pdsTwoLayerSmoothObj_ratio_at_crit hd hq₀_pos hL_eq
  have hw1_pos : 0 < pdsTwoLayerObj P R σSq d 1 :=
    pdsTwoLayerObj_one hP hσ d ▸ mul_pos (Real.exp_pos _) (hd.pos 0)
  obtain ⟨hc1, hc2, hc3⟩ := isOpt_of_dom_two
    ⟨(pdsTwoLayerCutoff_mem_Ioo hR).1.le.trans hα₀.1.le, hα₀.2.le⟩ hdom
  refine ⟨q₀, ⟨hq₀_mem, hL_eq,
      fun hΛ ↦ hc1 (hw_ratio ▸ lt_mul_of_one_lt_right hw1_pos hΛ),
      fun hΛ ↦ hc2 (hw_ratio ▸ mul_lt_of_lt_one_right hw1_pos hΛ),
      fun hΛ ↦ hc3 (by rw [hw_ratio, hΛ, mul_one])⟩,
    fun q ⟨hq_mem, hq_L, _⟩ ↦ hunq₀ q ⟨hq_mem, by rw [pdsTwoLayerH_apply, hq_L, div_self hr0.ne']⟩⟩

/-- **Exact tie-locus counterexample** to the literal "otherwise $\alpha^\star = 1$" uniqueness
statement of Theorem 4 (`\label{K=2theorem}`, `main.tex:874--876`): at $R = 2$,
$P = 3 / \ln(5/4)$, $\sigma^2 = 1$, and $d = ![16384 / 32009, 15625 / 32009]$, $q_0 = 4$ solves
`(35)` with $\Lambda = 1$, and **both** $![7/8, 1/8]$ and $![1, 0]$ are globally optimal in `(31)`
and `(30)`. -/
theorem pdsTwoLayer_tieLocus_counterexample :
    let R : ℝ := 2
    let P : ℝ := 3 / Real.log (5 / 4)
    let σSq : ℝ := 1
    let d : Fin 2 → ℝ := ![16384 / 32009, 15625 / 32009]
    0 < P ∧ 0 < R ∧ 0 < σSq ∧ IsNormalizedImportanceVec d ∧
      snrRatio R P σSq = Real.log (5 / 4) ∧
      0 < snrRatio R P σSq ∧ snrRatio R P σSq < (2 : ℝ) ^ (-R / 2) ∧
      pdsTwoLayerXi R (snrRatio R P σSq) < d 1 / d 0 ∧
      (4 : ℝ) ∈ Ioo (pdsQMinus R (snrRatio R P σSq)) (pdsQPlus R (snrRatio R P σSq)) ∧
      pdsTwoLayerEqLHS R (snrRatio R P σSq) 4 = d 1 / d 0 ∧
      pdsTwoLayerTieFactor R (snrRatio R P σSq) 4 = 1 ∧
      pdsQToAlpha R 4 = 7 / 8 ∧
      IsOptPDSUnmaxedSplit P R σSq d ![7 / 8, 1 / 8] ∧
      IsOptPDSUnmaxedSplit P R σSq d ![1, 0] ∧
      IsFirstOrderOptPDSSplit P R σSq d ![7 / 8, 1 / 8] ∧
      IsFirstOrderOptPDSSplit P R σSq d ![1, 0] ∧
      (![7 / 8, 1 / 8] : Fin 2 → ℝ) ≠ ![1, 0] := by
  intro R P σSq d
  have hlog_pos : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  have hP : 0 < P := div_pos (by norm_num) hlog_pos
  have hR : 0 < R := by norm_num [R]
  have hσ : 0 < σSq := by norm_num [σSq]
  have hd_imp : IsImportanceVec d :=
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [d]; norm_num,
      fun i ↦ by fin_cases i <;> simp [d]⟩
  have hd_norm : IsNormalizedImportanceVec d :=
    ⟨hd_imp, by rw [Fin.sum_univ_two]; simp [d]; norm_num⟩
  have h2R : (2 : ℝ) ^ R = 4 := by norm_num [R]
  have hθ_eq : snrRatio R P σSq = Real.log (5 / 4) := by
    rw [snrRatio_def, h2R]; dsimp [P, σSq]; field_simp [hlog_pos.ne']; ring
  have h2_neg : (2 : ℝ) ^ (-R / 2) = 1 / 2 := by
    rw [show -R / 2 = (-1 : ℤ) by norm_num [R], Real.rpow_intCast]; norm_num
  have hlog_lt_quarter : Real.log (5 / 4 : ℝ) < 1 / 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (show (1 / 4 : ℝ) ≠ 0 by norm_num)]
  have hθ_lt : snrRatio R P σSq < (2 : ℝ) ^ (-R / 2) := by rw [hθ_eq, h2_neg]; linarith
  have hθ_pos : 0 < snrRatio R P σSq := hθ_eq ▸ hlog_pos
  have h4_mem : (4 : ℝ) ∈ Ioo (pdsQMinus R (snrRatio R P σSq)) (pdsQPlus R (snrRatio R P σSq)) := by
    have hquad_neg : (4 : ℝ) ^ 2 - (2 / snrRatio R P σSq) * 4 + (2 : ℝ) ^ R < 0 := by
      rw [h2R, hθ_eq]
      have hdiv : 20 < 8 / Real.log (5 / 4 : ℝ) := by rw [lt_div_iff₀ hlog_pos]; linarith
      linarith [show (2 / Real.log (5 / 4 : ℝ)) * 4 = 8 / Real.log (5 / 4 : ℝ) by ring]
    rw [quad_factor hθ_pos hθ_lt] at hquad_neg
    obtain ⟨_, hqm_lt_qp⟩ := pdsQMinus_pos_and_lt_pdsQPlus hθ_pos hθ_lt
    refine ⟨lt_of_not_ge fun h1 ↦ ?_, lt_of_not_ge fun h2 ↦ ?_⟩
    · rcases eq_or_lt_of_le h1 with h1e | h1lt
      · rw [h1e] at hquad_neg; simp at hquad_neg
      · nlinarith [sub_neg.mpr h1lt, sub_neg.mpr (h1lt.trans hqm_lt_qp)]
    · nlinarith [sub_pos.mpr (hqm_lt_qp.trans_le h2), sub_nonneg.mpr h2]
  have hL4 : pdsTwoLayerEqLHS R (snrRatio R P σSq) 4 = d 1 / d 0 := by
    rw [pdsTwoLayerEqLHS_apply, h2R, hθ_eq,
      show Real.log (5 / 4 : ℝ) * (4 + 4 - 1 - 4 / 4) = (6 : ℕ) * Real.log (5 / 4 : ℝ) by
        push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
    simp [d]; norm_num
  have hxi_lt : pdsTwoLayerXi R (snrRatio R P σSq) < d 1 / d 0 := by
    rw [← pdsTwoLayerEqLHS_qPlus hθ_pos hθ_lt, ← hL4]
    exact strictAntiOn_pdsTwoLayerEqLHS_Icc hθ_pos hθ_lt ⟨h4_mem.1.le, h4_mem.2.le⟩
      ⟨(pdsQMinus_pos_and_lt_pdsQPlus hθ_pos hθ_lt).2.le, le_rfl⟩ h4_mem.2
  have hΛ4 : pdsTwoLayerTieFactor R (snrRatio R P σSq) 4 = 1 := by
    rw [pdsTwoLayerTieFactor, h2R, hθ_eq,
      show -Real.log (5 / 4 : ℝ) * 4 / 4 = -Real.log (5 / 4 : ℝ) by ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hα4 : pdsQToAlpha R 4 = 7 / 8 := by rw [pdsQToAlpha_apply, h2R]; norm_num
  obtain ⟨_, _, hbul3⟩ := pdsTwoLayer_theorem4 hP hR hσ hd_imp
  obtain ⟨q₀, ⟨hq₀_mem, hq₀_L, _, _, htie⟩, _⟩ := hbul3 hθ_lt hxi_lt
  have hq₀_eq4 : q₀ = 4 :=
    (strictAntiOn_pdsTwoLayerEqLHS_Ioo hθ_pos hθ_lt).injOn hq₀_mem h4_mem (hq₀_L.trans hL4.symm)
  subst hq₀_eq4
  have hopt_iff := htie hΛ4
  have hα_vec : (![pdsQToAlpha R 4, 1 - pdsQToAlpha R 4] : Fin 2 → ℝ) = ![7 / 8, 1 / 8] := by
    rw [hα4]; ext i; fin_cases i <;> norm_num
  have hopt_int : IsOptPDSUnmaxedSplit P R σSq d ![7 / 8, 1 / 8] :=
    (hopt_iff _).mpr (Or.inl hα_vec.symm)
  have hopt_bdry : IsOptPDSUnmaxedSplit P R σSq d ![1, 0] := (hopt_iff _).mpr (Or.inr rfl)
  exact ⟨hP, hR, hσ, hd_norm, hθ_eq, hθ_pos, hθ_lt, hxi_lt, h4_mem, hL4, hΛ4, hα4,
    hopt_int, hopt_bdry,
    (isFirstOrderOptPDSSplit_iff_isOptPDSUnmaxedSplit hP hR hσ hd_imp _).mpr hopt_int,
    (isFirstOrderOptPDSSplit_iff_isOptPDSUnmaxedSplit hP hR hσ hd_imp _).mpr hopt_bdry,
    fun h ↦ by have h0 := congr_fun h 0; norm_num at h0⟩

end Theorem4AndCounterexample

end Papers.arxiv_2602_24225
