module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Dent, Jared Tanner, "How Controlling
   the Variance can Improve Training Stability of Sparsely Activated DNNs and CNNs",
   arXiv:2602.05779 (v2), https://arxiv.org/abs/2602.05779. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05779.FiniteDimCorrection
public import Papers.arxiv_2602_05779.VarianceAnalysis
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Edge-of-Chaos Stability Synthesis and Activation Specializations

This module unifies the Edge-of-Chaos propagation theory (`EdgeOfChaos.lean`), the closed-form
Gaussian variance and susceptibility derivatives (`VarianceAnalysis.lean`), and the
finite-dimensional variance and fourth-moment corrections (`FiniteDimCorrection.lean`) for
Emily Dent and Jared Tanner, *"How Controlling the Variance can Improve Training Stability of
Sparsely Activated DNNs and CNNs"* (`arXiv:2602.05779v2`) under standard Lean axioms:

1. **First- and second-order sensitivity relations (Appendix C & Appendix D)**:
   - Exact first-order relations `chiOne_crelu_eq_deriv_varianceMap_add` and
     `chiOne_cst_eq_deriv_varianceMap_add` linking $\chi_{1,\phi}(q)$ and $V'_\phi(q)$.
   - Exact second-order relation `deriv_chiOne_crelu_eq_deriv_deriv_varianceMap_add` linking
     $\chi'_{1,\mathrm{CReLU}_{\tau,m}}(q^*)$ and $V''_{\mathrm{CReLU}_{\tau,m}}(q^*)$, together
     with the general sensitivity-reduction principle `antitoneOn_deriv_chiOne_of_decomposition`
     from Appendix D (, `main.tex:1058, 1065, 1071`).
2. **Edge-of-Chaos parameter positivity, fixed-point stability, and training stability
   (Section 2, Definition 2.1)**:
   - Strict positivity of both Edge-of-Chaos variance parameters (`eocWeightVar_crelu_pos`,
     `eocBiasVar_crelu_pos`, `eocWeightVar_cst_pos`, `eocBiasVar_cst_pos`) for all $\tau \ge 0$,
     $m > 0$, and $q^* > 0$, plus the identity `eocBiasVar_cst_eq`.
   - Joint Edge-of-Chaos stability theorems `deriv_varianceMap_crelu_eoc_mem_Ioo` and
     `deriv_varianceMap_cst_eoc_mem_Ioo` establishing $\sigma_w^2 > 0$, $\sigma_b^2 > 0$,
     $\chi_1(q^*) = 1$, $V(q^*) = q^*$, and $0 < V'(q^*) < 1$.
   - Edge-of-Chaos specializations `isTrainingStable_crelu_eoc` and `isTrainingStable_cst_eoc` of
     Definition 2.1 (, `main.tex:275–277`).
3. **Specialization of Lemma E.1 and Theorem 2.2 to $\mathrm{CReLU}_{\tau,m}$ and
   $\mathrm{CST}_{\tau,m}$**:
   - Strict positivity of `fourthMomentGap` (`fourthMomentGap_crelu_pos`,
     `fourthMomentGap_cst_pos`) via `fourthMomentGap_pos_of_two_intervals`.
   - Exact 1-to-1 specializations `fourthMomentSeq_eq_crelu` and `fourthMomentSeq_eq_cst` of
     Appendix E Lemma E.1 (, `main.tex:1086–1097`) requiring only
     $V'(q^*) \ne 1$ and $r(1) = 0$.
   - Unified Edge-of-Chaos specializations `abs_nloVarSeq_le_crelu_eoc` and
     `abs_nloVarSeq_le_cst_eoc` of Section 2.2 Theorem 2.2 (,
     `main.tex:419–426`).
4. **Edge-of-Chaos witnesses for compiled source discrepancies**:
   - `nloVarSeq_three_ne_unrepaired_crelu_eoc` on $\mathrm{CReLU}_{1,2}$ under exact Edge-of-Chaos
     initialization ($\sigma_w > 0$, $\sigma_b^2 > 0$, $\chi_1(q^*) = 1$, $V(q^*) = q^*$,
     $0 < V'(q^*) < 1$) for Appendix E (`main.tex:1144–1152`), together with
     `errorSecondMoment_backward_ne_forward_pow_crelu` under
     $\sigma_w^2 = 2\,\mathrm{eocWeightVar}\;(\mathrm{crelu}\;1\;1)\;1 > 0$ for Appendix A
     (`main.tex:674–678`).

## Main declarations

* `Papers.arxiv_2602_05779.chiOne_crelu_eq_deriv_varianceMap_add`,
  `Papers.arxiv_2602_05779.chiOne_cst_eq_deriv_varianceMap_add`,
  `Papers.arxiv_2602_05779.deriv_chiOne_crelu_eq_deriv_deriv_varianceMap_add`,
  `Papers.arxiv_2602_05779.antitoneOn_deriv_chiOne_of_decomposition`
* `Papers.arxiv_2602_05779.eocBiasVar_crelu_pos`,
  `Papers.arxiv_2602_05779.eocBiasVar_cst_pos`,
  `Papers.arxiv_2602_05779.deriv_varianceMap_crelu_eoc_mem_Ioo`,
  `Papers.arxiv_2602_05779.deriv_varianceMap_cst_eoc_mem_Ioo`,
  `Papers.arxiv_2602_05779.isTrainingStable_crelu_eoc`,
  `Papers.arxiv_2602_05779.isTrainingStable_cst_eoc`
* `Papers.arxiv_2602_05779.fourthMomentGap_crelu_pos`,
  `Papers.arxiv_2602_05779.fourthMomentGap_cst_pos`,
  `Papers.arxiv_2602_05779.fourthMomentSeq_eq_crelu`,
  `Papers.arxiv_2602_05779.fourthMomentSeq_eq_cst`,
  `Papers.arxiv_2602_05779.abs_nloVarSeq_le_crelu_eoc`,
  `Papers.arxiv_2602_05779.abs_nloVarSeq_le_cst_eoc`
* `Papers.arxiv_2602_05779.nloVarSeq_three_ne_unrepaired_crelu_eoc`,
  `Papers.arxiv_2602_05779.errorSecondMoment_backward_ne_forward_pow_crelu`

## Source correspondence

* Section 2 (Definition 2.1, , `main.tex:275–277`):
  `isTrainingStable_crelu_eoc`, `isTrainingStable_cst_eoc`.
* Appendix C (, `main.tex:928–937`):
  `chiOne_cst_eq_deriv_varianceMap_add`, `eocWeightVar_cst_eq`, `eocBiasVar_cst_eq`,
  `deriv_varianceMap_cst_eoc_mem_Ioo`.
* Appendix D (, `chi_vprime_relation_crelu`,
  `main.tex:1058, 1065, 1071`):
  `chiOne_crelu_eq_deriv_varianceMap_add`, `deriv_varianceMap_crelu_eoc_mem_Ioo`,
  `deriv_chiOne_crelu_eq_deriv_deriv_varianceMap_add`,
  `antitoneOn_deriv_chiOne_of_decomposition`.
* Section 2.2 (, Theorem 2.2, `main.tex:419–426`) and Appendix E
  (, Lemma E.1, `main.tex:1086–1097`; Proof of Theorem 2.2,
  `main.tex:1144–1152`):
  `fourthMomentGap_crelu_pos`, `fourthMomentGap_cst_pos`, `fourthMomentSeq_eq_crelu`,
  `fourthMomentSeq_eq_cst`, `abs_nloVarSeq_le_crelu_eoc`, `abs_nloVarSeq_le_cst_eoc`,
  `nloVarSeq_three_ne_unrepaired_crelu_eoc`.
* Appendix A (, `main.tex:674–678`):
  `errorSecondMoment_backward_ne_forward_pow_crelu`.

## Formalization notes

* Appendix A (, `main.tex:674–678` of `arXiv:2602.05779v2`):
  Edge-of-Chaos-scaled witness `errorSecondMoment_backward_ne_forward_pow_crelu` on `crelu 1 1`
  for backward-vs-forward constant-width error second-moment indexing.
* Appendix E (`main.tex:1144–1152` of `arXiv:2602.05779v2`, Proof of Theorem 2.2):
  Edge-of-Chaos witness `nloVarSeq_three_ne_unrepaired_crelu_eoc` for the intermediate closed-form
  numerator exponent $\ell - 1$ vs $\ell + 1$ at layer $\ell = 3$.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2602_05779

private lemma sqrt_eight_pi_cube_aux {q : ℝ} (hq : 0 < q) :
    √(8 * Real.pi * q ^ 3) = 2 * q * √(2 * Real.pi * q) := by
  rw [show 8 * Real.pi * q ^ 3 = (2 * q) ^ 2 * (2 * Real.pi * q) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

private lemma div_sqrt_q_div_sqrt_two_aux {q : ℝ} (hq : 0 < q) (c : ℝ) :
    c / √q / √2 = c / √(2 * q) := by
  rw [div_div, ← Real.sqrt_mul hq.le, mul_comm q 2]

private lemma gaussianPDFReal_div_sqrt_aux {q : ℝ} (hq : 0 < q) (c : ℝ) :
    gaussianPDFReal 0 1 (c / √q) = Real.exp (-c ^ 2 / (2 * q)) / √(2 * Real.pi) := by
  rw [gaussianPDFReal_zero_one_apply, div_pow, Real.sq_sqrt hq.le]; congr 2; ring

/-! ### Summary of findings identities and sensitivity-reduction principle -/

/-- Exact relation between $\chi_{1,\mathrm{CReLU}_{\tau,m}}(q)$ and
$V'_{\mathrm{CReLU}_{\tau,m}}(q)$ ($q > 0$, $m \ge 0$). -/
theorem chiOne_crelu_eq_deriv_varianceMap_add {τ m q : ℝ} (hq : 0 < q) (hm : 0 ≤ m)
    (σwSq σbSq : ℝ) :
    chiOne (crelu τ m) σwSq q =
      deriv (varianceMap (crelu τ m) σwSq σbSq) q +
        (σwSq * m / √(2 * Real.pi * q)) * Real.exp (-(τ + m) ^ 2 / (2 * q)) := by
  rw [chiOne_crelu_eq hq hm, deriv_varianceMap_crelu hq hm]; ring

/-- Exact relation between $\chi_{1,\mathrm{CST}_{\tau,m}}(q)$ and
$V'_{\mathrm{CST}_{\tau,m}}(q)$ ($\tau, m \ge 0$, $q > 0$). -/
theorem chiOne_cst_eq_deriv_varianceMap_add {τ m q : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m) (hq : 0 < q)
    (σwSq σbSq : ℝ) :
    chiOne (cst τ m) σwSq q =
      deriv (varianceMap (cst τ m) σwSq σbSq) q +
        (√2 * σwSq * m / √(Real.pi * q)) * Real.exp (-(τ + m) ^ 2 / (2 * q)) := by
  rw [chiOne_cst_eq hτ hm hq, deriv_varianceMap_cst hτ hm,
    chiOne_crelu_eq_deriv_varianceMap_add hq hm σwSq σbSq]
  set E := Real.exp (-(τ + m) ^ 2 / (2 * q))
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have hpiq : √(Real.pi * q) ≠ 0 := by positivity
  rw [show 2 * Real.pi * q = 2 * (Real.pi * q) by ring,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
  field_simp [h2, hpiq]
  linear_combination -σwSq * m * E * Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)

/-- Exact relation between $\chi'_{1,\mathrm{CReLU}_{\tau,m}}(q^*)$ and
$V''_{\mathrm{CReLU}_{\tau,m}}(q^*)$ ($q^* > 0$, $m \ge 0$). -/
theorem deriv_chiOne_crelu_eq_deriv_deriv_varianceMap_add {τ m qStar : ℝ} (hq : 0 < qStar)
    (hm : 0 ≤ m) (σwSq σbSq : ℝ) :
    deriv (chiOne (crelu τ m) σwSq) qStar =
      deriv (deriv (varianceMap (crelu τ m) σwSq σbSq)) qStar +
        (σwSq * m / √(2 * Real.pi * qStar)) * Real.exp (-(τ + m) ^ 2 / (2 * qStar)) *
          (-1 / (2 * qStar) + (τ + m) ^ 2 / (2 * qStar ^ 2)) := by
  rw [deriv_chiOne_crelu hq hm, deriv_deriv_varianceMap_crelu hq hm, sqrt_eight_pi_cube_aux hq]
  have hden : √(2 * Real.pi * qStar) ≠ 0 := by positivity
  field_simp [hq.ne', hden]; ring

/-- Sensitivity-reduction principle: if $\chi'_{1,\phi}(q) = V''_\phi(q) + f(q)$ on $s$ where both
$V''_\phi$ and $f$ are positive and antitone on $s$, then $\chi'_{1,\phi}$ and $|\chi'_{1,\phi}|$
are positive and antitone on $s$. -/
theorem antitoneOn_deriv_chiOne_of_decomposition {φ f : ℝ → ℝ} {σwSq σbSq : ℝ} {s : Set ℝ}
    (hdecomp : ∀ q ∈ s,
      deriv (chiOne φ σwSq) q = deriv (deriv (varianceMap φ σwSq σbSq)) q + f q)
    (hV_pos : ∀ q ∈ s, 0 < deriv (deriv (varianceMap φ σwSq σbSq)) q)
    (hf_pos : ∀ q ∈ s, 0 < f q)
    (hV_anti : AntitoneOn (deriv (deriv (varianceMap φ σwSq σbSq))) s)
    (hf_anti : AntitoneOn f s) :
    (∀ q ∈ s, 0 < deriv (chiOne φ σwSq) q) ∧
      AntitoneOn (deriv (chiOne φ σwSq)) s ∧
      AntitoneOn (fun q ↦ |deriv (chiOne φ σwSq) q|) s := by
  have hpos : ∀ q ∈ s, 0 < deriv (chiOne φ σwSq) q := fun q hq ↦ by
    rw [hdecomp q hq]; exact add_pos (hV_pos q hq) (hf_pos q hq)
  have hanti : AntitoneOn (deriv (chiOne φ σwSq)) s := fun q1 hq1 q2 hq2 hle ↦ by
    rw [hdecomp q1 hq1, hdecomp q2 hq2]
    exact add_le_add (hV_anti hq1 hq2 hle) (hf_anti hq1 hq2 hle)
  refine ⟨hpos, hanti, fun q1 hq1 q2 hq2 hle ↦ ?_⟩
  dsimp only; rw [abs_of_pos (hpos q1 hq1), abs_of_pos (hpos q2 hq2)]; exact hanti hq1 hq2 hle

/-! ### Edge-of-Chaos variance parameter positivity and fixed-point stability -/

private def millsExcess (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x / x - (1 - TauCeti.Real.erf (x / √2)) / 2

private lemma hasDerivAt_millsExcess {x : ℝ} (hx : 0 < x) :
    HasDerivAt millsExcess (-gaussianPDFReal 0 1 x / x ^ 2) x := by
  have hquot : HasDerivAt (fun t ↦ gaussianPDFReal 0 1 t / t)
      ((-x * gaussianPDFReal 0 1 x * x - gaussianPDFReal 0 1 x * 1) / x ^ 2) x :=
    (hasDerivAt_gaussianPDFReal_zero_one x).div (hasDerivAt_id x) hx.ne'
  have herf : HasDerivAt (fun t ↦ (1 - TauCeti.Real.erf (t / √2)) / 2)
      (-gaussianPDFReal 0 1 x) x := by
    have h1 := (hasDerivAt_erf_div_sqrt_two x).const_sub (1 / 2)
    exact (h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)
  refine (hquot.sub herf).congr_deriv ?_
  field_simp [hx.ne']
  ring

private lemma strictAntiOn_millsExcess : StrictAntiOn millsExcess (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (hasDerivAt_millsExcess hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_millsExcess hx).deriv]
    have hg_pos : 0 < gaussianPDFReal 0 1 x := by
      rw [gaussianPDFReal_zero_one_apply]; positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hg_pos) (sq_pos_of_pos hx)

private lemma tendsto_millsExcess_atTop : Tendsto millsExcess atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ gaussianPDFReal 0 1 x / x) atTop (𝓝 0) := by
    have hub : Tendsto (fun x : ℝ ↦ (1 / √(2 * Real.pi)) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' ?_ ?_ hub
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (gaussianPDFReal_nonneg 0 1 x) hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [gaussianPDFReal_zero_one_apply]
      have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hexp (by positivity)) hx.le
  have h2 : Tendsto (fun x : ℝ ↦ (1 - TauCeti.Real.erf (x / √2)) / 2) atTop (𝓝 0) := by
    have herf : Tendsto (fun x : ℝ ↦ TauCeti.Real.erf (x / √2)) atTop (𝓝 1) :=
      TauCeti.Real.tendsto_erf_atTop.comp (tendsto_id.atTop_div_const (by positivity))
    have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub herf).div_const 2
    rwa [sub_self, zero_div] at hsub
  have hdiff := h1.sub h2
  rwa [sub_zero] at hdiff

private lemma millsExcess_pos {x : ℝ} (hx : 0 < x) : 0 < millsExcess x := by
  have hx1 : 0 < x + 1 := by linarith
  have hlt : millsExcess (x + 1) < millsExcess x := strictAntiOn_millsExcess hx hx1 (by linarith)
  have hge : 0 ≤ millsExcess (x + 1) :=
    le_of_tendsto tendsto_millsExcess_atTop
      (by filter_upwards [eventually_gt_atTop (x + 1)] with y hy
          exact (strictAntiOn_millsExcess hx1 (by linarith : 0 < y) hy).le)
  linarith

/-- Strict positivity of the Edge-of-Chaos weight variance `eocWeightVar (crelu τ m) qStar`
for $m > 0$ and $q^* > 0$. -/
theorem eocWeightVar_crelu_pos {τ m qStar : ℝ} (hm : 0 < m) (hq : 0 < qStar) :
    0 < eocWeightVar (crelu τ m) qStar := by
  rw [eocWeightVar_def]
  exact inv_pos.mpr (diagJacobianMoment_crelu_pos le_rfl hq hm)

/-- Strict positivity of the Edge-of-Chaos bias variance `eocBiasVar (crelu τ m) qStar`
for all $\tau \ge 0$, $m > 0$, and $q^* > 0$. -/
theorem eocBiasVar_crelu_pos {τ m qStar : ℝ} (hτ : 0 ≤ τ) (hm : 0 < m) (hq : 0 < qStar) :
    0 < eocBiasVar (crelu τ m) qStar := by
  have hμ1_pos : 0 < diagJacobianMoment (crelu τ m) qStar 1 :=
    diagJacobianMoment_crelu_pos le_rfl hq hm
  have hsq_pos : 0 < √qStar := Real.sqrt_pos.mpr hq
  set b := (τ + m) / √qStar
  have hb_pos : 0 < b := div_pos (by linarith) hsq_pos
  have hdiff_pos :
      0 < qStar * diagJacobianMoment (crelu τ m) qStar 1 -
        ∫ z : ℝ, (crelu τ m (√qStar * z)) ^ 2 * gaussianPDFReal 0 1 z := by
    rw [diagJacobianMoment_crelu_eq le_rfl hq hm.le, integral_crelu_sq_mul_gaussianPDFReal hq hm.le]
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · have hid :
          qStar *
              ((TauCeti.Real.erf ((0 + m) / √(2 * qStar)) -
                  TauCeti.Real.erf (0 / √(2 * qStar))) / 2) -
            (((qStar + 0 ^ 2 - m ^ 2) / 2) * TauCeti.Real.erf ((0 + m) / √(2 * qStar)) -
              ((qStar + 0 ^ 2) / 2) * TauCeti.Real.erf (0 / √(2 * qStar)) + m ^ 2 / 2 +
              (√qStar * (0 - m) / √(2 * Real.pi)) * Real.exp (-(0 + m) ^ 2 / (2 * qStar)) -
              (√qStar * 0 / √(2 * Real.pi)) * Real.exp (-0 ^ 2 / (2 * qStar))) =
          m ^ 2 * millsExcess b := by
        simp only [millsExcess, b, zero_add, zero_div, TauCeti.Real.erf_zero,
          div_sqrt_q_div_sqrt_two_aux hq, gaussianPDFReal_div_sqrt_aux hq]
        have hpi : √(2 * Real.pi) ≠ 0 := by positivity
        field_simp [hm.ne', hsq_pos.ne', hpi]
        ring
      rw [hid]
      exact mul_pos (sq_pos_of_pos hm) (millsExcess_pos hb_pos)
    · set a := τ / √qStar
      have ha_pos : 0 < a := div_pos hτ_pos hsq_pos
      have hab : a < b := div_lt_div_of_pos_right (by linarith) hsq_pos
      have hma : millsExcess b < millsExcess a := strictAntiOn_millsExcess ha_pos hb_pos hab
      have htm_ne : τ + m ≠ 0 := by linarith
      have hid :
          qStar *
              ((TauCeti.Real.erf ((τ + m) / √(2 * qStar)) -
                  TauCeti.Real.erf (τ / √(2 * qStar))) / 2) -
            (((qStar + τ ^ 2 - m ^ 2) / 2) * TauCeti.Real.erf ((τ + m) / √(2 * qStar)) -
              ((qStar + τ ^ 2) / 2) * TauCeti.Real.erf (τ / √(2 * qStar)) + m ^ 2 / 2 +
              (√qStar * (τ - m) / √(2 * Real.pi)) * Real.exp (-(τ + m) ^ 2 / (2 * qStar)) -
              (√qStar * τ / √(2 * Real.pi)) * Real.exp (-τ ^ 2 / (2 * qStar))) =
          τ ^ 2 * (millsExcess a - millsExcess b) + m ^ 2 * millsExcess b := by
        simp only [millsExcess, a, b, div_sqrt_q_div_sqrt_two_aux hq,
          gaussianPDFReal_div_sqrt_aux hq]
        have hpi : √(2 * Real.pi) ≠ 0 := by positivity
        field_simp [hτ_pos.ne', htm_ne, hsq_pos.ne', hpi]
        ring
      rw [hid]
      exact add_pos (mul_pos (sq_pos_of_pos hτ_pos) (sub_pos.mpr hma))
        (mul_pos (sq_pos_of_pos hm) (millsExcess_pos hb_pos))
  rw [eocBiasVar_def, eocWeightVar_def, sub_pos, inv_mul_eq_div, div_lt_iff₀ hμ1_pos]
  linarith

/-- Halving relation `eocWeightVar (cst τ m) qStar = (1 / 2) * eocWeightVar (crelu τ m) qStar`
for $\tau, m \ge 0$ and $q^* > 0$. -/
theorem eocWeightVar_cst_eq {τ m qStar : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m) (hq : 0 < qStar) :
    eocWeightVar (cst τ m) qStar = (1 / 2) * eocWeightVar (crelu τ m) qStar := by
  rw [eocWeightVar_def, eocWeightVar_def, diagJacobianMoment_cst_eq le_rfl hτ hm hq]
  ring

/-- Strict positivity of `eocWeightVar (cst τ m) qStar` for $\tau \ge 0$ and $m, q^* > 0$. -/
theorem eocWeightVar_cst_pos {τ m qStar : ℝ} (hτ : 0 ≤ τ) (hm : 0 < m) (hq : 0 < qStar) :
    0 < eocWeightVar (cst τ m) qStar := by
  rw [eocWeightVar_cst_eq hτ hm.le hq]
  exact mul_pos (by positivity) (eocWeightVar_crelu_pos hm hq)

/-- Equality of the Edge-of-Chaos bias variances of $\mathrm{CST}_{\tau,m}$ and
$\mathrm{CReLU}_{\tau,m}$ ($\tau, m \ge 0$, $q^* > 0$). -/
theorem eocBiasVar_cst_eq {τ m qStar : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m) (hq : 0 < qStar) :
    eocBiasVar (cst τ m) qStar = eocBiasVar (crelu τ m) qStar := by
  have hv := varianceMap_cst_eq hτ hm 1 0 qStar
  rw [varianceMap_apply, varianceMap_apply] at hv
  simp only [one_mul, add_zero, sub_zero] at hv
  rw [eocBiasVar_def, eocBiasVar_def, eocWeightVar_cst_eq hτ hm hq, hv]
  ring

/-- Strict positivity of `eocBiasVar (cst τ m) qStar` for $\tau \ge 0$ and $m, q^* > 0$. -/
theorem eocBiasVar_cst_pos {τ m qStar : ℝ} (hτ : 0 ≤ τ) (hm : 0 < m) (hq : 0 < qStar) :
    0 < eocBiasVar (cst τ m) qStar := by
  rw [eocBiasVar_cst_eq hτ hm.le hq]
  exact eocBiasVar_crelu_pos hτ hm hq

/-- At Edge-of-Chaos initialization ($\tau \ge 0$, $m, q^* > 0$), $\mathrm{CReLU}_{\tau,m}$
simultaneously has $\sigma_w^2 > 0$, $\sigma_b^2 > 0$, $\chi_1(q^*) = 1$, $V(q^*) = q^*$, and
strict contraction $0 < V'(q^*) < 1$. -/
theorem deriv_varianceMap_crelu_eoc_mem_Ioo {τ m qStar : ℝ} (hτ : 0 ≤ τ) (hm : 0 < m)
    (hq : 0 < qStar) :
    0 < eocWeightVar (crelu τ m) qStar ∧
      0 < eocBiasVar (crelu τ m) qStar ∧
      chiOne (crelu τ m) (eocWeightVar (crelu τ m) qStar) qStar = 1 ∧
      varianceMap (crelu τ m) (eocWeightVar (crelu τ m) qStar)
        (eocBiasVar (crelu τ m) qStar) qStar = qStar ∧
      0 < deriv (varianceMap (crelu τ m) (eocWeightVar (crelu τ m) qStar)
        (eocBiasVar (crelu τ m) qStar)) qStar ∧
      deriv (varianceMap (crelu τ m) (eocWeightVar (crelu τ m) qStar)
        (eocBiasVar (crelu τ m) qStar)) qStar < 1 := by
  have hμ1_pos : 0 < diagJacobianMoment (crelu τ m) qStar 1 :=
    diagJacobianMoment_crelu_pos le_rfl hq hm
  have hχ1 : chiOne (crelu τ m) (eocWeightVar (crelu τ m) qStar) qStar = 1 :=
    chiOne_eocWeightVar hμ1_pos.ne'
  have hσw_pos : 0 < eocWeightVar (crelu τ m) qStar := eocWeightVar_crelu_pos hm hq
  have hrel := chiOne_crelu_eq_deriv_varianceMap_add (τ := τ) hq hm.le
    (eocWeightVar (crelu τ m) qStar) (eocBiasVar (crelu τ m) qStar)
  have hgap_pos : 0 < (eocWeightVar (crelu τ m) qStar * m / √(2 * Real.pi * qStar)) *
      Real.exp (-(τ + m) ^ 2 / (2 * qStar)) := by positivity
  exact ⟨hσw_pos, eocBiasVar_crelu_pos hτ hm hq, hχ1,
    varianceMap_eocWeightVar_eocBiasVar (crelu τ m) qStar,
    deriv_varianceMap_crelu_pos hτ hm hq hσw_pos _, by linarith⟩

/-- At Edge-of-Chaos initialization ($\tau \ge 0$, $m, q^* > 0$), $\mathrm{CST}_{\tau,m}$
simultaneously has $\sigma_w^2 > 0$, $\sigma_b^2 > 0$, $\chi_1(q^*) = 1$, $V(q^*) = q^*$, and
strict contraction $0 < V'(q^*) < 1$. -/
theorem deriv_varianceMap_cst_eoc_mem_Ioo {τ m qStar : ℝ} (hτ : 0 ≤ τ) (hm : 0 < m)
    (hq : 0 < qStar) :
    0 < eocWeightVar (cst τ m) qStar ∧
      0 < eocBiasVar (cst τ m) qStar ∧
      chiOne (cst τ m) (eocWeightVar (cst τ m) qStar) qStar = 1 ∧
      varianceMap (cst τ m) (eocWeightVar (cst τ m) qStar)
        (eocBiasVar (cst τ m) qStar) qStar = qStar ∧
      0 < deriv (varianceMap (cst τ m) (eocWeightVar (cst τ m) qStar)
        (eocBiasVar (cst τ m) qStar)) qStar ∧
      deriv (varianceMap (cst τ m) (eocWeightVar (cst τ m) qStar)
        (eocBiasVar (cst τ m) qStar)) qStar < 1 := by
  have hμ1_pos : 0 < diagJacobianMoment (cst τ m) qStar 1 := by
    rw [diagJacobianMoment_cst_eq le_rfl hτ hm.le hq]
    exact mul_pos zero_lt_two (diagJacobianMoment_crelu_pos le_rfl hq hm)
  have hχ1 : chiOne (cst τ m) (eocWeightVar (cst τ m) qStar) qStar = 1 :=
    chiOne_eocWeightVar hμ1_pos.ne'
  have hσw_pos : 0 < eocWeightVar (cst τ m) qStar := eocWeightVar_cst_pos hτ hm hq
  have hrel := chiOne_cst_eq_deriv_varianceMap_add hτ hm.le hq
    (eocWeightVar (cst τ m) qStar) (eocBiasVar (cst τ m) qStar)
  have hgap_pos : 0 < (√2 * eocWeightVar (cst τ m) qStar * m / √(Real.pi * qStar)) *
      Real.exp (-(τ + m) ^ 2 / (2 * qStar)) := by positivity
  have hv_pos : 0 < deriv (varianceMap (cst τ m) (eocWeightVar (cst τ m) qStar)
      (eocBiasVar (cst τ m) qStar)) qStar := by
    rw [deriv_varianceMap_cst hτ hm.le]
    exact mul_pos zero_lt_two (deriv_varianceMap_crelu_pos hτ hm hq hσw_pos _)
  exact ⟨hσw_pos, eocBiasVar_cst_pos hτ hm hq, hχ1,
    varianceMap_eocWeightVar_eocBiasVar (cst τ m) qStar, hv_pos, by linarith⟩

/-- Large-width training stability (Definition 2.1, ) for
$\mathrm{CReLU}_{\tau,m}$ ($m > 0$, $q^* > 0$) at Edge-of-Chaos weight variance
$\sigma_w^2 = \mathrm{eocWeightVar}\;(\mathrm{crelu}\;\tau\;m)\;q^*$ and constant layerwise
variance $q^{(\ell)} = q^*$ ($\ell \ge 1$). -/
theorem isTrainingStable_crelu_eoc {τ m qStar : ℝ} {q : ℕ → ℝ}
    (hm : 0 < m) (hq : 0 < qStar) (hq_const : ∀ ℓ ≥ 1, q ℓ = qStar) :
    IsTrainingStable (crelu τ m) (eocWeightVar (crelu τ m) qStar) q :=
  isTrainingStable_eoc (diagJacobianMoment_crelu_pos le_rfl hq hm).ne' hq_const

/-- Large-width training stability (Definition 2.1, ) for
$\mathrm{CST}_{\tau,m}$ ($\tau \ge 0$, $m > 0$, $q^* > 0$) at Edge-of-Chaos weight variance
$\sigma_w^2 = \mathrm{eocWeightVar}\;(\mathrm{cst}\;\tau\;m)\;q^*$ and constant layerwise
variance $q^{(\ell)} = q^*$ ($\ell \ge 1$). -/
theorem isTrainingStable_cst_eoc {τ m qStar : ℝ} {q : ℕ → ℝ}
    (hτ : 0 ≤ τ) (hm : 0 < m) (hq : 0 < qStar) (hq_const : ∀ ℓ ≥ 1, q ℓ = qStar) :
    IsTrainingStable (cst τ m) (eocWeightVar (cst τ m) qStar) q := by
  refine isTrainingStable_eoc ?_ hq_const
  rw [diagJacobianMoment_cst_eq le_rfl hτ hm.le hq]
  exact (mul_pos zero_lt_two (diagJacobianMoment_crelu_pos le_rfl hq hm)).ne'

/-! ### Finite-dimensional moment and variance-correction specializations -/

/-- Strict positivity of `fourthMomentGap (crelu τ m) q` for $m > 0$ and $q > 0$. -/
theorem fourthMomentGap_crelu_pos {τ m q : ℝ} (hm : 0 < m) (hq : 0 < q) :
    0 < fourthMomentGap (crelu τ m) q := by
  refine fourthMomentGap_pos_of_two_intervals (continuous_crelu hm.le)
    (fun z ↦ by rw [abs_of_nonneg (crelu_nonneg hm.le z)]; exact crelu_le hm.le z)
    (a := τ - 1) (b := τ) (c := τ + m + 1) (d := τ + m + 2)
    (M₁ := 0) (M₂ := m ^ 2) (by linarith) (by linarith) (sq_pos_of_pos hm)
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) hq
  · rw [crelu_of_le hm.le hz.2]; norm_num
  · rw [crelu_of_gt hm.le (by linarith [hz.1])]

/-- Strict positivity of `fourthMomentGap (cst τ m) q` for $\tau \ge 0$, $m > 0$, and $q > 0$. -/
theorem fourthMomentGap_cst_pos {τ m q : ℝ} (hτ : 0 ≤ τ) (hm : 0 < m) (hq : 0 < q) :
    0 < fourthMomentGap (cst τ m) q := by
  refine fourthMomentGap_pos_of_two_intervals (continuous_cst hτ hm.le) (abs_cst_le hτ hm.le)
    (a := τ) (b := τ + m / 2) (c := τ + m + 1) (d := τ + m + 2)
    (M₁ := (m / 2) ^ 2) (M₂ := m ^ 2) (by linarith) (by linarith) (by nlinarith)
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) hq
  · rw [cst_eq_crelu_sub_crelu_neg hτ hm.le, crelu_of_mem_Icc hz.1 (by linarith [hz.2]),
      crelu_of_le hm.le (by linarith [hz.1]), sub_zero]
    nlinarith [hz.1, hz.2]
  · have hz_pos : 0 < z := by linarith [hz.1]
    rw [cst_of_abs_gt hm.le (by rw [abs_of_pos hz_pos]; linarith [hz.1]),
      Real.sign_of_pos hz_pos, one_mul]

private lemma deriv_varianceMap_crelu_nonneg {τ m q σwSq : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m)
    (hq : 0 < q) (hσw : 0 ≤ σwSq) (σbSq : ℝ) :
    0 ≤ deriv (varianceMap (crelu τ m) σwSq σbSq) q := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · rw [deriv_varianceMap_crelu hq le_rfl]; simp
  · rcases eq_or_lt_of_le hσw with rfl | hσw_pos
    · rw [deriv_varianceMap_crelu hq hm]; simp
    · exact (deriv_varianceMap_crelu_pos hτ hm_pos hq hσw_pos σbSq).le

/-- Closed-form fourth-moment geometric-series formula of Appendix E Lemma E.1
(, `fourthMomentSeq_eq`) specialized to
$V = \mathrm{varianceMap}\;(\mathrm{crelu}\;\tau\;m)\;\sigma_w^2\;\sigma_b^2$ ($\tau, m \ge 0$,
$q^* > 0$), requiring only $V'(q^*) \ne 1$ and $r(1) = 0$. -/
theorem fourthMomentSeq_eq_crelu {τ m σw σbSq qStar : ℝ} {r : ℕ → ℝ}
    (hτ : 0 ≤ τ) (hm : 0 ≤ m) (hq : 0 < qStar)
    (hrec : ∀ ℓ ≥ 1,
      r (ℓ + 1) = (deriv (varianceMap (crelu τ m) (σw ^ 2) σbSq) qStar) ^ 2 * r ℓ +
        σw ^ 4 * (gaussianOperator qStar (fun z ↦ (crelu τ m z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (crelu τ m z) ^ 2)) ^ 2))
    (hv1 : deriv (varianceMap (crelu τ m) (σw ^ 2) σbSq) qStar ≠ 1) (hr1 : r 1 = 0)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    r ℓ = σw ^ 4 * (gaussianOperator qStar (fun z ↦ (crelu τ m z) ^ 4) -
      (gaussianOperator qStar (fun z ↦ (crelu τ m z) ^ 2)) ^ 2) *
      ((1 - (deriv (varianceMap (crelu τ m) (σw ^ 2) σbSq) qStar) ^ (2 * (ℓ - 1))) /
        (1 - (deriv (varianceMap (crelu τ m) (σw ^ 2) σbSq) qStar) ^ 2)) :=
  fourthMomentSeq_eq hrec hv1
    (fun hneg ↦ by linarith [deriv_varianceMap_crelu_nonneg hτ hm hq (sq_nonneg σw) σbSq])
    hr1 hℓ

/-- Closed-form fourth-moment geometric-series formula of Appendix E Lemma E.1
(, `fourthMomentSeq_eq`) specialized to
$V = \mathrm{varianceMap}\;(\mathrm{cst}\;\tau\;m)\;\sigma_w^2\;\sigma_b^2$ ($\tau, m \ge 0$,
$q^* > 0$), requiring only $V'(q^*) \ne 1$ and $r(1) = 0$. -/
theorem fourthMomentSeq_eq_cst {τ m σw σbSq qStar : ℝ} {r : ℕ → ℝ}
    (hτ : 0 ≤ τ) (hm : 0 ≤ m) (hq : 0 < qStar)
    (hrec : ∀ ℓ ≥ 1,
      r (ℓ + 1) = (deriv (varianceMap (cst τ m) (σw ^ 2) σbSq) qStar) ^ 2 * r ℓ +
        σw ^ 4 * (gaussianOperator qStar (fun z ↦ (cst τ m z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (cst τ m z) ^ 2)) ^ 2))
    (hv1 : deriv (varianceMap (cst τ m) (σw ^ 2) σbSq) qStar ≠ 1) (hr1 : r 1 = 0)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    r ℓ = σw ^ 4 * (gaussianOperator qStar (fun z ↦ (cst τ m z) ^ 4) -
      (gaussianOperator qStar (fun z ↦ (cst τ m z) ^ 2)) ^ 2) *
      ((1 - (deriv (varianceMap (cst τ m) (σw ^ 2) σbSq) qStar) ^ (2 * (ℓ - 1))) /
        (1 - (deriv (varianceMap (cst τ m) (σw ^ 2) σbSq) qStar) ^ 2)) := by
  refine fourthMomentSeq_eq hrec hv1 (fun hneg ↦ ?_) hr1 hℓ
  rw [deriv_varianceMap_cst hτ hm] at hneg
  linarith [deriv_varianceMap_crelu_nonneg hτ hm hq (sq_nonneg σw) σbSq]

/-- Uniform upper bound of Section 2.2 Theorem 2.2 (,
`abs_nloVarSeq_le`) on the next-leading-order variance correction specialized to
$\phi = \mathrm{crelu}\;\tau\;m$ ($\tau \ge 0$, $m > 0$, $q^* > 0$) at Edge-of-Chaos
initialization, discharging the fixed-point and contraction hypotheses automatically from
`deriv_varianceMap_crelu_eoc_mem_Ioo`. -/
theorem abs_nloVarSeq_le_crelu_eoc {τ m qStar : ℝ} {q r q1 : ℕ → ℝ}
    (hτ : 0 ≤ τ) (hm : 0 < m) (hq : 0 < qStar)
    (hq_rec : ∀ ℓ ≥ 1,
      q (ℓ + 1) = varianceMap (crelu τ m) (eocWeightVar (crelu τ m) qStar)
        (eocBiasVar (crelu τ m) qStar) (q ℓ))
    (hr_rec : ∀ ℓ ≥ 1,
      r (ℓ + 1) =
        (deriv (varianceMap (crelu τ m) (eocWeightVar (crelu τ m) qStar)
          (eocBiasVar (crelu τ m) qStar)) (q ℓ)) ^ 2 * r ℓ +
        (eocWeightVar (crelu τ m) qStar) ^ 2 *
          (gaussianOperator (q ℓ) (fun z ↦ (crelu τ m z) ^ 4) -
            (gaussianOperator (q ℓ) (fun z ↦ (crelu τ m z) ^ 2)) ^ 2))
    (hq1_rec : ∀ ℓ ≥ 1,
      q1 (ℓ + 1) =
        deriv (varianceMap (crelu τ m) (eocWeightVar (crelu τ m) qStar)
          (eocBiasVar (crelu τ m) qStar)) (q ℓ) * q1 ℓ +
        (1 / 2) * deriv (deriv (varianceMap (crelu τ m) (eocWeightVar (crelu τ m) qStar)
          (eocBiasVar (crelu τ m) qStar))) (q ℓ) * r ℓ)
    (hq_init : q 1 = qStar) (hq1_init : q1 1 = 0) (hr_init : r 1 = 0)
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    |q1 ℓ| ≤ ((eocWeightVar (crelu τ m) qStar) ^ 2 / 2) *
      (|deriv (deriv (varianceMap (crelu τ m) (eocWeightVar (crelu τ m) qStar)
          (eocBiasVar (crelu τ m) qStar))) qStar| *
        |gaussianOperator qStar (fun z ↦ (crelu τ m z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (crelu τ m z) ^ 2)) ^ 2| /
        ((1 - deriv (varianceMap (crelu τ m) (eocWeightVar (crelu τ m) qStar)
            (eocBiasVar (crelu τ m) qStar)) qStar) ^ 2 *
          (1 + deriv (varianceMap (crelu τ m) (eocWeightVar (crelu τ m) qStar)
            (eocBiasVar (crelu τ m) qStar)) qStar))) := by
  obtain ⟨hσw, _, _, hfp, hv_pos, hv_lt⟩ := deriv_varianceMap_crelu_eoc_mem_Ioo hτ hm hq
  have hsq : (√(eocWeightVar (crelu τ m) qStar)) ^ 2 = eocWeightVar (crelu τ m) qStar :=
    Real.sq_sqrt hσw.le
  have h4 : (√(eocWeightVar (crelu τ m) qStar)) ^ 4 = (eocWeightVar (crelu τ m) qStar) ^ 2 := by
    calc
      (√(eocWeightVar (crelu τ m) qStar)) ^ 4
          = ((√(eocWeightVar (crelu τ m) qStar)) ^ 2) ^ 2 := by ring
      _ = (eocWeightVar (crelu τ m) qStar) ^ 2 := by rw [hsq]
  have hbound := abs_nloVarSeq_le
    (V := varianceMap (crelu τ m) ((√(eocWeightVar (crelu τ m) qStar)) ^ 2)
      (eocBiasVar (crelu τ m) qStar))
    (φ := crelu τ m) (σw := √(eocWeightVar (crelu τ m) qStar)) (qStar := qStar)
    (fun k hk ↦ by simpa only [hsq] using hq_rec k hk)
    (fun k hk ↦ by simpa only [hsq, h4] using hr_rec k hk)
    (fun k hk ↦ by simpa only [hsq] using hq1_rec k hk)
    hq_init (by simpa only [hsq] using hfp) (by simpa only [hsq] using hv_pos)
    (by simpa only [hsq] using hv_lt) hq1_init hr_init hℓ
  simpa only [hsq, h4] using hbound

/-- Uniform upper bound of Section 2.2 Theorem 2.2 (,
`abs_nloVarSeq_le`) on the next-leading-order variance correction specialized to
$\phi = \mathrm{cst}\;\tau\;m$ ($\tau \ge 0$, $m > 0$, $q^* > 0$) at Edge-of-Chaos
initialization, discharging the fixed-point and contraction hypotheses automatically from
`deriv_varianceMap_cst_eoc_mem_Ioo`. -/
theorem abs_nloVarSeq_le_cst_eoc {τ m qStar : ℝ} {q r q1 : ℕ → ℝ}
    (hτ : 0 ≤ τ) (hm : 0 < m) (hq : 0 < qStar)
    (hq_rec : ∀ ℓ ≥ 1,
      q (ℓ + 1) = varianceMap (cst τ m) (eocWeightVar (cst τ m) qStar)
        (eocBiasVar (cst τ m) qStar) (q ℓ))
    (hr_rec : ∀ ℓ ≥ 1,
      r (ℓ + 1) =
        (deriv (varianceMap (cst τ m) (eocWeightVar (cst τ m) qStar)
          (eocBiasVar (cst τ m) qStar)) (q ℓ)) ^ 2 * r ℓ +
        (eocWeightVar (cst τ m) qStar) ^ 2 *
          (gaussianOperator (q ℓ) (fun z ↦ (cst τ m z) ^ 4) -
            (gaussianOperator (q ℓ) (fun z ↦ (cst τ m z) ^ 2)) ^ 2))
    (hq1_rec : ∀ ℓ ≥ 1,
      q1 (ℓ + 1) =
        deriv (varianceMap (cst τ m) (eocWeightVar (cst τ m) qStar)
          (eocBiasVar (cst τ m) qStar)) (q ℓ) * q1 ℓ +
        (1 / 2) * deriv (deriv (varianceMap (cst τ m) (eocWeightVar (cst τ m) qStar)
          (eocBiasVar (cst τ m) qStar))) (q ℓ) * r ℓ)
    (hq_init : q 1 = qStar) (hq1_init : q1 1 = 0) (hr_init : r 1 = 0)
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    |q1 ℓ| ≤ ((eocWeightVar (cst τ m) qStar) ^ 2 / 2) *
      (|deriv (deriv (varianceMap (cst τ m) (eocWeightVar (cst τ m) qStar)
          (eocBiasVar (cst τ m) qStar))) qStar| *
        |gaussianOperator qStar (fun z ↦ (cst τ m z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (cst τ m z) ^ 2)) ^ 2| /
        ((1 - deriv (varianceMap (cst τ m) (eocWeightVar (cst τ m) qStar)
            (eocBiasVar (cst τ m) qStar)) qStar) ^ 2 *
          (1 + deriv (varianceMap (cst τ m) (eocWeightVar (cst τ m) qStar)
            (eocBiasVar (cst τ m) qStar)) qStar))) := by
  obtain ⟨hσw, _, _, hfp, hv_pos, hv_lt⟩ := deriv_varianceMap_cst_eoc_mem_Ioo hτ hm hq
  have hsq : (√(eocWeightVar (cst τ m) qStar)) ^ 2 = eocWeightVar (cst τ m) qStar :=
    Real.sq_sqrt hσw.le
  have h4 : (√(eocWeightVar (cst τ m) qStar)) ^ 4 = (eocWeightVar (cst τ m) qStar) ^ 2 := by
    calc
      (√(eocWeightVar (cst τ m) qStar)) ^ 4
          = ((√(eocWeightVar (cst τ m) qStar)) ^ 2) ^ 2 := by ring
      _ = (eocWeightVar (cst τ m) qStar) ^ 2 := by rw [hsq]
  have hbound := abs_nloVarSeq_le
    (V := varianceMap (cst τ m) ((√(eocWeightVar (cst τ m) qStar)) ^ 2)
      (eocBiasVar (cst τ m) qStar))
    (φ := cst τ m) (σw := √(eocWeightVar (cst τ m) qStar)) (qStar := qStar)
    (fun k hk ↦ by simpa only [hsq] using hq_rec k hk)
    (fun k hk ↦ by simpa only [hsq, h4] using hr_rec k hk)
    (fun k hk ↦ by simpa only [hsq] using hq1_rec k hk)
    hq_init (by simpa only [hsq] using hfp) (by simpa only [hsq] using hv_pos)
    (by simpa only [hsq] using hv_lt) hq1_init hr_init hℓ
  simpa only [hsq, h4] using hbound

/-! ### Edge-of-Chaos witnesses for compiled source discrepancies -/

private lemma nineteen_lt_exp_four : (19 : ℝ) < Real.exp 4 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h2 : (3 / 2 : ℝ) ^ 8 ≤ (Real.exp (1 / 2)) ^ 8 :=
    pow_le_pow_left₀ (by norm_num) h1 8
  rw [← Real.exp_nat_mul, show (8 : ℕ) * (1 / 2 : ℝ) = 4 by norm_num] at h2
  linarith [show (19 : ℝ) < (3 / 2) ^ 8 by norm_num]

/-- Edge-of-Chaos witness at $(\tau, m, q^*) = (1, 2, 1)$ on $\phi = \mathrm{crelu}\;1\;2$ for the
Appendix E (`main.tex:1144–1152`, Proof of Theorem 2.2) layer $\ell = 3$ closed-form numerator
exponent discrepancy: all standing Edge-of-Chaos positivity and stability conditions hold
($\sigma_w > 0$, $\sigma_b^2 > 0$, $\chi_1(1) = 1$, $V(1) = 1$, $0 < V'(1) < 1$, $V''(1) > 0$,
and `fourthMomentGap φ 1 > 0`), while $q_1(3)$ differs from the closed form written with numerator
exponent $\ell + 1 = 4$. -/
theorem nloVarSeq_three_ne_unrepaired_crelu_eoc :
    let φ : ℝ → ℝ := crelu 1 2
    let σw : ℝ := √(eocWeightVar φ 1)
    let σbSq : ℝ := eocBiasVar φ 1
    let qStar : ℝ := 1
    let V : ℝ → ℝ := varianceMap φ (σw ^ 2) σbSq
    let q : ℕ → ℝ := fun _ ↦ qStar
    let r : ℕ → ℝ := fun ℓ ↦
      Nat.rec 0 (fun k rk ↦
        (deriv V (q (k + 1))) ^ 2 * rk + σw ^ 4 * fourthMomentGap φ (q (k + 1))) (ℓ - 1)
    let q1 : ℕ → ℝ := fun ℓ ↦
      Nat.rec 0 (fun k q1k ↦
        deriv V (q (k + 1)) * q1k + (1 / 2) * deriv (deriv V) (q (k + 1)) * r (k + 1)) (ℓ - 1)
    0 < qStar ∧ 0 < σw ∧ 0 < σbSq ∧
      chiOne φ (σw ^ 2) qStar = 1 ∧
      (∀ ℓ ≥ 1, q (ℓ + 1) = V (q ℓ)) ∧
      (∀ ℓ ≥ 1, r (ℓ + 1) =
        (deriv V (q ℓ)) ^ 2 * r ℓ +
          σw ^ 4 * (gaussianOperator (q ℓ) (fun z ↦ (φ z) ^ 4) -
            (gaussianOperator (q ℓ) (fun z ↦ (φ z) ^ 2)) ^ 2)) ∧
      (∀ ℓ ≥ 1, q1 (ℓ + 1) =
        deriv V (q ℓ) * q1 ℓ + (1 / 2) * deriv (deriv V) (q ℓ) * r ℓ) ∧
      q 1 = qStar ∧ V qStar = qStar ∧
      0 < deriv V qStar ∧ deriv V qStar < 1 ∧
      0 < deriv (deriv V) qStar ∧ 0 < fourthMomentGap φ qStar ∧
      q1 1 = 0 ∧ r 1 = 0 ∧
      q1 3 ≠ (σw ^ 4 / 2) * (deriv (deriv V) qStar / (1 - (deriv V qStar) ^ 2)) *
        (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2) *
        (((1 - (deriv V qStar) ^ (3 - 2)) * (1 - (deriv V qStar) ^ (3 + 1))) /
          (1 - deriv V qStar)) := by
  dsimp only
  let φ : ℝ → ℝ := crelu 1 2
  obtain ⟨hσwSq, hσb, hχ1, hfp0, hv0, hv1⟩ :=
    deriv_varianceMap_crelu_eoc_mem_Ioo (τ := 1) (m := 2) (qStar := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have hsq : (√(eocWeightVar φ 1)) ^ 2 = eocWeightVar φ 1 := Real.sq_sqrt hσwSq.le
  have hσw_pos : 0 < √(eocWeightVar φ 1) := Real.sqrt_pos.mpr hσwSq
  let V : ℝ → ℝ := varianceMap φ ((√(eocWeightVar φ 1)) ^ 2) (eocBiasVar φ 1)
  have hV_eq : V = varianceMap φ (eocWeightVar φ 1) (eocBiasVar φ 1) := by
    dsimp only [V]; rw [hsq]
  have hfp : V 1 = 1 := by rw [hV_eq]; exact hfp0
  have hv_pos : 0 < deriv V 1 := by rw [hV_eq]; exact hv0
  have hv_lt : deriv V 1 < 1 := by rw [hV_eq]; exact hv1
  have hv2_pos : 0 < deriv (deriv V) 1 := by
    rw [hV_eq, deriv_deriv_varianceMap_crelu_factored (by norm_num) (by norm_num)]
    have hc_pos : 0 < (eocWeightVar φ 1 / √(8 * Real.pi * (1 : ℝ) ^ 5)) *
        Real.exp (-((1 : ℝ) + 2) ^ 2 / (2 * 1)) := by positivity
    have hin_pos : 0 < 1 * 1 * Real.exp ((2 * (2 : ℝ) * 1 + 2 ^ 2) / (2 * 1)) - 1 * 1 -
        2 * ((1 : ℝ) + 2) ^ 2 := by
      rw [show (2 * (2 : ℝ) * 1 + 2 ^ 2) / (2 * 1) = 4 by norm_num]
      linarith [nineteen_lt_exp_four]
    exact mul_pos hc_pos hin_pos
  have hgap_pos : 0 < fourthMomentGap φ 1 :=
    fourthMomentGap_crelu_pos (by norm_num) (by norm_num)
  let r : ℕ → ℝ := fun ℓ ↦
    Nat.rec 0 (fun _ rk ↦
      (deriv V 1) ^ 2 * rk + (√(eocWeightVar φ 1)) ^ 4 * fourthMomentGap φ 1) (ℓ - 1)
  let q1 : ℕ → ℝ := fun ℓ ↦
    Nat.rec 0 (fun k q1k ↦ deriv V 1 * q1k + (1 / 2) * deriv (deriv V) 1 * r (k + 1)) (ℓ - 1)
  have hr_rec : ∀ ℓ ≥ 1,
      r (ℓ + 1) = (deriv V 1) ^ 2 * r ℓ +
        (√(eocWeightVar φ 1)) ^ 4 * (gaussianOperator 1 (fun z ↦ (φ z) ^ 4) -
          (gaussianOperator 1 (fun z ↦ (φ z) ^ 2)) ^ 2) := by
    intro ℓ hℓ
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
    rw [← fourthMomentGap_def]
    rfl
  have hq1_rec : ∀ ℓ ≥ 1,
      q1 (ℓ + 1) = deriv V 1 * q1 ℓ + (1 / 2) * deriv (deriv V) 1 * r ℓ := by
    intro ℓ hℓ
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
    rfl
  have hgap_ne : gaussianOperator 1 (fun z ↦ (φ z) ^ 4) -
      (gaussianOperator 1 (fun z ↦ (φ z) ^ 2)) ^ 2 ≠ 0 := by
    rw [← fourthMomentGap_def]; exact hgap_pos.ne'
  refine ⟨by norm_num, hσw_pos, hσb, by rw [hsq]; exact hχ1, fun _ _ ↦ hfp.symm, hr_rec,
    hq1_rec, rfl, hfp, hv_pos, hv_lt, hv2_pos, hgap_pos, rfl, rfl, ?_⟩
  exact nloVarSeq_three_ne_unrepaired_formula hr_rec hq1_rec hv_pos hv_lt hv2_pos.ne'
    hσw_pos.ne' hgap_ne rfl rfl

/-- Unconditional Edge-of-Chaos-scaled counterexample on `crelu 1 1` at $q^* = 1$ with
$\sigma_w^2 = 2\,\mathrm{eocWeightVar}\;(\mathrm{crelu}\;1\;1)\;1 > 0$ (giving
$\chi_1 = 2 \ne 1$): the sequence $\tilde{v}^{(\ell)} = (1/2)^\ell$ satisfies Appendix A's
(, `main.tex:674–678`) backward constant-width recurrence at width
$N_\ell = N_0 = 1$, yet $\tilde{v}^{(1)} = 1/2 \ne 2 = \tilde{v}^{(0)} \chi_1^1$. -/
theorem errorSecondMoment_backward_ne_forward_pow_crelu :
    let φ : ℝ → ℝ := crelu 1 1
    let σwSq : ℝ := 2 * eocWeightVar φ 1
    let σbSq : ℝ := eocBiasVar φ 1
    let v : ℕ → ℝ := fun ℓ ↦ (1 / 2 : ℝ) ^ ℓ
    let N : ℕ → ℕ := fun _ ↦ 1
    let N₀ : ℕ := 1
    let χ1 : ℝ := chiOne φ σwSq 1
    0 < σwSq ∧ 0 < σbSq ∧ χ1 = 2 ∧
      N₀ ≠ 0 ∧ (∀ ℓ, N ℓ = N₀) ∧
      (∀ ℓ, v ℓ = v (ℓ + 1) * ((N (ℓ + 1) : ℝ) / (N ℓ : ℝ)) * χ1) ∧
      v 0 ≠ 0 ∧ χ1 ≠ 0 ∧ v 1 ≠ v 0 * χ1 ^ 1 := by
  dsimp only
  set φ : ℝ → ℝ := crelu 1 1
  have hσw1 : 0 < eocWeightVar φ 1 := eocWeightVar_crelu_pos one_pos one_pos
  have hσb : 0 < eocBiasVar φ 1 := eocBiasVar_crelu_pos zero_le_one one_pos one_pos
  have hχ1 : chiOne φ (2 * eocWeightVar φ 1) 1 = 2 := by
    rw [chiOne_eq_mul_diagJacobianMoment_one, mul_assoc,
      ← chiOne_eq_mul_diagJacobianMoment_one,
      chiOne_eocWeightVar (diagJacobianMoment_crelu_pos le_rfl one_pos one_pos).ne',
      mul_one]
  refine ⟨by linarith, hσb, hχ1, one_ne_zero, fun _ ↦ rfl, fun ℓ ↦ ?_, by norm_num,
    by rw [hχ1]; norm_num, by rw [hχ1]; norm_num⟩
  rw [hχ1]
  simp only [Nat.cast_one, div_one, pow_succ]
  ring

end Papers.arxiv_2602_05779

end

end
