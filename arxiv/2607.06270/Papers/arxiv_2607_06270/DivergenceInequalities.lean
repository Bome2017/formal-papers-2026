module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Richter, Adi Ben-Ari, Tom Talpir, Elad
   Schneidman, "Sample complexity bounds for the Jensen-Shannon divergence", arXiv:2607.06270
   (v1), https://arxiv.org/abs/2607.06270. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06270.Divergences

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Divergence Comparison Hierarchy and Lin's Total-Variation Bound

This module formalizes Lemmas 1–3, Corollary 1, and Lin's total-variation upper bound from
`main.tex` (`arXiv:2607.06270v1`) on canonical `PMF` carriers:
$$\log(2) \cdot D_{\mathrm{JS}}(P, Q) \le H^2(P, Q) \le B(P, Q) \le C(P, Q),$$
together with $D_{\mathrm{JS}}(P, Q) \le \frac{1}{2} \|P - Q\|_1$.

## Main declarations

- `Papers.arxiv_2607_06270.bhattacharyyaDist_le_chernoffInfo`:
  Lemma 1 (`lem:chernoff_bhatt`), $B(P, Q) \le C(P, Q)$.
- `Papers.arxiv_2607_06270.hellingerDistSq_le_bhattacharyyaDist`:
  Lemma 2 (`lem:bhatt_hellinger`), $H^2(P, Q) \le B(P, Q)$.
- `Papers.arxiv_2607_06270.log_two_mul_jsDiv2_le_hellingerDistSq`:
  Lemma 3 (`lem:hellinger_djs`), $\log(2) \cdot D_{\mathrm{JS}}(P, Q) \le H^2(P, Q)$ proved via
  degree-$1$ positive homogeneity and the derivative analysis of $A(u) = G(u) - F(u)$.
- `Papers.arxiv_2607_06270.log_two_mul_jsDiv2_le_chernoffInfo` and
  `Papers.arxiv_2607_06270.chernoffInfo_pos_of_ne`:
  Corollary 1 (`cor:combining`), $\log(2) \cdot D_{\mathrm{JS}}(P, Q) \le C(P, Q)$ and strict
  positivity for $P \ne Q$.
- `Papers.arxiv_2607_06270.jsDiv2_le_half_tvDistPMF`:
  Lin's $\ell_1$ upper bound $D_{\mathrm{JS}}(P, Q) \le \frac{1}{2}\,\mathrm{tvDistPMF}\,P\,Q$.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.06270v1`):

- Lemma `\label{lem:chernoff_bhatt}` (`\label{eq:step1}`, lines 132–142):
  `bhattacharyyaDist_le_chernoffInfo`.
- Lemma `\label{lem:bhatt_hellinger}` (`\label{eq:step2}`, lines 144–155):
  `hellingerDistSq_le_bhattacharyyaDist`.
- Lemma `\label{lem:hellinger_djs}` (`\label{eq:phi_psi_def}`–`\label{eq:step3}`, lines 157–207):
  `log_two_mul_jsDiv2_le_hellingerDistSq`.
- Corollary `\label{cor:combining}` (`\label{eq:chernoff_js_bound}`,
  lines 110–114, 209–218):
  `log_two_mul_jsDiv2_le_chernoffInfo`, `chernoffInfo_pos_of_ne`.
- Lin's bound (underlying `\label{eq:lin_bound}`, line 270):
  `jsDiv2_le_half_tvDistPMF`.

## Formalization Notes

None.
-/

public section

open InformationTheory PaperLib.InformationTheory Real Set
open scoped BigOperators

namespace Papers.arxiv_2607_06270

section ComparisonHierarchy

variable {X : Type*} [Fintype X]

/-- **Lemma 1 (`lem:chernoff_bhatt`)**: for full-support distributions
$P, Q : \mathrm{PMF}\,X$, Chernoff information dominates the Bhattacharyya distance:
$B(P, Q) \le C(P, Q)$. -/
theorem bhattacharyyaDist_le_chernoffInfo {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) :
    pmfSkewedBhattacharyyaDiv (1 / 2) P Q ≤ chernoffInfo P Q :=
  le_chernoffInfo_of_mem_Icc hP hQ ⟨by norm_num, by norm_num⟩

/-- **Lemma 2 (`lem:bhatt_hellinger`)**: for distributions
$P, Q : \mathrm{PMF}\,X$ with $Q$ having full support (so $\mathrm{BC}(P, Q) > 0$), the
Bhattacharyya distance dominates the squared Hellinger distance: $H^2(P, Q) \le B(P, Q)$. -/
theorem hellingerDistSq_le_bhattacharyyaDist {P Q : PMF X} (hQ : Q.support = Set.univ) :
    hellingerDistSq P Q ≤ pmfSkewedBhattacharyyaDiv (1 / 2) P Q := by
  rw [hellingerDistSq_eq_one_sub_bhattacharyyaCoeff, pmfSkewedBhattacharyyaDiv_def]
  linarith [Real.log_le_sub_one_of_pos
    (pmfSkewedBhattacharyyaCoeff_half_pos_of_support_eq_univ (P := P) hQ)]

/-! ### Private scalar helpers for Lemma 3 (`lem:hellinger_djs`) and Lin's bound -/

private noncomputable def jsTermPhi (a b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * jsKernel a b

private lemma jsTermPhi_eq (a b : ℝ) :
    jsTermPhi a b =
      (1 / 2 : ℝ) * a * Real.log (2 * a / (a + b)) +
        (1 / 2 : ℝ) * b * Real.log (2 * b / (a + b)) := by
  rw [jsTermPhi, jsKernel_def]
  ring

private lemma jsTermPhi_smul (c a b : ℝ) :
    jsTermPhi (c * a) (c * b) = c * jsTermPhi a b := by
  rw [jsTermPhi, jsTermPhi, jsKernel_mul]
  ring

private lemma jsTermPhi_zero_zero : jsTermPhi 0 0 = 0 := by
  simp [jsTermPhi_eq]

private noncomputable def hellingerTermPsi (a b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (a + b) - √(a * b)

private lemma hellingerTermPsi_zero_zero : hellingerTermPsi 0 0 = 0 := by
  simp [hellingerTermPsi]

private lemma hellingerTermPsi_eq_half_sq_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    hellingerTermPsi a b = (1 / 2 : ℝ) * (√a - √b) ^ 2 := by
  rw [hellingerTermPsi, sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha]
  ring

private lemma hellingerTermPsi_smul {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    hellingerTermPsi (c * a) (c * b) = c * hellingerTermPsi a b := by
  rw [hellingerTermPsi, hellingerTermPsi,
    show c * a * (c * b) = c ^ 2 * (a * b) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  ring

private noncomputable def jsOneVarF (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u * Real.log (2 * u) + (1 - u) * Real.log (2 * (1 - u)))

private lemma jsOneVarF_eq_jsTermPhi (u : ℝ) :
    jsOneVarF u = jsTermPhi u (1 - u) := by
  rw [jsOneVarF, jsTermPhi_eq, add_sub_cancel, div_one, div_one]
  ring

private lemma jsOneVarF_one_sub (u : ℝ) : jsOneVarF (1 - u) = jsOneVarF u := by
  rw [jsOneVarF, jsOneVarF, sub_sub_cancel, add_comm]

private lemma jsOneVarF_half : jsOneVarF (1 / 2) = 0 := by
  rw [jsOneVarF]
  norm_num

private noncomputable def hellingerOneVarG (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) - √(u * (1 - u))

private lemma hellingerOneVarG_eq_hellingerTermPsi (u : ℝ) :
    hellingerOneVarG u = hellingerTermPsi u (1 - u) := by
  rw [hellingerOneVarG, hellingerTermPsi, add_sub_cancel, mul_one]

private lemma hellingerOneVarG_one_sub (u : ℝ) :
    hellingerOneVarG (1 - u) = hellingerOneVarG u := by
  rw [hellingerOneVarG, hellingerOneVarG, sub_sub_cancel, mul_comm]

private lemma hellingerOneVarG_half : hellingerOneVarG (1 / 2) = 0 := by
  rw [hellingerOneVarG, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by ring,
    Real.sqrt_sq (by norm_num), sub_self]

private noncomputable def hellingerJsGapA (u : ℝ) : ℝ :=
  hellingerOneVarG u - jsOneVarF u

private lemma hellingerJsGapA_one_sub (u : ℝ) :
    hellingerJsGapA (1 - u) = hellingerJsGapA u := by
  rw [hellingerJsGapA, hellingerJsGapA, hellingerOneVarG_one_sub, jsOneVarF_one_sub]

private lemma hellingerJsGapA_half : hellingerJsGapA (1 / 2) = 0 := by
  rw [hellingerJsGapA, hellingerOneVarG_half, jsOneVarF_half, sub_self]

private noncomputable def gapDerivAuxG (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (t - t⁻¹) - Real.log t

private lemma hasDerivAt_gapDerivAuxG {t : ℝ} (ht : 0 < t) :
    HasDerivAt gapDerivAuxG ((1 / 2 : ℝ) * (1 - t⁻¹) ^ 2) t := by
  have h1 : HasDerivAt gapDerivAuxG ((1 / 2 : ℝ) * (1 - -(t ^ 2)⁻¹) - t⁻¹) t :=
    (((hasDerivAt_id' t).sub (hasDerivAt_inv ht.ne')).const_mul (1 / 2 : ℝ)).sub
      (Real.hasDerivAt_log ht.ne')
  refine h1.congr_deriv ?_
  have := ht.ne'
  field_simp
  ring

private lemma gapDerivAuxG_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ gapDerivAuxG t := by
  have hcont : ContinuousOn gapDerivAuxG (Set.Ici 1) := by
    refine ContinuousOn.sub (ContinuousOn.mul continuousOn_const
      (continuousOn_id.sub (continuousOn_inv₀.mono ?_))) (Real.continuousOn_log.mono ?_)
    · intro x hx; exact (zero_lt_one.trans_le hx).ne'
    · intro x hx; exact (zero_lt_one.trans_le hx).ne'
  have hdiff : DifferentiableOn ℝ gapDerivAuxG (interior (Set.Ici 1)) := by
    rw [interior_Ici]
    intro x hx
    exact (hasDerivAt_gapDerivAuxG (zero_lt_one.trans hx)).differentiableAt.differentiableWithinAt
  have hderiv : ∀ x ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ deriv gapDerivAuxG x := by
    rw [interior_Ici]
    intro x hx
    rw [(hasDerivAt_gapDerivAuxG (zero_lt_one.trans hx)).deriv]
    positivity
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont hdiff hderiv
  have h1 : gapDerivAuxG 1 = 0 := by simp [gapDerivAuxG]
  rw [← h1]
  exact hmono le_rfl ht ht

private lemma continuous_jsOneVarF : Continuous jsOneVarF := by
  have heq : jsOneVarF = fun u : ℝ ↦
      (1 / 4 : ℝ) * ((2 * u) * Real.log (2 * u) + (2 * (1 - u)) * Real.log (2 * (1 - u))) := by
    ext u; rw [jsOneVarF]; ring
  rw [heq]
  have hmul : Continuous (fun x : ℝ ↦ x * Real.log x) := Real.continuous_mul_log
  exact continuous_const.mul
    ((hmul.comp (continuous_const.mul continuous_id)).add
      (hmul.comp (continuous_const.mul (continuous_const.sub continuous_id))))

private lemma continuous_hellingerJsGapA : Continuous hellingerJsGapA := by
  rw [show hellingerJsGapA = fun u ↦ hellingerOneVarG u - jsOneVarF u from rfl]
  refine Continuous.sub ?_ continuous_jsOneVarF
  unfold hellingerOneVarG
  fun_prop

private lemma hasDerivAt_hellingerJsGapA {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt hellingerJsGapA (gapDerivAuxG (√(u / (1 - u)))) u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hprod : 0 < u * (1 - u) := mul_pos hu0 h1u
  have h1x : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u :=
    (hasDerivAt_id' u).const_sub (1 : ℝ)
  have hquad : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * u) u := by
    refine ((hasDerivAt_id' u).mul h1x).congr_deriv ?_
    ring
  have hG : HasDerivAt hellingerOneVarG ((2 * u - 1) / (2 * √(u * (1 - u)))) u := by
    unfold hellingerOneVarG
    refine ((hquad.sqrt hprod.ne').const_sub (1 / 2 : ℝ)).congr_deriv ?_
    ring
  have hlin1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
    simpa only [mul_one] using (hasDerivAt_id' u).const_mul (2 : ℝ)
  have hlin2 : HasDerivAt (fun x : ℝ ↦ 2 * (1 - x)) (-2) u := by
    refine (h1x.const_mul (2 : ℝ)).congr_deriv ?_
    ring
  have hF1 : HasDerivAt (fun x : ℝ ↦ (2 * x) * Real.log (2 * x))
      ((Real.log (2 * u) + 1) * 2) u :=
    HasDerivAt.comp u (Real.hasDerivAt_mul_log (mul_pos zero_lt_two hu0).ne') hlin1
  have hF2 : HasDerivAt (fun x : ℝ ↦ (2 * (1 - x)) * Real.log (2 * (1 - x)))
      ((Real.log (2 * (1 - u)) + 1) * (-2)) u :=
    HasDerivAt.comp u (Real.hasDerivAt_mul_log (mul_pos zero_lt_two h1u).ne') hlin2
  have hF : HasDerivAt jsOneVarF
      ((1 / 2 : ℝ) * (Real.log (2 * u) - Real.log (2 * (1 - u)))) u := by
    have heq : jsOneVarF = fun x : ℝ ↦
        (1 / 4 : ℝ) * ((2 * x) * Real.log (2 * x) + (2 * (1 - x)) * Real.log (2 * (1 - x))) := by
      ext x; rw [jsOneVarF]; ring
    rw [heq]
    refine ((hF1.add hF2).const_mul (1 / 4 : ℝ)).congr_deriv ?_
    ring
  refine (hG.sub hF).congr_deriv ?_
  rw [gapDerivAuxG]
  have hsu : 0 < √u := Real.sqrt_pos.mpr hu0
  have hs1u : 0 < √(1 - u) := Real.sqrt_pos.mpr h1u
  have hsqrt_div : √(u / (1 - u)) = √u / √(1 - u) := Real.sqrt_div hu0.le (1 - u)
  have hsqrt_mul : √(u * (1 - u)) = √u * √(1 - u) := Real.sqrt_mul hu0.le (1 - u)
  have hterm1 : (2 * u - 1) / (2 * √(u * (1 - u))) =
      (1 / 2 : ℝ) * (√(u / (1 - u)) - (√(u / (1 - u)))⁻¹) := by
    rw [hsqrt_div, hsqrt_mul, inv_div]
    have hsu_ne := hsu.ne'
    have hs1u_ne := hs1u.ne'
    have hsq1 : √u * √u = u := Real.mul_self_sqrt hu0.le
    have hsq2 : √(1 - u) * √(1 - u) = 1 - u := Real.mul_self_sqrt h1u.le
    calc (2 * u - 1) / (2 * (√u * √(1 - u)))
        = (√u * √u - √(1 - u) * √(1 - u)) / (2 * (√u * √(1 - u))) := by
          rw [hsq1, hsq2]; ring_nf
      _ = (1 / 2 : ℝ) * (√u / √(1 - u) - √(1 - u) / √u) := by field_simp
  have hterm2 : (1 / 2 : ℝ) * (Real.log (2 * u) - Real.log (2 * (1 - u))) =
      Real.log (√(u / (1 - u))) := by
    rw [Real.log_sqrt (div_nonneg hu0.le h1u.le),
      ← Real.log_div (mul_pos zero_lt_two hu0).ne' (mul_pos zero_lt_two h1u).ne',
      mul_div_mul_left u (1 - u) two_ne_zero, one_div, inv_mul_eq_div]
  rw [hterm1, hterm2]

private lemma hellingerJsGapA_nonneg {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    0 ≤ hellingerJsGapA u := by
  have hmono_right : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, 0 ≤ hellingerJsGapA x := by
    have hcont : ContinuousOn hellingerJsGapA (Set.Icc (1 / 2 : ℝ) 1) :=
      continuous_hellingerJsGapA.continuousOn
    have hdiff : DifferentiableOn ℝ hellingerJsGapA (interior (Set.Icc (1 / 2 : ℝ) 1)) := by
      rw [interior_Icc]
      intro x hx
      exact (hasDerivAt_hellingerJsGapA (by linarith [hx.1]) hx.2).differentiableAt
        |>.differentiableWithinAt
    have hderiv : ∀ x ∈ interior (Set.Icc (1 / 2 : ℝ) 1), 0 ≤ deriv hellingerJsGapA x := by
      rw [interior_Icc]
      intro x hx
      rw [(hasDerivAt_hellingerJsGapA (by linarith [hx.1]) hx.2).deriv]
      refine gapDerivAuxG_nonneg ?_
      rw [Real.one_le_sqrt, one_le_div (sub_pos.mpr hx.2)]
      linarith [hx.1]
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2 : ℝ) 1) hcont hdiff hderiv
    intro x hx
    rw [← hellingerJsGapA_half]
    exact hmono ⟨le_rfl, by norm_num⟩ hx hx.1
  rcases le_total (1 / 2 : ℝ) u with hhalf | hhalf
  · exact hmono_right u ⟨hhalf, hu.2⟩
  · rw [← hellingerJsGapA_one_sub]
    exact hmono_right (1 - u) ⟨by linarith, by linarith [hu.1]⟩

private lemma jsTermPhi_le_hellingerTermPsi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    jsTermPhi a b ≤ hellingerTermPsi a b := by
  rcases (add_nonneg ha hb).eq_or_lt with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, jsTermPhi_zero_zero, hellingerTermPsi_zero_zero]
  · set s := a + b
    set u := a / s
    have hu : u ∈ Set.Icc 0 1 := ⟨div_nonneg ha hab_pos.le, (div_le_one hab_pos).mpr (by linarith)⟩
    have h1u : 1 - u = b / s := by
      dsimp [u, s]
      rw [← div_self hab_pos.ne', ← sub_div, add_sub_cancel_left]
    have ha_eq : a = s * u := (mul_div_cancel₀ a hab_pos.ne').symm
    have hb_eq : b = s * (1 - u) := by
      rw [h1u]
      exact (mul_div_cancel₀ b hab_pos.ne').symm
    rw [ha_eq, hb_eq, jsTermPhi_smul, hellingerTermPsi_smul hab_pos.le,
      ← jsOneVarF_eq_jsTermPhi, ← hellingerOneVarG_eq_hellingerTermPsi]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (hellingerJsGapA_nonneg hu)) hab_pos.le

omit [Fintype X] in
/-- **Lemma 3 (`lem:hellinger_djs`)**: for all $P, Q : \mathrm{PMF}\,X$,
the squared Hellinger distance dominates $\log(2) \cdot D_{\mathrm{JS}}(P, Q)$:
$$\log(2) \cdot D_{\mathrm{JS}}(P, Q) \le H^2(P, Q).$$ -/
theorem log_two_mul_jsDiv2_le_hellingerDistSq [Finite X] (P Q : PMF X) :
    Real.log 2 * jsDiv2 P Q ≤ hellingerDistSq P Q := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [log_two_mul_jsDiv2_eq_half_sum_jsKernel, hellingerDistSq_eq_half_sum_sq_sub_sqrt,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have h1 := jsTermPhi_le_hellingerTermPsi (ENNReal.toReal_nonneg : 0 ≤ (P x).toReal)
    (ENNReal.toReal_nonneg : 0 ≤ (Q x).toReal)
  rw [jsTermPhi, hellingerTermPsi_eq_half_sq_sub ENNReal.toReal_nonneg ENNReal.toReal_nonneg] at h1
  exact h1

/-- **Corollary 1 (`cor:combining`)**:
for full-support distributions $P, Q : \mathrm{PMF}\,X$,
$$\log(2) \cdot D_{\mathrm{JS}}(P, Q) \le C(P, Q).$$ -/
theorem log_two_mul_jsDiv2_le_chernoffInfo {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) :
    Real.log 2 * jsDiv2 P Q ≤ chernoffInfo P Q :=
  (log_two_mul_jsDiv2_le_hellingerDistSq P Q).trans
    ((hellingerDistSq_le_bhattacharyyaDist hQ).trans
      (bhattacharyyaDist_le_chernoffInfo hP hQ))

/-- For distinct full-support distributions $P \ne Q$ on a finite alphabet $X$, the Chernoff
information is strictly positive: $0 < C(P, Q)$. -/
theorem chernoffInfo_pos_of_ne {P Q : PMF X}
    (hP : P.support = Set.univ) (hQ : Q.support = Set.univ) (hne : P ≠ Q) :
    0 < chernoffInfo P Q := by
  refine (mul_pos (Real.log_pos one_lt_two) ((jsDiv2_pos_iff P Q).mpr hne)).trans_le ?_
  exact log_two_mul_jsDiv2_le_chernoffInfo hP hQ

private lemma jsTermPhi_eq_midpoint_mul_klFun {a b : ℝ} (hab : a + b ≠ 0) :
    jsTermPhi a b =
      ((a + b) / 2) *
        ((1 / 2 : ℝ) * klFun (2 * a / (a + b)) + (1 / 2 : ℝ) * klFun (2 * b / (a + b))) := by
  have ha : ((a + b) / 2) * (2 * a / (a + b)) = a := by
    calc ((a + b) / 2) * (2 * a / (a + b))
        = a * ((a + b) / (a + b)) := by ring
      _ = a := by rw [div_self hab, mul_one]
  have hb : ((a + b) / 2) * (2 * b / (a + b)) = b := by
    calc ((a + b) / 2) * (2 * b / (a + b))
        = b * ((a + b) / (a + b)) := by ring
      _ = b := by rw [div_self hab, mul_one]
  rw [jsTermPhi_eq, klFun_apply, klFun_apply]
  linear_combination
    -(1 / 2 : ℝ) * (Real.log (2 * a / (a + b)) - 1) * ha -
      (1 / 2 : ℝ) * (Real.log (2 * b / (a + b)) - 1) * hb

private lemma half_klFun_add_half_klFun_le_log_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v = 2) :
    (1 / 2 : ℝ) * klFun u + (1 / 2 : ℝ) * klFun v ≤ (Real.log 2 / 2) * |u - v| := by
  wlog hvu : v ≤ u generalizing u v
  · rw [add_comm, abs_sub_comm]
    exact this hv hu (by linarith) (le_of_not_ge hvu)
  set δ := u - 1
  have hc₁ := convexOn_klFun.2 (zero_le_one' ℝ) (by norm_num : (0 : ℝ) ≤ 2)
    (by linarith : 0 ≤ 1 - δ) (by linarith : 0 ≤ δ) (by ring)
  have hc₂ := convexOn_klFun.2 (zero_le_one' ℝ) (le_refl (0 : ℝ))
    (by linarith : 0 ≤ 1 - δ) (by linarith : 0 ≤ δ) (by ring)
  simp only [smul_eq_mul, klFun_one, klFun_zero, mul_zero, zero_add, add_zero, mul_one] at hc₁ hc₂
  rw [show 1 - δ + δ * 2 = u by linarith,
    show klFun 2 = 2 * Real.log 2 - 1 by rw [klFun_apply]; ring] at hc₁
  rw [show 1 - δ = v by linarith] at hc₂
  rw [abs_of_nonneg (by linarith : 0 ≤ u - v), show u - v = 2 * δ by linarith]
  linarith

private lemma jsTermPhi_le_half_log_two_mul_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    jsTermPhi a b ≤ (Real.log 2 / 2) * |a - b| := by
  rcases (add_nonneg ha hb).eq_or_lt with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, jsTermPhi_zero_zero]
  · rw [jsTermPhi_eq_midpoint_mul_klFun hab_pos.ne']
    have huv : 2 * a / (a + b) + 2 * b / (a + b) = 2 := by
      rw [← add_div, ← mul_add, mul_div_cancel_right₀ 2 hab_pos.ne']
    have hkl := half_klFun_add_half_klFun_le_log_two (by positivity) (by positivity) huv
    calc ((a + b) / 2) *
            ((1 / 2 : ℝ) * klFun (2 * a / (a + b)) + (1 / 2 : ℝ) * klFun (2 * b / (a + b)))
        ≤ ((a + b) / 2) * ((Real.log 2 / 2) * |2 * a / (a + b) - 2 * b / (a + b)|) :=
          mul_le_mul_of_nonneg_left hkl (by positivity)
      _ = (Real.log 2 / 2) * (((a + b) / 2) * |2 * (a - b) / (a + b)|) := by
          rw [← sub_div, ← mul_sub]; ring
      _ = (Real.log 2 / 2) * |a - b| := by
          congr 1
          rw [← abs_of_pos (div_pos hab_pos zero_lt_two), ← abs_mul]
          congr 1
          have := hab_pos.ne'
          field_simp

/-- **Lin's $\ell_1$ upper bound on Jensen–Shannon divergence**: for all $P, Q : \mathrm{PMF}\,X$,
$D_{\mathrm{JS}}(P, Q) \le \frac{1}{2}\,\mathrm{tvDistPMF}\,P\,Q =
\frac{1}{2} \sum_{x \in X} |P(x) - Q(x)|$. -/
theorem jsDiv2_le_half_tvDistPMF (P Q : PMF X) :
    jsDiv2 P Q ≤ (1 / 2 : ℝ) * tvDistPMF P Q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_mul_le_mul_left ?_ hlog2
  rw [log_two_mul_jsDiv2_eq_half_sum_jsKernel, tvDistPMF_def,
    show Real.log 2 * ((1 / 2 : ℝ) * ∑ x : X, |(P x).toReal - (Q x).toReal|) =
      ∑ x : X, (Real.log 2 / 2) * |(P x).toReal - (Q x).toReal| by
        rw [← Finset.mul_sum]; ring]
  exact Finset.sum_le_sum fun x _ ↦
    jsTermPhi_le_half_log_two_mul_abs_sub ENNReal.toReal_nonneg ENNReal.toReal_nonneg

end ComparisonHierarchy

end Papers.arxiv_2607_06270
