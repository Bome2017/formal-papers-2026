module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei ShuAng, "A Proof for Generalized
   Egalitarianism", arXiv:2610.40312 (v1), https://arxiv.org/abs/2610.40312v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40312.PositiveLinearParts
public import Papers.arxiv_2610_40312.InverseTaylor
public import Papers.arxiv_2610_40312.FunctionalClassification
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Coefficient Comparison and the Bilinear Compatibility Identity

This module formalizes Subsection 3.5 of `arXiv:2610.40312v1`, comparing the normalized primal and
dual linear functionals $T, m : V \to \mathbb{R}$ across common indifference fibres on
$\mathcal{L}^\uparrow$ via the second-order Taylor expansion of curve inversion around the equality
curve $E$. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_40312.curveInv_perturb_eq_invPerturb`: identification of $(E - t g)^{-1}$
  with `invPerturb g t` for $g \in V$ and $t \in I_g$.
* `Papers.arxiv_2610_40312.refSlopeBound` and `Papers.arxiv_2610_40312.refTransferMap`: the
  reference slope bound $s_q = 1 / q'(0)$ and the fibre transfer map
  $\Phi(s) = d_W(E - s q) = m(F_q(s, \cdot) - E)$ on $[0, s_q)$, together with monotonicity,
  continuity, and the all-curve transfer identity `normDualGap_eq_refTransferMap`.
* `Papers.arxiv_2610_40312.bilinearCoeff` and `Papers.arxiv_2610_40312.dualScalarRemainder`:
  the scalar coefficient $c = 2 m(q q')$ and scalar remainder $r_g(t) = m(R_g(t, \cdot))$, together
  with `scalar_inverse_expansion`, `max_abs_normFunctionals_invRemainder_le_of_isCompact`,
  `max_abs_normFunctionals_invRemainder_le`, `max_abs_normFunctionals_invRemainder_le_symm`,
  `abs_dualScalarRemainder_le`, and `refTransferMap_second_order`.
* `Papers.arxiv_2610_40312.ConcaveSmoothDirection`,
  `Papers.arxiv_2610_40312.IsComparisonRadius`, and
  `Papers.arxiv_2610_40312.compRemainderConst`: the uniformly strictly concave direction cone
  $V_{\mathrm{conc}}$, admissible comparison radii $\rho$, and the uniform comparison remainder
  constant $C_{\mathrm{comp}}(g, \rho)$.
* `Papers.arxiv_2610_40312.normDualFunctional_eq_normPrimalFunctional`,
  `Papers.arxiv_2610_40312.bilinear_compatibility`,
  `Papers.arxiv_2610_40312.second_order_compatibility`, and
  `Papers.arxiv_2610_40312.isNormalizedBilinearDirFunctional_normPrimalFunctional`: equality
  $m = T$ on $V$ and the bilinear compatibility identity $T((hk)') = c\,T(h)\,T(k)$ for all
  $h, k \in V$.

## Source correspondence

* Subsection 3.5 (`\label{subsec:second-order-compatibility}`, lines 2312–2869 of
  `arXiv:2610.40312v1`), Proposition 2 (`\label{prop:second-order-compatibility}`,
  lines 2330–2343) and its seven-part proof:
  * Part (i) (`\label{eq:reference-transfer}`, lines 2345–2401):
    `refSlopeBound`, `refCurve_mem_strictLorenzDomain`, `normPrimalGap_refCurve`, `refTransferMap`,
    `normDualGap_eq_refTransferMap`, `strictMonoOn_refTransferMap`, `continuousOn_refTransferMap`.
  * Part (ii) (`\label{eq:inverse-scalar-remainder}`, lines 1877–1884 and 2402–2481):
    `bilinearCoeff`,
    `dualScalarRemainder`, `scalar_inverse_expansion`,
    `max_abs_normFunctionals_invRemainder_le_of_isCompact`,
    `max_abs_normFunctionals_invRemainder_le`, `max_abs_normFunctionals_invRemainder_le_symm`,
    `abs_dualScalarRemainder_le`, `refTransferMap_second_order`,
    `abs_dualScalarRemainder_refGap_le`.
  * Part (iii) (`\label{eq:comparison-radius}`,
    lines 2482–2668): `ConcaveSmoothDirection`,
    `normPrimalFunctional_pos_of_mem_concaveSmoothDirection`, `IsComparisonRadius`,
    `comparison_of_variations`, `compRemainderConst`, `first_variation_comparison`.
  * Part (iv) (`\label{eq:first-coefficient-on-cone}`, lines 2669–2741):
    `normDualFunctional_eq_on_concave`, `normDualFunctional_eq_normPrimalFunctional`,
    `bilinearCoeff_eq_two_mul_normPrimalFunctional`.
  * Part (v) (`\label{eq:quadratic-on-cone}`, lines 2742–2772): `quadratic_on_concave`.
  * Part (vi) (symmetric finite difference, lines 2773–2839): `quadDefect`,
    `quadDefect_symm_diff`, `normPrimalFunctional_mul_smoothDeriv`.
  * Part (vii) (polarization, lines 2840–2868):
    `bilinear_compatibility`, `second_order_compatibility`,
    `isNormalizedBilinearDirFunctional_normPrimalFunctional`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_40312

open MeasureTheory Filter Set
open scoped unitInterval Topology ContDiff

variable {r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop}

/-! ### 0. Second-Derivative Helpers and Perturbed Curve Inversion -/

private theorem iteratedDerivIcc_two_equalityCurve {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    iteratedDerivIcc 2 equalityCurve x = 0 := by
  rw [← derivIcc_smoothDeriv equalityCurve_mem_smoothIcc hx, smoothDeriv_equalityCurve,
    derivIcc_one hx]

private theorem iteratedDerivIcc_two_add {f g : C(unitInterval, ℝ)}
    (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    iteratedDerivIcc 2 (f + g) x = iteratedDerivIcc 2 f x + iteratedDerivIcc 2 g x := by
  rw [← derivIcc_smoothDeriv (add_mem_smoothIcc hf hg) hx, smoothDeriv_add hf hg,
    derivIcc_add (smoothDeriv_mem_smoothIcc f) (smoothDeriv_mem_smoothIcc g) hx,
    derivIcc_smoothDeriv hf hx, derivIcc_smoothDeriv hg hx]

private theorem iteratedDerivIcc_two_sub {f g : C(unitInterval, ℝ)}
    (hf : f ∈ SmoothIcc) (hg : g ∈ SmoothIcc) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    iteratedDerivIcc 2 (f - g) x = iteratedDerivIcc 2 f x - iteratedDerivIcc 2 g x := by
  rw [← derivIcc_smoothDeriv (sub_mem_smoothIcc hf hg) hx, smoothDeriv_sub hf hg,
    derivIcc_sub (smoothDeriv_mem_smoothIcc f) (smoothDeriv_mem_smoothIcc g) hx,
    derivIcc_smoothDeriv hf hx, derivIcc_smoothDeriv hg hx]

private theorem iteratedDerivIcc_two_smul (c : ℝ) {f : C(unitInterval, ℝ)}
    (hf : f ∈ SmoothIcc) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    iteratedDerivIcc 2 (c • f) x = c * iteratedDerivIcc 2 f x := by
  rw [← derivIcc_smoothDeriv (smul_mem_smoothIcc c hf) hx, smoothDeriv_smul c hf,
    derivIcc_smul c (smoothDeriv_mem_smoothIcc f) hx, derivIcc_smoothDeriv hf hx]

private theorem abs_iteratedDerivIcc_two_le_norm {f : C(unitInterval, ℝ)} (hf : f ∈ SmoothIcc)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |iteratedDerivIcc 2 f x| ≤ ‖smoothDeriv (smoothDeriv f)‖ := by
  rw [← derivIcc_smoothDeriv hf hx]
  exact abs_derivIcc_le_norm_smoothDeriv (smoothDeriv_mem_smoothIcc f) hx

private theorem derivIcc_le_derivIcc_zero_of_second_deriv_nonpos {f : C(unitInterval, ℝ)}
    (hf : f ∈ SmoothIcc) (h2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, iteratedDerivIcc 2 f x ≤ 0)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    derivIcc f x ≤ derivIcc f 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hftc := integral_iteratedDerivIcc 1 hf h0 hx
  rw [iteratedDerivIcc_one, iteratedDerivIcc_one] at hftc
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..x, -iteratedDerivIcc 2 f t :=
    intervalIntegral.integral_nonneg hx.1 fun t ht ↦
      neg_nonneg.mpr (h2 t ⟨ht.1, le_trans ht.2 hx.2⟩)
  rw [intervalIntegral.integral_neg] at hint_nn
  linarith

/-- For any smooth direction $g \in V$ and admissible parameter $t \in I_g$, the curve inverse of
$E - t g$ coincides with the inverse perturbation $F_g(t, \cdot)$. -/
theorem curveInv_perturb_eq_invPerturb {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) :
    curveInv (equalityCurve - t • g) = invPerturb g t := by
  have hinv : (equalityCurve - t • g) 0 = 0 ∧ (equalityCurve - t • g) 1 = 1 ∧
      StrictMono (equalityCurve - t • g) :=
    ⟨by simp [hg.2.1], by simp [hg.2.2], strictMono_perturbCurve hg ht⟩
  ext y
  let x : unitInterval := ⟨invPerturb g t y, invPerturb_mem_Icc g t y⟩
  refine (curveInv_eq_iff hinv x y).mpr ?_
  have hsub := invPerturb_sub_smul_eq hg ht y
  have hx_eq : extendIcc g (invPerturb g t y) = g x := extendIcc_coe g x
  rw [hx_eq] at hsub
  simpa [x, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul] using hsub

/-! ### 1. Part (i): Reference Family $R_s = E - s q$ and Fibre Transfer Map $\Phi$ -/

/-- The reference slope bound $s_q := 1 / q'(0)$ associated to a reference gap $q$. -/
noncomputable def refSlopeBound (q : C(unitInterval, ℝ)) : ℝ :=
  1 / derivIcc q 0

theorem refSlopeBound_def (q : C(unitInterval, ℝ)) :
    refSlopeBound q = 1 / derivIcc q 0 := rfl

/-- Positivity $s_q > 0$ for any reference gap $q$. -/
theorem refSlopeBound_pos {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    0 < refSlopeBound q :=
  one_div_pos.mpr (refGap_deriv_zero_pos hq)

private theorem one_sub_mul_derivIcc_zero_pos {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {s : ℝ} (hs : s < refSlopeBound q) :
    0 < 1 - s * derivIcc q 0 := by
  have hq0 : 0 < derivIcc q 0 := refGap_deriv_zero_pos hq
  rw [refSlopeBound_def] at hs
  linarith [(lt_div_iff₀ hq0).mp hs]

/-- Every compact subinterval $[0, \eta]$ with $0 \le \eta < s_q$ lies inside the admissible
inverse parameter domain $I_q$. -/
theorem Icc_subset_invParamDomain_refGap {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {η : ℝ} (hη : η < refSlopeBound q) :
    Set.Icc 0 η ⊆ invParamDomain q := by
  intro s hs
  rw [mem_invParamDomain_iff]
  have hpos : 0 < 1 - η * derivIcc q 0 := one_sub_mul_derivIcc_zero_pos hq hη
  have hq0_pos : 0 < derivIcc q 0 := refGap_deriv_zero_pos hq
  refine lt_of_lt_of_le hpos ((le_minSlope_iff hq.mem_smoothDirection.1 s _).mpr fun x hx ↦ ?_)
  rw [deltaSlope_def]
  have hqx_le : derivIcc q x ≤ derivIcc q 0 :=
    derivIcc_le_derivIcc_zero_of_second_deriv_nonpos hq.mem_smoothDirection.1
      (fun z hz ↦ (hq.second_deriv_neg z hz).le) hx
  have h1 : s * derivIcc q x ≤ s * derivIcc q 0 := mul_le_mul_of_nonneg_left hqx_le hs.1
  have h2 : s * derivIcc q 0 ≤ η * derivIcc q 0 := mul_le_mul_of_nonneg_right hs.2 hq0_pos.le
  linarith

/-- Every $s \in [0, s_q)$ belongs to the inverse parameter domain $I_q$. -/
theorem mem_invParamDomain_of_mem_Ico_refSlopeBound {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) {s : ℝ} (hs : s ∈ Set.Ico 0 (refSlopeBound q)) :
    s ∈ invParamDomain q :=
  Icc_subset_invParamDomain_refGap hq hs.2 ⟨hs.1, le_rfl⟩

/-- For $s \in [0, s_q)$, the reference curve $R_s = E - s q$ belongs to $\mathcal{L}^\uparrow$. -/
theorem refCurve_mem_strictLorenzDomain {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {s : ℝ} (hs : s ∈ Set.Ico 0 (refSlopeBound q)) :
    equalityCurve - s • q ∈ StrictLorenzDomain := by
  have hq_sm : q ∈ SmoothIcc := hq.mem_smoothDirection.1
  refine mem_strictLorenzDomain_of_smooth (equalityCurve_sub_smul_refGap_mem_smoothIcc hq s)
    (by simp [hq.mem_smoothDirection.2.1]) (by simp [hq.mem_smoothDirection.2.2])
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [derivIcc_sub equalityCurve_mem_smoothIcc (smul_mem_smoothIcc s hq_sm) hx,
      derivIcc_equalityCurve hx, derivIcc_smul s hq_sm hx]
    have hqx_le : derivIcc q x ≤ derivIcc q 0 :=
      derivIcc_le_derivIcc_zero_of_second_deriv_nonpos hq_sm
        (fun z hz ↦ (hq.second_deriv_neg z hz).le) hx
    linarith [mul_le_mul_of_nonneg_left hqx_le hs.1, one_sub_mul_derivIcc_zero_pos hq hs.2]
  · rw [iteratedDerivIcc_two_sub equalityCurve_mem_smoothIcc (smul_mem_smoothIcc s hq_sm) hx,
      iteratedDerivIcc_two_equalityCurve hx, iteratedDerivIcc_two_smul s hq_sm hx]
    nlinarith [hq.second_deriv_neg x hx, hs.1]

/-- For $s \in [0, s_q)$, the reference curve $R_s = E - s q$ belongs to
$\mathcal{L}^\uparrow \cap C^\infty([0, 1])$. -/
theorem refCurve_mem_strictLorenzDomain_inter_smoothIcc {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) {s : ℝ} (hs : s ∈ Set.Ico 0 (refSlopeBound q)) :
    equalityCurve - s • q ∈ StrictLorenzDomain ∩ SmoothIcc :=
  ⟨refCurve_mem_strictLorenzDomain hq hs, equalityCurve_sub_smul_refGap_mem_smoothIcc hq s⟩

/-- For $s \in [0, s_q)$, the inverse of $R_s = E - s q$ equals $F_q(s, \cdot)$. -/
theorem curveInv_refCurve_eq_invPerturb {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {s : ℝ} (hs : s ∈ Set.Ico 0 (refSlopeBound q)) :
    curveInv (equalityCurve - s • q) = invPerturb q s :=
  curveInv_perturb_eq_invPerturb hq.mem_smoothDirection
    (mem_invParamDomain_of_mem_Ico_refSlopeBound hq hs)

/-- Normalized primal gap $d_U(E - s q) = s$ along the reference family for $s \in [0, s_q)$. -/
theorem normPrimalGap_refCurve (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {s : ℝ} (hs : s ∈ Set.Ico 0 (refSlopeBound q)) :
    normPrimalGap reps q (equalityCurve - s • q) = s := by
  have hdom : equalityCurve - s • q ∈ LorenzDomain := (refCurve_mem_strictLorenzDomain hq hs).1
  have hsm : equalityCurve - s • q ∈ SmoothIcc :=
    equalityCurve_sub_smul_refGap_mem_smoothIcc hq s
  rw [normPrimalGap_eq_normPrimalFunctional reps q hdom hsm]
  have hdir : (⟨equalityCurve - (equalityCurve - s • q),
      equalityCurve_sub_mem_smoothDirection hdom hsm⟩ : SmoothDirection) =
      s • ⟨q, hq.mem_smoothDirection⟩ := by
    apply Subtype.ext; ext x; simp
  rw [hdir, map_smul, smul_eq_mul, normPrimalFunctional_refGap hr reps hq, mul_one]

/-- The reference transfer map $\Phi(s) := d_W(E - s q)$ mapping normalized primal gaps in
$[0, s_q)$ to normalized dual gaps. -/
noncomputable def refTransferMap (reps : AffineReps r) (q : C(unitInterval, ℝ)) (s : ℝ) : ℝ :=
  normDualGap reps q (equalityCurve - s • q)

theorem refTransferMap_def (reps : AffineReps r) (q : C(unitInterval, ℝ)) (s : ℝ) :
    refTransferMap reps q s = normDualGap reps q (equalityCurve - s • q) := rfl

@[simp]
theorem refTransferMap_zero (reps : AffineReps r) (q : C(unitInterval, ℝ)) :
    refTransferMap reps q 0 = 0 := by
  simp [refTransferMap]

/-- Nonnegativity $\Phi(s) \ge 0$ for $s \in [0, s_q)$. -/
theorem refTransferMap_nonneg (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {s : ℝ} (hs : s ∈ Set.Ico 0 (refSlopeBound q)) :
    0 ≤ refTransferMap reps q s :=
  normDualGap_nonneg hr reps hq (refCurve_mem_strictLorenzDomain hq hs)

/-- Smooth dual-functional formula $\Phi(s) = m(F_q(s, \cdot) - E)$ for $s \in [0, s_q)$. -/
theorem refTransferMap_eq_normDualFunctional (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {s : ℝ} (hs : s ∈ Set.Ico 0 (refSlopeBound q)) :
    refTransferMap reps q s =
      normDualFunctional reps q ⟨invPerturb q s - equalityCurve,
        invPerturb_sub_equalityCurve_mem_smoothDirection hq.mem_smoothDirection
          (mem_invParamDomain_of_mem_Ico_refSlopeBound hq hs)⟩ := by
  have hRs : equalityCurve - s • q ∈ StrictLorenzDomain := refCurve_mem_strictLorenzDomain hq hs
  have hinv_eq : curveInv (equalityCurve - s • q) = invPerturb q s :=
    curveInv_refCurve_eq_invPerturb hq hs
  have hinv_sm : curveInv (equalityCurve - s • q) ∈ SmoothIcc := by
    rw [hinv_eq]
    exact invPerturb_mem_smoothIcc hq.mem_smoothDirection
      (mem_invParamDomain_of_mem_Ico_refSlopeBound hq hs)
  rw [refTransferMap_def, normDualGap_eq_normDualFunctional reps q hRs hinv_sm]
  exact congrArg (normDualFunctional reps q)
    (Subtype.ext (congrArg (· - equalityCurve) hinv_eq))

/-- All-curve fibre transfer identity: for every $L \in \mathcal{L}^\uparrow$ with
$d_U(L) < s_q$, the normalized dual gap satisfies $d_W(L) = \Phi(d_U(L))$. -/
theorem normDualGap_eq_refTransferMap (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {L : C(unitInterval, ℝ)}
    (hL : L ∈ StrictLorenzDomain) (hgap : normPrimalGap reps q L < refSlopeBound q) :
    normDualGap reps q L = refTransferMap reps q (normPrimalGap reps q L) := by
  let s := normPrimalGap reps q L
  have hs : s ∈ Set.Ico 0 (refSlopeBound q) := ⟨normPrimalGap_nonneg hr reps hq hL.1, hgap⟩
  have hRs : equalityCurve - s • q ∈ StrictLorenzDomain := refCurve_mem_strictLorenzDomain hq hs
  have hdU : normPrimalGap reps q L = normPrimalGap reps q (equalityCurve - s • q) :=
    (normPrimalGap_refCurve hr reps hq hs).symm
  exact (normPrimalGap_eq_iff_normDualGap_eq hr reps hq hL hRs).mp hdU

/-- Strict monotonicity of the transfer map $\Phi$ on $[0, s_q)$. -/
theorem strictMonoOn_refTransferMap (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    StrictMonoOn (refTransferMap reps q) (Set.Ico 0 (refSlopeBound q)) := by
  intro s hs t ht hst
  have hRs : equalityCurve - s • q ∈ StrictLorenzDomain := refCurve_mem_strictLorenzDomain hq hs
  have hRt : equalityCurve - t • q ∈ StrictLorenzDomain := refCurve_mem_strictLorenzDomain hq ht
  have hdU_lt :
      normPrimalGap reps q (equalityCurve - s • q) <
        normPrimalGap reps q (equalityCurve - t • q) := by
    rwa [normPrimalGap_refCurve hr reps hq hs, normPrimalGap_refCurve hr reps hq ht]
  exact (normPrimalGap_lt_iff_normDualGap_lt hr reps hq hRs hRt).mp hdU_lt

/-- Continuity of the transfer map $\Phi$ on $[0, s_q)$. -/
theorem continuousOn_refTransferMap (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    ContinuousOn (refTransferMap reps q) (Set.Ico 0 (refSlopeBound q)) := by
  have hcurve_cont : Continuous (fun s : ℝ ↦ equalityCurve - s • q) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hdW_cont : ContinuousOn (normDualGap reps q) StrictLorenzDomain := by
    have hdef_cont : ContinuousOn (dualDeficiency reps) StrictLorenzDomain :=
      continuousOn_const.sub (continuousOn_primalDualRep_strictLorenzDomain reps)
    exact hdef_cont.div_const (dualScale reps q)
  exact hdW_cont.comp hcurve_cont.continuousOn fun _ hs ↦ refCurve_mem_strictLorenzDomain hq hs

/-! ### 2. Part (ii): Exact Scalar Inverse Expansions and Remainder Bounds -/

/-- The scalar bilinear compatibility coefficient $c := 2\,m(q q')$ associated to $(U, W_Y)$ and
reference direction $q \in V$ (defaulting to $0$ outside $V$). -/
noncomputable def bilinearCoeff (reps : AffineReps r) (q : C(unitInterval, ℝ)) : ℝ :=
  @dite _ (q ∈ SmoothDirection) (Classical.propDecidable _)
    (fun hq ↦
      2 * normDualFunctional reps q
        ⟨q * smoothDeriv q, mul_mem_smoothDirection hq (smoothDeriv_mem_smoothIcc q)⟩)
    (fun _ ↦ 0)

theorem bilinearCoeff_def (reps : AffineReps r) (q : C(unitInterval, ℝ)) :
    bilinearCoeff reps q =
      @dite _ (q ∈ SmoothDirection) (Classical.propDecidable _)
        (fun hq ↦
          2 * normDualFunctional reps q
            ⟨q * smoothDeriv q, mul_mem_smoothDirection hq (smoothDeriv_mem_smoothIcc q)⟩)
        (fun _ ↦ 0) := rfl

@[simp, grind =]
theorem bilinearCoeff_of_mem_smoothDirection (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : q ∈ SmoothDirection) :
    bilinearCoeff reps q =
      2 * normDualFunctional reps q
        ⟨q * smoothDeriv q, mul_mem_smoothDirection hq (smoothDeriv_mem_smoothIcc q)⟩ :=
  dite_eq_left_of_eq_true (eq_true hq)

/-- The scalar remainder $r_g(t) := m(R_g(t, \cdot))$ obtained by applying the normalized dual
functional $m$ to the spatial inverse remainder $R_g(t, \cdot) \in V$ (defaulting to $0$ outside
$V \times I_g$). -/
noncomputable def dualScalarRemainder (reps : AffineReps r) (q g : C(unitInterval, ℝ))
    (t : ℝ) : ℝ :=
  @dite _ (g ∈ SmoothDirection ∧ t ∈ invParamDomain g) (Classical.propDecidable _)
    (fun h ↦ normDualFunctional reps q ⟨invRemainder g t, invRemainder_mem_smoothDirection h.1 h.2⟩)
    (fun _ ↦ 0)

theorem dualScalarRemainder_def (reps : AffineReps r) (q g : C(unitInterval, ℝ)) (t : ℝ) :
    dualScalarRemainder reps q g t =
      @dite _ (g ∈ SmoothDirection ∧ t ∈ invParamDomain g) (Classical.propDecidable _)
        (fun h ↦
          normDualFunctional reps q ⟨invRemainder g t, invRemainder_mem_smoothDirection h.1 h.2⟩)
        (fun _ ↦ 0) := rfl

theorem dualScalarRemainder_of_mem (reps : AffineReps r) (q : C(unitInterval, ℝ))
    {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection) {t : ℝ} (ht : t ∈ invParamDomain g) :
    dualScalarRemainder reps q g t =
      normDualFunctional reps q ⟨invRemainder g t, invRemainder_mem_smoothDirection hg ht⟩ :=
  dite_eq_left_of_eq_true (eq_true ⟨hg, ht⟩)

/-- Exact second-order scalar expansion of $m(F_g(t, \cdot) - E)$ for $g \in V$ and $t \in I_g$:
$m(F_g(t, \cdot) - E) = t\,m(g) + t^2\,m(g g') + r_g(t)$. -/
theorem scalar_inverse_expansion (reps : AffineReps r) (q : C(unitInterval, ℝ))
    {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection) {t : ℝ} (ht : t ∈ invParamDomain g) :
    normDualFunctional reps q
        ⟨invPerturb g t - equalityCurve,
          invPerturb_sub_equalityCurve_mem_smoothDirection hg ht⟩ =
      t * normDualFunctional reps q ⟨g, hg⟩ +
        t ^ 2 * normDualFunctional reps q
          ⟨g * smoothDeriv g, mul_mem_smoothDirection hg (smoothDeriv_mem_smoothIcc g)⟩ +
        dualScalarRemainder reps q g t := by
  have hgg' : g * smoothDeriv g ∈ SmoothDirection :=
    mul_mem_smoothDirection hg (smoothDeriv_mem_smoothIcc g)
  have hrem : invRemainder g t ∈ SmoothDirection := invRemainder_mem_smoothDirection hg ht
  have hdecomp :
      (⟨invPerturb g t - equalityCurve,
          invPerturb_sub_equalityCurve_mem_smoothDirection hg ht⟩ : SmoothDirection) =
        t • ⟨g, hg⟩ + t ^ 2 • ⟨g * smoothDeriv g, hgg'⟩ + ⟨invRemainder g t, hrem⟩ := by
    apply Subtype.ext
    have htay := invPerturb_eq_taylor g t
    ext y
    have hy := congrArg (fun f : C(unitInterval, ℝ) ↦ f y) htay
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ContinuousMap.sub_apply,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at hy ⊢
    linarith
  rw [hdecomp, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    dualScalarRemainder_of_mem reps q hg ht]

/-- **Lemma 2 scalar remainder bound** (`\label{eq:inverse-scalar-remainder}`, lines 1877–1881):
for any compact convex parameter set $K \subseteq I_g$ with $0 \in K$ and every $t \in K$,
$\max\{|T(R_g(t, \cdot))|, |m(R_g(t, \cdot))|\} \le C_q\,C(g, K)\,|t|^3$. -/
theorem max_abs_normFunctionals_invRemainder_le_of_isCompact
    (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) {K : Set ℝ} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (h0 : (0 : ℝ) ∈ K) (hK_sub : K ⊆ invParamDomain g) {t : ℝ} (ht : t ∈ K) :
    max |normPrimalFunctional reps q ⟨invRemainder g t,
          invRemainder_mem_smoothDirection hg (hK_sub ht)⟩|
        |normDualFunctional reps q ⟨invRemainder g t,
          invRemainder_mem_smoothDirection hg (hK_sub ht)⟩| ≤
      refScaleConst q * invRemainderConst g K * |t| ^ 3 := by
  let R : SmoothDirection := ⟨invRemainder g t, invRemainder_mem_smoothDirection hg (hK_sub ht)⟩
  have hmax := max_abs_normFunctionals_le hr reps hq R
  calc max |normPrimalFunctional reps q R| |normDualFunctional reps q R|
      ≤ refScaleConst q * ‖smoothDeriv (invRemainder g t)‖ := le_trans hmax.1 hmax.2
    _ ≤ refScaleConst q * (invRemainderConst g K * |t| ^ 3) :=
        mul_le_mul_of_nonneg_left
          (norm_smoothDeriv_invRemainder_le_of_isCompact hg hK_comp hK_conv h0 hK_sub ht)
          (refScaleConst_pos hq).le
    _ = refScaleConst q * invRemainderConst g K * |t| ^ 3 := by ring

/-- **Lemma 2 scalar remainder bound on $[a, b]$** (`\label{eq:inverse-scalar-remainder}`,
lines 1863–1881): for any compact interval $K = [a, b] \subseteq I_g$ with $a \le 0 \le b$ and
every $t \in [a, b]$,
$\max\{|T(R_g(t, \cdot))|, |m(R_g(t, \cdot))|\} \le C_q\,C(g, [a, b])\,|t|^3$. -/
theorem max_abs_normFunctionals_invRemainder_le
    (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hsub : Set.Icc a b ⊆ invParamDomain g) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    max |normPrimalFunctional reps q ⟨invRemainder g t,
          invRemainder_mem_smoothDirection hg (hsub ht)⟩|
        |normDualFunctional reps q ⟨invRemainder g t,
          invRemainder_mem_smoothDirection hg (hsub ht)⟩| ≤
      refScaleConst q * invRemainderConst g (Set.Icc a b) * |t| ^ 3 :=
  max_abs_normFunctionals_invRemainder_le_of_isCompact hr reps hq hg
    isCompact_Icc (convex_Icc a b) ⟨ha, hb⟩ hsub ht

/-- **Lemma 2 symmetric-interval scalar remainder bound** (`\label{eq:inverse-scalar-remainder}`,
lines 1882–1884): if $\rho > 0$ and $\rho \|g'\|_\infty < 1$, then uniformly for $|t| \le \rho$,
$\max\{|T(R_g(t, \cdot))|, |m(R_g(t, \cdot))|\} \le C_q\,C(g, \rho)\,|t|^3$. -/
theorem max_abs_normFunctionals_invRemainder_le_symm
    (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ : ρ * ‖smoothDeriv g‖ < 1)
    {t : ℝ} (ht : |t| ≤ ρ) :
    max |normPrimalFunctional reps q ⟨invRemainder g t,
          invRemainder_mem_smoothDirection hg
            (Icc_subset_invParamDomain_of_mul_norm_lt_one hg hρ (abs_le.mp ht))⟩|
        |normDualFunctional reps q ⟨invRemainder g t,
          invRemainder_mem_smoothDirection hg
            (Icc_subset_invParamDomain_of_mul_norm_lt_one hg hρ (abs_le.mp ht))⟩| ≤
      refScaleConst q * invRemainderConstSymm g ρ * |t| ^ 3 := by
  rw [invRemainderConstSymm_def]
  exact max_abs_normFunctionals_invRemainder_le hr reps hq hg
    (neg_nonpos.mpr hρ_pos.le) hρ_pos.le
    (Icc_subset_invParamDomain_of_mul_norm_lt_one hg hρ) (abs_le.mp ht)

/-- Cubic scalar remainder bound $|r_g(t)| \le C_q\,C(g, [0, \rho])\,t^3$ for $0 \le t \le \rho$
when $[0, \rho] \subseteq I_g$. -/
theorem abs_dualScalarRemainder_le (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) {ρ : ℝ} (hρ : 0 ≤ ρ) (hsub : Set.Icc 0 ρ ⊆ invParamDomain g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 ρ) :
    |dualScalarRemainder reps q g t| ≤
      refScaleConst q * invRemainderConst g (Set.Icc 0 ρ) * t ^ 3 := by
  rw [dualScalarRemainder_of_mem reps q hg (hsub ht)]
  have hmax := max_abs_normFunctionals_invRemainder_le hr reps hq hg le_rfl hρ hsub ht
  simpa [abs_of_nonneg ht.1] using le_trans (le_max_right _ _) hmax

/-- Second-order expansion of the transfer map: $\Phi(s) = s + \frac{c}{2} s^2 + r_q(s)$ for all
$s \in [0, s_q)$. -/
theorem refTransferMap_second_order (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {s : ℝ} (hs : s ∈ Set.Ico 0 (refSlopeBound q)) :
    refTransferMap reps q s =
      s + (bilinearCoeff reps q / 2) * s ^ 2 + dualScalarRemainder reps q q s := by
  have hs_dom : s ∈ invParamDomain q := mem_invParamDomain_of_mem_Ico_refSlopeBound hq hs
  rw [refTransferMap_eq_normDualFunctional reps hq hs,
    scalar_inverse_expansion reps q hq.mem_smoothDirection hs_dom,
    normDualFunctional_refGap hr reps hq,
    bilinearCoeff_of_mem_smoothDirection reps hq.mem_smoothDirection]
  ring

/-- Cubic bound on the reference transfer remainder $|r_q(s)| \le C_q\,C(q, [0, \eta])\,s^3$ for
$0 \le s \le \eta < s_q$. -/
theorem abs_dualScalarRemainder_refGap_le (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {η : ℝ} (hη_nonneg : 0 ≤ η) (hη_lt : η < refSlopeBound q)
    {s : ℝ} (hs : s ∈ Set.Icc 0 η) :
    |dualScalarRemainder reps q q s| ≤
      refScaleConst q * invRemainderConst q (Set.Icc 0 η) * s ^ 3 :=
  abs_dualScalarRemainder_le hr reps hq hq.mem_smoothDirection hη_nonneg
    (Icc_subset_invParamDomain_refGap hq hη_lt) hs

/-! ### 3. Parts (iii)–(vii): Concave Cone, Coefficient Comparison, and Bilinear Identity -/

/-- The cone $V_{\mathrm{conc}} := \{g \in V : \forall x \in [0, 1],\; g''(x) < 0\}$ of uniformly
strictly concave smooth endpoint-vanishing directions. -/
def ConcaveSmoothDirection : Set C(unitInterval, ℝ) :=
  {g : C(unitInterval, ℝ) |
    g ∈ SmoothDirection ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, iteratedDerivIcc 2 g x < 0}

theorem concaveSmoothDirection_def :
    ConcaveSmoothDirection =
      {g : C(unitInterval, ℝ) |
        g ∈ SmoothDirection ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, iteratedDerivIcc 2 g x < 0} := rfl

@[simp, grind =]
theorem mem_concaveSmoothDirection_iff (g : C(unitInterval, ℝ)) :
    g ∈ ConcaveSmoothDirection ↔
      g ∈ SmoothDirection ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, iteratedDerivIcc 2 g x < 0 := Iff.rfl

/-- Equivalence of membership in $V_{\mathrm{conc}}$ with positivity of the minimum negative second
derivative $\gamma_g = \inf_{x \in [0, 1]}(-g''(x)) > 0$. -/
theorem mem_concaveSmoothDirection_iff_sInf_pos (g : C(unitInterval, ℝ)) :
    g ∈ ConcaveSmoothDirection ↔
      g ∈ SmoothDirection ∧ 0 < sInf ((fun x ↦ -iteratedDerivIcc 2 g x) '' Set.Icc 0 1) := by
  refine and_congr_right fun hg ↦ ⟨fun hneg ↦ ?_, fun hpos x hx ↦ ?_⟩
  · have hcont := (continuousOn_iteratedDerivIcc 2 hg.1).neg
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hcont
    refine lt_of_lt_of_le (neg_pos.mpr (hneg x₀ hx₀_mem))
      (le_csInf ⟨-iteratedDerivIcc 2 g 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_)
    rintro _ ⟨x, hx, rfl⟩; exact hx₀_min hx
  · have hbdd := isCompact_Icc.bddBelow_image (continuousOn_iteratedDerivIcc 2 hg.1).neg
    linarith [lt_of_lt_of_le hpos (csInf_le hbdd ⟨x, hx, rfl⟩)]

/-- Every reference gap $q$ belongs to $V_{\mathrm{conc}}$. -/
theorem refGap_mem_concaveSmoothDirection {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    q ∈ ConcaveSmoothDirection :=
  ⟨hq.mem_smoothDirection, hq.second_deriv_neg⟩

/-- Strict positivity $T(g) > 0$ of the normalized primal functional on $V_{\mathrm{conc}}$. -/
theorem normPrimalFunctional_pos_of_mem_concaveSmoothDirection (hr : IsLorenzPreferenceRel r)
    (reps : AffineReps r) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {g : C(unitInterval, ℝ)} (hg : g ∈ ConcaveSmoothDirection) :
    0 < normPrimalFunctional reps q ⟨g, hg.1⟩ := by
  let ratio : ℝ → ℝ := fun x ↦ (-iteratedDerivIcc 2 g x) / (-iteratedDerivIcc 2 q x)
  have hratio_cont : ContinuousOn ratio (Set.Icc 0 1) :=
    (continuousOn_iteratedDerivIcc 2 hg.1.1).neg.div
      (continuousOn_iteratedDerivIcc 2 hq.mem_smoothDirection.1).neg
      fun x hx ↦ (neg_pos.mpr (hq.second_deriv_neg x hx)).ne'
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hratio_cont
  let lam : ℝ := ratio x₀
  have hlam_pos : 0 < lam :=
    div_pos (neg_pos.mpr (hg.2 x₀ hx₀_mem)) (neg_pos.mpr (hq.second_deriv_neg x₀ hx₀_mem))
  let w : C(unitInterval, ℝ) := g - lam • q
  have hw_dir : w ∈ SmoothDirection := SmoothDirection.sub_mem hg.1
    (SmoothDirection.smul_mem lam hq.mem_smoothDirection)
  have hw_conc : ConcaveOn ℝ (Set.Icc 0 1) (extendIcc w) := by
    refine concaveOn_extendIcc_of_second_deriv_nonpos hw_dir.1 fun x hx ↦ ?_
    have hq_pos : 0 < -iteratedDerivIcc 2 q x := neg_pos.mpr (hq.second_deriv_neg x hx)
    have hle : lam ≤ (-iteratedDerivIcc 2 g x) / (-iteratedDerivIcc 2 q x) := hx₀_min hx
    have hmul := (le_div_iff₀ hq_pos).mp hle
    rw [iteratedDerivIcc_two_sub hg.1.1 (smul_mem_smoothIcc lam hq.mem_smoothDirection.1) hx,
      iteratedDerivIcc_two_smul lam hq.mem_smoothDirection.1 hx]
    linarith
  have hw_nonneg : ∀ x : unitInterval, 0 ≤ w x := fun x ↦ by
    have hcomb := hw_conc.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (sub_nonneg.mpr x.2.2) x.2.1 (sub_add_cancel 1 (x : ℝ))
    have hpt : (1 - (x : ℝ)) • (0 : ℝ) + (x : ℝ) • (1 : ℝ) = (x : ℝ) := by simp [smul_eq_mul]
    rw [hpt, extendIcc_coe, extendIcc_of_le_zero _ le_rfl, extendIcc_of_one_le _ le_rfl,
      hw_dir.2.1, hw_dir.2.2, smul_zero, smul_zero, add_zero] at hcomb
    exact hcomb
  have hT_w : 0 ≤ normPrimalFunctional reps q ⟨w, hw_dir⟩ :=
    normPrimalFunctional_nonneg hr reps hq hw_nonneg
  have hw_eq : (⟨w, hw_dir⟩ : SmoothDirection) =
      ⟨g, hg.1⟩ - lam • ⟨q, hq.mem_smoothDirection⟩ := rfl
  rw [hw_eq, map_sub, map_smul, smul_eq_mul, normPrimalFunctional_refGap hr reps hq,
    mul_one] at hT_w
  linarith

/-- Admissibility condition $0 < \rho < \frac{1}{\max\{g'(0),\, q'(0) T(g)\}}$ for a comparison
radius $\rho$ associated to $g \in V_{\mathrm{conc}}$. -/
def IsComparisonRadius (reps : AffineReps r) (q g : C(unitInterval, ℝ)) (ρ : ℝ) : Prop :=
  @dite _ (g ∈ SmoothDirection) (Classical.propDecidable _)
    (fun hg ↦
      0 < ρ ∧ ρ < 1 / max (derivIcc g 0) (derivIcc q 0 * normPrimalFunctional reps q ⟨g, hg⟩))
    (fun _ ↦ False)

theorem isComparisonRadius_of_mem (reps : AffineReps r) (q : C(unitInterval, ℝ))
    {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection) (ρ : ℝ) :
    IsComparisonRadius reps q g ρ ↔
      0 < ρ ∧ ρ < 1 / max (derivIcc g 0) (derivIcc q 0 * normPrimalFunctional reps q ⟨g, hg⟩) :=
  (dite_eq_left_of_eq_true (eq_true hg)).to_iff

/-- Existence of an admissible comparison radius $\rho > 0$ for every $g \in V_{\mathrm{conc}}$. -/
theorem exists_comparisonRadius (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {g : C(unitInterval, ℝ)} (hg : g ∈ ConcaveSmoothDirection) :
    ∃ ρ : ℝ, IsComparisonRadius reps q g ρ := by
  have hTg : 0 < normPrimalFunctional reps q ⟨g, hg.1⟩ :=
    normPrimalFunctional_pos_of_mem_concaveSmoothDirection hr reps hq hg
  have hM_pos :
      0 < max (derivIcc g 0) (derivIcc q 0 * normPrimalFunctional reps q ⟨g, hg.1⟩) :=
    lt_of_lt_of_le (mul_pos (refGap_deriv_zero_pos hq) hTg) (le_max_right _ _)
  let M := max (derivIcc g 0) (derivIcc q 0 * normPrimalFunctional reps q ⟨g, hg.1⟩)
  refine ⟨1 / (2 * M), (isComparisonRadius_of_mem reps q hg.1 _).mpr ⟨by positivity, ?_⟩⟩
  rw [one_div_lt_one_div (by positivity) hM_pos]
  linarith

private theorem comparisonRadius_bounds (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {g : C(unitInterval, ℝ)} (hg : g ∈ ConcaveSmoothDirection)
    {ρ : ℝ} (hρ : IsComparisonRadius reps q g ρ) :
    0 < ρ ∧ ρ * derivIcc g 0 < 1 ∧
      ρ * normPrimalFunctional reps q ⟨g, hg.1⟩ < refSlopeBound q := by
  obtain ⟨hρ_pos, hρ_lt⟩ := (isComparisonRadius_of_mem reps q hg.1 ρ).mp hρ
  have hTg : 0 < normPrimalFunctional reps q ⟨g, hg.1⟩ :=
    normPrimalFunctional_pos_of_mem_concaveSmoothDirection hr reps hq hg
  have hq0 : 0 < derivIcc q 0 := refGap_deriv_zero_pos hq
  let M := max (derivIcc g 0) (derivIcc q 0 * normPrimalFunctional reps q ⟨g, hg.1⟩)
  have hM_pos : 0 < M := lt_of_lt_of_le (mul_pos hq0 hTg) (le_max_right _ _)
  have hρM : ρ * M < 1 := (lt_div_iff₀ hM_pos).mp hρ_lt
  have h1 : ρ * derivIcc g 0 < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) hρ_pos.le) hρM
  have h2 : ρ * (derivIcc q 0 * normPrimalFunctional reps q ⟨g, hg.1⟩) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) hρ_pos.le) hρM
  refine ⟨hρ_pos, h1, ?_⟩
  rw [refSlopeBound_def, lt_div_iff₀ hq0]
  linarith

/-- Inclusion of $[0, \rho]$ in $I_g$ and $[0, \rho\,T(g)]$ in $I_q$ for any comparison radius
$\rho$ of $g \in V_{\mathrm{conc}}$. -/
theorem Icc_subset_invParamDomain_of_comparisonRadius (hr : IsLorenzPreferenceRel r)
    (reps : AffineReps r) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {g : C(unitInterval, ℝ)} (hg : g ∈ ConcaveSmoothDirection)
    {ρ : ℝ} (hρ : IsComparisonRadius reps q g ρ) :
    Set.Icc 0 ρ ⊆ invParamDomain g ∧
      Set.Icc 0 (ρ * normPrimalFunctional reps q ⟨g, hg.1⟩) ⊆ invParamDomain q := by
  obtain ⟨hρ_pos, hρg0, hρTg⟩ := comparisonRadius_bounds hr reps hq hg hρ
  refine ⟨fun u hu ↦ ?_, Icc_subset_invParamDomain_refGap hq hρTg⟩
  rw [mem_invParamDomain_iff]
  have hpos : 0 < 1 - u * derivIcc g 0 := by
    rcases le_or_gt (derivIcc g 0) 0 with hg0_le | hg0_pos
    · nlinarith [hu.1]
    · linarith [mul_le_mul_of_nonneg_right hu.2 hg0_pos.le]
  refine lt_of_lt_of_le hpos ((le_minSlope_iff hg.1.1 u _).mpr fun x hx ↦ ?_)
  rw [deltaSlope_def]
  have hgx_le : derivIcc g x ≤ derivIcc g 0 :=
    derivIcc_le_derivIcc_zero_of_second_deriv_nonpos hg.1.1
      (fun z hz ↦ (hg.2 z hz).le) hx
  linarith [mul_le_mul_of_nonneg_left hgx_le hu.1]

/-- For $g \in V_{\mathrm{conc}}$, comparison radius $\rho$, and $t \in [0, \rho]$, the perturbed
curve $E - t g$ lies in $\mathcal{L}^\uparrow \cap C^\infty([0, 1])$. -/
theorem perturb_mem_strictLorenzDomain_of_comparisonRadius (hr : IsLorenzPreferenceRel r)
    (reps : AffineReps r) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {g : C(unitInterval, ℝ)} (hg : g ∈ ConcaveSmoothDirection)
    {ρ : ℝ} (hρ : IsComparisonRadius reps q g ρ) {t : ℝ} (ht : t ∈ Set.Icc 0 ρ) :
    equalityCurve - t • g ∈ StrictLorenzDomain ∩ SmoothIcc := by
  have ht_dom : t ∈ invParamDomain g :=
    (Icc_subset_invParamDomain_of_comparisonRadius hr reps hq hg hρ).1 ht
  have hsm : equalityCurve - t • g ∈ SmoothIcc :=
    sub_mem_smoothIcc equalityCurve_mem_smoothIcc (smul_mem_smoothIcc t hg.1.1)
  refine ⟨mem_strictLorenzDomain_of_smooth hsm
    (by simp [hg.1.2.1]) (by simp [hg.1.2.2]) (fun x hx ↦ ?_) (fun x hx ↦ ?_), hsm⟩
  · rw [derivIcc_sub equalityCurve_mem_smoothIcc (smul_mem_smoothIcc t hg.1.1) hx,
      derivIcc_equalityCurve hx, derivIcc_smul t hg.1.1 hx, ← deltaSlope_def]
    exact deltaSlope_pos hg.1.1 ht_dom hx
  · rw [iteratedDerivIcc_two_sub equalityCurve_mem_smoothIcc (smul_mem_smoothIcc t hg.1.1) hx,
      iteratedDerivIcc_two_equalityCurve hx, iteratedDerivIcc_two_smul t hg.1.1 hx]
    nlinarith [hg.2 x hx, ht.1]

/-- Normalized primal gap $d_U(E - t g) = t\,T(g)$ for $g \in V_{\mathrm{conc}}$ and
$t \in [0, \rho]$. -/
theorem normPrimalGap_perturb_of_comparisonRadius (hr : IsLorenzPreferenceRel r)
    (reps : AffineReps r) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {g : C(unitInterval, ℝ)} (hg : g ∈ ConcaveSmoothDirection)
    {ρ : ℝ} (hρ : IsComparisonRadius reps q g ρ) {t : ℝ} (ht : t ∈ Set.Icc 0 ρ) :
    normPrimalGap reps q (equalityCurve - t • g) =
      t * normPrimalFunctional reps q ⟨g, hg.1⟩ := by
  obtain ⟨hstrict, hsm⟩ := perturb_mem_strictLorenzDomain_of_comparisonRadius hr reps hq hg hρ ht
  rw [normPrimalGap_eq_normPrimalFunctional reps q hstrict.1 hsm]
  have hdir : (⟨equalityCurve - (equalityCurve - t • g),
      equalityCurve_sub_mem_smoothDirection hstrict.1 hsm⟩ : SmoothDirection) =
      t • ⟨g, hg.1⟩ := by
    apply Subtype.ext; ext x; simp
  rw [hdir, map_smul, smul_eq_mul]

/-- Exact comparison of second-order variations along $E - t g$ and $R_{t T(g)}$ for
$g \in V_{\mathrm{conc}}$ and $t \in [0, \rho]$. -/
theorem comparison_of_variations (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {g : C(unitInterval, ℝ)} (hg : g ∈ ConcaveSmoothDirection)
    {ρ : ℝ} (hρ : IsComparisonRadius reps q g ρ) {t : ℝ} (ht : t ∈ Set.Icc 0 ρ) :
    t * normDualFunctional reps q ⟨g, hg.1⟩ +
        t ^ 2 * normDualFunctional reps q
          ⟨g * smoothDeriv g, mul_mem_smoothDirection hg.1 (smoothDeriv_mem_smoothIcc g)⟩ +
        dualScalarRemainder reps q g t =
      t * normPrimalFunctional reps q ⟨g, hg.1⟩ +
        (bilinearCoeff reps q / 2) * t ^ 2 * (normPrimalFunctional reps q ⟨g, hg.1⟩) ^ 2 +
        dualScalarRemainder reps q q (t * normPrimalFunctional reps q ⟨g, hg.1⟩) := by
  obtain ⟨_, _, hρTg⟩ := comparisonRadius_bounds hr reps hq hg hρ
  have hTg_pos : 0 < normPrimalFunctional reps q ⟨g, hg.1⟩ :=
    normPrimalFunctional_pos_of_mem_concaveSmoothDirection hr reps hq hg
  have ht_dom : t ∈ invParamDomain g :=
    (Icc_subset_invParamDomain_of_comparisonRadius hr reps hq hg hρ).1 ht
  obtain ⟨hL_strict, _⟩ := perturb_mem_strictLorenzDomain_of_comparisonRadius hr reps hq hg hρ ht
  have hdU_eq : normPrimalGap reps q (equalityCurve - t • g) =
      t * normPrimalFunctional reps q ⟨g, hg.1⟩ :=
    normPrimalGap_perturb_of_comparisonRadius hr reps hq hg hρ ht
  have hs_Ico : t * normPrimalFunctional reps q ⟨g, hg.1⟩ ∈ Set.Ico 0 (refSlopeBound q) :=
    ⟨mul_nonneg ht.1 hTg_pos.le,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht.2 hTg_pos.le) hρTg⟩
  have hinv_eq : curveInv (equalityCurve - t • g) = invPerturb g t :=
    curveInv_perturb_eq_invPerturb hg.1 ht_dom
  have hinv_sm : curveInv (equalityCurve - t • g) ∈ SmoothIcc := by
    rw [hinv_eq]; exact invPerturb_mem_smoothIcc hg.1 ht_dom
  have hdW_lhs :
      normDualGap reps q (equalityCurve - t • g) =
        normDualFunctional reps q
          ⟨invPerturb g t - equalityCurve,
            invPerturb_sub_equalityCurve_mem_smoothDirection hg.1 ht_dom⟩ := by
    rw [normDualGap_eq_normDualFunctional reps q hL_strict hinv_sm]
    exact congrArg (normDualFunctional reps q)
      (Subtype.ext (congrArg (· - equalityCurve) hinv_eq))
  have hdW_rhs :
      normDualGap reps q (equalityCurve - t • g) =
        refTransferMap reps q (t * normPrimalFunctional reps q ⟨g, hg.1⟩) := by
    rw [← hdU_eq]
    exact normDualGap_eq_refTransferMap hr reps hq hL_strict (hdU_eq ▸ hs_Ico.2)
  rw [← scalar_inverse_expansion reps q hg.1 ht_dom, ← hdW_lhs, hdW_rhs,
    refTransferMap_second_order hr reps hq hs_Ico]
  ring

/-- The uniform comparison remainder constant
$C_{\mathrm{comp}}(g, \rho) := C_q\bigl(C(g, [0, \rho]) + T(g)^3 C(q, [0, \rho T(g)])\bigr)$
for $g \in V$ (defaulting to $0$ outside $V$). -/
noncomputable def compRemainderConst (reps : AffineReps r) (q g : C(unitInterval, ℝ))
    (ρ : ℝ) : ℝ :=
  @dite _ (g ∈ SmoothDirection) (Classical.propDecidable _)
    (fun hg ↦
      let Tg := normPrimalFunctional reps q ⟨g, hg⟩
      refScaleConst q *
        (invRemainderConst g (Set.Icc 0 ρ) + Tg ^ 3 * invRemainderConst q (Set.Icc 0 (ρ * Tg))))
    (fun _ ↦ 0)

theorem compRemainderConst_of_mem (reps : AffineReps r) (q : C(unitInterval, ℝ))
    {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection) (ρ : ℝ) :
    compRemainderConst reps q g ρ =
      refScaleConst q *
        (invRemainderConst g (Set.Icc 0 ρ) +
          (normPrimalFunctional reps q ⟨g, hg⟩) ^ 3 *
            invRemainderConst q
              (Set.Icc 0 (ρ * normPrimalFunctional reps q ⟨g, hg⟩))) :=
  dite_eq_left_of_eq_true (eq_true hg)

/-- First-variation comparison inequality
$|\alpha_g + t \beta_g| \le t^2 C_{\mathrm{comp}}(g, \rho)$ for $0 < t \le \rho$, where
$\alpha_g = m(g) - T(g)$ and $\beta_g = m(g g') - \frac{c}{2} T(g)^2$. -/
theorem first_variation_comparison (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {g : C(unitInterval, ℝ)} (hg : g ∈ ConcaveSmoothDirection)
    {ρ : ℝ} (hρ : IsComparisonRadius reps q g ρ) {t : ℝ} (ht : t ∈ Set.Ioc 0 ρ) :
    |(normDualFunctional reps q ⟨g, hg.1⟩ - normPrimalFunctional reps q ⟨g, hg.1⟩) +
        t * (normDualFunctional reps q
              ⟨g * smoothDeriv g, mul_mem_smoothDirection hg.1 (smoothDeriv_mem_smoothIcc g)⟩ -
            (bilinearCoeff reps q / 2) * (normPrimalFunctional reps q ⟨g, hg.1⟩) ^ 2)| ≤
      t ^ 2 * compRemainderConst reps q g ρ := by
  obtain ⟨hρ_pos, _, hρTg⟩ := comparisonRadius_bounds hr reps hq hg hρ
  obtain ⟨hsub_g, _⟩ := Icc_subset_invParamDomain_of_comparisonRadius hr reps hq hg hρ
  have hTg_pos : 0 < normPrimalFunctional reps q ⟨g, hg.1⟩ :=
    normPrimalFunctional_pos_of_mem_concaveSmoothDirection hr reps hq hg
  let Tg := normPrimalFunctional reps q ⟨g, hg.1⟩
  let α := normDualFunctional reps q ⟨g, hg.1⟩ - Tg
  let β := normDualFunctional reps q
    ⟨g * smoothDeriv g, mul_mem_smoothDirection hg.1 (smoothDeriv_mem_smoothIcc g)⟩ -
    (bilinearCoeff reps q / 2) * Tg ^ 2
  have ht_Icc : t ∈ Set.Icc 0 ρ := ⟨ht.1.le, ht.2⟩
  have hcomp := comparison_of_variations hr reps hq hg hρ ht_Icc
  have hexact : t * α + t ^ 2 * β =
      dualScalarRemainder reps q q (t * Tg) - dualScalarRemainder reps q g t := by
    dsimp [α, β, Tg]; linarith
  have hrg : |dualScalarRemainder reps q g t| ≤
      refScaleConst q * invRemainderConst g (Set.Icc 0 ρ) * t ^ 3 :=
    abs_dualScalarRemainder_le hr reps hq hg.1 hρ_pos.le hsub_g ht_Icc
  have hs_Icc : t * Tg ∈ Set.Icc 0 (ρ * Tg) :=
    ⟨mul_nonneg ht.1.le hTg_pos.le, mul_le_mul_of_nonneg_right ht.2 hTg_pos.le⟩
  have hrq : |dualScalarRemainder reps q q (t * Tg)| ≤
      refScaleConst q * invRemainderConst q (Set.Icc 0 (ρ * Tg)) * (t * Tg) ^ 3 :=
    abs_dualScalarRemainder_refGap_le hr reps hq (mul_nonneg hρ_pos.le hTg_pos.le) hρTg hs_Icc
  have hsum : |t * α + t ^ 2 * β| ≤ t ^ 3 * compRemainderConst reps q g ρ := by
    rw [hexact, compRemainderConst_of_mem reps q hg.1 ρ]
    have htri : |dualScalarRemainder reps q q (t * Tg) - dualScalarRemainder reps q g t| ≤
        |dualScalarRemainder reps q q (t * Tg)| + |dualScalarRemainder reps q g t| :=
      abs_sub _ _
    calc
      |dualScalarRemainder reps q q (t * Tg) - dualScalarRemainder reps q g t|
        ≤ refScaleConst q * invRemainderConst q (Set.Icc 0 (ρ * Tg)) * (t * Tg) ^ 3 +
            refScaleConst q * invRemainderConst g (Set.Icc 0 ρ) * t ^ 3 :=
          le_trans htri (add_le_add hrq hrg)
      _ = t ^ 3 * (refScaleConst q *
            (invRemainderConst g (Set.Icc 0 ρ) +
              Tg ^ 3 * invRemainderConst q (Set.Icc 0 (ρ * Tg)))) := by ring
  have hfac : |t * α + t ^ 2 * β| = t * |α + t * β| := by
    rw [show t * α + t ^ 2 * β = t * (α + t * β) by ring, abs_mul, abs_of_pos ht.1]
  have hmul_le : t * |α + t * β| ≤ t * (t ^ 2 * compRemainderConst reps q g ρ) := by
    calc t * |α + t * β| = |t * α + t ^ 2 * β| := hfac.symm
      _ ≤ t ^ 3 * compRemainderConst reps q g ρ := hsum
      _ = t * (t ^ 2 * compRemainderConst reps q g ρ) := by ring
  exact le_of_mul_le_mul_left hmul_le ht.1

private theorem eq_zero_of_abs_add_mul_le_sq {α β C ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ t ∈ Set.Ioc 0 ρ, |α + t * β| ≤ t ^ 2 * C) :
    α = 0 ∧ β = 0 := by
  have hα : α = 0 := by
    by_contra hne
    have hδ : 0 < |α| := abs_pos.mpr hne
    let M : ℝ := |β| + ρ * max C 0 + 1
    have hM : 0 < M := by positivity
    let t : ℝ := min ρ (|α| / (2 * M))
    have ht_pos : 0 < t := lt_min hρ (div_pos hδ (by positivity))
    have ht_le : t ≤ ρ := min_le_left _ _
    have ht_le2 : t ≤ |α| / (2 * M) := min_le_right _ _
    have hstep := h t ⟨ht_pos, ht_le⟩
    have htri : |α| ≤ |α + t * β| + t * |β| := by
      calc |α| = |(α + t * β) - t * β| := by ring_nf
        _ ≤ |α + t * β| + |t * β| := abs_sub _ _
        _ = |α + t * β| + t * |β| := by rw [abs_mul, abs_of_pos ht_pos]
    have hC_le : t ^ 2 * C ≤ t * (ρ * max C 0) := by
      calc t ^ 2 * C ≤ t ^ 2 * max C 0 :=
          mul_le_mul_of_nonneg_left (le_max_left C 0) (sq_nonneg t)
        _ = t * (t * max C 0) := by ring
        _ ≤ t * (ρ * max C 0) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ht_le (le_max_right C 0)) ht_pos.le
    have htM : t * M ≤ |α| / 2 := by
      have hm := mul_le_mul_of_nonneg_right ht_le2 hM.le
      have hcancel : (|α| / (2 * M)) * M = |α| / 2 := by field_simp [hM.ne']
      linarith
    have hstrict : t * |β| + t ^ 2 * C < t * M := by
      dsimp [M]; linarith [hC_le, ht_pos]
    linarith
  refine ⟨hα, ?_⟩
  by_contra hβ_ne
  have hη : 0 < |β| := abs_pos.mpr hβ_ne
  let K : ℝ := max C 0 + 1
  have hK : 0 < K := by positivity
  let t : ℝ := min ρ (|β| / (2 * K))
  have ht_pos : 0 < t := lt_min hρ (div_pos hη (by positivity))
  have ht_le : t ≤ ρ := min_le_left _ _
  have ht_le2 : t ≤ |β| / (2 * K) := min_le_right _ _
  have hstep := h t ⟨ht_pos, ht_le⟩
  rw [hα, zero_add, abs_mul, abs_of_pos ht_pos] at hstep
  have hβ_le : |β| ≤ t * C :=
    le_of_mul_le_mul_left (by calc t * |β| ≤ t ^ 2 * C := hstep
      _ = t * (t * C) := by ring) ht_pos
  have htC : t * C < t * K := by
    dsimp [K]
    have hle : C < max C 0 + 1 := lt_of_le_of_lt (le_max_left C 0) (by linarith)
    exact mul_lt_mul_of_pos_left hle ht_pos
  have htK : t * K ≤ |β| / 2 := by
    have hm := mul_le_mul_of_nonneg_right ht_le2 hK.le
    have hcancel : (|β| / (2 * K)) * K = |β| / 2 := by field_simp [hK.ne']
    linarith
  linarith

private theorem linear_and_quad_eq_on_concave (hr : IsLorenzPreferenceRel r)
    (reps : AffineReps r) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {g : C(unitInterval, ℝ)} (hg : g ∈ ConcaveSmoothDirection) :
    normDualFunctional reps q ⟨g, hg.1⟩ = normPrimalFunctional reps q ⟨g, hg.1⟩ ∧
      normDualFunctional reps q
          ⟨g * smoothDeriv g, mul_mem_smoothDirection hg.1 (smoothDeriv_mem_smoothIcc g)⟩ =
        (bilinearCoeff reps q / 2) * (normPrimalFunctional reps q ⟨g, hg.1⟩) ^ 2 := by
  obtain ⟨ρ, hρ⟩ := exists_comparisonRadius hr reps hq hg
  obtain ⟨hρ_pos, _, _⟩ := comparisonRadius_bounds hr reps hq hg hρ
  obtain ⟨hα, hβ⟩ := eq_zero_of_abs_add_mul_le_sq hρ_pos fun t ht ↦
    first_variation_comparison hr reps hq hg hρ ht
  exact ⟨sub_eq_zero.mp hα, sub_eq_zero.mp hβ⟩

/-- Agreement $m(g) = T(g)$ on the concave cone $V_{\mathrm{conc}}$. -/
theorem normDualFunctional_eq_on_concave (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {g : C(unitInterval, ℝ)} (hg : g ∈ ConcaveSmoothDirection) :
    normDualFunctional reps q ⟨g, hg.1⟩ = normPrimalFunctional reps q ⟨g, hg.1⟩ :=
  (linear_and_quad_eq_on_concave hr reps hq hg).1

/-- For every direction $h \in V$, there exists $s > 0$ such that both $q + s h$ and $q - s h$
belong to the strictly concave cone $V_{\mathrm{conc}}$. -/
theorem exists_pos_perturb_mem_concaveSmoothDirection {q : C(unitInterval, ℝ)}
    (hq : IsReferenceGap q) (h : SmoothDirection) :
    ∃ s : ℝ, 0 < s ∧
      q + s • h.1 ∈ ConcaveSmoothDirection ∧ q - s • h.1 ∈ ConcaveSmoothDirection := by
  let s : ℝ := refCurvMin q / (2 * (‖smoothDeriv (smoothDeriv h.1)‖ + 1))
  have hs_pos : 0 < s := div_pos (refCurvMin_pos hq) (by positivity)
  have hs_bound : s * ‖smoothDeriv (smoothDeriv h.1)‖ < refCurvMin q := by
    have hlt : s * (‖smoothDeriv (smoothDeriv h.1)‖ + 1) = refCurvMin q / 2 := by
      dsimp [s]
      have hne : 2 * (‖smoothDeriv (smoothDeriv h.1)‖ + 1) ≠ 0 := by positivity
      field_simp [hne]
    linarith [refCurvMin_pos hq,
      mul_le_mul_of_nonneg_left
        (by linarith : ‖smoothDeriv (smoothDeriv h.1)‖ ≤ ‖smoothDeriv (smoothDeriv h.1)‖ + 1)
        hs_pos.le]
  refine ⟨s, hs_pos, ⟨SmoothDirection.add_mem hq.mem_smoothDirection
      (SmoothDirection.smul_mem s h.2), fun x hx ↦ ?_⟩,
    ⟨SmoothDirection.sub_mem hq.mem_smoothDirection
      (SmoothDirection.smul_mem s h.2), fun x hx ↦ ?_⟩⟩
  · rw [iteratedDerivIcc_two_add hq.mem_smoothDirection.1 (smul_mem_smoothIcc s h.2.1) hx,
      iteratedDerivIcc_two_smul s h.2.1 hx]
    have hq2 := le_neg_iteratedDerivIcc_two hq hx
    have hh2 := mul_le_mul_of_nonneg_left (abs_iteratedDerivIcc_two_le_norm h.2.1 hx) hs_pos.le
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (iteratedDerivIcc 2 h.1 x)) hs_pos.le]
  · rw [iteratedDerivIcc_two_sub hq.mem_smoothDirection.1 (smul_mem_smoothIcc s h.2.1) hx,
      iteratedDerivIcc_two_smul s h.2.1 hx]
    have hq2 := le_neg_iteratedDerivIcc_two hq hx
    have hh2 := mul_le_mul_of_nonneg_left (abs_iteratedDerivIcc_two_le_norm h.2.1 hx) hs_pos.le
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs (iteratedDerivIcc 2 h.1 x)) hs_pos.le]

/-- Equality $m = T$ of the normalized dual and primal linear functionals on all of $V$. -/
theorem normDualFunctional_eq_normPrimalFunctional (hr : IsLorenzPreferenceRel r)
    (reps : AffineReps r) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    normDualFunctional reps q = normPrimalFunctional reps q := by
  ext h
  obtain ⟨s, hs_pos, hplus, _⟩ := exists_pos_perturb_mem_concaveSmoothDirection hq h
  have heq_plus := normDualFunctional_eq_on_concave hr reps hq hplus
  have heq_q := normDualFunctional_eq_on_concave hr reps hq (refGap_mem_concaveSmoothDirection hq)
  have hdir : (⟨q + s • h.1, hplus.1⟩ : SmoothDirection) = ⟨q, hq.mem_smoothDirection⟩ + s • h :=
    rfl
  rw [hdir, map_add, map_smul, smul_eq_mul, map_add, map_smul, smul_eq_mul, heq_q] at heq_plus
  exact mul_left_cancel₀ hs_pos.ne' (by linarith)

/-- Primal formula $c = 2\,T(q q')$ for the bilinear compatibility coefficient. -/
theorem bilinearCoeff_eq_two_mul_normPrimalFunctional (hr : IsLorenzPreferenceRel r)
    (reps : AffineReps r) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    bilinearCoeff reps q =
      2 * normPrimalFunctional reps q
        ⟨q * smoothDeriv q,
          mul_mem_smoothDirection hq.mem_smoothDirection (smoothDeriv_mem_smoothIcc q)⟩ := by
  rw [bilinearCoeff_of_mem_smoothDirection reps hq.mem_smoothDirection,
    normDualFunctional_eq_normPrimalFunctional hr reps hq]

/-- Quadratic compatibility identity $T(g g') = \frac{c}{2}\,T(g)^2$ on the concave cone
$V_{\mathrm{conc}}$. -/
theorem quadratic_on_concave (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {g : C(unitInterval, ℝ)} (hg : g ∈ ConcaveSmoothDirection) :
    normPrimalFunctional reps q
        ⟨g * smoothDeriv g, mul_mem_smoothDirection hg.1 (smoothDeriv_mem_smoothIcc g)⟩ =
      (bilinearCoeff reps q / 2) * (normPrimalFunctional reps q ⟨g, hg.1⟩) ^ 2 := by
  have h := (linear_and_quad_eq_on_concave hr reps hq hg).2
  rwa [normDualFunctional_eq_normPrimalFunctional hr reps hq] at h

/-- The quadratic defect functional $Z(v) := T(v v') - \frac{c}{2}\,T(v)^2$ on $V$. -/
noncomputable def quadDefect (reps : AffineReps r) (q : C(unitInterval, ℝ))
    (v : SmoothDirection) : ℝ :=
  normPrimalFunctional reps q
      ⟨v.1 * smoothDeriv v.1, mul_mem_smoothDirection v.2 (smoothDeriv_mem_smoothIcc v.1)⟩ -
    (bilinearCoeff reps q / 2) * (normPrimalFunctional reps q v) ^ 2

theorem quadDefect_def (reps : AffineReps r) (q : C(unitInterval, ℝ)) (v : SmoothDirection) :
    quadDefect reps q v =
      normPrimalFunctional reps q
          ⟨v.1 * smoothDeriv v.1, mul_mem_smoothDirection v.2 (smoothDeriv_mem_smoothIcc v.1)⟩ -
        (bilinearCoeff reps q / 2) * (normPrimalFunctional reps q v) ^ 2 := rfl

private theorem quadDefect_eq_zero_of_concave (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q)
    {g : C(unitInterval, ℝ)} (hg : g ∈ ConcaveSmoothDirection) :
    quadDefect reps q ⟨g, hg.1⟩ = 0 :=
  sub_eq_zero.mpr (quadratic_on_concave hr reps hq hg)

private theorem quadDefect_add_smul (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) (h : SmoothDirection) (s : ℝ) :
    let qDir : SmoothDirection := ⟨q, hq.mem_smoothDirection⟩
    let mixDir : SmoothDirection :=
      ⟨q * smoothDeriv h.1 + h.1 * smoothDeriv q,
        SmoothDirection.add_mem
          (mul_mem_smoothDirection hq.mem_smoothDirection (smoothDeriv_mem_smoothIcc h.1))
          (mul_mem_smoothDirection h.2 (smoothDeriv_mem_smoothIcc q))⟩
    quadDefect reps q (qDir + s • h) =
      quadDefect reps q qDir +
        s * (normPrimalFunctional reps q mixDir -
          bilinearCoeff reps q * normPrimalFunctional reps q h) +
        s ^ 2 * quadDefect reps q h := by
  intro qDir mixDir
  have hq_sm : q ∈ SmoothIcc := hq.mem_smoothDirection.1
  have hv_prod :
      (⟨(qDir + s • h).1 * smoothDeriv (qDir + s • h).1,
          mul_mem_smoothDirection (qDir + s • h).2
            (smoothDeriv_mem_smoothIcc (qDir + s • h).1)⟩ : SmoothDirection) =
        ⟨q * smoothDeriv q,
            mul_mem_smoothDirection hq.mem_smoothDirection (smoothDeriv_mem_smoothIcc q)⟩ +
          s • mixDir +
          s ^ 2 • ⟨h.1 * smoothDeriv h.1,
            mul_mem_smoothDirection h.2 (smoothDeriv_mem_smoothIcc h.1)⟩ := by
    apply Subtype.ext
    change (q + s • h.1) * smoothDeriv (q + s • h.1) = _
    rw [smoothDeriv_add hq_sm (smul_mem_smoothIcc s h.2.1), smoothDeriv_smul s h.2.1]
    ext x
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, mixDir, ContinuousMap.add_apply,
      ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [quadDefect_def, quadDefect_def, quadDefect_def, hv_prod, map_add, map_add, map_smul,
    map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    normPrimalFunctional_refGap hr reps hq]
  ring

/-- Symmetric second finite-difference identity
$Z(q + s h) + Z(q - s h) - 2 Z(q) = 2 s^2 Z(h)$ for $h \in V$ and $s \in \mathbb{R}$. -/
theorem quadDefect_symm_diff (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) (h : SmoothDirection) (s : ℝ) :
    let qDir : SmoothDirection := ⟨q, hq.mem_smoothDirection⟩
    quadDefect reps q (qDir + s • h) + quadDefect reps q (qDir - s • h) -
        2 * quadDefect reps q qDir =
      2 * s ^ 2 * quadDefect reps q h := by
  intro qDir
  have hplus := quadDefect_add_smul hr reps hq h s
  have hminus := quadDefect_add_smul hr reps hq h (-s)
  have hsub : qDir - s • h = qDir + (-s) • h := by rw [neg_smul, sub_eq_add_neg]
  rw [hsub]
  dsimp only at hplus hminus
  linarith

/-- Quadratic compatibility identity $T(h h') = \frac{c}{2}\,T(h)^2$ for every smooth direction
$h \in V$. -/
theorem normPrimalFunctional_mul_smoothDeriv (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) (h : SmoothDirection) :
    normPrimalFunctional reps q
        ⟨h.1 * smoothDeriv h.1, mul_mem_smoothDirection h.2 (smoothDeriv_mem_smoothIcc h.1)⟩ =
      (bilinearCoeff reps q / 2) * (normPrimalFunctional reps q h) ^ 2 := by
  obtain ⟨s, hs_pos, hplus, hminus⟩ := exists_pos_perturb_mem_concaveSmoothDirection hq h
  let qDir : SmoothDirection := ⟨q, hq.mem_smoothDirection⟩
  have hsymm := quadDefect_symm_diff hr reps hq h s
  dsimp only at hsymm
  have hz_plus : quadDefect reps q (qDir + s • h) = 0 :=
    quadDefect_eq_zero_of_concave hr reps hq hplus
  have hz_minus : quadDefect reps q (qDir - s • h) = 0 :=
    quadDefect_eq_zero_of_concave hr reps hq hminus
  have hz_q : quadDefect reps q qDir = 0 :=
    quadDefect_eq_zero_of_concave hr reps hq (refGap_mem_concaveSmoothDirection hq)
  rw [hz_plus, hz_minus, hz_q] at hsymm
  have hs2_ne : 2 * s ^ 2 ≠ 0 := by positivity
  have hz_h : quadDefect reps q h = 0 := mul_left_cancel₀ hs2_ne (by linarith)
  exact sub_eq_zero.mp hz_h

/-- Bilinear compatibility identity $T((h k)') = c\,T(h)\,T(k)$ for all $h, k \in V$. -/
theorem bilinear_compatibility (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) (h k : SmoothDirection) :
    normPrimalFunctional reps q (prodDerivDir h k) =
      bilinearCoeff reps q * normPrimalFunctional reps q h * normPrimalFunctional reps q k := by
  have hpol :
      prodDerivDir h k =
        ⟨(h + k).1 * smoothDeriv (h + k).1,
            mul_mem_smoothDirection (h + k).2 (smoothDeriv_mem_smoothIcc (h + k).1)⟩ -
          ⟨h.1 * smoothDeriv h.1,
            mul_mem_smoothDirection h.2 (smoothDeriv_mem_smoothIcc h.1)⟩ -
          ⟨k.1 * smoothDeriv k.1,
            mul_mem_smoothDirection k.2 (smoothDeriv_mem_smoothIcc k.1)⟩ := by
    apply Subtype.ext
    rw [coe_prodDerivDir, smoothDeriv_mul h.2.1 k.2.1]
    change smoothDeriv h.1 * k.1 + h.1 * smoothDeriv k.1 =
      (h.1 + k.1) * smoothDeriv (h.1 + k.1) - h.1 * smoothDeriv h.1 - k.1 * smoothDeriv k.1
    rw [smoothDeriv_add h.2.1 k.2.1]
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply]
    ring
  rw [hpol, map_sub, map_sub,
    normPrimalFunctional_mul_smoothDeriv hr reps hq (h + k),
    normPrimalFunctional_mul_smoothDeriv hr reps hq h,
    normPrimalFunctional_mul_smoothDeriv hr reps hq k, map_add]
  ring

/-- Complete statement of second-order compatibility between the primal and dual normalized linear
parts: $m(h) = T(h)$ for all $h \in V$, $c = 2\,m(q q') = 2\,T(q q')$, and
$T((h k)') = c\,T(h)\,T(k)$ for all $h, k \in V$. -/
theorem second_order_compatibility (hr : IsLorenzPreferenceRel r) (reps : AffineReps r)
    {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    (∀ h : SmoothDirection, normDualFunctional reps q h = normPrimalFunctional reps q h) ∧
      bilinearCoeff reps q =
        2 * normPrimalFunctional reps q
          ⟨q * smoothDeriv q,
            mul_mem_smoothDirection hq.mem_smoothDirection (smoothDeriv_mem_smoothIcc q)⟩ ∧
      (∀ h k : SmoothDirection,
        normPrimalFunctional reps q (prodDerivDir h k) =
          bilinearCoeff reps q * normPrimalFunctional reps q h *
            normPrimalFunctional reps q k) :=
  ⟨fun h ↦ DFunLike.congr_fun (normDualFunctional_eq_normPrimalFunctional hr reps hq) h,
    bilinearCoeff_eq_two_mul_normPrimalFunctional hr reps hq,
    bilinear_compatibility hr reps hq⟩

/-- For any Lorenz preference relation and reference gap $q$, the normalized primal functional $T$
and scalar $c = 2\,m(q q')$ satisfy `IsNormalizedBilinearDirFunctional q T c`. -/
theorem isNormalizedBilinearDirFunctional_normPrimalFunctional (hr : IsLorenzPreferenceRel r)
    (reps : AffineReps r) {q : C(unitInterval, ℝ)} (hq : IsReferenceGap q) :
    IsNormalizedBilinearDirFunctional q (normPrimalFunctional reps q) (bilinearCoeff reps q) :=
  IsNormalizedBilinearDirFunctional.of_prodDerivDir hq.mem_smoothDirection
    (fun _ hh ↦ normPrimalFunctional_nonneg hr reps hq hh)
    (normPrimalFunctional_refGap hr reps hq)
    (bilinear_compatibility hr reps hq)

end Papers.arxiv_2610_40312
