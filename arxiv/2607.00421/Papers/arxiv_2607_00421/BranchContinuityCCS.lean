module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, "When Self-Protection
   Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction Model with
   Nonlinear Relapse", arXiv:2607.00421v1, https://arxiv.org/abs/2607.00421v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00421.Model
public import Papers.arxiv_2607_00421.DynamicProgram
public import Papers.arxiv_2607_00421.AdaptiveSystem
public import Papers.arxiv_2607_00421.BifurcationComparison

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact

/-!
# Continuity of Optimal Contact Policy Along Endemic Branch Intervals

This module establishes `continuousOn_branchOptimalContact_of_secondDeriv` in support of
Subsection 5.4 (`\ref{subsec:ccs}`, Eq. `\eqref{eq:ccs}`) of Fabio Sanchez, *"When Self-Protection
Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction Model with
Nonlinear Relapse"* (`arXiv:2607.00421v1`):

Whenever the finite-horizon Bellman objective
`C ↦ bellmanObj p q s*(a) a s̃*(a) V_k(s*(a)) V_k(a) C`
is uniformly strictly concave on `[cLow, c₀]` (`0 < cLow < c₀`) and strictly dominated on
`[0, cLow]` by `c₀`, the optimal contact policy `optimalContact` and the slow-manifold modifier
`adaptiveBranchModifier` are continuous on `[0, aMax]`, and `a ↦ R_cl(a) / M(a)` is continuous
on `(0, aMax]`.

## Main declarations

- `Papers.arxiv_2607_00421.continuousOn_branchOptimalContact_of_secondDeriv`

## Source correspondence

- `adaptive_sar_model.tex`:
  - Subsection `\label{subsec:ccs}`, Eq. `\label{eq:ccs}`: continuity of the branch policy
    underlying the intermediate-value existence of sub-threshold endemic equilibria.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

open Filter Set Topology

noncomputable section

namespace Papers.arxiv_2607_00421

private lemma hasDerivAt_bellmanObj_exact {p : EpidemiologicalParams}
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st vS vA C : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hC : C ∈ Set.Ioo 0 q.bs) :
    HasDerivAt (bellmanObj p q s a st vS vA)
      (q.γu * (q.bs * C - C ^ 2) ^ (q.γu - 1) * (q.bs - 2 * C) -
        q.δ * (vS - vA) * addictionProbIntervalLipschitz p q C s a st) C := by
  have hu := hasDerivAt_flowUtility (b := q.bs) (aConst := 0) (γu := q.γu) hC
  have hmean : meanContact q s a st C ≠ 0 := by
    rw [meanContact_def]
    have h1 : 0 < s * C := mul_pos hs hC.1
    have h2 : 0 ≤ a * staticAddictedContact q := mul_nonneg ha (staticAddictedContact_pos hq).le
    have h3 : 0 ≤ st * staticReformedContact q :=
      mul_nonneg hst
        (by rw [staticReformedContact_eq hq]; exact (staticSusceptibleContact_pos hq).le)
    linarith
  have hpa := hasDerivAt_addictionProb p hq hmean
  have hfun : bellmanObj p q s a st vS vA = fun c : ℝ ↦
      flowUtility q.bs 0 q.γu c + q.δ * (vS - (vS - vA) * addictionProb p q c s a st) := by
    ext c
    rw [bellmanObj_eq_sub]
    ring
  rw [hfun]
  have hsub : HasDerivAt (fun c : ℝ ↦ vS - (vS - vA) * addictionProb p q c s a st)
      (-((vS - vA) * addictionProbIntervalLipschitz p q C s a st)) C := by
    have h0 := (hasDerivAt_const C vS).sub ((hasDerivAt_const C (vS - vA)).mul hpa)
    have hfun2 : (fun c : ℝ ↦ vS - (vS - vA) * addictionProb p q c s a st) =
        (fun _ : ℝ ↦ vS) - (fun _ : ℝ ↦ vS - vA) * fun c : ℝ ↦ addictionProb p q c s a st := by
      ext c; simp
    rw [hfun2]
    refine h0.congr_deriv ?_
    rw [addictionProbIntervalLipschitz_def]
    ring
  exact (hu.add (hsub.const_mul q.δ)).congr_deriv (by ring)

private lemma strictAntiOn_objDeriv_of_secondDeriv {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible) {s a st K cLow : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hK : 0 ≤ K) (hcLow_pos : 0 < cLow)
    (hbound : ∀ C ∈ Set.Icc cLow (staticSusceptibleContact q),
      let Bc : ℝ := p.β * reducingFn p st * a
      let Ac : ℝ := a * staticAddictedContact q + st * staticReformedContact q
      let D : ℝ := meanContact q s a st C
      K * ((Bc * Ac / D ^ 2) ^ 2 + 2 * s * (Bc * Ac) / D ^ 3) <
        flowUtilityStrongConcavity q) :
    StrictAntiOn (fun C : ℝ ↦
      q.γu * (q.bs * C - C ^ 2) ^ (q.γu - 1) * (q.bs - 2 * C) -
        K * addictionProbIntervalLipschitz p q C s a st)
      (Set.Icc cLow (staticSusceptibleContact q)) := by
  set c0 := staticSusceptibleContact q
  set ca := staticAddictedContact q
  set cr := staticReformedContact q
  have hca_pos : 0 < ca := staticAddictedContact_pos hq
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hcr_eq : cr = c0 := staticReformedContact_eq hq
  set Bc : ℝ := p.β * reducingFn p st * a
  set Ac : ℝ := a * ca + st * cr
  have hBc_nn : 0 ≤ Bc := mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hst).le) ha
  have hAc_nn : 0 ≤ Ac :=
    add_nonneg (mul_nonneg ha hca_pos.le) (mul_nonneg hst (by rw [hcr_eq]; exact hc0_pos.le))
  set f : ℝ → ℝ := fun C ↦
    q.γu * (q.bs * C - C ^ 2) ^ (q.γu - 1) * (q.bs - 2 * C) -
      K * addictionProbIntervalLipschitz p q C s a st
  have hderiv : ∀ C ∈ Set.Icc cLow c0, HasDerivAt f
      ((q.γu * (q.γu - 1) * (q.bs * C - C ^ 2) ^ (q.γu - 2) * (q.bs - 2 * C) ^ 2 -
        2 * q.γu * (q.bs * C - C ^ 2) ^ (q.γu - 1)) -
        K * (Real.exp (-(Bc * C / meanContact q s a st C)) *
          (-(Bc * Ac / meanContact q s a st C ^ 2) ^ 2 -
            2 * s * (Bc * Ac) / meanContact q s a st C ^ 3))) C := by
    intro C hC
    have hC_pos : 0 < C := hcLow_pos.trans_le hC.1
    have hC_bs : C < q.bs := by
      have : c0 < q.bs := by dsimp [c0]; rw [staticSusceptibleContact_def]; linarith [hq.bs_pos]
      exact hC.2.trans_lt this
    have hu2 := hasDerivAt_flowUtilityDeriv (b := q.bs) (γu := q.γu) (C := C) ⟨hC_pos, hC_bs⟩
    set D : ℝ → ℝ := fun c ↦ s * c + Ac
    have hDC : ∀ c, D c = meanContact q s a st c := fun c ↦ by
      dsimp [D, Ac, ca, cr]; rw [meanContact_def]; ring
    have hD_pos : 0 < D C := by
      dsimp [D]
      linarith [mul_pos hs hC_pos]
    have hD_deriv : HasDerivAt D s C := by
      simpa [D] using ((hasDerivAt_id C).const_mul s).add_const Ac
    have hlam_deriv : HasDerivAt (fun c ↦ Bc * c / D c) (Bc * Ac / (D C) ^ 2) C := by
      refine (((hasDerivAt_id C).const_mul Bc).div hD_deriv hD_pos.ne').congr_deriv ?_
      dsimp [D]
      ring
    have hexp_deriv : HasDerivAt (fun c ↦ Real.exp (-(Bc * c / D c)))
        (Real.exp (-(Bc * C / D C)) * (-(Bc * Ac / (D C) ^ 2))) C :=
      hlam_deriv.neg.exp
    have hfrac_deriv : HasDerivAt (fun c ↦ Bc * Ac / (D c) ^ 2)
        (-(Bc * Ac * (2 * D C * s)) / ((D C) ^ 2) ^ 2) C := by
      have hD2 : HasDerivAt (fun c ↦ (D c) ^ 2) (2 * D C ^ 1 * s) C := hD_deriv.pow 2
      convert (hasDerivAt_const C (Bc * Ac)).div hD2 (pow_ne_zero 2 hD_pos.ne') using 1
      simp only [zero_mul, zero_sub, pow_one]
    have hexp_eq : ∀ c, forceOfAddiction p q c s a st = Bc * c / D c := fun c ↦ by
      rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq c s a st, mixingFactor_def, hDC]
      dsimp [Bc]
      ring
    have hpa_lip_eq : (fun c ↦ addictionProbIntervalLipschitz p q c s a st) =
        fun c ↦ Real.exp (-(Bc * c / D c)) * (Bc * Ac / (D c) ^ 2) := by
      ext c
      rw [addictionProbIntervalLipschitz_def, hexp_eq c, hDC]
    have hpa2_deriv : HasDerivAt (fun c ↦ addictionProbIntervalLipschitz p q c s a st)
        (Real.exp (-(Bc * C / meanContact q s a st C)) *
          (-(Bc * Ac / meanContact q s a st C ^ 2) ^ 2 -
            2 * s * (Bc * Ac) / meanContact q s a st C ^ 3)) C := by
      rw [hpa_lip_eq]
      refine (hexp_deriv.mul hfrac_deriv).congr_deriv ?_
      rw [← hDC C]
      field_simp [hD_pos.ne']
      ring
    exact hu2.sub (hpa2_deriv.const_mul K)
  refine strictAntiOn_of_deriv_neg (convex_Icc cLow c0)
    (fun C hC ↦ (hderiv C hC).continuousAt.continuousWithinAt) fun C hC ↦ ?_
  have hC_Icc : C ∈ Set.Icc cLow c0 := interior_subset hC
  rw [(hderiv C hC_Icc).deriv]
  have hC_pos : 0 < C := hcLow_pos.trans_le hC_Icc.1
  have hu2_le := flowUtilityStrongConcavity_le_neg_secondDeriv hq hC_pos hC_Icc.2
  have hD_pos : 0 < meanContact q s a st C := by
    rw [meanContact_def]
    linarith [mul_pos hs hC_pos]
  have hexp_le : Real.exp (-(Bc * C / meanContact q s a st C)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg hBc_nn hC_pos.le) hD_pos.le))
  have hpos_br : 0 ≤ (Bc * Ac / meanContact q s a st C ^ 2) ^ 2 +
      2 * s * (Bc * Ac) / meanContact q s a st C ^ 3 := by
    positivity
  have hb := hbound C hC_Icc
  dsimp only [Bc, Ac, ca, cr] at hb ⊢
  have hmul : K * (Real.exp (-(p.β * reducingFn p st * a * C / meanContact q s a st C)) *
      ((p.β * reducingFn p st * a * (a * staticAddictedContact q + st * staticReformedContact q) /
          meanContact q s a st C ^ 2) ^ 2 +
        2 * s * (p.β * reducingFn p st * a *
          (a * staticAddictedContact q + st * staticReformedContact q)) /
          meanContact q s a st C ^ 3)) ≤
      K * ((p.β * reducingFn p st * a *
          (a * staticAddictedContact q + st * staticReformedContact q) /
          meanContact q s a st C ^ 2) ^ 2 +
        2 * s * (p.β * reducingFn p st * a *
          (a * staticAddictedContact q + st * staticReformedContact q)) /
          meanContact q s a st C ^ 3) :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hpos_br hexp_le) hK
  linarith

private lemma tendsto_bellmanObj_on_pos {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {vA : ℝ}
    {sN aN stN vSN cN : ℕ → ℝ} {s a st vS c : ℝ}
    (hs_pos : 0 < s) (ha_nn : 0 ≤ a) (hst_nn : 0 ≤ st) (hc_pos : 0 < c)
    (hs_t : Tendsto sN atTop (𝓝 s)) (ha_t : Tendsto aN atTop (𝓝 a))
    (hst_t : Tendsto stN atTop (𝓝 st)) (hvS_t : Tendsto vSN atTop (𝓝 vS))
    (hc_t : Tendsto cN atTop (𝓝 c)) :
    Tendsto (fun n ↦ bellmanObj p q (sN n) (aN n) (stN n) (vSN n) vA (cN n))
      atTop (𝓝 (bellmanObj p q s a st vS vA c)) := by
  have hquad : Tendsto (fun n ↦ q.bs * cN n - cN n ^ 2) atTop (𝓝 (q.bs * c - c ^ 2)) :=
    (tendsto_const_nhds.mul hc_t).sub (hc_t.pow 2)
  have hu : Tendsto (fun n ↦ flowUtility q.bs 0 q.γu (cN n)) atTop
      (𝓝 (flowUtility q.bs 0 q.γu c)) := by
    simp only [flowUtility_def, sub_zero]
    exact hquad.rpow_const (Or.inr hq.gammau_pos.le)
  have hden_g : 1 + p.ν * st ≠ 0 := by
    nlinarith [mul_nonneg hp.nu_nonneg hst_nn]
  have hg : Tendsto (fun n ↦ reducingFn p (stN n)) atTop (𝓝 (reducingFn p st)) := by
    simp_rw [reducingFn_def]
    exact tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.mul hst_t)) hden_g
  have hmean_pos : 0 < meanContact q s a st c := by
    rw [meanContact_def]
    have hca : 0 < staticAddictedContact q := staticAddictedContact_pos hq
    have hcr : 0 < staticReformedContact q := by
      rw [staticReformedContact_eq hq]; exact staticSusceptibleContact_pos hq
    linarith [mul_pos hs_pos hc_pos, mul_nonneg ha_nn hca.le, mul_nonneg hst_nn hcr.le]
  have hmean : Tendsto (fun n ↦ meanContact q (sN n) (aN n) (stN n) (cN n)) atTop
      (𝓝 (meanContact q s a st c)) := by
    simp_rw [meanContact_def]
    exact ((hs_t.mul hc_t).add (ha_t.mul tendsto_const_nhds)).add (hst_t.mul tendsto_const_nhds)
  have hlam : Tendsto (fun n ↦ forceOfAddiction p q (cN n) (sN n) (aN n) (stN n)) atTop
      (𝓝 (forceOfAddiction p q c s a st)) := by
    have hlam_eq : ∀ cs s' a' st', forceOfAddiction p q cs s' a' st' =
        p.β * reducingFn p st' * a' * cs / meanContact q s' a' st' cs := fun cs s' a' st' ↦ by
      rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq cs s' a' st', mixingFactor_def]
      ring
    simp_rw [hlam_eq]
    exact (((tendsto_const_nhds.mul hg).mul ha_t).mul hc_t).div hmean hmean_pos.ne'
  have hpa : Tendsto (fun n ↦ addictionProb p q (cN n) (sN n) (aN n) (stN n)) atTop
      (𝓝 (addictionProb p q c s a st)) := by
    simp_rw [addictionProb_def]
    exact tendsto_const_nhds.sub hlam.neg.rexp
  simp_rw [bellmanObj_def]
  exact hu.add (tendsto_const_nhds.mul (((tendsto_const_nhds.sub hpa).mul hvS_t).add
    (hpa.mul tendsto_const_nhds)))

private lemma continuousOn_bellmanObj_comp {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {vA : ℝ}
    {s st vS c : ℝ → ℝ} {S : Set ℝ}
    (hs_pos : ∀ a ∈ S, 0 < s a) (ha_nn : ∀ a ∈ S, 0 ≤ a) (hst_nn : ∀ a ∈ S, 0 ≤ st a)
    (hc_pos : ∀ a ∈ S, 0 < c a)
    (hs_c : ContinuousOn s S) (hst_c : ContinuousOn st S)
    (hvS_c : ContinuousOn vS S) (hc_c : ContinuousOn c S) :
    ContinuousOn (fun a ↦ bellmanObj p q (s a) a (st a) (vS a) vA (c a)) S := by
  have hquad : ContinuousOn (fun a ↦ q.bs * c a - c a ^ 2) S :=
    (continuousOn_const.mul hc_c).sub (hc_c.pow 2)
  have hu : ContinuousOn (fun a ↦ flowUtility q.bs 0 q.γu (c a)) S := by
    simp only [flowUtility_def, sub_zero]
    exact hquad.rpow_const fun _ _ ↦ Or.inr hq.gammau_pos.le
  have hg : ContinuousOn (fun a ↦ reducingFn p (st a)) S := by
    simp_rw [reducingFn_def]
    refine continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul hst_c))
      fun a ha ↦ ?_
    have h1 : 0 ≤ p.ν * st a := mul_nonneg hp.nu_nonneg (hst_nn a ha)
    linarith
  have hmean : ContinuousOn (fun a ↦ meanContact q (s a) a (st a) (c a)) S := by
    simp_rw [meanContact_def]
    exact ((hs_c.mul hc_c).add (continuousOn_id.mul continuousOn_const)).add
      (hst_c.mul continuousOn_const)
  have hlam : ContinuousOn (fun a ↦ forceOfAddiction p q (c a) (s a) a (st a)) S := by
    have hlam_eq : ∀ a, forceOfAddiction p q (c a) (s a) a (st a) =
        p.β * reducingFn p (st a) * a * c a / meanContact q (s a) a (st a) (c a) := fun a ↦ by
      rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq (c a) (s a) a (st a),
        mixingFactor_def]
      ring
    simp_rw [hlam_eq]
    refine (((continuousOn_const.mul hg).mul continuousOn_id).mul hc_c).div hmean fun a ha ↦ ?_
    rw [meanContact_def]
    have hca : 0 < staticAddictedContact q := staticAddictedContact_pos hq
    have hcr : 0 < staticReformedContact q := by
      rw [staticReformedContact_eq hq]; exact staticSusceptibleContact_pos hq
    have h1 : 0 < s a * c a := mul_pos (hs_pos a ha) (hc_pos a ha)
    have h2 : 0 ≤ a * staticAddictedContact q := mul_nonneg (ha_nn a ha) hca.le
    have h3 : 0 ≤ st a * staticReformedContact q := mul_nonneg (hst_nn a ha) hcr.le
    linarith
  have hpa : ContinuousOn (fun a ↦ addictionProb p q (c a) (s a) a (st a)) S := by
    simp_rw [addictionProb_def]
    exact continuousOn_const.sub hlam.neg.rexp
  simp_rw [bellmanObj_def]
  exact hu.add (continuousOn_const.mul (((continuousOn_const.sub hpa).mul hvS_c).add
    (hpa.mul continuousOn_const)))

private lemma unique_isMaxOn_of_strictAnti_deriv {cLow c0 : ℝ} {f f' : ℝ → ℝ}
    (hcLow_pos : 0 < cLow)
    (hderiv : ∀ C ∈ Set.Icc cLow c0, HasDerivAt f (f' C) C)
    (hanti : StrictAntiOn f' (Set.Icc cLow c0))
    (hinterior : ∀ C ∈ Set.Icc 0 c0, IsMaxOn f (Set.Icc 0 c0) C → cLow < C)
    {c₁ c₂ : ℝ} (hc₁_mem : c₁ ∈ Set.Icc 0 c0) (hc₁_max : IsMaxOn f (Set.Icc 0 c0) c₁)
    (hc₂_mem : c₂ ∈ Set.Icc 0 c0) (hc₂_max : IsMaxOn f (Set.Icc 0 c0) c₂) :
    c₁ = c₂ := by
  by_contra hne
  wlog hlt : c₁ < c₂ generalizing c₁ c₂
  · exact this hc₂_mem hc₂_max hc₁_mem hc₁_max (Ne.symm hne)
      ((lt_or_gt_of_ne hne).resolve_left hlt)
  have hc1_gt : cLow < c₁ := hinterior c₁ hc₁_mem hc₁_max
  have hc1_Ioo : c₁ ∈ Set.Ioo 0 c0 := ⟨hcLow_pos.trans hc1_gt, hlt.trans_le hc₂_mem.2⟩
  have hlocal : IsLocalMax f c₁ :=
    hc₁_max.isLocalMax (mem_nhds_iff.mpr ⟨Set.Ioo 0 c0, Ioo_subset_Icc_self, isOpen_Ioo, hc1_Ioo⟩)
  have hf'1 : f' c₁ = 0 := by
    have hderiv0 : deriv f c₁ = 0 := hlocal.deriv_eq_zero
    rw [(hderiv c₁ ⟨hc1_gt.le, hc₁_mem.2⟩).deriv] at hderiv0
    exact hderiv0
  have hsub : Set.Icc c₁ c₂ ⊆ Set.Icc cLow c0 := fun x hx ↦
    ⟨hc1_gt.le.trans hx.1, hx.2.trans hc₂_mem.2⟩
  have hcont : ContinuousOn f (Set.Icc c₁ c₂) := fun x hx ↦
    (hderiv x (hsub hx)).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo c₁ c₂, HasDerivAt f (f' x) x := fun x hx ↦
    hderiv x (hsub (Ioo_subset_Icc_self hx))
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiff
  have hf'ξ : f' ξ < f' c₁ :=
    hanti ⟨hc1_gt.le, hc₁_mem.2⟩ (hsub (Ioo_subset_Icc_self hξ_mem)) hξ_mem.1
  have hslope_neg : (f c₂ - f c₁) / (c₂ - c₁) < 0 := by linarith
  have hfc_lt : f c₂ < f c₁ := by
    have := (div_neg_iff.mp hslope_neg).resolve_left (fun h ↦ by linarith [hlt, h.2])
    linarith [this.1]
  have hle : f c₁ ≤ f c₂ := hc₂_max hc₁_mem
  linarith

private lemma continuousAt_reformedBranch_of_nonneg' {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {a : ℝ} (ha : 0 ≤ a) :
    ContinuousAt (reformedBranch p) a := by
  have hden : p.φ * a + p.μ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hp.phi_pos.le ha) hp.mu_pos).ne'
  have hfun : reformedBranch p = fun x ↦ p.γ * x / (p.φ * x + p.μ) := rfl
  rw [hfun]
  exact (continuousAt_const.mul continuousAt_id).div
    ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hden

private lemma continuousAt_susceptibleBranch_of_nonneg' {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {a : ℝ} (ha : 0 ≤ a) :
    ContinuousAt (susceptibleBranch p) a := by
  have hfun : susceptibleBranch p = fun x ↦ 1 - x - reformedBranch p x := rfl
  rw [hfun]
  exact (continuousAt_const.sub continuousAt_id).sub
    (continuousAt_reformedBranch_of_nonneg' hp ha)

/-- **Branch continuity under uniform concavity**: on any interval `[0, aMax] ⊂ [0, ā)` where every
step of the Bellman objective is strictly concave on `[cLow, c₀]` (`0 < cLow < c₀`) and
strictly dominated on `[0, cLow]` by `c₀`, both `optimalContact` and `adaptiveBranchModifier` are
continuous on `[0, aMax]`, and `a ↦ R_cl(a) / M(a)` is continuous on `(0, aMax]`. -/
theorem continuousOn_branchOptimalContact_of_secondDeriv {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible)
    {aMax cLow : ℝ} (haMax_lt : aMax < maxAddictedPrevalence p)
    (hcLow_pos : 0 < cLow) (hcLow_lt : cLow < staticSusceptibleContact q)
    (hdom : ∀ a ∈ Set.Icc 0 aMax, ∀ k : ℕ, ∀ C ∈ Set.Icc 0 cLow,
      bellmanObj p q (susceptibleBranch p a) a (reformedBranch p a)
        (susceptibleValue p q (susceptibleBranch p a) a (reformedBranch p a) k)
        (addictedValue p q k) C <
      bellmanObj p q (susceptibleBranch p a) a (reformedBranch p a)
        (susceptibleValue p q (susceptibleBranch p a) a (reformedBranch p a) k)
        (addictedValue p q k) (staticSusceptibleContact q))
    (hbound : ∀ a ∈ Set.Icc 0 aMax, ∀ k : ℕ, ∀ C ∈ Set.Icc cLow (staticSusceptibleContact q),
      let s := susceptibleBranch p a
      let st := reformedBranch p a
      let K := q.δ * (susceptibleValue p q s a st k - addictedValue p q k)
      let Bc := p.β * reducingFn p st * a
      let Ac := a * staticAddictedContact q + st * staticReformedContact q
      let D := meanContact q s a st C
      K * ((Bc * Ac / D ^ 2) ^ 2 + 2 * s * (Bc * Ac) / D ^ 3) <
        flowUtilityStrongConcavity q) :
    (∀ k : ℕ,
      ContinuousOn (fun a ↦ optimalContact p q (susceptibleBranch p a) a (reformedBranch p a) k)
        (Set.Icc 0 aMax)) ∧
    ContinuousOn (adaptiveBranchModifier p q) (Set.Icc 0 aMax) ∧
    ContinuousOn (fun a ↦ classicalBranchCurve p a / adaptiveBranchModifier p q a)
      (Set.Ioc 0 aMax) := by
  set c0 := staticSusceptibleContact q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hc0_bs : c0 < q.bs := by
    dsimp [c0]; rw [staticSusceptibleContact_def]; linarith [hq.bs_pos]
  have hs_pos_on : ∀ a ∈ Set.Icc 0 aMax, 0 < susceptibleBranch p a := fun a ha ↦
    (susceptibleBranch_pos_iff hp ha.1).mpr (ha.2.trans_lt haMax_lt)
  have hst_nn_on : ∀ a ∈ Set.Icc 0 aMax, 0 ≤ reformedBranch p a := fun a ha ↦
    reformedBranch_nonneg hp ha.1
  have hsum_on : ∀ a : ℝ, susceptibleBranch p a + a + reformedBranch p a = 1 := fun a ↦ by
    rw [susceptibleBranch_def]; ring
  have hinterior_on : ∀ a ∈ Set.Icc 0 aMax, ∀ k : ℕ, ∀ C ∈ Set.Icc 0 c0,
      IsMaxOn (bellmanObj p q (susceptibleBranch p a) a (reformedBranch p a)
        (susceptibleValue p q (susceptibleBranch p a) a (reformedBranch p a) k)
        (addictedValue p q k)) (Set.Icc 0 c0) C → cLow < C := by
    intro a ha k C hC hmax
    by_contra hle_cLow
    push Not at hle_cLow
    have hlt := hdom a ha k C ⟨hC.1, hle_cLow⟩
    have hle : bellmanObj p q (susceptibleBranch p a) a (reformedBranch p a)
        (susceptibleValue p q (susceptibleBranch p a) a (reformedBranch p a) k)
        (addictedValue p q k) c0 ≤
      bellmanObj p q (susceptibleBranch p a) a (reformedBranch p a)
        (susceptibleValue p q (susceptibleBranch p a) a (reformedBranch p a) k)
        (addictedValue p q k) C := hmax ⟨hc0_pos.le, le_rfl⟩
    linarith
  have hind : ∀ k : ℕ,
      ContinuousOn (fun a ↦ susceptibleValue p q (susceptibleBranch p a) a (reformedBranch p a) k)
        (Set.Icc 0 aMax) ∧
      ContinuousOn (fun a ↦ optimalContact p q (susceptibleBranch p a) a (reformedBranch p a) k)
        (Set.Icc 0 aMax) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · have heq : (fun a ↦ susceptibleValue p q (susceptibleBranch p a) a (reformedBranch p a) 0) =
            fun _ ↦ 0 := by ext a; exact susceptibleValue_zero p q _ _ _
        rw [heq]; exact continuousOn_const
      · have heq : (fun a ↦ optimalContact p q (susceptibleBranch p a) a (reformedBranch p a) 0) =
            fun _ ↦ c0 := by ext a; exact optimalContact_zero p q _ _ _
        rw [heq]; exact continuousOn_const
    | succ m ih =>
      obtain ⟨ihV, _⟩ := ih
      set s := susceptibleBranch p
      set st := reformedBranch p
      set Vm : ℝ → ℝ := fun a ↦ susceptibleValue p q (s a) a (st a) m
      set cm : ℝ → ℝ := fun a ↦ optimalContact p q (s a) a (st a) (m + 1)
      have hs_cont : ContinuousOn s (Set.Icc 0 aMax) := fun a ha ↦
        (continuousAt_susceptibleBranch_of_nonneg' hp ha.1).continuousWithinAt
      have hst_cont : ContinuousOn st (Set.Icc 0 aMax) := fun a ha ↦
        (continuousAt_reformedBranch_of_nonneg' hp ha.1).continuousWithinAt
      have hcm_cont : ContinuousOn cm (Set.Icc 0 aMax) := by
        rw [Metric.continuousOn_iff]
        intro a₀ ha₀_mem ε hε_pos
        by_contra hnot
        push Not at hnot
        have hex : ∀ n : ℕ, ∃ u : ℝ,
            u ∈ Set.Icc 0 aMax ∧ dist u a₀ < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (cm u) (cm a₀) :=
          fun n ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
        choose u hu_mem hu_dist hu_far using hex
        have hu_tend : Tendsto u atTop (𝓝 a₀) := by
          rw [tendsto_iff_dist_tendsto_zero]
          exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hu_dist n).le)
            tendsto_one_div_add_atTop_nhds_zero_nat
        have hmem_Icc : ∀ n, cm (u n) ∈ Set.Icc 0 c0 := fun n ↦
          optimalContact_mem_Icc p hq (hs_pos_on _ (hu_mem n)).le (hu_mem n).1
            (hst_nn_on _ (hu_mem n)) (hsum_on _) (m + 1)
        obtain ⟨cStar, hcStar_mem, ψ, hψ_mono, hc_tend⟩ :=
          isCompact_Icc.tendsto_subseq hmem_Icc
        have hw_tend : Tendsto (fun n ↦ u (ψ n)) atTop (𝓝 a₀) :=
          hu_tend.comp hψ_mono.tendsto_atTop
        have hw_within : Tendsto (fun n ↦ u (ψ n)) atTop (𝓝[Set.Icc 0 aMax] a₀) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_tend
            (Eventually.of_forall fun n ↦ hu_mem (ψ n))
        have hV_tend : Tendsto (fun n ↦ Vm (u (ψ n))) atTop (𝓝 (Vm a₀)) :=
          (ihV a₀ ha₀_mem).tendsto.comp hw_within
        have hs_tend : Tendsto (fun n ↦ s (u (ψ n))) atTop (𝓝 (s a₀)) :=
          (hs_cont a₀ ha₀_mem).tendsto.comp hw_within
        have hst_tend : Tendsto (fun n ↦ st (u (ψ n))) atTop (𝓝 (st a₀)) :=
          (hst_cont a₀ ha₀_mem).tendsto.comp hw_within
        have hca0_mem : cm a₀ ∈ Set.Icc 0 c0 :=
          optimalContact_mem_Icc p hq (hs_pos_on _ ha₀_mem).le ha₀_mem.1 (hst_nn_on _ ha₀_mem)
            (hsum_on _) (m + 1)
        have hca0_max : IsMaxOn (bellmanObj p q (s a₀) a₀ (st a₀) (Vm a₀)
            (addictedValue p q m)) (Set.Icc 0 c0) (cm a₀) :=
          isMaxOn_optimalContact p hq (hs_pos_on _ ha₀_mem).le ha₀_mem.1 (hst_nn_on _ ha₀_mem)
            (hsum_on _) m
        have hca0_gt : cLow < cm a₀ := hinterior_on a₀ ha₀_mem m (cm a₀) hca0_mem hca0_max
        have hcwn_gt : ∀ n, cLow < cm (u (ψ n)) := fun n ↦
          hinterior_on (u (ψ n)) (hu_mem (ψ n)) m (cm (u (ψ n)))
            (hmem_Icc (ψ n))
            (isMaxOn_optimalContact p hq (hs_pos_on _ (hu_mem (ψ n))).le (hu_mem (ψ n)).1
              (hst_nn_on _ (hu_mem (ψ n))) (hsum_on _) m)
        have hcStar_ge : cLow ≤ cStar :=
          le_of_tendsto_of_tendsto' tendsto_const_nhds hc_tend fun n ↦ (hcwn_gt n).le
        have hJ1_tend : Tendsto
            (fun n ↦ bellmanObj p q (s (u (ψ n))) (u (ψ n)) (st (u (ψ n))) (Vm (u (ψ n)))
              (addictedValue p q m) (cm (u (ψ n))))
            atTop
            (𝓝 (bellmanObj p q (s a₀) a₀ (st a₀) (Vm a₀) (addictedValue p q m) cStar)) :=
          tendsto_bellmanObj_on_pos hp hq (hs_pos_on _ ha₀_mem) ha₀_mem.1 (hst_nn_on _ ha₀_mem)
            (hcLow_pos.trans_le hcStar_ge) hs_tend hw_tend hst_tend hV_tend hc_tend
        have hJ2_tend : Tendsto
            (fun n ↦ bellmanObj p q (s (u (ψ n))) (u (ψ n)) (st (u (ψ n))) (Vm (u (ψ n)))
              (addictedValue p q m) (cm a₀))
            atTop
            (𝓝 (bellmanObj p q (s a₀) a₀ (st a₀) (Vm a₀) (addictedValue p q m) (cm a₀))) :=
          tendsto_bellmanObj_on_pos hp hq (hs_pos_on _ ha₀_mem) ha₀_mem.1 (hst_nn_on _ ha₀_mem)
            (hcLow_pos.trans hca0_gt) hs_tend hw_tend hst_tend hV_tend tendsto_const_nhds
        have hle_J : bellmanObj p q (s a₀) a₀ (st a₀) (Vm a₀) (addictedValue p q m) (cm a₀) ≤
            bellmanObj p q (s a₀) a₀ (st a₀) (Vm a₀) (addictedValue p q m) cStar :=
          le_of_tendsto_of_tendsto' hJ2_tend hJ1_tend fun n ↦
            isMaxOn_optimalContact p hq (hs_pos_on _ (hu_mem (ψ n))).le (hu_mem (ψ n)).1
              (hst_nn_on _ (hu_mem (ψ n))) (hsum_on _) m hca0_mem
        have hcStar_max : IsMaxOn (bellmanObj p q (s a₀) a₀ (st a₀) (Vm a₀)
            (addictedValue p q m)) (Set.Icc 0 c0) cStar := fun c hc ↦
          (hca0_max hc).trans hle_J
        have hK_nn : 0 ≤ q.δ * (Vm a₀ - addictedValue p q m) := mul_nonneg hq.delta_pos.le
          (sub_nonneg.mpr (addictedValue_le_susceptibleValue_of_s_pos hp hq
            (hs_pos_on _ ha₀_mem) ha₀_mem.1 (hst_nn_on _ ha₀_mem) m))
        have heq : cStar = cm a₀ := unique_isMaxOn_of_strictAnti_deriv hcLow_pos
          (fun c hc ↦ hasDerivAt_bellmanObj_exact hq (hs_pos_on _ ha₀_mem) ha₀_mem.1
            (hst_nn_on _ ha₀_mem) ⟨hcLow_pos.trans_le hc.1, hc.2.trans_lt hc0_bs⟩)
          (strictAntiOn_objDeriv_of_secondDeriv hp hq (hs_pos_on _ ha₀_mem) ha₀_mem.1
            (hst_nn_on _ ha₀_mem) hK_nn hcLow_pos (hbound a₀ ha₀_mem m))
          (hinterior_on a₀ ha₀_mem m)
          hcStar_mem hcStar_max hca0_mem hca0_max
        have hdist_lim : Tendsto (fun n ↦ dist (cm (u (ψ n))) (cm a₀)) atTop (𝓝 0) := by
          simpa [heq] using hc_tend.dist (tendsto_const_nhds (x := cm a₀))
        have hle0 : ε ≤ 0 :=
          le_of_tendsto_of_tendsto' tendsto_const_nhds hdist_lim fun n ↦ hu_far (ψ n)
        linarith
      refine ⟨?_, hcm_cont⟩
      have hcm_pos : ∀ a ∈ Set.Icc 0 aMax, 0 < cm a := fun a ha ↦ by
        have hcm_mem := optimalContact_mem_Icc p hq (hs_pos_on a ha).le ha.1 (hst_nn_on a ha)
          (hsum_on a) (m + 1)
        have hcm_max := isMaxOn_optimalContact p hq (hs_pos_on a ha).le ha.1 (hst_nn_on a ha)
          (hsum_on a) m
        exact hcLow_pos.trans (hinterior_on a ha m (cm a) hcm_mem hcm_max)
      have hcomp : ContinuousOn
          (fun a ↦ bellmanObj p q (s a) a (st a) (Vm a) (addictedValue p q m) (cm a))
          (Set.Icc 0 aMax) :=
        continuousOn_bellmanObj_comp hp hq hs_pos_on (fun _ ha ↦ ha.1) hst_nn_on hcm_pos
          hs_cont hst_cont ihV hcm_cont
      refine hcomp.congr fun a ha ↦ ?_
      exact susceptibleValue_succ_eq_bellmanObj p q (s a) a (st a) m
        (optimalContact_mem_Icc p hq (hs_pos_on a ha).le ha.1 (hst_nn_on a ha) (hsum_on a) (m + 1))
        (isMaxOn_optimalContact p hq (hs_pos_on a ha).le ha.1 (hst_nn_on a ha) (hsum_on a) m)
  have hcs_cont : ContinuousOn (adaptiveBranchContact p q) (Set.Icc 0 aMax) := by
    change ContinuousOn (fun a ↦ adaptiveBranchContact p q a) (Set.Icc 0 aMax)
    simp_rw [adaptiveBranchContact_def]
    exact (hind q.τ).2
  have hmean_cont : ContinuousOn
      (fun a ↦ meanContact q (susceptibleBranch p a) a (reformedBranch p a)
        (adaptiveBranchContact p q a))
      (Set.Icc 0 aMax) := by
    simp_rw [meanContact_def]
    have hs_cont : ContinuousOn (susceptibleBranch p) (Set.Icc 0 aMax) := fun a ha ↦
      (continuousAt_susceptibleBranch_of_nonneg' hp ha.1).continuousWithinAt
    have hst_cont : ContinuousOn (reformedBranch p) (Set.Icc 0 aMax) := fun a ha ↦
      (continuousAt_reformedBranch_of_nonneg' hp ha.1).continuousWithinAt
    exact ((hs_cont.mul hcs_cont).add (continuousOn_id.mul continuousOn_const)).add
      (hst_cont.mul continuousOn_const)
  have hmean_pos_on : ∀ a ∈ Set.Icc 0 aMax,
      0 < meanContact q (susceptibleBranch p a) a (reformedBranch p a)
        (adaptiveBranchContact p q a) := by
    intro a ha
    have hcm_mem := optimalContact_mem_Icc p hq (hs_pos_on a ha).le ha.1 (hst_nn_on a ha)
      (hsum_on a) q.τ
    have hcs_gt : cLow < adaptiveBranchContact p q a := by
      cases htau : q.τ with
      | zero =>
        rw [adaptiveBranchContact_def, htau, optimalContact_zero]
        exact hcLow_lt
      | succ m =>
        rw [adaptiveBranchContact_def, htau]
        exact hinterior_on a ha m _ (by simpa [htau] using hcm_mem)
          (isMaxOn_optimalContact p hq (hs_pos_on a ha).le ha.1 (hst_nn_on a ha) (hsum_on a) m)
    rw [meanContact_def]
    have hca : 0 < staticAddictedContact q := staticAddictedContact_pos hq
    have hcr : 0 < staticReformedContact q := by
      rw [staticReformedContact_eq hq]; exact hc0_pos
    linarith [mul_pos (hs_pos_on a ha) (hcLow_pos.trans hcs_gt), mul_nonneg ha.1 hca.le,
      mul_nonneg (hst_nn_on a ha) hcr.le]
  have hmod_cont : ContinuousOn (adaptiveBranchModifier p q) (Set.Icc 0 aMax) := by
    change ContinuousOn (fun a ↦ adaptiveBranchModifier p q a) (Set.Icc 0 aMax)
    simp_rw [adaptiveBranchModifier_def, mixingFactor_def]
    exact hcs_cont.div hmean_cont fun a ha ↦ (hmean_pos_on a ha).ne'
  refine ⟨fun k ↦ (hind k).2, hmod_cont, ?_⟩
  have hsub : Set.Ioc 0 aMax ⊆ Set.Ioo 0 (maxAddictedPrevalence p) := fun a ha ↦
    ⟨ha.1, ha.2.trans_lt haMax_lt⟩
  have hsub2 : Set.Ioc 0 aMax ⊆ Set.Icc 0 aMax := fun a ha ↦ ⟨ha.1.le, ha.2⟩
  refine ((continuousOn_classicalBranchCurve hp).mono hsub).div (hmod_cont.mono hsub2)
    fun a ha ↦ ?_
  have hmem := hsub2 ha
  have hcm_mem := optimalContact_mem_Icc p hq (hs_pos_on a hmem).le hmem.1 (hst_nn_on a hmem)
    (hsum_on a) q.τ
  have hcs_pos : 0 < adaptiveBranchContact p q a := hcLow_pos.trans_le (by
    cases htau : q.τ with
    | zero =>
      rw [adaptiveBranchContact_def, htau, optimalContact_zero]
      exact hcLow_lt.le
    | succ m =>
      rw [adaptiveBranchContact_def, htau]
      exact (hinterior_on a hmem m _ (by simpa [htau] using hcm_mem)
        (isMaxOn_optimalContact p hq (hs_pos_on a hmem).le hmem.1 (hst_nn_on a hmem)
          (hsum_on a) m)).le)
  rw [adaptiveBranchModifier_def, mixingFactor_def]
  exact (div_pos hcs_pos (hmean_pos_on a hmem)).ne'

end Papers.arxiv_2607_00421

end
