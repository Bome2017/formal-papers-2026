module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.MaskingBoundary
public import Papers.arxiv_2608_23554.DiscretizationDTC
public import Papers.arxiv_2608_23554.MaskingEffectiveTC
public import Papers.arxiv_2608_23554.MainTheoremUniform

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Pure Masking Boundary ($p_M = 1$): Discretization and Effective Total Correlation Bounds

This module proves the discretization error bounds for the pure masking process ($p_M = 1$,
$q_0 > 0$) on the reachable alphabet `Option (Fin S)`:

1. `discrErrStep_mask_le_two_mul_step`: sharp step-size discretization bound
   $\mathcal{L}_{\mathrm{discr}}^{(k)} \le 2(\ell - u)(\mathrm{DTC}(X_u) - \mathrm{DTC}(X_\ell))$
   for $0 < u \le \ell$ with $\ell - u \le 1$, via the exact $k = 0$ Grönwall inequality
   ($\partial_t \partial_v I(X_t^i; X_v^{-i}) = -\partial_v I(X_t^i; X_v^{-i})$).
2. `dualTotalCorrelation_mask_antitone_pos`: antitonicity of `dualTotalCorrelation` along the
   masking forward process ($q_0 > 0$).
3. `prop_main_discr_mask_pos`: Proposition 3 at $p_M = 1$ ($q_0 > 0$)
   with sharp constant $2\kappa \le 74\kappa$.
4. `sum_discrErrStep_mask_le_effectiveTotalCorrelation`: Appendix D discretization bound
   (`appendix/etc.tex`, lines 48–50):
   $\sum_{k=0}^{N-1} \mathcal{L}_{\mathrm{discr}}^{(k)} \le 2\kappa\,\mathcal{D}(q_0)$.

## Main declarations

- `Papers.arxiv_2608_23554.discrErrStep_mask_le_two_mul_step`,
  `Papers.arxiv_2608_23554.dualTotalCorrelation_mask_antitone_pos`,
  `Papers.arxiv_2608_23554.prop_main_discr_mask_pos`,
  `Papers.arxiv_2608_23554.sum_discrErrStep_mask_le_effectiveTotalCorrelation`.

## Source correspondence

- `results.tex`:
  `prop_main_discr_mask_pos`.
- `appendix/etc.tex` (lines 43–51):
  `discrErrStep_mask_le_two_mul_step`, `sum_discrErrStep_mask_le_effectiveTotalCorrelation`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_23554

open Finset Matrix MeasureTheory Set Topology

public section

variable {d : ℕ}

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith

private lemma hasDerivAt_optMask_forwardMarginal (S : ℕ)
    (w : (Fin d → Option (Fin S)) → ℝ) (v : ℝ) (z : Fin d → Option (Fin S)) :
    HasDerivAt (fun v' ↦ forwardMarginal w (fun _ ↦ optMaskTransition S v') z)
      (∑ y : Fin d → Option (Fin S),
        forwardMarginal w (fun _ ↦ optMaskTransition S v) y *
          productRateMatrix d (optMaskQtok S) y z) v := by
  have hfun : (fun v' ↦ forwardMarginal w (fun _ ↦ optMaskTransition S v') z) =
      fun v' ↦ ∑ x0 : Fin d → Option (Fin S),
        w x0 * ∏ k : Fin d, optMaskTransition S v' (x0 k) (z k) := by
    ext v'; rw [forwardMarginal_def]; simp only [productTransition_apply]
  rw [hfun]
  have hterm : ∀ x0 ∈ (univ : Finset (Fin d → Option (Fin S))),
      HasDerivAt (fun v' ↦ w x0 * ∏ k : Fin d, optMaskTransition S v' (x0 k) (z k))
        (w x0 * ∑ y : Fin d → Option (Fin S),
          (∏ k : Fin d, optMaskTransition S v (x0 k) (y k)) *
            productRateMatrix d (optMaskQtok S) y z) v := by
    intro x0 _
    have hprod := hasDerivAt_product_kolmogorov
      (fun s k b ↦ optMaskTransition S s (x0 k) b)
      (fun _ _ ↦ coordRateMatrix (optMaskQtok S)) v
      (fun k b ↦ by
        have hd := hasDerivAt_optMaskTransition S v (x0 k) b
        rwa [Matrix.mul_apply] at hd) z
    rw [indepRateMatrix_const] at hprod
    exact hprod.const_mul (w x0)
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  simp_rw [forwardMarginal_def, productTransition_apply, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

private lemma twoTimeLooJoint_optMask_eq_looMarginal (S : ℕ)
    (q0 : (Fin d → Option (Fin S)) → ℝ) (t v' : ℝ) (i : Fin d)
    (zM : {j : Fin d // j ≠ i} → Option (Fin S)) (a : Option (Fin S)) :
    twoTimeLooJoint q0 (fun _ ↦ optMaskTransition S t)
      (fun _ ↦ optMaskTransition S (v' - t)) i zM a =
    looMarginal
      (forwardMarginal (fun x0 ↦ q0 x0 * optMaskTransition S t (x0 i) a)
        (fun _ ↦ optMaskTransition S v')) i zM := by
  have htv : optMaskTransition S t * optMaskTransition S (v' - t) = optMaskTransition S v' := by
    rw [optMaskTransition_mul, add_sub_cancel]
  rw [twoTimeLooJoint_def, looMarginal_def]
  simp_rw [htv, forwardMarginal_def]
  rw [sum_comm]
  refine sum_congr rfl fun x0 _ ↦ ?_
  have hsplit : ∀ c : Option (Fin S),
      q0 x0 * optMaskTransition S t (x0 i) a *
        productTransition (fun _ ↦ optMaskTransition S v') x0 (insertCoord i zM c) =
      optMaskTransition S v' (x0 i) c *
        (q0 x0 * optMaskTransition S t (x0 i) a *
          ∏ j : {j : Fin d // j ≠ i}, optMaskTransition S v' (x0 j.1) (zM j)) := by
    intro c
    rw [productTransition_eq_mul_erase _ x0 (insertCoord i zM c) i, insertCoord_same]
    have hprod : (∏ j : {j : Fin d // j ≠ i},
        optMaskTransition S v' (x0 j.1) (insertCoord i zM c j.1)) =
        ∏ j : {j : Fin d // j ≠ i}, optMaskTransition S v' (x0 j.1) (zM j) :=
      prod_congr rfl fun j _ ↦ by rw [insertCoord_other i zM c j.2]
    rw [hprod]; ring
  simp_rw [hsplit, ← sum_mul, sum_optMaskTransition_row S v' (x0 i), one_mul]

private lemma hasDerivAt_optMask_twoTimeLooCondProb_t (S : ℕ)
    (q0 : (Fin d → Option (Fin S)) → ℝ) (v t : ℝ) (i : Fin d)
    (zM : {j : Fin d // j ≠ i} → Option (Fin S)) (a : Option (Fin S)) :
    HasDerivAt
      (fun t' ↦ twoTimeLooCondProb q0 (fun _ ↦ optMaskTransition S t')
        (fun _ ↦ optMaskTransition S (v - t')) i zM a)
      (∑ c : Option (Fin S),
        twoTimeLooCondProb q0 (fun _ ↦ optMaskTransition S t)
          (fun _ ↦ optMaskTransition S (v - t)) i zM c *
          coordRateMatrix (optMaskQtok S) c a) t := by
  have hmul : ∀ r : ℝ, (fun _ : Fin d ↦ optMaskTransition S r * optMaskTransition S (v - r)) =
      fun _ ↦ optMaskTransition S v := fun r ↦ funext fun _ ↦ by
    rw [optMaskTransition_mul, add_sub_cancel]
  let w : Option (Fin S) → ℝ :=
    looCondProb (forwardMarginal q0 (Function.update (fun _ : Fin d ↦ optMaskTransition S v) i 1))
      i zM
  have hfun : (fun t' ↦ twoTimeLooCondProb q0 (fun _ ↦ optMaskTransition S t')
      (fun _ ↦ optMaskTransition S (v - t')) i zM a) =
      fun t' ↦ ∑ c : Option (Fin S), w c * optMaskTransition S t' c a := by
    ext t'; rw [twoTimeLooCondProb_def, hmul t']
  rw [hfun]
  have hterm : ∀ c ∈ (univ : Finset (Option (Fin S))),
      HasDerivAt (fun t' ↦ w c * optMaskTransition S t' c a)
        (w c * ∑ b : Option (Fin S),
          optMaskTransition S t c b * coordRateMatrix (optMaskQtok S) b a) t := fun c _ ↦ by
    have hd := hasDerivAt_optMaskTransition S t c a
    rw [Matrix.mul_apply] at hd
    exact hd.const_mul (w c)
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  have hw_t : ∀ b : Option (Fin S),
      twoTimeLooCondProb q0 (fun _ ↦ optMaskTransition S t)
        (fun _ ↦ optMaskTransition S (v - t)) i zM b =
      ∑ c : Option (Fin S), w c * optMaskTransition S t c b := fun b ↦ by
    rw [twoTimeLooCondProb_def, hmul t]
  simp_rw [hw_t, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

private lemma continuousOn_upper_triangle_integral {u ℓ : ℝ} (huℓ : u ≤ ℓ) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc u ℓ ×ˢ Set.Icc u ℓ)) :
    ContinuousOn (fun t ↦ ∫ v in t..ℓ, f t v) (Set.Icc u ℓ) := by
  have hcomp : IsCompact (Set.Icc u ℓ ×ˢ Set.Icc u ℓ) := isCompact_Icc.prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous hf
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hf
  have hM_nn : 0 ≤ M := by
    have h0 := hM (u, u) ⟨left_mem_Icc.mpr huℓ, left_mem_Icc.mpr huℓ⟩
    exact le_trans (norm_nonneg _) h0
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hδ1_pos : 0 < ε / (2 * (ℓ - u + 1)) := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (ℓ - u + 1))) hδ1_pos
  let δ := min δ₁ (ε / (2 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  refine ⟨δ, hδ_pos, fun t' ht' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hsplit : (∫ v in t'..ℓ, f t' v) - (∫ v in t..ℓ, f t v) =
      (∫ v in t'..ℓ, (f t' v - f t v)) + (∫ v in t'..t, f t v) := by
    have hi1 : IntervalIntegrable (fun v ↦ f t' v) volume t' ℓ :=
      (hf.comp (s := Set.Icc t' ℓ) (continuous_const.prodMk continuous_id).continuousOn
        fun v hv ↦ ⟨ht', ⟨le_trans ht'.1 hv.1, hv.2⟩⟩).intervalIntegrable_of_Icc ht'.2
    have hi2 : IntervalIntegrable (fun v ↦ f t v) volume t' ℓ :=
      (hf.comp (s := Set.Icc t' ℓ) (continuous_const.prodMk continuous_id).continuousOn
        fun v hv ↦ ⟨ht, ⟨le_trans ht'.1 hv.1, hv.2⟩⟩).intervalIntegrable_of_Icc ht'.2
    have hi2_t : IntervalIntegrable (fun v ↦ f t v) volume t ℓ :=
      (hf.comp (s := Set.Icc t ℓ) (continuous_const.prodMk continuous_id).continuousOn
        fun v hv ↦ ⟨ht, ⟨le_trans ht.1 hv.1, hv.2⟩⟩).intervalIntegrable_of_Icc ht.2
    have hi3 : IntervalIntegrable (fun v ↦ f t v) volume t' t :=
      (hf.comp (s := Set.uIcc t' t)
        (continuous_const.prodMk continuous_id).continuousOn fun v hv ↦ by
        rw [Set.mem_uIcc] at hv
        rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨ht, ⟨le_trans ht'.1 h1, le_trans h2 ht.2⟩⟩
        · exact ⟨ht, ⟨le_trans ht.1 h1, le_trans h2 ht'.2⟩⟩).intervalIntegrable
    rw [intervalIntegral.integral_sub hi1 hi2,
      ← intervalIntegral.integral_add_adjacent_intervals hi3 hi2_t]
    ring
  rw [hsplit]
  have hb1 : |(∫ v in t'..ℓ, (f t' v - f t v))| ≤ (ε / (2 * (ℓ - u + 1))) * (ℓ - t') := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t') (b := ℓ)
      (f := fun v ↦ f t' v - f t v) (C := ε / (2 * (ℓ - u + 1))) fun v hv ↦ by
        rw [Set.uIoc_of_le ht'.2] at hv
        have hv_icc : v ∈ Set.Icc u ℓ := ⟨le_trans ht'.1 hv.1.le, hv.2⟩
        have hpd : dist (t', v) (t, v) < δ₁ := by
          rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
          exact lt_of_lt_of_le hdist (min_le_left _ _)
        have hlt := hδ₁ (t', v) ⟨ht', hv_icc⟩ (t, v) ⟨ht, hv_icc⟩ hpd
        rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair] at hlt
        rw [Real.norm_eq_abs]
        exact hlt.le
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht'.2)] using hnorm
  have hb2 : |(∫ v in t'..t, f t v)| ≤ M * |t - t'| := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t') (b := t)
      (f := fun v ↦ f t v) (C := M) fun v hv ↦ by
        have hv_icc : v ∈ Set.Icc u ℓ := by
          rw [Set.mem_uIoc] at hv
          rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨le_trans ht'.1 h1.le, le_trans h2 ht.2⟩
          · exact ⟨le_trans ht.1 h1.le, le_trans h2 ht'.2⟩
        simpa only [Function.uncurry_apply_pair] using hM (t, v) ⟨ht, hv_icc⟩
    simpa only [Real.norm_eq_abs] using hnorm
  have h1 : (ε / (2 * (ℓ - u + 1))) * (ℓ - t') < ε / 2 := by
    have hle1 : ℓ - t' < ℓ - u + 1 := by linarith [ht'.1]
    calc (ε / (2 * (ℓ - u + 1))) * (ℓ - t')
        < (ε / (2 * (ℓ - u + 1))) * (ℓ - u + 1) :=
          mul_lt_mul_of_pos_left hle1 hδ1_pos
      _ = ε / 2 := by field_simp [show (ℓ - u + 1 : ℝ) ≠ 0 by linarith]
  have h2 : M * |t - t'| < ε / 2 := by
    have hdt : |t - t'| < ε / (2 * (M + 1)) := by
      rw [abs_sub_comm]; exact lt_of_lt_of_le hdist (min_le_right _ _)
    calc M * |t - t'|
        ≤ M * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hdt.le hM_nn
      _ < (M + 1) * (ε / (2 * (M + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]
  calc |(∫ v in t'..ℓ, (f t' v - f t v)) + (∫ v in t'..t, f t v)|
      ≤ |(∫ v in t'..ℓ, (f t' v - f t v))| + |(∫ v in t'..t, f t v)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hb1 h1) (lt_of_le_of_lt hb2 h2)
    _ = ε := add_halves ε

private lemma continuousOn_sum_finset {α X : Type*} [TopologicalSpace X]
    (s : Finset α) {f : α → X → ℝ} {t : Set X}
    (hf : ∀ a ∈ s, ContinuousOn (f a) t) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun b hb ↦ hf b (mem_insert_of_mem hb))

/-- **Sharp step-size discretization bound for pure masking ($p_M = 1$, $q_0 > 0$)**:
for $0 < u \le \ell$ with $\ell - u \le 1$,
$$\mathcal{L}_{\mathrm{discr}}^{(k)} \le
  2 (\ell - u) \bigl(\mathrm{DTC}(X_u) - \mathrm{DTC}(X_\ell)\bigr).$$ -/
theorem discrErrStep_mask_le_two_mul_step (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0)
    {u ℓ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ) (hstep1 : ℓ - u ≤ 1) :
    let qOpt := optLiftDist q0
    let P := fun r (_ : Fin d) ↦ optMaskTransition S r
    let qJoint := fun t ↦ twoTimeJoint (forwardMarginal qOpt (P t)) (P (ℓ - t))
    let sTrue := fun t ↦ concreteScore (forwardMarginal qOpt (P t))
    let sTilde := fun t xEll y x ↦ bayesOptScore qOpt (P t) (P (ℓ - t)) xEll y x
    discrErrStep (fun _ ↦ optMaskQtok S) qJoint sTrue sTilde u ℓ ≤
      2 * (ℓ - u) * (dualTotalCorrelation (forwardMarginal qOpt (P u)) -
        dualTotalCorrelation (forwardMarginal qOpt (P ℓ))) := by
  intro qOpt P qJoint sTrue sTilde
  have hP_cont : ∀ a b : Option (Fin S), Continuous (fun r ↦ optMaskTransition S r a b) :=
    fun a b ↦ continuous_iff_continuousAt.mpr fun r ↦
      (hasDerivAt_optMaskTransition S r a b).continuousAt
  have hfm_cont : ∀ z : Fin d → Option (Fin S),
      Continuous (fun r ↦ forwardMarginal qOpt (P r) z) := by
    intro z
    have hfun : (fun r ↦ forwardMarginal qOpt (P r) z) =
        fun r ↦ ∑ x0 : Fin d → Option (Fin S),
          qOpt x0 * ∏ k : Fin d, optMaskTransition S r (x0 k) (z k) := by
      ext r; rw [forwardMarginal_def]; simp only [productTransition_apply, P]
    rw [hfun]; fun_prop
  have hloo_cont : ∀ (i : Fin d) (zM : {j : Fin d // j ≠ i} → Option (Fin S)),
      Continuous (fun r ↦ looMarginal (forwardMarginal qOpt (P r)) i zM) := fun i zM ↦ by
    have hfun : (fun r ↦ looMarginal (forwardMarginal qOpt (P r)) i zM) =
        fun r ↦ ∑ c : Option (Fin S), forwardMarginal qOpt (P r) (insertCoord i zM c) :=
      funext fun r ↦ looMarginal_def _ i zM
    rw [hfun]; fun_prop
  have hP_mul : ∀ t v : ℝ, (fun j : Fin d ↦ P t j * P (v - t) j) = P v := fun t v ↦
    funext fun _ ↦ by
      change optMaskTransition S t * optMaskTransition S (v - t) = optMaskTransition S v
      rw [optMaskTransition_mul, add_sub_cancel]
  have hqt_pos : ∀ t ∈ Set.Icc u ℓ, ∀ z : Fin d → Option (Fin S),
      0 < forwardMarginal qOpt (P t) z := fun t ht z ↦
    optMask_marginal_pos S hq0_pos (lt_of_lt_of_le hu ht.1) z
  have hloo_pos : ∀ v ∈ Set.Icc u ℓ, ∀ (i : Fin d) (zM : {j : Fin d // j ≠ i} → Option (Fin S)),
      0 < looMarginal (forwardMarginal qOpt (P v)) i zM := fun v hv i zM ↦ by
    have hle := le_looMarginal (fun z ↦ (hqt_pos v hv z).le) (insertCoord i zM none) i
    rw [eraseCoord_insertCoord] at hle
    exact lt_of_lt_of_le (hqt_pos v hv (insertCoord i zM none)) hle
  have hjoint_pos : ∀ t ∈ Set.Icc u ℓ, ∀ v ∈ Set.Icc u ℓ, ∀ (i : Fin d)
      (zM : {j : Fin d // j ≠ i} → Option (Fin S)) (a : Option (Fin S)),
      0 < twoTimeLooJoint qOpt (P t) (P (v - t)) i zM a := fun t ht v hv i zM a ↦
    twoTimeLooJoint_optMask_pos S hq0_pos (lt_of_lt_of_le hu ht.1) (lt_of_lt_of_le hu hv.1) i zM a
  have hcond_eq_div : ∀ (t v : ℝ) (i : Fin d) (zM : {j : Fin d // j ≠ i} → Option (Fin S))
      (a : Option (Fin S)),
      twoTimeLooCondProb qOpt (P t) (P (v - t)) i zM a =
        twoTimeLooJoint qOpt (P t) (P (v - t)) i zM a /
          looMarginal (forwardMarginal qOpt (P v)) i zM := fun t v i zM a ↦ by
    rw [twoTimeLooCondProb_eq_div_looMarginal qOpt i (sum_optMaskTransition_row S t)
      (sum_optMaskTransition_row S (v - t)), hP_mul t v]
  have hcond_pos : ∀ t ∈ Set.Icc u ℓ, ∀ v ∈ Set.Icc u ℓ, ∀ (i : Fin d)
      (zM : {j : Fin d // j ≠ i} → Option (Fin S)) (a : Option (Fin S)),
      0 < twoTimeLooCondProb qOpt (P t) (P (v - t)) i zM a := fun t ht v hv i zM a ↦ by
    rw [hcond_eq_div]; exact div_pos (hjoint_pos t ht v hv i zM a) (hloo_pos v hv i zM)
  have hcond_sum : ∀ t ∈ Set.Icc u ℓ, ∀ v ∈ Set.Icc u ℓ, ∀ (i : Fin d)
      (zM : {j : Fin d // j ≠ i} → Option (Fin S)),
      ∑ a : Option (Fin S), twoTimeLooCondProb qOpt (P t) (P (v - t)) i zM a = 1 :=
    fun t _ v hv i zM ↦ sum_twoTimeLooCondProb qOpt i (sum_optMaskTransition_row S t)
      (sum_optMaskTransition_row S (v - t)) zM (by rw [hP_mul t v]; exact (hloo_pos v hv i zM).ne')
  have hjoint_cont : ∀ (i : Fin d) (zM : {j : Fin d // j ≠ i} → Option (Fin S))
      (a : Option (Fin S)),
      Continuous (Function.uncurry fun t v ↦ twoTimeLooJoint qOpt (P t) (P (v - t)) i zM a) := by
    intro i zM a
    have hfun : (Function.uncurry fun t v ↦ twoTimeLooJoint qOpt (P t) (P (v - t)) i zM a) =
        fun p : ℝ × ℝ ↦ ∑ x0 : Fin d → Option (Fin S),
          qOpt x0 * optMaskTransition S p.1 (x0 i) a *
            ∏ j : {j : Fin d // j ≠ i}, optMaskTransition S p.2 (x0 j.1) (zM j) := by
      ext ⟨t, v⟩
      rw [Function.uncurry_apply_pair, twoTimeLooJoint_def]
      refine sum_congr rfl fun x0 _ ↦ congrArg _ (prod_congr rfl fun j _ ↦ ?_)
      change (optMaskTransition S t * optMaskTransition S (v - t)) (x0 j.1) (zM j) = _
      rw [optMaskTransition_mul, add_sub_cancel]
    rw [hfun]; fun_prop
  have hcond_cont : ∀ (i : Fin d) (zM : {j : Fin d // j ≠ i} → Option (Fin S)) (a : Option (Fin S)),
      ContinuousOn (Function.uncurry fun t v ↦ twoTimeLooCondProb qOpt (P t) (P (v - t)) i zM a)
        (Set.Icc u ℓ ×ˢ Set.Icc u ℓ) := by
    intro i zM a
    have hfun : (Function.uncurry fun t v ↦ twoTimeLooCondProb qOpt (P t) (P (v - t)) i zM a) =
        fun p : ℝ × ℝ ↦
          (Function.uncurry fun t v ↦ twoTimeLooJoint qOpt (P t) (P (v - t)) i zM a) p /
          looMarginal (forwardMarginal qOpt (P p.2)) i zM := by
      ext ⟨t, v⟩; exact hcond_eq_div t v i zM a
    rw [hfun]
    exact (hjoint_cont i zM a).continuousOn.div
      ((hloo_cont i zM).comp continuous_snd).continuousOn
      fun p hp ↦ (hloo_pos p.2 hp.2 i zM).ne'
  have hmix_cont : ∀ i : Fin d, ContinuousOn
      (Function.uncurry fun t v ↦ miMixedPartialDeriv (optMaskQtok S) (optMaskQtok S)
        (looMarginal (forwardMarginal qOpt (P v)) i)
        (twoTimeLooCondProb qOpt (P t) (P (v - t)) i))
      (Set.Icc u ℓ ×ˢ Set.Icc u ℓ) := by
    intro i
    have hfun : (Function.uncurry fun t v ↦ miMixedPartialDeriv (optMaskQtok S) (optMaskQtok S)
        (looMarginal (forwardMarginal qOpt (P v)) i)
        (twoTimeLooCondProb qOpt (P t) (P (v - t)) i)) =
        fun p : ℝ × ℝ ↦ ∑ zM : {j : Fin d // j ≠ i} → Option (Fin S),
          looMarginal (forwardMarginal qOpt (P p.2)) i zM *
            ∑ j : {j : Fin d // j ≠ i}, ∑ a : Option (Fin S), ∑ b : Option (Fin S),
              ∑ c : Option (Fin S),
                optMaskQtok S (zM j) b * optMaskQtok S a c *
                  twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i (updateEraseCoord zM j b) a *
                  ((twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i zM a /
                      twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i
                        (updateEraseCoord zM j b) a) *
                    Real.log ((twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i zM a /
                        twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i
                          (updateEraseCoord zM j b) a) /
                      (twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i zM c /
                        twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i
                          (updateEraseCoord zM j b) c)) +
                    (twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i zM c /
                      twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i
                        (updateEraseCoord zM j b) c) -
                    (twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i zM a /
                      twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i
                        (updateEraseCoord zM j b) a)) := by
      ext ⟨t, v⟩; exact miMixedPartialDeriv_def _ _ _ _
    rw [hfun]
    refine continuousOn_sum_finset _ fun zM _ ↦
      ((hloo_cont i zM).comp continuous_snd).continuousOn.mul
        (continuousOn_sum_finset _ fun j _ ↦ continuousOn_sum_finset _ fun a _ ↦
          continuousOn_sum_finset _ fun b _ ↦ continuousOn_sum_finset _ fun c _ ↦ ?_)
    have hrA : ContinuousOn (fun p : ℝ × ℝ ↦
        twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i zM a /
          twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i (updateEraseCoord zM j b) a)
        (Set.Icc u ℓ ×ˢ Set.Icc u ℓ) :=
      (hcond_cont i zM a).div (hcond_cont i (updateEraseCoord zM j b) a)
        fun p hp ↦ (hcond_pos p.1 hp.1 p.2 hp.2 i _ a).ne'
    have hrC : ContinuousOn (fun p : ℝ × ℝ ↦
        twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i zM c /
          twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i (updateEraseCoord zM j b) c)
        (Set.Icc u ℓ ×ˢ Set.Icc u ℓ) :=
      (hcond_cont i zM c).div (hcond_cont i (updateEraseCoord zM j b) c)
        fun p hp ↦ (hcond_pos p.1 hp.1 p.2 hp.2 i _ c).ne'
    have hlog : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (
        (twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i zM a /
          twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i (updateEraseCoord zM j b) a) /
        (twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i zM c /
          twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i (updateEraseCoord zM j b) c)))
        (Set.Icc u ℓ ×ˢ Set.Icc u ℓ) :=
      (hrA.div hrC fun p hp ↦ (div_pos (hcond_pos p.1 hp.1 p.2 hp.2 i zM c)
        (hcond_pos p.1 hp.1 p.2 hp.2 i _ c)).ne').log fun p hp ↦
        (div_pos (div_pos (hcond_pos p.1 hp.1 p.2 hp.2 i zM a) (hcond_pos p.1 hp.1 p.2 hp.2 i _ a))
          (div_pos (hcond_pos p.1 hp.1 p.2 hp.2 i zM c) (hcond_pos p.1 hp.1 p.2 hp.2 i _ c))).ne'
    exact ((continuousOn_const.mul (hcond_cont i (updateEraseCoord zM j b) a)).mul
      (((hrA.mul hlog).add hrC).sub hrA))
  have hmiV_cont : ∀ i : Fin d, ContinuousOn
      (Function.uncurry fun t v ↦ miPartialDerivV (optMaskQtok S)
        (looMarginal (forwardMarginal qOpt (P v)) i)
        (twoTimeLooCondProb qOpt (P t) (P (v - t)) i))
      (Set.Icc u ℓ ×ˢ Set.Icc u ℓ) := by
    intro i
    have hfun : (Function.uncurry fun t v ↦ miPartialDerivV (optMaskQtok S)
        (looMarginal (forwardMarginal qOpt (P v)) i)
        (twoTimeLooCondProb qOpt (P t) (P (v - t)) i)) =
        fun p : ℝ × ℝ ↦ ∑ zM : {j : Fin d // j ≠ i} → Option (Fin S),
          looMarginal (forwardMarginal qOpt (P p.2)) i zM *
            ∑ j : {j : Fin d // j ≠ i}, ∑ a : Option (Fin S), ∑ b : Option (Fin S),
              optMaskQtok S (zM j) b *
                twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i zM a *
                Real.log (twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i
                    (updateEraseCoord zM j b) a /
                  twoTimeLooCondProb qOpt (P p.1) (P (p.2 - p.1)) i zM a) := by
      ext ⟨t, v⟩; exact miPartialDerivV_def _ _ _
    rw [hfun]
    refine continuousOn_sum_finset _ fun zM _ ↦
      ((hloo_cont i zM).comp continuous_snd).continuousOn.mul
        (continuousOn_sum_finset _ fun j _ ↦ continuousOn_sum_finset _ fun a _ ↦
          continuousOn_sum_finset _ fun b _ ↦ ?_)
    exact (continuousOn_const.mul (hcond_cont i zM a)).mul
      (((hcond_cont i (updateEraseCoord zM j b) a).div (hcond_cont i zM a)
        fun p hp ↦ (hcond_pos p.1 hp.1 p.2 hp.2 i zM a).ne').log fun p hp ↦
        (div_pos (hcond_pos p.1 hp.1 p.2 hp.2 i _ a) (hcond_pos p.1 hp.1 p.2 hp.2 i zM a)).ne')
  have hmiT_cont_v : ∀ t ∈ Set.Icc u ℓ, ∀ i : Fin d, ContinuousOn
      (fun v ↦ miPartialDerivT (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
        (twoTimeLooCondProb qOpt (P t) (P (v - t)) i))
      (Set.Icc t ℓ) := by
    intro t ht i
    have hsub : Set.Icc t ℓ ⊆ Set.Icc u ℓ := Set.Icc_subset_Icc_left ht.1
    have hc_v : ∀ zM a, ContinuousOn
        (fun v ↦ twoTimeLooCondProb qOpt (P t) (P (v - t)) i zM a) (Set.Icc t ℓ) := fun zM a ↦ by
      have hcomp := (hcond_cont i zM a).comp (s := Set.Icc t ℓ)
        (continuous_const.prodMk continuous_id).continuousOn fun v hv ↦ ⟨ht, hsub hv⟩
      simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using hcomp
    have hcm_v : ∀ a : Option (Fin S), ContinuousOn
        (fun v ↦ twoTimeCoordMarginal (looMarginal (forwardMarginal qOpt (P v)) i)
          (twoTimeLooCondProb qOpt (P t) (P (v - t)) i) a) (Set.Icc t ℓ) := fun a ↦ by
      have hfun : (fun v ↦ twoTimeCoordMarginal (looMarginal (forwardMarginal qOpt (P v)) i)
          (twoTimeLooCondProb qOpt (P t) (P (v - t)) i) a) =
          fun v ↦ ∑ zM : {j : Fin d // j ≠ i} → Option (Fin S),
            looMarginal (forwardMarginal qOpt (P v)) i zM *
              twoTimeLooCondProb qOpt (P t) (P (v - t)) i zM a :=
        funext fun v ↦ twoTimeCoordMarginal_def _ _ a
      rw [hfun]
      exact continuousOn_sum_finset _ fun zM _ ↦ (hloo_cont i zM).continuousOn.mul (hc_v zM a)
    have hcm_pos : ∀ v ∈ Set.Icc t ℓ, ∀ a : Option (Fin S),
        0 < twoTimeCoordMarginal (looMarginal (forwardMarginal qOpt (P v)) i)
          (twoTimeLooCondProb qOpt (P t) (P (v - t)) i) a := fun v hv a ↦ by
      rw [twoTimeCoordMarginal_def]
      obtain ⟨zM0⟩ : Nonempty ({j : Fin d // j ≠ i} → Option (Fin S)) := ⟨fun _ ↦ none⟩
      exact lt_of_lt_of_le
        (mul_pos (hloo_pos v (hsub hv) i zM0) (hcond_pos t ht v (hsub hv) i zM0 a))
        (single_le_sum (f := fun zM ↦ looMarginal (forwardMarginal qOpt (P v)) i zM *
            twoTimeLooCondProb qOpt (P t) (P (v - t)) i zM a)
          (fun zM _ ↦ mul_nonneg (hloo_pos v (hsub hv) i zM).le
            (hcond_pos t ht v (hsub hv) i zM a).le) (mem_univ zM0))
    have hfun : (fun v ↦ miPartialDerivT (optMaskQtok S)
        (looMarginal (forwardMarginal qOpt (P v)) i)
        (twoTimeLooCondProb qOpt (P t) (P (v - t)) i)) =
        fun v ↦
          (-∑ a : Option (Fin S),
            twoTimeCoordMarginal (looMarginal (forwardMarginal qOpt (P v)) i)
              (twoTimeLooCondProb qOpt (P t) (P (v - t)) i) a *
              ∑ b : Option (Fin S), optMaskQtok S a b *
                Real.log (twoTimeCoordMarginal (looMarginal (forwardMarginal qOpt (P v)) i)
                    (twoTimeLooCondProb qOpt (P t) (P (v - t)) i) b /
                  twoTimeCoordMarginal (looMarginal (forwardMarginal qOpt (P v)) i)
                    (twoTimeLooCondProb qOpt (P t) (P (v - t)) i) a)) +
          ∑ zM : {j : Fin d // j ≠ i} → Option (Fin S),
            looMarginal (forwardMarginal qOpt (P v)) i zM *
              ∑ a : Option (Fin S), twoTimeLooCondProb qOpt (P t) (P (v - t)) i zM a *
                ∑ b : Option (Fin S), optMaskQtok S a b *
                  Real.log (twoTimeLooCondProb qOpt (P t) (P (v - t)) i zM b /
                    twoTimeLooCondProb qOpt (P t) (P (v - t)) i zM a) := by
      ext v; rw [miPartialDerivT_def, coordEntropyDeriv_def]
    rw [hfun]
    refine (continuousOn_sum_finset _ fun a _ ↦ (hcm_v a).mul
      (continuousOn_sum_finset _ fun b _ ↦ continuousOn_const.mul
        (((hcm_v b).div (hcm_v a) fun v hv ↦ (hcm_pos v hv a).ne').log fun v hv ↦
          (div_pos (hcm_pos v hv b) (hcm_pos v hv a)).ne'))).neg.add
      (continuousOn_sum_finset _ fun zM _ ↦ (hloo_cont i zM).continuousOn.mul
        (continuousOn_sum_finset _ fun a _ ↦ (hc_v zM a).mul
          (continuousOn_sum_finset _ fun b _ ↦ continuousOn_const.mul
            (((hc_v zM b).div (hc_v zM a) fun v hv ↦ (hcond_pos t ht v (hsub hv) i zM a).ne').log
              fun v hv ↦ (div_pos (hcond_pos t ht v (hsub hv) i zM b)
                (hcond_pos t ht v (hsub hv) i zM a)).ne'))))
  -- 1. Apply `thm_main_discr` and swap the triangle integral
  have hthm1 : discrErrStep (fun _ ↦ optMaskQtok S) qJoint sTrue sTilde u ℓ =
      ∑ i : Fin d, ∫ t in u..ℓ, ∫ v in t..ℓ,
        miMixedPartialDeriv (optMaskQtok S) (optMaskQtok S)
          (looMarginal (forwardMarginal qOpt (P v)) i)
          (twoTimeLooCondProb qOpt (P t) (P (v - t)) i) := by
    refine thm_main_discr (optMaskQtok S) qOpt P u ℓ hu.le huℓ
      (fun _ ↦ optMaskTransition_zero S) (fun r _ _ ↦ sum_optMaskTransition_row S r)
      (fun t _ v _ _ ↦ by
        change optMaskTransition S t * optMaskTransition S (v - t) = _
        rw [optMaskTransition_mul, add_sub_cancel])
      hqt_pos (fun t ht v hv ↦ hjoint_pos t ht v ⟨le_trans ht.1 hv.1, hv.2⟩)
      (fun t ht v hv i zM a ↦ ?_) hmiT_cont_v
      (fun t ht i ↦ ((hmix_cont i).comp (s := Set.Icc t ℓ)
        (continuous_const.prodMk continuous_id).continuousOn
        fun v hv' ↦ ⟨ht, ⟨le_trans ht.1 hv'.1, hv'.2⟩⟩).intervalIntegrable_of_Icc ht.2)
      (fun i ↦
        (continuousOn_upper_triangle_integral huℓ (hmix_cont i)).intervalIntegrable_of_Icc huℓ)
    have hloo_deriv := hasDerivAt_looMarginal_product (optMaskQtok S) i
      (hasDerivAt_optMask_forwardMarginal S
        (fun x0 ↦ qOpt x0 * optMaskTransition S t (x0 i) a) v) zM
    have hev : (fun v' ↦ looMarginal (forwardMarginal qOpt (P v')) i zM *
        twoTimeLooCondProb qOpt (P t) (P (v' - t)) i zM a) =ᶠ[𝓝 v]
        (fun v' ↦ looMarginal (forwardMarginal
          (fun x0 ↦ qOpt x0 * optMaskTransition S t (x0 i) a) (P v')) i zM) := by
      filter_upwards [Ioo_mem_nhds hv.1 hv.2] with v' hv'
      have hv'_icc : v' ∈ Set.Icc u ℓ := ⟨le_trans ht.1 hv'.1.le, hv'.2.le⟩
      rw [hcond_eq_div, mul_div_cancel₀ _ (hloo_pos v' hv'_icc i zM).ne',
        twoTimeLooJoint_optMask_eq_looMarginal]
    refine (hloo_deriv.congr_of_eventuallyEq hev).congr_deriv ?_
    refine sum_congr rfl fun yM _ ↦ ?_
    have hv_icc : v ∈ Set.Icc u ℓ := ⟨le_trans ht.1 hv.1.le, hv.2.le⟩
    rw [← twoTimeLooJoint_optMask_eq_looMarginal, hcond_eq_div,
      mul_div_cancel₀ _ (hloo_pos v hv_icc i yM).ne']
  -- 2. Swap triangle integral and evaluate inner t-integral via FTC + Grönwall (k = 0)
  have hdiag_eq : ∀ v : ℝ, ∀ i : Fin d,
      twoTimeLooCondProb qOpt (P v) (P (v - v)) i =
        looCondProb (forwardMarginal qOpt (P v)) i := fun v i ↦ by
    ext zM a
    rw [sub_self]
    have hP0 : P 0 = fun _ ↦ (1 : Matrix (Option (Fin S)) (Option (Fin S)) ℝ) :=
      funext fun _ ↦ optMaskTransition_zero S
    rw [hP0, twoTimeLooCondProb_one_eq_looCondProb qOpt i (sum_optMaskTransition_row S v)]
  have hmiV_t : ∀ (i : Fin d) {v : ℝ} (hv : v ∈ Set.Icc u ℓ), ContinuousOn
      (fun t ↦ miPartialDerivV (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
        (twoTimeLooCondProb qOpt (P t) (P (v - t)) i)) (Set.Icc u v) := fun i {v} hv ↦ by
    have hcomp := (hmiV_cont i).comp (s := Set.Icc u v)
      (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨⟨ht.1, le_trans ht.2 hv.2⟩, hv⟩
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using hcomp
  have hmix_t : ∀ (i : Fin d) {v : ℝ} (hv : v ∈ Set.Icc u ℓ), ContinuousOn
      (fun t ↦ miMixedPartialDeriv (optMaskQtok S) (optMaskQtok S)
        (looMarginal (forwardMarginal qOpt (P v)) i)
        (twoTimeLooCondProb qOpt (P t) (P (v - t)) i)) (Set.Icc u v) := fun i {v} hv ↦ by
    have hcomp := (hmix_cont i).comp (s := Set.Icc u v)
      (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨⟨ht.1, le_trans ht.2 hv.2⟩, hv⟩
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using hcomp
  have hmiV_u : ∀ i : Fin d, ContinuousOn
      (fun v ↦ miPartialDerivV (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
        (twoTimeLooCondProb qOpt (P u) (P (v - u)) i)) (Set.Icc u ℓ) := fun i ↦ by
    have hcomp := (hmiV_cont i).comp (s := Set.Icc u ℓ)
      (continuous_const.prodMk continuous_id).continuousOn
      fun v hv ↦ ⟨left_mem_Icc.mpr huℓ, hv⟩
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using hcomp
  have hdiag_cont_all : ∀ i : Fin d, ContinuousOn (fun v ↦ -miPartialDerivV (optMaskQtok S)
      (looMarginal (forwardMarginal qOpt (P v)) i)
      (looCondProb (forwardMarginal qOpt (P v)) i)) (Set.Icc u ℓ) := fun i ↦ by
    have hcomp : ContinuousOn (fun v ↦ -miPartialDerivV (optMaskQtok S)
        (looMarginal (forwardMarginal qOpt (P v)) i)
        (twoTimeLooCondProb qOpt (P v) (P (v - v)) i)) (Set.Icc u ℓ) := by
      have h := ((hmiV_cont i).comp (s := Set.Icc u ℓ)
        (continuous_id.prodMk continuous_id).continuousOn fun v hv ↦ ⟨hv, hv⟩).neg
      simpa only [Pi.neg_def, Function.comp_def, Function.uncurry_apply_pair, id_eq] using h
    exact hcomp.congr fun v _ ↦ by dsimp only; rw [hdiag_eq v i]
  have hftc_inner : ∀ (i : Fin d) {v : ℝ} (hv : v ∈ Set.Icc u ℓ),
      (∫ t in u..v, miMixedPartialDeriv (optMaskQtok S) (optMaskQtok S)
        (looMarginal (forwardMarginal qOpt (P v)) i)
        (twoTimeLooCondProb qOpt (P t) (P (v - t)) i)) =
      miPartialDerivV (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
        (looCondProb (forwardMarginal qOpt (P v)) i) -
      miPartialDerivV (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
        (twoTimeLooCondProb qOpt (P u) (P (v - u)) i) := fun i {v} hv ↦ by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.1 (hmiV_t i hv)
      (fun t ht ↦ hasDerivAt_miPartialDerivV_eq_miMixedPartialDeriv (optMaskQtok S)
        (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
        (hcond_pos t ⟨ht.1.le, le_trans ht.2.le hv.2⟩ v hv i)
        (hasDerivAt_optMask_twoTimeLooCondProb_t S qOpt v t i))
      ((hmix_t i hv).intervalIntegrable_of_Icc hv.1)
    rwa [hdiag_eq v i] at h
  have hcoord_le : ∀ i : Fin d,
      (∫ t in u..ℓ, ∫ v in t..ℓ,
        miMixedPartialDeriv (optMaskQtok S) (optMaskQtok S)
          (looMarginal (forwardMarginal qOpt (P v)) i)
          (twoTimeLooCondProb qOpt (P t) (P (v - t)) i)) ≤
      2 * (ℓ - u) * ∫ v in u..ℓ,
        (-miPartialDerivV (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
          (looCondProb (forwardMarginal qOpt (P v)) i)) := by
    intro i
    rw [integral_integral_triangle_swap huℓ (hmix_cont i)]
    have hinner : ∀ v ∈ Set.Icc u ℓ,
        (∫ t in u..v, miMixedPartialDeriv (optMaskQtok S) (optMaskQtok S)
          (looMarginal (forwardMarginal qOpt (P v)) i)
          (twoTimeLooCondProb qOpt (P t) (P (v - t)) i)) ≤
        2 * (ℓ - u) * (-miPartialDerivV (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
          (looCondProb (forwardMarginal qOpt (P v)) i)) := by
      intro v hv
      have huv : u ≤ v := hv.1
      rw [hftc_inner i hv]
      have hgron := gronwall_miPartialDerivV_le hu huv 0
        (g := fun t ↦ -miPartialDerivV (optMaskQtok S)
          (looMarginal (forwardMarginal qOpt (P v)) i)
          (twoTimeLooCondProb qOpt (P t) (P (v - t)) i))
        (g' := fun t ↦ -miMixedPartialDeriv (optMaskQtok S) (optMaskQtok S)
          (looMarginal (forwardMarginal qOpt (P v)) i)
          (twoTimeLooCondProb qOpt (P t) (P (v - t)) i))
        (hmiV_t i hv).neg
        (fun t ht ↦ neg_nonneg.mpr (miPartialDerivV_nonpos
          (fun a b _ ↦ optMaskQtok_nonneg S a b)
          (fun zM ↦ (hloo_pos v hv i zM).le)
          (hcond_pos t ⟨ht.1, le_trans ht.2 hv.2⟩ v hv i)
          (hcond_sum t ⟨ht.1, le_trans ht.2 hv.2⟩ v hv i)))
        (fun t ht ↦ (hasDerivAt_miPartialDerivV_eq_miMixedPartialDeriv (optMaskQtok S)
          (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
          (hcond_pos t ⟨ht.1.le, le_trans ht.2.le hv.2⟩ v hv i)
          (hasDerivAt_optMask_twoTimeLooCondProb_t S qOpt v t i)).fun_neg)
        (fun t ht ↦ by
          have ht_icc : t ∈ Set.Icc u ℓ := ⟨ht.1.le, le_trans ht.2.le hv.2⟩
          have hv_pos : 0 < v := lt_of_lt_of_le hu hv.1
          have hnone : ∀ zM₁ zM₂, twoTimeLooCondProb qOpt (P t) (P (v - t)) i zM₁ none =
              twoTimeLooCondProb qOpt (P t) (P (v - t)) i zM₂ none := fun zM₁ zM₂ ↦ by
            rw [optMask_twoTimeLooCondProb_eq S hq0_pos hv_pos i zM₁ none,
              optMask_twoTimeLooCondProb_eq S hq0_pos hv_pos i zM₂ none]
          have heq := optMask_miMixedPartialDeriv_eq_neg_miPartialDerivV S
            (looMarginal (forwardMarginal qOpt (P v)) i)
            (hcond_pos t ht_icc v hv i) (hcond_sum t ht_icc v hv i) hnone
          simp only [Nat.cast_zero, zero_div, add_zero]
          linarith)
      rw [hdiag_eq v i, pow_zero, mul_one] at hgron
      have hneg_nn : 0 ≤
        -miPartialDerivV (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
          (looCondProb (forwardMarginal qOpt (P v)) i) :=
        neg_nonneg.mpr (miPartialDerivV_nonpos (fun a b _ ↦ optMaskQtok_nonneg S a b)
          (fun zM ↦ (hloo_pos v hv i zM).le)
          (fun zM a ↦ by rw [← hdiag_eq v i]; exact hcond_pos v hv v hv i zM a)
          (fun zM ↦ by rw [← hdiag_eq v i]; exact hcond_sum v hv v hv i zM))
      have hexp_le : Real.exp (v - u) - 1 ≤ 2 * (ℓ - u) :=
        (exp_sub_one_le_two_mul (sub_nonneg.mpr huv)
          (by linarith [hv.2])).trans (by linarith [hv.2])
      nlinarith
    have hlhs_cont : ContinuousOn (fun v ↦ ∫ t in u..v, miMixedPartialDeriv (optMaskQtok S)
        (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
        (twoTimeLooCondProb qOpt (P t) (P (v - t)) i)) (Set.Icc u ℓ) := by
      have hpos_diag : ContinuousOn (fun v ↦ miPartialDerivV (optMaskQtok S)
          (looMarginal (forwardMarginal qOpt (P v)) i)
          (looCondProb (forwardMarginal qOpt (P v)) i)) (Set.Icc u ℓ) := by
        simpa only [Pi.neg_def, neg_neg] using (hdiag_cont_all i).neg
      exact (hpos_diag.sub (hmiV_u i)).congr fun v hv ↦ hftc_inner i hv
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on huℓ (hlhs_cont.intervalIntegrable_of_Icc huℓ)
      (((hdiag_cont_all i).const_mul _).intervalIntegrable_of_Icc huℓ) hinner
  -- 3. Sum over coordinates and integrate d/dv DTC(X_v) via FTC
  have hdtc_cont : ContinuousOn (fun v ↦ dualTotalCorrelation (forwardMarginal qOpt (P v)))
      (Set.Icc u ℓ) := by
    have hH : Continuous (fun v ↦ shannonEntropy (forwardMarginal qOpt (P v))) := by
      have hfun : (fun v ↦ shannonEntropy (forwardMarginal qOpt (P v))) =
          fun v ↦ -∑ z : Fin d → Option (Fin S),
            (fun y : ℝ ↦ y * Real.log y) (forwardMarginal qOpt (P v) z) :=
        funext fun v ↦ shannonEntropy_def _
      rw [hfun]
      have hterm : ∀ z, Continuous (fun v ↦ (fun y : ℝ ↦ y * Real.log y)
          (forwardMarginal qOpt (P v) z)) := fun z ↦ Real.continuous_mul_log.comp (hfm_cont z)
      fun_prop
    have hloo : ∀ i : Fin d, Continuous (fun v ↦ looEntropy (forwardMarginal qOpt (P v)) i) := by
      intro i
      have hfun : (fun v ↦ looEntropy (forwardMarginal qOpt (P v)) i) =
          fun v ↦ -∑ zM : {j : Fin d // j ≠ i} → Option (Fin S),
            (fun y : ℝ ↦ y * Real.log y) (looMarginal (forwardMarginal qOpt (P v)) i zM) :=
        funext fun v ↦ by rw [looEntropy_def, shannonEntropy_def]
      rw [hfun]
      have hterm : ∀ zM, Continuous (fun v ↦ (fun y : ℝ ↦ y * Real.log y)
          (looMarginal (forwardMarginal qOpt (P v)) i zM)) :=
        fun zM ↦ Real.continuous_mul_log.comp (hloo_cont i zM)
      fun_prop
    have hfun : (fun v ↦ dualTotalCorrelation (forwardMarginal qOpt (P v))) =
        fun v ↦ shannonEntropy (forwardMarginal qOpt (P v)) -
          ∑ i : Fin d, (shannonEntropy (forwardMarginal qOpt (P v)) -
            looEntropy (forwardMarginal qOpt (P v)) i) :=
      funext fun v ↦ by simp only [dualTotalCorrelation_def, condCoordEntropy_def]
    exact (by rw [hfun]; fun_prop : Continuous _).continuousOn
  have hftc_dtc : (∫ v in u..ℓ, ∑ i : Fin d,
        (-miPartialDerivV (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
          (looCondProb (forwardMarginal qOpt (P v)) i))) =
      dualTotalCorrelation (forwardMarginal qOpt (P u)) -
        dualTotalCorrelation (forwardMarginal qOpt (P ℓ)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huℓ hdtc_cont.neg
      (fun v hv ↦ by
        have hdv := hasDerivAt_dualTotalCorrelation (optMaskQtok S)
          (hqt_pos v (Set.Ioo_subset_Icc_self hv)) (hasDerivAt_optMask_forwardMarginal S qOpt v)
        simpa [sum_neg_distrib] using hdv.neg)
      ((continuousOn_sum_finset _ fun i _ ↦ hdiag_cont_all i).intervalIntegrable_of_Icc huℓ)
    simp only [Pi.neg_def] at h
    linarith
  calc discrErrStep (fun _ ↦ optMaskQtok S) qJoint sTrue sTilde u ℓ
      = ∑ i : Fin d, ∫ t in u..ℓ, ∫ v in t..ℓ,
          miMixedPartialDeriv (optMaskQtok S) (optMaskQtok S)
            (looMarginal (forwardMarginal qOpt (P v)) i)
            (twoTimeLooCondProb qOpt (P t) (P (v - t)) i) := hthm1
    _ ≤ ∑ i : Fin d, 2 * (ℓ - u) * ∫ v in u..ℓ,
          (-miPartialDerivV (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
            (looCondProb (forwardMarginal qOpt (P v)) i)) := sum_le_sum fun i _ ↦ hcoord_le i
    _ = 2 * (ℓ - u) * ∑ i : Fin d, ∫ v in u..ℓ,
          (-miPartialDerivV (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
            (looCondProb (forwardMarginal qOpt (P v)) i)) := (mul_sum _ _ _).symm
    _ = 2 * (ℓ - u) * ∫ v in u..ℓ, ∑ i : Fin d,
          (-miPartialDerivV (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
            (looCondProb (forwardMarginal qOpt (P v)) i)) := by
          congr 1
          have hsum_int : ∀ s : Finset (Fin d),
              (∑ i ∈ s, ∫ v in u..ℓ,
                (-miPartialDerivV (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
                  (looCondProb (forwardMarginal qOpt (P v)) i))) =
              ∫ v in u..ℓ, ∑ i ∈ s,
                (-miPartialDerivV (optMaskQtok S) (looMarginal (forwardMarginal qOpt (P v)) i)
                  (looCondProb (forwardMarginal qOpt (P v)) i)) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              rw [ih, ← intervalIntegral.integral_add
                ((hdiag_cont_all a).intervalIntegrable_of_Icc huℓ)
                ((continuousOn_sum_finset s fun i _ ↦ hdiag_cont_all i).intervalIntegrable_of_Icc
                  huℓ)]
          exact hsum_int univ
    _ = 2 * (ℓ - u) * (dualTotalCorrelation (forwardMarginal qOpt (P u)) -
          dualTotalCorrelation (forwardMarginal qOpt (P ℓ))) := by rw [hftc_dtc]

/-- Antitonicity of `dualTotalCorrelation` along the masking forward process ($q_0 > 0$). -/
theorem dualTotalCorrelation_mask_antitone_pos (S : ℕ) [NeZero S]
    {q0 : (Fin d → Fin S) → ℝ} (hq0_pos : ∀ x0, 0 < q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    dualTotalCorrelation (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 v)) ≤
      dualTotalCorrelation
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 u)) := by
  let dtc : ℝ → ℝ := fun t ↦
    dualTotalCorrelation (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t))
  have hcont : ContinuousOn dtc (Set.Icc u v) := by
    have hp_cont : ∀ x : Fin d → RemaskState S,
        Continuous (fun t ↦
          forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t) x) := by
      intro x
      have htr : ∀ (c : Fin S) (b : RemaskState S),
          Continuous (fun t ↦ remaskTransition S 1 t (.token c) b) := fun c b ↦
        continuous_iff_continuousAt.mpr fun t ↦
          (hasDerivAt_remaskTransition S le_rfl t (.token c) b).continuousAt
      have hfun : (fun t ↦
            forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t) x) =
          fun t ↦ ∑ x0 : Fin d → Fin S,
            q0 x0 * ∏ k : Fin d, remaskTransition S 1 t (.token (x0 k)) (x k) :=
        funext fun t ↦ forwardMarginal_remaskLiftDist q0 _ x
      rw [hfun]; fun_prop
    have hH : Continuous (fun t ↦ shannonEntropy
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t))) := by
      have hfun : (fun t ↦ shannonEntropy
          (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t))) =
          fun t ↦ -∑ x : Fin d → RemaskState S, (fun y : ℝ ↦ y * Real.log y)
            (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t) x) :=
        funext fun t ↦ shannonEntropy_def _
      rw [hfun]
      have ht : ∀ x, Continuous (fun t ↦ (fun y : ℝ ↦ y * Real.log y)
          (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t) x)) :=
        fun x ↦ Real.continuous_mul_log.comp (hp_cont x)
      fun_prop
    have hloo : ∀ i : Fin d, Continuous (fun t ↦ looEntropy
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)) i) := fun i ↦ by
      have hm : ∀ xM, Continuous (fun t ↦ looMarginal
          (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)) i xM) :=
            fun xM ↦ by
        have h : (fun t ↦ looMarginal
            (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)) i xM) =
            fun t ↦ ∑ b : RemaskState S,
              forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)
                (insertCoord i xM b) := funext fun t ↦ looMarginal_def _ i xM
        rw [h]; fun_prop
      have hfun : (fun t ↦ looEntropy
          (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)) i) =
          fun t ↦ -∑ xM : {j : Fin d // j ≠ i} → RemaskState S, (fun y : ℝ ↦ y * Real.log y)
            (looMarginal
              (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)) i xM) :=
        funext fun t ↦ by rw [looEntropy_def, shannonEntropy_def]
      rw [hfun]
      have ht : ∀ xM, Continuous (fun t ↦ (fun y : ℝ ↦ y * Real.log y)
          (looMarginal
            (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)) i xM)) :=
        fun xM ↦ Real.continuous_mul_log.comp (hm xM)
      fun_prop
    have hdtc : dtc = fun t ↦ shannonEntropy
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)) -
        ∑ i : Fin d, (shannonEntropy
          (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)) -
          looEntropy (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)) i) :=
      funext fun t ↦ by simp only [dtc, dualTotalCorrelation_def, condCoordEntropy_def]
    exact (by rw [hdtc]; fun_prop : Continuous dtc).continuousOn
  have hderiv : ∀ t ∈ interior (Set.Icc u v), HasDerivAt dtc
      (-∑ i : Fin d, ∑ j ∈ univ.erase i, condPairMutualInfo
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)) i j) t := by
    intro t ht
    rw [interior_Icc] at ht
    exact masking_dtc_deriv_eq_neg_sum_condPairMutualInfo S hq0_pos hq0_sum
      (lt_of_le_of_lt hu ht.1)
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc u v) hcont
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [(hderiv t ht).deriv, neg_nonpos]
      rw [interior_Icc] at ht
      have ht_nn : 0 ≤ t := le_trans hu ht.1.le
      have hp_nn : ∀ x,
          0 ≤ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t) x :=
        forwardMarginal_nonneg (remaskLiftDist_nonneg fun x0 ↦ (hq0_pos x0).le)
          (fun _ a b ↦ remaskTransition_nonneg_of_pos S zero_le_one le_rfl ht_nn a b)
      have hp_sum : ∑ x,
          forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t) x = 1 :=
        sum_forwardMarginal ((sum_remaskLiftDist q0).trans hq0_sum)
          (fun _ ↦ sum_remaskTransition_row S 1 t)
      exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ condPairMutualInfo_nonneg hp_nn hp_sum i j)
  exact hanti (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv

/-- **Proposition 3 at $p_M = 1$ ($q_0 > 0$)**:
for pure masking with $0 < u \le \ell$ and $\ell - u \le \kappa \min(1, u)$ ($0 \le \kappa \le 1$),
$$\mathcal{L}_{\mathrm{discr}}^{(k)} \le 2\kappa\bigl(\mathrm{DTC}(X_u) -
  \mathrm{DTC}(X_\ell)\bigr).$$ -/
theorem prop_main_discr_mask_pos (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {u ℓ κ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ℓ - u ≤ κ * min 1 u) :
    let qOpt := optLiftDist q0
    let P := fun r (_ : Fin d) ↦ optMaskTransition S r
    let qJoint := fun t ↦ twoTimeJoint (forwardMarginal qOpt (P t)) (P (ℓ - t))
    let sTrue := fun t ↦ concreteScore (forwardMarginal qOpt (P t))
    let sTilde := fun t xEll y x ↦ bayesOptScore qOpt (P t) (P (ℓ - t)) xEll y x
    discrErrStep (fun _ ↦ optMaskQtok S) qJoint sTrue sTilde u ℓ ≤
      2 * κ * (dualTotalCorrelation (forwardMarginal qOpt (P u)) -
        dualTotalCorrelation (forwardMarginal qOpt (P ℓ))) := by
  intro qOpt P qJoint sTrue sTilde
  have hstep_κ : ℓ - u ≤ κ :=
    hstep.trans (mul_le_of_le_one_right hκ0 (min_le_left 1 u))
  have h1 := discrErrStep_mask_le_two_mul_step S q0 hq0_pos hu huℓ (hstep_κ.trans hκ1)
  have hdtc_nn : 0 ≤ dualTotalCorrelation (forwardMarginal qOpt (P u)) -
      dualTotalCorrelation (forwardMarginal qOpt (P ℓ)) := by
    have hru := (mask_marginals_eq_opt S q0 u).2.2.1
    have hrℓ := (mask_marginals_eq_opt S q0 ℓ).2.2.1
    rw [← hru, ← hrℓ]
    exact sub_nonneg.mpr (dualTotalCorrelation_mask_antitone_pos S hq0_pos hq0_sum hu.le huℓ)
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hdtc_nn)

/-- **Appendix D discretization bound (`appendix/etc.tex`, lines 48–50)**:
for the pure masking process ($p_M = 1$, $q_0 > 0$) along any non-decreasing grid
$0 = t_0 \le \dots \le t_N < T$ with $t_{k+1} - t_k \le \kappa \min(1, T - t_{k+1})$
($0 \le \kappa \le 1$),
$$\sum_{k=0}^{N-1} \mathcal{L}_{\mathrm{discr}}^{(k)} \le 2\kappa\,\mathcal{D}(q_0).$$ -/
theorem sum_discrErrStep_mask_le_effectiveTotalCorrelation (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (N : ℕ) (T κ : ℝ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = 0) (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ)) :
    let qOpt := optLiftDist q0
    let P := fun r (_ : Fin d) ↦ optMaskTransition S r
    let q := fun r ↦ forwardMarginal qOpt (P r)
    let qJoint := fun (k : Fin N) r ↦ twoTimeJoint (q r) (P ((T - t k.castSucc) - r))
    let sTrue := fun r ↦ concreteScore (q r)
    let sTilde := fun (k : Fin N) r xEll y x ↦
      bayesOptScore qOpt (P r) (P ((T - t k.castSucc) - r)) xEll y x
    (∑ k : Fin N, discrErrStep (fun _ ↦ optMaskQtok S) (qJoint k) sTrue (sTilde k)
      (T - t k.succ) (T - t k.castSucc)) ≤
      2 * κ * effectiveTotalCorrelation S q0 := by
  intro qOpt P q qJoint sTrue sTilde
  let pRem : ℝ → (Fin d → RemaskState S) → ℝ :=
    fun r ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 r)
  let gSum : ℝ → ℝ := fun r ↦ ∑ i : Fin d, ∑ j ∈ univ.erase i, condPairMutualInfo (pRem r) i j
  have hp_cont : ∀ x : Fin d → RemaskState S, Continuous (fun r ↦ pRem r x) := by
    intro x
    have htr : ∀ (c : Fin S) (b : RemaskState S),
        Continuous (fun r ↦ remaskTransition S 1 r (.token c) b) := fun c b ↦
      continuous_iff_continuousAt.mpr fun r ↦
        (hasDerivAt_remaskTransition S le_rfl r (.token c) b).continuousAt
    have hfun : (fun r ↦ pRem r x) = fun r ↦ ∑ x0 : Fin d → Fin S,
        q0 x0 * ∏ m : Fin d, remaskTransition S 1 r (.token (x0 m)) (x m) :=
      funext fun r ↦ forwardMarginal_remaskLiftDist q0 _ x
    rw [hfun]; fun_prop
  have hH_cont : Continuous (fun r ↦ shannonEntropy (pRem r)) := by
    have hfun : (fun r ↦ shannonEntropy (pRem r)) =
        fun r ↦ -∑ x : Fin d → RemaskState S, (fun y : ℝ ↦ y * Real.log y) (pRem r x) :=
      funext fun r ↦ shannonEntropy_def _
    rw [hfun]
    have ht : ∀ x, Continuous (fun r ↦ (fun y : ℝ ↦ y * Real.log y) (pRem r x)) :=
      fun x ↦ Real.continuous_mul_log.comp (hp_cont x)
    fun_prop
  have hloo_cont : ∀ i : Fin d, Continuous (fun r ↦ looEntropy (pRem r) i) := fun i ↦ by
    have hm : ∀ xM, Continuous (fun r ↦ looMarginal (pRem r) i xM) := fun xM ↦ by
      have h : (fun r ↦ looMarginal (pRem r) i xM) =
          fun r ↦ ∑ b : RemaskState S, pRem r (insertCoord i xM b) :=
        funext fun r ↦ looMarginal_def _ i xM
      rw [h]; fun_prop
    have hfun : (fun r ↦ looEntropy (pRem r) i) =
        fun r ↦ -∑ xM : {j : Fin d // j ≠ i} → RemaskState S,
          (fun y : ℝ ↦ y * Real.log y) (looMarginal (pRem r) i xM) :=
      funext fun r ↦ by rw [looEntropy_def, shannonEntropy_def]
    rw [hfun]
    have ht : ∀ xM, Continuous (fun r ↦ (fun y : ℝ ↦ y * Real.log y) (looMarginal (pRem r) i xM)) :=
      fun xM ↦ Real.continuous_mul_log.comp (hm xM)
    fun_prop
  have hcont_g : Continuous gSum := by
    have hpair : ∀ i j : Fin d, Continuous (fun r ↦ condPairMutualInfo (pRem r) i j) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [condPairMutualInfo_self, continuous_const]
      have hep : Continuous (fun r ↦ shannonEntropy (erasePairMarginal (pRem r) i j)) := by
        have hm : ∀ zP, Continuous (fun r ↦ erasePairMarginal (pRem r) i j zP) := fun zP ↦ by
          have h : (fun r ↦ erasePairMarginal (pRem r) i j zP) =
              fun r ↦ ∑ a : RemaskState S, ∑ b : RemaskState S,
                pRem r (insertPairCoord i j zP a b) :=
            funext fun r ↦ erasePairMarginal_of_ne (pRem r) hij zP
          rw [h]; fun_prop
        have hfun : (fun r ↦ shannonEntropy (erasePairMarginal (pRem r) i j)) =
            fun r ↦ -∑ zP : {k : Fin d // k ≠ i ∧ k ≠ j} → RemaskState S,
              (fun y : ℝ ↦ y * Real.log y) (erasePairMarginal (pRem r) i j zP) :=
          funext fun r ↦ shannonEntropy_def _
        rw [hfun]
        have ht : ∀ zP, Continuous (fun r ↦ (fun y : ℝ ↦ y * Real.log y)
            (erasePairMarginal (pRem r) i j zP)) :=
          fun zP ↦ Real.continuous_mul_log.comp (hm zP)
        fun_prop
      have hfun : (fun r ↦ condPairMutualInfo (pRem r) i j) = fun r ↦
          looEntropy (pRem r) j + looEntropy (pRem r) i -
            shannonEntropy (erasePairMarginal (pRem r) i j) - shannonEntropy (pRem r) :=
        funext fun r ↦ condPairMutualInfo_of_ne (pRem r) hij
      rw [hfun]; fun_prop
    dsimp only [gSum]; fun_prop
  have hg_nn : ∀ {v : ℝ}, 0 ≤ v → 0 ≤ gSum v := by
    intro v hv
    have hp_nn : ∀ x, 0 ≤ pRem v x :=
      forwardMarginal_nonneg (remaskLiftDist_nonneg fun x0 ↦ (hq0_pos x0).le)
        (fun _ a b ↦ remaskTransition_nonneg_of_pos S zero_le_one le_rfl hv a b)
    have hp_sum : ∑ x, pRem v x = 1 :=
      sum_forwardMarginal ((sum_remaskLiftDist q0).trans hq0_sum)
        (fun _ ↦ sum_remaskTransition_row S 1 v)
    exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ condPairMutualInfo_nonneg hp_nn hp_sum i j
  have hstep_le : ∀ k : Fin N,
      discrErrStep (fun _ ↦ optMaskQtok S) (qJoint k) sTrue (sTilde k)
        (T - t k.succ) (T - t k.castSucc) ≤
      2 * κ * ∫ v in (T - t k.succ)..(T - t k.castSucc), min 1 v * gSum v := by
    intro k
    have hu_pos : 0 < T - t k.succ := by
      have hle : t k.succ ≤ t (Fin.last N) :=
        (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.succ)
      linarith
    have huℓ : T - t k.succ ≤ T - t k.castSucc := by linarith [ht_mono k]
    have hstep_k : (T - t k.castSucc) - (T - t k.succ) ≤ κ * min 1 (T - t k.succ) := by
      linarith [hstep k]
    have hstep1 : (T - t k.castSucc) - (T - t k.succ) ≤ 1 :=
      hstep_k.trans ((mul_le_of_le_one_right hκ0 (min_le_left 1 _)).trans hκ1)
    have h1 := discrErrStep_mask_le_two_mul_step S q0 hq0_pos hu_pos huℓ hstep1
    have hdtc_eq : ∀ r, dualTotalCorrelation (pRem r) = dualTotalCorrelation (q r) :=
      fun r ↦ (mask_marginals_eq_opt S q0 r).2.2.1
    have hftc : dualTotalCorrelation (q (T - t k.succ)) -
        dualTotalCorrelation (q (T - t k.castSucc)) =
        ∫ v in (T - t k.succ)..(T - t k.castSucc), gSum v := by
      rw [← hdtc_eq, ← hdtc_eq]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v ↦ -dualTotalCorrelation (pRem v)) (f' := gSum)
        (fun v hv ↦ by
          rw [Set.uIcc_of_le huℓ] at hv
          have hd := (masking_dtc_deriv_eq_neg_sum_condPairMutualInfo S hq0_pos hq0_sum
            (lt_of_lt_of_le hu_pos hv.1)).fun_neg
          simpa only [neg_neg] using hd)
        (hcont_g.intervalIntegrable (μ := volume) (T - t k.succ) (T - t k.castSucc))
      linarith
    have hdtc_nn : 0 ≤ dualTotalCorrelation (q (T - t k.succ)) -
        dualTotalCorrelation (q (T - t k.castSucc)) := by
      rw [← hdtc_eq, ← hdtc_eq]
      exact sub_nonneg.mpr (dualTotalCorrelation_mask_antitone_pos S hq0_pos hq0_sum hu_pos.le huℓ)
    calc discrErrStep (fun _ ↦ optMaskQtok S) (qJoint k) sTrue (sTilde k)
            (T - t k.succ) (T - t k.castSucc)
        ≤ 2 * ((T - t k.castSucc) - (T - t k.succ)) *
            (dualTotalCorrelation (q (T - t k.succ)) -
              dualTotalCorrelation (q (T - t k.castSucc))) := h1
      _ ≤ 2 * (κ * min 1 (T - t k.succ)) *
            (dualTotalCorrelation (q (T - t k.succ)) -
              dualTotalCorrelation (q (T - t k.castSucc))) :=
          mul_le_mul_of_nonneg_right (by linarith) hdtc_nn
      _ = 2 * κ * ∫ v in (T - t k.succ)..(T - t k.castSucc),
            min 1 (T - t k.succ) * gSum v := by
          rw [hftc, intervalIntegral.integral_const_mul]; ring
      _ ≤ 2 * κ * ∫ v in (T - t k.succ)..(T - t k.castSucc), min 1 v * gSum v := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine intervalIntegral.integral_mono_on huℓ
            ((hcont_g.const_mul _).intervalIntegrable (μ := volume)
              (T - t k.succ) (T - t k.castSucc))
            (((continuous_const.min continuous_id').mul hcont_g).intervalIntegrable (μ := volume)
              (T - t k.succ) (T - t k.castSucc))
            fun v hv ↦ mul_le_mul_of_nonneg_right (min_le_min_left 1 hv.1)
              (hg_nn (le_trans hu_pos.le hv.1))
  have hsum_int :
      (∑ k : Fin N, ∫ v in (T - t k.succ)..(T - t k.castSucc), min 1 v * gSum v) =
        ∫ v in (T - t (Fin.last N))..T, min 1 v * gSum v := by
    let F : ℝ → ℝ := fun x ↦ ∫ v in (0 : ℝ)..x, min 1 v * gSum v
    have hcont_mg : Continuous (fun v ↦ min 1 v * gSum v) :=
      (continuous_const.min continuous_id').mul hcont_g
    have hdiff : ∀ k : Fin N,
        (∫ v in (T - t k.succ)..(T - t k.castSucc), min 1 v * gSum v) =
          F (T - t k.castSucc) - F (T - t k.succ) := fun k ↦ by
      dsimp only [F]
      have h := intervalIntegral.integral_add_adjacent_intervals
        (hcont_mg.intervalIntegrable (μ := volume) 0 (T - t k.succ))
        (hcont_mg.intervalIntegrable (μ := volume) (T - t k.succ) (T - t k.castSucc))
      linarith
    have htel := sum_fin_succ_sub_castSucc N (fun k ↦ -F (T - t k))
    have hsum_eq : (∑ k : Fin N, (F (T - t k.castSucc) - F (T - t k.succ))) =
        F T - F (T - t (Fin.last N)) := by
      have h1 : (∑ k : Fin N, (-F (T - t k.succ) - -F (T - t k.castSucc))) =
          -F (T - t (Fin.last N)) - -F (T - t 0) := htel
      simp only [ht0, sub_zero, sub_neg_eq_add] at h1
      have h2 : (∑ k : Fin N, (F (T - t k.castSucc) - F (T - t k.succ))) =
          ∑ k : Fin N, (-F (T - t k.succ) + F (T - t k.castSucc)) :=
        sum_congr rfl fun k _ ↦ by ring
      linarith
    simp_rw [hdiff, hsum_eq]
    dsimp only [F]
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hcont_mg.intervalIntegrable (μ := volume) 0 (T - t (Fin.last N)))
      (hcont_mg.intervalIntegrable (μ := volume) (T - t (Fin.last N)) T)
    linarith
  have hint_le_etc : (∫ v in (T - t (Fin.last N))..T, min 1 v * gSum v) ≤
      effectiveTotalCorrelation S q0 := by
    rw [effectiveTotalCorrelation_def]
    have hle_T : T - t (Fin.last N) ≤ T := by
      have h0_le : t 0 ≤ t (Fin.last N) :=
        (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.zero_le (Fin.last N))
      linarith
    rw [intervalIntegral.integral_of_le hle_T]
    have hsub : Set.Ioc (T - t (Fin.last N)) T ⊆ Set.Ioi (0 : ℝ) :=
      fun v hv ↦ lt_trans (sub_pos.mpr hTN) hv.1
    have hmg_int : IntegrableOn (fun v ↦ min 1 v * gSum v) (Set.Ioi (0 : ℝ)) volume := by
      have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (NeZero.pos S)
      have hexp_int : IntegrableOn (fun v : ℝ ↦ Real.exp (-v)) (Set.Ioi (0 : ℝ)) volume := by
        simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
      refine (hexp_int.const_mul ((d : ℝ) * (d : ℝ) * Real.log (S : ℝ))).mono'
        ((continuous_const.min continuous_id').mul hcont_g).aestronglyMeasurable ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ ?_
      have hv_pos : 0 < v := hv
      rw [Real.norm_of_nonneg (mul_nonneg (le_min zero_le_one hv_pos.le) (hg_nn hv_pos.le))]
      have hcell_nn : 0 ≤ Real.exp (-v) * Real.log (S : ℝ) :=
        mul_nonneg (Real.exp_pos _).le (Real.log_nonneg hS_ge1)
      have hsum_le : gSum v ≤ (d : ℝ) * (d : ℝ) * (Real.exp (-v) * Real.log (S : ℝ)) := by
        calc gSum v
            ≤ ∑ i : Fin d, ∑ _j ∈ univ.erase i, (Real.exp (-v) * Real.log (S : ℝ)) :=
              sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
                condPairMutualInfo_mask_le_exp_neg_mul_log S (fun x0 ↦ (hq0_pos x0).le)
                  hq0_sum hv_pos i j
          _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (Real.exp (-v) * Real.log (S : ℝ)) :=
              sum_le_sum fun i _ ↦ sum_le_univ_sum_of_nonneg (fun _ ↦ hcell_nn)
          _ = (d : ℝ) * (d : ℝ) * (Real.exp (-v) * Real.log (S : ℝ)) := by simp [mul_assoc]
      calc min 1 v * gSum v ≤ 1 * ((d : ℝ) * (d : ℝ) * (Real.exp (-v) * Real.log (S : ℝ))) :=
            mul_le_mul (min_le_left 1 v) hsum_le (hg_nn hv_pos.le) zero_le_one
        _ = (d : ℝ) * (d : ℝ) * Real.log (S : ℝ) * Real.exp (-v) := by ring
    exact setIntegral_mono_set hmg_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦
        mul_nonneg (le_min zero_le_one (le_of_lt hv)) (hg_nn (le_of_lt hv)))
      (ae_of_all _ fun _ h ↦ hsub h)
  calc ∑ k : Fin N, discrErrStep (fun _ ↦ optMaskQtok S) (qJoint k) sTrue (sTilde k)
          (T - t k.succ) (T - t k.castSucc)
      ≤ ∑ k : Fin N, 2 * κ * ∫ v in (T - t k.succ)..(T - t k.castSucc), min 1 v * gSum v :=
        sum_le_sum fun k _ ↦ hstep_le k
    _ = 2 * κ * ∑ k : Fin N, ∫ v in (T - t k.succ)..(T - t k.castSucc), min 1 v * gSum v :=
        (mul_sum _ _ _).symm
    _ = 2 * κ * ∫ v in (T - t (Fin.last N))..T, min 1 v * gSum v := by rw [hsum_int]
    _ ≤ 2 * κ * effectiveTotalCorrelation S q0 :=
        mul_le_mul_of_nonneg_left hint_le_etc (by positivity)

end

end Papers.arxiv_2608_23554
