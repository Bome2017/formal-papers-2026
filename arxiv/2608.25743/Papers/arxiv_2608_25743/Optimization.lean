module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25743.Defs
public import Papers.arxiv_2608_25743.PrunedDerivatives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gradient Descent Optimization and Pruned Network Gradient Bounds

This module formalizes the deterministic gradient descent optimization bounds and pruned neural
network derivative/smoothness estimates from Section 5.3 of Kohler, Krzyżak, and Molinero Römer
(`arXiv:2608.25743v1`), building on `PrunedDerivatives`:

- Linear Taylor surrogate `fLin` / `prunedLinEvalNet` and linearized empirical risk
  `prunedLinEmpiricalRisk`.
- Monotone distance-to-target bound along Armijo gradient descent prior to linear-surrogate
  crossing (`le12_norm_sub_le`), optimization error bound for variable-stepsize Armijo gradient
  descent (`le11_optimization_error_le`), and path-length bound (`le13_path_length_le`).
- Active-weight gradient Lipschitz continuity (`le6_prunedEvalNet_gradient_lipschitz` and
  `le6_evalNet_gradient_lipschitz_of_respectsMask`), empirical risk gradient norm bound
  (`le7_prunedEmpiricalRisk_gradient_norm_le`), and empirical risk gradient Lipschitz bound
  (`le9_prunedEmpiricalRisk_gradient_lipschitz`).

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- : `fLin`, `prunedLinEvalNet`, `prunedLinEmpiricalRisk`, `le12_norm_sub_le`.
- : `le11_step1`, `le11_step2`, `le11_optimization_error_le`.
- : `le13_path_length_le`.
- : `le6_prunedEvalNet_gradient_lipschitz`,
  `le6_evalNet_gradient_lipschitz_of_respectsMask`.
- : `le7_prunedEmpiricalRisk_gradient_norm_le`.
- : `le9_prunedEmpiricalRisk_gradient_lipschitz`.

## Formalization Notes

None (standard tacit conventions made explicit: `1 ≤ L` and `1 ≤ t_n`, `0 ≤ C_n` in `le11`, and
symmetric hidden-layer weight bounds for both weight vectors in `le6`).
-/

@[expose] public section

open Filter Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_25743

/-! ### Linearized Taylor Models and Optimization (`le12`, `le13`, `le11`) -/

section LinearizedRiskAndGD

/-- Linear Taylor polynomial `f_{lin, w, wTilde}(x)` of `evalNet · x` around `w` (`(le12eq1)`). -/
noncomputable def fLin {d L r_n : ℕ} (w wTilde : WeightVec d L r_n)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  evalNet w x + ⟪gradient (fun u ↦ evalNet u x) w, wTilde - w⟫_ℝ

lemma fLin_def {d L r_n : ℕ} (w wTilde : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d)) :
    fLin w wTilde x = evalNet w x + ⟪gradient (fun u ↦ evalNet u x) w, wTilde - w⟫_ℝ := rfl

/-- Linear Taylor polynomial of the pruned network `u ↦ prunedEvalNet mask u x` around `w`
(`(le12eq1)`). -/
noncomputable def prunedLinEvalNet {d L r_n : ℕ} (mask : PruneMask L r_n)
    (w wTilde : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  prunedEvalNet mask w x + ⟪gradient (fun u ↦ prunedEvalNet mask u x) w, wTilde - w⟫_ℝ

lemma prunedLinEvalNet_def {d L r_n : ℕ} (mask : PruneMask L r_n)
    (w wTilde : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d)) :
    prunedLinEvalNet mask w wTilde x =
      prunedEvalNet mask w x + ⟪gradient (fun u ↦ prunedEvalNet mask u x) w, wTilde - w⟫_ℝ :=
  rfl

@[simp, grind =]
lemma prunedLinEvalNet_self {d L r_n : ℕ} (mask : PruneMask L r_n)
    (w : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d)) :
    prunedLinEvalNet mask w w x = prunedEvalNet mask w x := by
  simp [prunedLinEvalNet_def]

lemma prunedLinEvalNet_eq_fLin_of_respectsMask {d L r_n : ℕ} {mask : PruneMask L r_n}
    {w wTilde : WeightVec d L r_n} (hw : RespectsMask mask w) (hwT : RespectsMask mask wTilde)
    (x : EuclideanSpace ℝ (Fin d)) :
    prunedLinEvalNet mask w wTilde x = fLin w wTilde x := by
  rw [prunedLinEvalNet_def, fLin_def, prunedEvalNet_eq_of_respectsMask hw,
    gradient_prunedEvalNet_eq, pruneProj_eq_self hw, inner_pruneProj_left]
  have hsub : pruneProj mask (wTilde - w) = wTilde - w := by
    rw [← pruneProjCLM_apply, (pruneProjCLM mask).map_sub, pruneProjCLM_apply,
      pruneProjCLM_apply, pruneProj_eq_self hwT, pruneProj_eq_self hw]
  rw [hsub]

/-- Linearized empirical `L²` risk `F_{n,lin,w}(wTilde)` for the pruned network (`le12`). -/
noncomputable def prunedLinEmpiricalRisk {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w wTilde : WeightVec d L r_n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - prunedLinEvalNet mask w wTilde (X i)) ^ 2

lemma prunedLinEmpiricalRisk_def {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w wTilde : WeightVec d L r_n) :
    prunedLinEmpiricalRisk mask X Y w wTilde =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - prunedLinEvalNet mask w wTilde (X i)) ^ 2 := rfl

@[simp, grind =]
lemma prunedLinEmpiricalRisk_self {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w : WeightVec d L r_n) :
    prunedLinEmpiricalRisk mask X Y w w = prunedEmpiricalRisk mask X Y w := by
  rw [prunedLinEmpiricalRisk_def, prunedEmpiricalRisk_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prunedLinEvalNet_self]
  ring

/-- First-order convexity lower bound for the linearized empirical risk around `w`:
`F_{n,lin,w}(w) - F_{n,lin,w}(wStar) ≤ ⟪∇ F_n(w), w - wStar⟫`. -/
lemma prunedLinEmpiricalRisk_self_sub_le {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w wStar : WeightVec d L r_n) :
    prunedEmpiricalRisk mask X Y w - prunedLinEmpiricalRisk mask X Y w wStar ≤
      ⟪gradient (prunedEmpiricalRisk mask X Y) w, w - wStar⟫_ℝ := by
  rw [prunedEmpiricalRisk_eq_sum, prunedLinEmpiricalRisk_def,
    gradient_prunedEmpiricalRisk_eq_sum, real_inner_smul_left, sum_inner,
    ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [prunedLinEvalNet_def, real_inner_smul_left]
  set f := prunedEvalNet mask w (X i)
  set d_i := ⟪gradient (fun u ↦ prunedEvalNet mask u (X i)) w, wStar - w⟫_ℝ
  have hneg : ⟪gradient (fun u ↦ prunedEvalNet mask u (X i)) w, w - wStar⟫_ℝ = -d_i := by
    rw [← neg_sub wStar w, inner_neg_right]
  rw [hneg]
  have hsq : 0 ≤ d_i ^ 2 := sq_nonneg _
  linarith [show (f - Y i) ^ 2 - (Y i - (f + d_i)) ^ 2 =
      2 * (f - Y i) * (-d_i) - d_i ^ 2 by ring]

/-- Monotone distance bound along Armijo gradient descent before the linear-surrogate crossing
(`le12` in `neurogradprun6.tex`). -/
theorem le12_norm_sub_le {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : ℕ → WeightVec d L r_n) (wStar : WeightVec d L r_n) (lam : ℕ → ℝ) (t : ℕ)
    (hlam : ∀ s < t, 0 ≤ lam s)
    (hstep : ∀ s < t,
      w (s + 1) = w s - lam s • gradient (prunedEmpiricalRisk mask X Y) (w s))
    (harm : ∀ s < t, prunedEmpiricalRisk mask X Y (w (s + 1)) ≤
      prunedEmpiricalRisk mask X Y (w s) -
        (lam s / 2) * ‖gradient (prunedEmpiricalRisk mask X Y) (w s)‖ ^ 2)
    (hlin : ∀ s < t,
      prunedLinEmpiricalRisk mask X Y (w s) wStar ≤
        prunedEmpiricalRisk mask X Y (w (s + 1))) :
    ∀ s ≤ t, ‖w s - wStar‖ ≤ ‖w 0 - wStar‖ := by
  intro s hs
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    have hlt : s < t := hs
    have hstep_s := hstep s hlt
    have harm_s := harm s hlt
    have hlin_s := hlin s hlt
    have hlam_s := hlam s hlt
    have hconv := prunedLinEmpiricalRisk_self_sub_le mask X Y (w s) wStar
    set g := gradient (prunedEmpiricalRisk mask X Y) (w s)
    have hexpand : ‖w (s + 1) - wStar‖ ^ 2 =
        ‖w s - wStar‖ ^ 2 - 2 * lam s * ⟪g, w s - wStar⟫_ℝ + (lam s) ^ 2 * ‖g‖ ^ 2 := by
      rw [hstep_s, sub_right_comm, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hlam_s,
        mul_pow, real_inner_smul_right, real_inner_comm (w s - wStar) g]
      ring
    have hgrad_bound :
        2 * lam s * (prunedEmpiricalRisk mask X Y (w s) -
          prunedLinEmpiricalRisk mask X Y (w s) wStar) ≤
          2 * lam s * ⟪g, w s - wStar⟫_ℝ :=
      mul_le_mul_of_nonneg_left hconv (by positivity)
    have harm_bound :
        (lam s) ^ 2 * ‖g‖ ^ 2 ≤
          2 * lam s * (prunedEmpiricalRisk mask X Y (w s) -
            prunedEmpiricalRisk mask X Y (w (s + 1))) := by
      have h1 : (lam s / 2) * ‖g‖ ^ 2 ≤
          prunedEmpiricalRisk mask X Y (w s) - prunedEmpiricalRisk mask X Y (w (s + 1)) := by
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * lam s)]
    have hlin_bound :
        0 ≤ 2 * lam s * (prunedEmpiricalRisk mask X Y (w (s + 1)) -
          prunedLinEmpiricalRisk mask X Y (w s) wStar) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hlin_s)
    have hsq_le : ‖w (s + 1) - wStar‖ ^ 2 ≤ ‖w s - wStar‖ ^ 2 := by linarith
    have hnorm_le : ‖w (s + 1) - wStar‖ ≤ ‖w s - wStar‖ :=
      le_of_sq_le_sq hsq_le (norm_nonneg _)
    exact hnorm_le.trans (ih (Nat.le_of_lt hlt))

/-- Gradient descent path-length bound under the Armijo sufficient-decrease condition
(`le13` in `neurogradprun6.tex`). -/
theorem le13_path_length_le {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : ℕ → WeightVec d L r_n) (lam : ℕ → ℝ) (t : ℕ)
    (hlam : ∀ s < t, 0 ≤ lam s)
    (hstep : ∀ s < t,
      w (s + 1) = w s - lam s • gradient (prunedEmpiricalRisk mask X Y) (w s))
    (harm : ∀ s < t, prunedEmpiricalRisk mask X Y (w (s + 1)) ≤
      prunedEmpiricalRisk mask X Y (w s) -
        (lam s / 2) * ‖gradient (prunedEmpiricalRisk mask X Y) (w s)‖ ^ 2) :
    ‖w t - w 0‖ ≤
      Real.sqrt (∑ s ∈ Finset.range t, lam s) *
        Real.sqrt (2 * prunedEmpiricalRisk mask X Y (w 0)) := by
  have htele : w t - w 0 = ∑ s ∈ Finset.range t, (w (s + 1) - w s) :=
    (Finset.sum_range_sub w t).symm
  have htri : ‖w t - w 0‖ ≤ ∑ s ∈ Finset.range t, ‖w (s + 1) - w s‖ := by
    rw [htele]
    exact norm_sum_le _ _
  have hrew : ∑ s ∈ Finset.range t, ‖w (s + 1) - w s‖ =
      ∑ s ∈ Finset.range t,
        Real.sqrt (lam s) *
          (Real.sqrt (lam s) * ‖gradient (prunedEmpiricalRisk mask X Y) (w s)‖) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hlt := Finset.mem_range.mp hs
    rw [hstep s hlt, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (hlam s hlt),
      ← mul_assoc, Real.mul_self_sqrt (hlam s hlt)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
    (fun s ↦ Real.sqrt (lam s))
    (fun s ↦ Real.sqrt (lam s) * ‖gradient (prunedEmpiricalRisk mask X Y) (w s)‖)
  have hsum1 : ∑ s ∈ Finset.range t, (Real.sqrt (lam s)) ^ 2 = ∑ s ∈ Finset.range t, lam s :=
    Finset.sum_congr rfl fun s hs ↦ Real.sq_sqrt (hlam s (Finset.mem_range.mp hs))
  have hsum2 :
      ∑ s ∈ Finset.range t,
        (Real.sqrt (lam s) * ‖gradient (prunedEmpiricalRisk mask X Y) (w s)‖) ^ 2 ≤
        2 * prunedEmpiricalRisk mask X Y (w 0) := by
    calc ∑ s ∈ Finset.range t,
          (Real.sqrt (lam s) * ‖gradient (prunedEmpiricalRisk mask X Y) (w s)‖) ^ 2
        = ∑ s ∈ Finset.range t,
            lam s * ‖gradient (prunedEmpiricalRisk mask X Y) (w s)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [mul_pow, Real.sq_sqrt (hlam s (Finset.mem_range.mp hs))]
      _ ≤ ∑ s ∈ Finset.range t,
            2 * (prunedEmpiricalRisk mask X Y (w s) - prunedEmpiricalRisk mask X Y (w (s + 1))) :=
          Finset.sum_le_sum fun s hs ↦ by
            have := harm s (Finset.mem_range.mp hs)
            linarith
      _ = 2 * ∑ s ∈ Finset.range t,
            (prunedEmpiricalRisk mask X Y (w s) - prunedEmpiricalRisk mask X Y (w (s + 1))) := by
          rw [← Finset.mul_sum]
      _ = 2 * (prunedEmpiricalRisk mask X Y (w 0) - prunedEmpiricalRisk mask X Y (w t)) := by
          rw [Finset.sum_range_sub']
      _ ≤ 2 * prunedEmpiricalRisk mask X Y (w 0) := by
          linarith [prunedEmpiricalRisk_nonneg mask X Y (w t)]
  have hsum1_nonneg : 0 ≤ ∑ s ∈ Finset.range t, lam s :=
    Finset.sum_nonneg fun s hs ↦ hlam s (Finset.mem_range.mp hs)
  have hsq : ‖w t - w 0‖ ^ 2 ≤
      (∑ s ∈ Finset.range t, lam s) * (2 * prunedEmpiricalRisk mask X Y (w 0)) := by
    have htri_sq : ‖w t - w 0‖ ^ 2 ≤ (∑ s ∈ Finset.range t, ‖w (s + 1) - w s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [hrew] at htri_sq
    rw [hsum1] at hcs
    have hmul : (∑ s ∈ Finset.range t, lam s) *
        ∑ s ∈ Finset.range t,
          (Real.sqrt (lam s) * ‖gradient (prunedEmpiricalRisk mask X Y) (w s)‖) ^ 2 ≤
        (∑ s ∈ Finset.range t, lam s) * (2 * prunedEmpiricalRisk mask X Y (w 0)) :=
      mul_le_mul_of_nonneg_left hsum2 hsum1_nonneg
    exact htri_sq.trans (hcs.trans hmul)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hsum1_nonneg] at hsqrt
  exact hsqrt

/-- Step 1 of `le11`: linear Taylor remainder bound for `prunedEvalNet` from gradient
Lipschitz continuity on the ball around `wStar`. -/
theorem le11_step1 {d L r_n : ℕ} (mask : PruneMask L r_n)
    (w0 wStar w : WeightVec d L r_n) {C_n : ℝ} (hCn : 0 ≤ C_n)
    (x : EuclideanSpace ℝ (Fin d))
    (hlip : ∀ w₁ w₂ : WeightVec d L r_n,
      max ‖wStar - w₁‖ ‖wStar - w₂‖ ≤ ‖wStar - w0‖ →
      ‖gradient (fun u ↦ prunedEvalNet mask u x) w₁ -
        gradient (fun u ↦ prunedEvalNet mask u x) w₂‖ ^ 2 ≤
        C_n ^ 2 * ‖w₁ - w₂‖ ^ 2)
    (hw : ‖wStar - w‖ ≤ ‖wStar - w0‖) :
    |prunedEvalNet mask wStar x - prunedLinEvalNet mask w wStar x| ≤
      (1 / 2) * C_n * ‖wStar - w‖ ^ 2 := by
  let H : ℝ → ℝ := fun s ↦ prunedEvalNet mask (w + s • (wStar - w)) x
  let g : WeightVec d L r_n → WeightVec d L r_n :=
    fun u ↦ gradient (fun v ↦ prunedEvalNet mask v x) u
  have hderiv : ∀ s : ℝ,
      HasDerivAt H ⟪g (w + s • (wStar - w)), wStar - w⟫_ℝ s := by
    intro s
    have hf := (differentiable_prunedEvalNet_w mask x (w + s • (wStar - w))).hasGradientAt
    have hline : HasDerivAt (fun t : ℝ ↦ w + t • (wStar - w)) (wStar - w) s := by
      simpa using ((hasDerivAt_id s).smul_const (wStar - w)).const_add w
    have hcomp := hf.hasFDerivAt.comp_hasDerivAt s hline
    rw [InnerProductSpace.toDual_apply_apply] at hcomp
    exact hcomp
  have hcont_deriv : Continuous fun s : ℝ ↦ ⟪g (w + s • (wStar - w)), wStar - w⟫_ℝ := by
    have hg_cont : Continuous g := by
      have hcd : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun u ↦ prunedEvalNet mask u x) :=
        contDiff_prunedEvalNet_w mask x
      have hfderiv_cont : Continuous (fderiv ℝ fun u ↦ prunedEvalNet mask u x) :=
        hcd.continuous_fderiv (by simp)
      exact (InnerProductSpace.toDual ℝ (WeightVec d L r_n)).symm.continuous.comp hfderiv_cont
    exact (hg_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const
  have hftc : (∫ s in (0 : ℝ)..1, ⟪g (w + s • (wStar - w)), wStar - w⟫_ℝ) = H 1 - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont_deriv.intervalIntegrable 0 1)
  have hH1 : H 1 = prunedEvalNet mask wStar x := by simp [H]
  have hH0 : H 0 = prunedEvalNet mask w x := by simp [H]
  have heq : prunedEvalNet mask wStar x - prunedLinEvalNet mask w wStar x =
      ∫ s in (0 : ℝ)..1, ⟪g (w + s • (wStar - w)) - g w, wStar - w⟫_ℝ := by
    rw [prunedLinEvalNet_def, sub_add_eq_sub_sub, ← hH1, ← hH0, ← hftc]
    have hconst : ⟪g w, wStar - w⟫_ℝ = ∫ _ in (0 : ℝ)..1, ⟪g w, wStar - w⟫_ℝ := by
      simp
    rw [hconst, ← intervalIntegral.integral_sub
      (hcont_deriv.intervalIntegrable 0 1) intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [inner_sub_left]
  have hbound_integrand : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖⟪g (w + s • (wStar - w)) - g w, wStar - w⟫_ℝ‖ ≤
        (C_n * ‖wStar - w‖ ^ 2) * s := by
    intro s hs
    have h1s : ‖wStar - (w + s • (wStar - w))‖ ≤ ‖wStar - w0‖ := by
      have hvec : wStar - (w + s • (wStar - w)) = (1 - s) • (wStar - w) := by
        rw [← sub_sub, sub_smul, one_smul]
      rw [hvec, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])).trans hw
    have hlip_s := hlip (w + s • (wStar - w)) w (max_le h1s hw)
    have hgnorm : ‖g (w + s • (wStar - w)) - g w‖ ≤ C_n * ‖s • (wStar - w)‖ := by
      have hsq : ‖g (w + s • (wStar - w)) - g w‖ ^ 2 ≤ (C_n * ‖s • (wStar - w)‖) ^ 2 := by
        simpa [g, mul_pow, add_sub_cancel_left] using hlip_s
      exact le_of_sq_le_sq hsq (mul_nonneg hCn (norm_nonneg _))
    rw [norm_smul, Real.norm_of_nonneg hs.1] at hgnorm
    calc ‖⟪g (w + s • (wStar - w)) - g w, wStar - w⟫_ℝ‖
        ≤ ‖g (w + s • (wStar - w)) - g w‖ * ‖wStar - w‖ := norm_inner_le_norm _ _
      _ ≤ (C_n * (s * ‖wStar - w‖)) * ‖wStar - w‖ :=
          mul_le_mul_of_nonneg_right hgnorm (norm_nonneg _)
      _ = (C_n * ‖wStar - w‖ ^ 2) * s := by ring
  have hint_le :
      ‖∫ s in (0 : ℝ)..1, ⟪g (w + s • (wStar - w)) - g w, wStar - w⟫_ℝ‖ ≤
        ∫ s in (0 : ℝ)..1, (C_n * ‖wStar - w‖ ^ 2) * s :=
    intervalIntegral.norm_integral_le_of_norm_le
      zero_le_one (Eventually.of_forall fun s hs ↦ hbound_integrand s (Set.Ioc_subset_Icc_self hs))
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
  have hint_s : (∫ s in (0 : ℝ)..1, s) = 1 / 2 := by
    have hftc_s :
        (∫ s in (0 : ℝ)..1, s) = ((1 : ℝ) * 1 / 2) - ((0 : ℝ) * 0 / 2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ s * s / 2) (f' := id)
        (fun s _ ↦ by
          have hm := ((hasDerivAt_id s).mul (hasDerivAt_id s)).div_const (2 : ℝ)
          refine hm.congr_deriv ?_
          dsimp only [id_eq]
          ring)
        (continuous_id.intervalIntegrable 0 1)
    linarith
  have hint_id : (∫ s in (0 : ℝ)..1, (C_n * ‖wStar - w‖ ^ 2) * s) =
      (1 / 2) * C_n * ‖wStar - w‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, hint_s]
    ring
  rw [← Real.norm_eq_abs, heq]
  exact hint_le.trans_eq hint_id

/-- Step 2 of `le11`: linearized empirical risk difference at `wStar` is bounded by
`5 * β_n * C_n * ‖wStar - w‖^2`. -/
theorem le11_step2 {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w0 wStar w : WeightVec d L r_n) {C_n β_n : ℝ} (hCn : 0 ≤ C_n)
    (hlip : ∀ w₁ w₂ : WeightVec d L r_n,
      max ‖wStar - w₁‖ ‖wStar - w₂‖ ≤ ‖wStar - w0‖ →
      ∀ i : Fin n,
        ‖gradient (fun u ↦ prunedEvalNet mask u (X i)) w₁ -
          gradient (fun u ↦ prunedEvalNet mask u (X i)) w₂‖ ^ 2 ≤
          C_n ^ 2 * ‖w₁ - w₂‖ ^ 2)
    (hY : ∀ i : Fin n, |Y i| ≤ β_n)
    (hf : ∀ i : Fin n, |prunedEvalNet mask wStar (X i)| ≤ β_n)
    (hCβ : C_n * ‖wStar - w0‖ ^ 2 ≤ β_n)
    (hw : ‖wStar - w‖ ≤ ‖wStar - w0‖) :
    |prunedLinEmpiricalRisk mask X Y w wStar - prunedEmpiricalRisk mask X Y wStar| ≤
      5 * β_n * C_n * ‖wStar - w‖ ^ 2 := by
  have hβ : 0 ≤ β_n := le_trans (mul_nonneg hCn (sq_nonneg _)) hCβ
  have hCβw : C_n * ‖wStar - w‖ ^ 2 ≤ β_n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) hCn).trans hCβ
  rw [prunedLinEmpiricalRisk_def, prunedEmpiricalRisk_eq_sum, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), ← Finset.sum_sub_distrib]
  have hsum :
      |∑ i : Fin n,
        ((Y i - prunedLinEvalNet mask w wStar (X i)) ^ 2 -
          (prunedEvalNet mask wStar (X i) - Y i) ^ 2)| ≤
        ∑ i : Fin n, (5 * β_n * C_n * ‖wStar - w‖ ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hstep1 := le11_step1 mask w0 wStar w hCn (X i)
      (fun w₁ w₂ hmax ↦ hlip w₁ w₂ hmax i) hw
    have hrem : |prunedEvalNet mask wStar (X i) - prunedLinEvalNet mask w wStar (X i)| ≤
        C_n * ‖wStar - w‖ ^ 2 :=
      hstep1.trans (by nlinarith [mul_nonneg hCn (sq_nonneg ‖wStar - w‖)])
    have hfac : (Y i - prunedLinEvalNet mask w wStar (X i)) ^ 2 -
        (prunedEvalNet mask wStar (X i) - Y i) ^ 2 =
        (2 * Y i - 2 * prunedEvalNet mask wStar (X i) +
          (prunedEvalNet mask wStar (X i) - prunedLinEvalNet mask w wStar (X i))) *
          (prunedEvalNet mask wStar (X i) - prunedLinEvalNet mask w wStar (X i)) := by
      ring
    rw [hfac, abs_mul]
    have hfirst : |2 * Y i - 2 * prunedEvalNet mask wStar (X i) +
        (prunedEvalNet mask wStar (X i) - prunedLinEvalNet mask w wStar (X i))| ≤
        5 * β_n := by
      have h1 : |2 * Y i - 2 * prunedEvalNet mask wStar (X i)| ≤ 4 * β_n := by
        have htri := abs_sub (2 * Y i) (2 * prunedEvalNet mask wStar (X i))
        have hy := hY i
        have hfi := hf i
        rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at htri
        rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at htri
        linarith
      have h2 := (abs_add_le _ _).trans (add_le_add h1 (hrem.trans hCβw))
      linarith
    have := mul_le_mul hfirst hrem (abs_nonneg _) (by positivity)
    linarith
  have havg : (n : ℝ)⁻¹ * |∑ i : Fin n,
      ((Y i - prunedLinEvalNet mask w wStar (X i)) ^ 2 -
        (prunedEvalNet mask wStar (X i) - Y i) ^ 2)| ≤
      (n : ℝ)⁻¹ * ∑ _ : Fin n, (5 * β_n * C_n * ‖wStar - w‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine havg.trans ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
  by_cases hn : n = 0
  · rw [hn]
    simp only [Nat.cast_zero, inv_zero, zero_mul]
    positivity
  · have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [inv_mul_cancel₀ hn_pos, one_mul]

private lemma prunedEmpiricalRisk_antitone {d L r_n n : ℕ} {mask : PruneMask L r_n}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {Y : Fin n → ℝ}
    {w : ℕ → WeightVec d L r_n} {lam : ℕ → ℝ} {t_n : ℕ}
    (hlam : ∀ s < t_n, 0 < lam s)
    (harm : ∀ s < t_n, prunedEmpiricalRisk mask X Y (w (s + 1)) ≤
      prunedEmpiricalRisk mask X Y (w s) -
        (lam s / 2) * ‖gradient (prunedEmpiricalRisk mask X Y) (w s)‖ ^ 2) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ t_n →
      prunedEmpiricalRisk mask X Y (w b) ≤ prunedEmpiricalRisk mask X Y (w a) := by
  intro a b hab hb
  have hdec : ∀ k, k < t_n →
      prunedEmpiricalRisk mask X Y (w (k + 1)) ≤ prunedEmpiricalRisk mask X Y (w k) := by
    intro k hk
    have h1 := harm k hk
    have h2 : 0 ≤ (lam k / 2) * ‖gradient (prunedEmpiricalRisk mask X Y) (w k)‖ ^ 2 :=
      mul_nonneg (div_nonneg (hlam k hk).le two_pos.le) (sq_nonneg _)
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : a + m ≤ t_n := by omega
    have hm2 : a + m < t_n := by omega
    exact (hdec (a + m) hm2).trans (ih hm1)

/-- Optimization error bound for Armijo gradient descent with variable step sizes
(`le11` in `neurogradprun6.tex`). -/
theorem le11_optimization_error_le {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : ℕ → WeightVec d L r_n) (wStar : WeightVec d L r_n) (lam : ℕ → ℝ)
    {t_n : ℕ} (ht : 1 ≤ t_n) {C_n β_n : ℝ} (hCn : 0 ≤ C_n)
    (hlam : ∀ s < t_n, 0 < lam s)
    (hstep : ∀ s < t_n,
      w (s + 1) = w s - lam s • gradient (prunedEmpiricalRisk mask X Y) (w s))
    (harm : ∀ s < t_n, prunedEmpiricalRisk mask X Y (w (s + 1)) ≤
      prunedEmpiricalRisk mask X Y (w s) -
        (lam s / 2) * ‖gradient (prunedEmpiricalRisk mask X Y) (w s)‖ ^ 2)
    (hlip : ∀ w₁ w₂ : WeightVec d L r_n,
      max ‖wStar - w₁‖ ‖wStar - w₂‖ ≤ ‖wStar - w 0‖ →
      ∀ i : Fin n,
        ‖gradient (fun u ↦ prunedEvalNet mask u (X i)) w₁ -
          gradient (fun u ↦ prunedEvalNet mask u (X i)) w₂‖ ^ 2 ≤
          C_n ^ 2 * ‖w₁ - w₂‖ ^ 2)
    (hY : ∀ i : Fin n, |Y i| ≤ β_n)
    (hf : ∀ i : Fin n, |prunedEvalNet mask wStar (X i)| ≤ β_n)
    (hCβ : C_n * ‖wStar - w 0‖ ^ 2 ≤ β_n) :
    prunedEmpiricalRisk mask X Y (w t_n) ≤
      prunedEmpiricalRisk mask X Y wStar +
        (5 * β_n * C_n + (2 * ∑ s ∈ Finset.range t_n, lam s)⁻¹) *
          ‖wStar - w 0‖ ^ 2 +
        ((Finset.range t_n).sup' ⟨0, Finset.mem_range.mpr ht⟩ lam /
          ∑ s ∈ Finset.range t_n, lam s) *
          prunedEmpiricalRisk mask X Y (w 0) := by
  classical
  have hne : (Finset.range t_n).Nonempty := ⟨0, Finset.mem_range.mpr ht⟩
  set S : ℝ := ∑ s ∈ Finset.range t_n, lam s
  set Lmax : ℝ := (Finset.range t_n).sup' hne lam
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun s hs ↦ hlam s (Finset.mem_range.mp hs)) hne
  have hLmax_nonneg : 0 ≤ Lmax :=
    (hlam 0 ht).le.trans (Finset.le_sup' lam (Finset.mem_range.mpr ht))
  have hβ : 0 ≤ β_n := le_trans (mul_nonneg hCn (sq_nonneg _)) hCβ
  by_cases hcross : ∃ s < t_n,
      prunedEmpiricalRisk mask X Y (w (s + 1)) <
        prunedLinEmpiricalRisk mask X Y (w s) wStar
  · set s0 := Nat.find hcross
    have hs0_spec : s0 < t_n ∧
        prunedEmpiricalRisk mask X Y (w (s0 + 1)) <
          prunedLinEmpiricalRisk mask X Y (w s0) wStar := Nat.find_spec hcross
    have hs0_min : ∀ t < s0,
        prunedLinEmpiricalRisk mask X Y (w t) wStar ≤
          prunedEmpiricalRisk mask X Y (w (t + 1)) := by
      intro t hts0
      by_contra! hlt
      exact Nat.find_min hcross hts0 ⟨hts0.trans hs0_spec.1, hlt⟩
    have hnorm_s0 : ‖w s0 - wStar‖ ≤ ‖w 0 - wStar‖ :=
      le12_norm_sub_le mask X Y w wStar lam s0
        (fun s hs ↦ (hlam s (hs.trans hs0_spec.1)).le)
        (fun s hs ↦ hstep s (hs.trans hs0_spec.1))
        (fun s hs ↦ harm s (hs.trans hs0_spec.1))
        hs0_min s0 le_rfl
    have hw_s0 : ‖wStar - w s0‖ ≤ ‖wStar - w 0‖ := by
      simpa only [norm_sub_rev] using hnorm_s0
    have hstep2 := le11_step2 mask X Y (w 0) wStar (w s0) hCn hlip hY hf hCβ hw_s0
    have hstep2_upper : prunedLinEmpiricalRisk mask X Y (w s0) wStar -
        prunedEmpiricalRisk mask X Y wStar ≤ 5 * β_n * C_n * ‖wStar - w s0‖ ^ 2 :=
      (le_abs_self _).trans hstep2
    have hmono := prunedEmpiricalRisk_antitone hlam harm hs0_spec.1 le_rfl
    have hnorm_sq : ‖wStar - w s0‖ ^ 2 ≤ ‖wStar - w 0‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hw_s0 2
    have hextra1 : 0 ≤ (2 * S)⁻¹ * ‖wStar - w 0‖ ^ 2 := by positivity
    have hextra2 : 0 ≤ (Lmax / S) * prunedEmpiricalRisk mask X Y (w 0) :=
      mul_nonneg (div_nonneg hLmax_nonneg hS_pos.le) (prunedEmpiricalRisk_nonneg _ _ _ _)
    have hcoef : 0 ≤ 5 * β_n * C_n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hnorm_sq hcoef]
  · push Not at hcross
    have hnorm_all : ∀ s ≤ t_n, ‖w s - wStar‖ ≤ ‖w 0 - wStar‖ :=
      le12_norm_sub_le mask X Y w wStar lam t_n
        (fun s hs ↦ (hlam s hs).le) hstep harm hcross
    have havg_bound : prunedEmpiricalRisk mask X Y (w t_n) ≤
        S⁻¹ * ∑ s ∈ Finset.range t_n, lam s * prunedEmpiricalRisk mask X Y (w s) := by
      have hsum_ge : S * prunedEmpiricalRisk mask X Y (w t_n) ≤
          ∑ s ∈ Finset.range t_n, lam s * prunedEmpiricalRisk mask X Y (w s) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hlt := Finset.mem_range.mp hs
        exact mul_le_mul_of_nonneg_left
          (prunedEmpiricalRisk_antitone hlam harm hlt.le le_rfl) (hlam s hlt).le
      calc prunedEmpiricalRisk mask X Y (w t_n)
          = S⁻¹ * (S * prunedEmpiricalRisk mask X Y (w t_n)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
        _ ≤ S⁻¹ * ∑ s ∈ Finset.range t_n, lam s * prunedEmpiricalRisk mask X Y (w s) :=
            mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hS_pos.le)
    have hlin_err :
        S⁻¹ * ∑ s ∈ Finset.range t_n,
          lam s * (prunedLinEmpiricalRisk mask X Y (w s) wStar -
            prunedEmpiricalRisk mask X Y wStar) ≤
          5 * β_n * C_n * ‖wStar - w 0‖ ^ 2 := by
      have hterm : ∑ s ∈ Finset.range t_n,
          lam s * (prunedLinEmpiricalRisk mask X Y (w s) wStar -
            prunedEmpiricalRisk mask X Y wStar) ≤
          ∑ s ∈ Finset.range t_n, lam s * (5 * β_n * C_n * ‖wStar - w 0‖ ^ 2) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hlt := Finset.mem_range.mp hs
        have hws : ‖wStar - w s‖ ≤ ‖wStar - w 0‖ := by
          simpa only [norm_sub_rev] using hnorm_all s hlt.le
        have h2 := (le_abs_self _).trans
          (le11_step2 mask X Y (w 0) wStar (w s) hCn hlip hY hf hCβ hws)
        have hsq : ‖wStar - w s‖ ^ 2 ≤ ‖wStar - w 0‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hws 2
        have hle := h2.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
        exact mul_le_mul_of_nonneg_left hle (hlam s hlt).le
      rw [← Finset.sum_mul] at hterm
      calc S⁻¹ * ∑ s ∈ Finset.range t_n,
            lam s * (prunedLinEmpiricalRisk mask X Y (w s) wStar -
              prunedEmpiricalRisk mask X Y wStar)
          ≤ S⁻¹ * (S * (5 * β_n * C_n * ‖wStar - w 0‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hS_pos.le)
        _ = 5 * β_n * C_n * ‖wStar - w 0‖ ^ 2 := by
            rw [← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
    have hgrad_sum :
        S⁻¹ * ∑ s ∈ Finset.range t_n,
          lam s * (prunedEmpiricalRisk mask X Y (w s) -
            prunedLinEmpiricalRisk mask X Y (w s) wStar) ≤
          (2 * S)⁻¹ * ‖wStar - w 0‖ ^ 2 +
            (Lmax / S) * prunedEmpiricalRisk mask X Y (w 0) := by
      have hconv_sum :
          ∑ s ∈ Finset.range t_n,
            lam s * (prunedEmpiricalRisk mask X Y (w s) -
              prunedLinEmpiricalRisk mask X Y (w s) wStar) ≤
            ∑ s ∈ Finset.range t_n,
              ((1 / 2 : ℝ) * (‖w s - wStar‖ ^ 2 - ‖w (s + 1) - wStar‖ ^ 2) +
                lam s * (lam s / 2 *
                  ‖gradient (prunedEmpiricalRisk mask X Y) (w s)‖ ^ 2)) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hlt := Finset.mem_range.mp hs
        have hconv := prunedLinEmpiricalRisk_self_sub_le mask X Y (w s) wStar
        set g := gradient (prunedEmpiricalRisk mask X Y) (w s)
        have hexp : ‖w (s + 1) - wStar‖ ^ 2 =
            ‖w s - wStar‖ ^ 2 - 2 * lam s * ⟪g, w s - wStar⟫_ℝ +
              (lam s) ^ 2 * ‖g‖ ^ 2 := by
          rw [hstep s hlt, sub_right_comm, norm_sub_sq_real, norm_smul,
            Real.norm_of_nonneg (hlam s hlt).le, mul_pow, real_inner_smul_right,
            real_inner_comm (w s - wStar) g]
          ring
        have hmul := mul_le_mul_of_nonneg_left hconv (hlam s hlt).le
        linarith
      have htele_sum :
          ∑ s ∈ Finset.range t_n,
            ((1 / 2 : ℝ) * (‖w s - wStar‖ ^ 2 - ‖w (s + 1) - wStar‖ ^ 2) +
              lam s * (lam s / 2 *
                ‖gradient (prunedEmpiricalRisk mask X Y) (w s)‖ ^ 2)) ≤
            (1 / 2 : ℝ) * ‖wStar - w 0‖ ^ 2 +
              Lmax * prunedEmpiricalRisk mask X Y (w 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub']
        have hpart1 : (1 / 2 : ℝ) * (‖w 0 - wStar‖ ^ 2 - ‖w t_n - wStar‖ ^ 2) ≤
            (1 / 2 : ℝ) * ‖wStar - w 0‖ ^ 2 := by
          rw [norm_sub_rev (w 0) wStar]
          linarith [sq_nonneg ‖w t_n - wStar‖]
        have hpart2 :
            ∑ s ∈ Finset.range t_n,
              lam s * (lam s / 2 * ‖gradient (prunedEmpiricalRisk mask X Y) (w s)‖ ^ 2) ≤
              Lmax * prunedEmpiricalRisk mask X Y (w 0) := by
          calc ∑ s ∈ Finset.range t_n,
                lam s * (lam s / 2 * ‖gradient (prunedEmpiricalRisk mask X Y) (w s)‖ ^ 2)
              ≤ ∑ s ∈ Finset.range t_n,
                  Lmax * (lam s / 2 * ‖gradient (prunedEmpiricalRisk mask X Y) (w s)‖ ^ 2) :=
                Finset.sum_le_sum fun s hs ↦
                  mul_le_mul_of_nonneg_right (Finset.le_sup' lam hs)
                    (mul_nonneg (div_nonneg (hlam s (Finset.mem_range.mp hs)).le two_pos.le)
                      (sq_nonneg _))
            _ = Lmax * ∑ s ∈ Finset.range t_n,
                  (lam s / 2 * ‖gradient (prunedEmpiricalRisk mask X Y) (w s)‖ ^ 2) := by
                rw [← Finset.mul_sum]
            _ ≤ Lmax * ∑ s ∈ Finset.range t_n,
                  (prunedEmpiricalRisk mask X Y (w s) -
                    prunedEmpiricalRisk mask X Y (w (s + 1))) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun s hs ↦ by
                    have := harm s (Finset.mem_range.mp hs)
                    linarith)
                  hLmax_nonneg
            _ = Lmax * (prunedEmpiricalRisk mask X Y (w 0) -
                  prunedEmpiricalRisk mask X Y (w t_n)) := by
                rw [Finset.sum_range_sub']
            _ ≤ Lmax * prunedEmpiricalRisk mask X Y (w 0) := by
                nlinarith [prunedEmpiricalRisk_nonneg mask X Y (w t_n)]
        exact add_le_add hpart1 hpart2
      calc S⁻¹ * ∑ s ∈ Finset.range t_n,
            lam s * (prunedEmpiricalRisk mask X Y (w s) -
              prunedLinEmpiricalRisk mask X Y (w s) wStar)
          ≤ S⁻¹ * ((1 / 2 : ℝ) * ‖wStar - w 0‖ ^ 2 +
              Lmax * prunedEmpiricalRisk mask X Y (w 0)) :=
            mul_le_mul_of_nonneg_left (hconv_sum.trans htele_sum) (inv_nonneg.mpr hS_pos.le)
        _ = (2 * S)⁻¹ * ‖wStar - w 0‖ ^ 2 +
              (Lmax / S) * prunedEmpiricalRisk mask X Y (w 0) := by
            rw [mul_inv, div_eq_mul_inv]
            ring
    have hsplit : prunedEmpiricalRisk mask X Y (w t_n) - prunedEmpiricalRisk mask X Y wStar ≤
        S⁻¹ * ∑ s ∈ Finset.range t_n,
          lam s * (prunedEmpiricalRisk mask X Y (w s) -
            prunedLinEmpiricalRisk mask X Y (w s) wStar) +
        S⁻¹ * ∑ s ∈ Finset.range t_n,
          lam s * (prunedLinEmpiricalRisk mask X Y (w s) wStar -
            prunedEmpiricalRisk mask X Y wStar) := by
      have hcombine :
          S⁻¹ * ∑ s ∈ Finset.range t_n,
            lam s * (prunedEmpiricalRisk mask X Y (w s) -
              prunedLinEmpiricalRisk mask X Y (w s) wStar) +
          S⁻¹ * ∑ s ∈ Finset.range t_n,
            lam s * (prunedLinEmpiricalRisk mask X Y (w s) wStar -
              prunedEmpiricalRisk mask X Y wStar) =
          S⁻¹ * ∑ s ∈ Finset.range t_n, lam s * prunedEmpiricalRisk mask X Y (w s) -
            prunedEmpiricalRisk mask X Y wStar := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        have hpt : ∀ s ∈ Finset.range t_n,
            lam s * (prunedEmpiricalRisk mask X Y (w s) -
              prunedLinEmpiricalRisk mask X Y (w s) wStar) +
            lam s * (prunedLinEmpiricalRisk mask X Y (w s) wStar -
              prunedEmpiricalRisk mask X Y wStar) =
            lam s * prunedEmpiricalRisk mask X Y (w s) -
              lam s * prunedEmpiricalRisk mask X Y wStar := fun s _ ↦ by ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_mul,
          mul_sub, ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
      linarith
    linarith [add_le_add hgrad_sum hlin_err]

end LinearizedRiskAndGD

/-! ### Main Pruned Gradient Norm and Lipschitz Bounds (`le6`, `le7`, `le9`) -/

section MainGradientBounds

/-- Uniform `L²` bound on `netPartial mask w x` over `WeightIdx d L r_n` on `closedCube d a`. -/
lemma sum_sq_netPartial_le {d L r_n r : ℕ} (hL : 1 ≤ L) {a B_n γ : ℝ}
    (hBn : 1 ≤ B_n) (hγ : 1 ≤ γ) (mask : PruneMask L r_n)
    (hmask : IsActiveBoundedBy mask r) (w : WeightVec d L r_n)
    (hw_out : ∑ k : Fin r_n, (w (.outputW k)) ^ 2 ≤ γ ^ 2)
    (hw_hid : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w (.hiddenW l i k)| ≤ B_n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube d a) :
    ∑ e : WeightIdx d L r_n, (netPartial mask w x e) ^ 2 ≤
      (1 + layerGradSqConst d r a (L - 1)) * (r_n : ℝ) * γ ^ 2 * B_n ^ (2 * L) := by
  let outTerm : WeightIdx d L r_n → ℝ := fun e ↦ match e with
    | .outputW k => prunedEvalLayerNet mask w (L - 1) k x
    | _ => 0
  let hidTerm : WeightIdx d L r_n → ℝ := fun e ↦
    ∑ k : Fin r_n, w (.outputW k) * layerPartial mask w x (L - 1) k e
  have hsplit : ∑ e : WeightIdx d L r_n, (netPartial mask w x e) ^ 2 =
      (∑ e : WeightIdx d L r_n, (outTerm e) ^ 2) +
        (∑ e : WeightIdx d L r_n, (hidTerm e) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases e with
    | outputW k =>
      simp only [netPartial_eq_add hL, outTerm, hidTerm, layerPartial_outputW, mul_zero,
        Finset.sum_const_zero, add_zero, zero_pow two_ne_zero]
    | inputW _ _ | inputB _ | hiddenW _ _ _ | hiddenB _ _ =>
      simp only [netPartial_eq_add hL, outTerm, hidTerm, zero_add, zero_pow two_ne_zero]
  have hout : ∑ e : WeightIdx d L r_n, (outTerm e) ^ 2 ≤ (r_n : ℝ) := by
    rw [sum_weightIdx]
    have h_inW : (∑ i : Fin r_n, ∑ j : Fin d, (outTerm (.inputW i j)) ^ 2) = 0 := by
      simp [outTerm]
    have h_inB : (∑ i : Fin r_n, (outTerm (.inputB i)) ^ 2) = 0 := by simp [outTerm]
    have h_hidW : (∑ l : Fin (L - 1), ∑ i : Fin r_n, ∑ k : Fin r_n,
        (outTerm (.hiddenW l i k)) ^ 2) = 0 := by simp [outTerm]
    have h_hidB : (∑ l : Fin (L - 1), ∑ i : Fin r_n, (outTerm (.hiddenB l i)) ^ 2) = 0 := by
      simp [outTerm]
    have h_outW : ∑ k : Fin r_n, (outTerm (.outputW k)) ^ 2 ≤ (r_n : ℝ) := by
      calc ∑ k : Fin r_n, (outTerm (.outputW k)) ^ 2
          ≤ ∑ _ : Fin r_n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hbd := abs_prunedEvalLayerNet_le_one mask w (L - 1) k x
            rw [abs_le] at hbd
            dsimp only [outTerm]
            nlinarith
        _ = (r_n : ℝ) := by simp
    linarith
  have hhid : ∑ e : WeightIdx d L r_n, (hidTerm e) ^ 2 ≤
      layerGradSqConst d r a (L - 1) * (r_n : ℝ) * γ ^ 2 * B_n ^ (2 * (L - 1)) := by
    have h1 := sum_sq_weighted_finset_le (Finset.univ : Finset (Fin r_n))
      (fun k ↦ w (.outputW k)) (fun k e ↦ layerPartial mask w x (L - 1) k e)
      (sq_nonneg γ) hw_out
      (fun k _ ↦ sum_sq_layerPartial_le hBn mask hmask w hw_hid hx le_rfl k)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans_eq (by ring)
  have hγ_ge : 1 ≤ γ ^ 2 := one_le_pow₀ hγ
  have hBn_ge : 1 ≤ B_n ^ (2 * L) := one_le_pow₀ hBn
  have hBn_pow : B_n ^ (2 * (L - 1)) ≤ B_n ^ (2 * L) := pow_le_pow_right₀ hBn (by omega)
  have hG : 0 ≤ layerGradSqConst d r a (L - 1) := (layerGradSqConst_pos d r a (L - 1)).le
  have hout' : (r_n : ℝ) ≤ (r_n : ℝ) * γ ^ 2 * B_n ^ (2 * L) := by
    calc (r_n : ℝ) = (r_n : ℝ) * (1 * 1) := by ring
      _ ≤ (r_n : ℝ) * (γ ^ 2 * B_n ^ (2 * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hγ_ge hBn_ge zero_le_one (by positivity))
            (Nat.cast_nonneg r_n)
      _ = (r_n : ℝ) * γ ^ 2 * B_n ^ (2 * L) := by ring
  have hhid' :
      layerGradSqConst d r a (L - 1) * (r_n : ℝ) * γ ^ 2 * B_n ^ (2 * (L - 1)) ≤
        layerGradSqConst d r a (L - 1) * (r_n : ℝ) * γ ^ 2 * B_n ^ (2 * L) :=
    mul_le_mul_of_nonneg_left hBn_pow (by positivity)
  linarith

/-- Output-`L²` bound implies `|prunedEvalNet mask w x| ≤ r_n * γ`. -/
lemma abs_prunedEvalNet_le_mul_of_sum_sq {d L r_n : ℕ} (mask : PruneMask L r_n)
    (w : WeightVec d L r_n) {γ : ℝ} (hγ : 0 ≤ γ)
    (hw_out : ∑ k : Fin r_n, (w (.outputW k)) ^ 2 ≤ γ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    |prunedEvalNet mask w x| ≤ (r_n : ℝ) * γ := by
  have h1 := abs_prunedEvalNet_le mask w x
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r_n))
    (fun _ ↦ (1 : ℝ)) (fun k ↦ |w (.outputW k)|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hr_sq : (r_n : ℝ) ≤ (r_n : ℝ) ^ 2 := by
    have hnat : r_n ≤ r_n ^ 2 := by
      cases r_n with
      | zero => simp
      | succ m => nlinarith
    exact_mod_cast hnat
  have hsq : (∑ k : Fin r_n, |w (.outputW k)|) ^ 2 ≤ ((r_n : ℝ) * γ) ^ 2 := by
    calc (∑ k : Fin r_n, |w (.outputW k)|) ^ 2
        ≤ (r_n : ℝ) * ∑ k : Fin r_n, (w (.outputW k)) ^ 2 := hcs
      _ ≤ (r_n : ℝ) * γ ^ 2 := mul_le_mul_of_nonneg_left hw_out (Nat.cast_nonneg r_n)
      _ ≤ (r_n : ℝ) ^ 2 * γ ^ 2 := mul_le_mul_of_nonneg_right hr_sq (sq_nonneg γ)
      _ = ((r_n : ℝ) * γ) ^ 2 := by ring
  exact h1.trans (le_of_sq_le_sq hsq (mul_nonneg (Nat.cast_nonneg r_n) hγ))

/-- Squared Lipschitz estimate for `w ↦ prunedEvalNet mask w x` on `closedCube d a`. -/
lemma sq_prunedEvalNet_sub_le {d L r_n r : ℕ} (hL : 1 ≤ L) {a B_n γ : ℝ}
    (ha : 1 ≤ a) (hBn : 1 ≤ B_n) (hγ : 1 ≤ γ) (mask : PruneMask L r_n)
    (hmask : IsActiveBoundedBy mask r) (w₁ w₂ : WeightVec d L r_n)
    (hw₂_out : ∑ k : Fin r_n, (w₂ (.outputW k)) ^ 2 ≤ γ ^ 2)
    (hw₂_hid : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w₂ (.hiddenW l i k)| ≤ B_n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube d a) :
    (prunedEvalNet mask w₁ x - prunedEvalNet mask w₂ x) ^ 2 ≤
      (2 + 2 * (layerLipConst d r a (L - 1)) ^ 2) *
        (r_n : ℝ) * γ ^ 2 * B_n ^ (2 * L) * ‖w₁ - w₂‖ ^ 2 := by
  rw [prunedEvalNet_eq_sum hL, prunedEvalNet_eq_sum hL, ← Finset.sum_sub_distrib]
  let S₁ : ℝ := ∑ k : Fin r_n,
    (w₁ (.outputW k) - w₂ (.outputW k)) * prunedEvalLayerNet mask w₁ (L - 1) k x
  let S₂ : ℝ := ∑ k : Fin r_n,
    w₂ (.outputW k) * (prunedEvalLayerNet mask w₁ (L - 1) k x -
      prunedEvalLayerNet mask w₂ (L - 1) k x)
  have hrew : ∑ k : Fin r_n,
      (w₁ (.outputW k) * prunedEvalLayerNet mask w₁ (L - 1) k x -
        w₂ (.outputW k) * prunedEvalLayerNet mask w₂ (L - 1) k x) = S₁ + S₂ := by
    dsimp only [S₁, S₂]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew]
  have hS1 : S₁ ^ 2 ≤ (r_n : ℝ) * ‖w₁ - w₂‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r_n))
      (fun k ↦ w₁ (.outputW k) - w₂ (.outputW k))
      (fun k ↦ prunedEvalLayerNet mask w₁ (L - 1) k x)
    have hact : ∑ k : Fin r_n, (prunedEvalLayerNet mask w₁ (L - 1) k x) ^ 2 ≤ (r_n : ℝ) := by
      calc ∑ k : Fin r_n, (prunedEvalLayerNet mask w₁ (L - 1) k x) ^ 2
          ≤ ∑ _ : Fin r_n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hbd := abs_prunedEvalLayerNet_le_one mask w₁ (L - 1) k x
            rw [abs_le] at hbd
            nlinarith
        _ = (r_n : ℝ) := by simp
    have hprod := mul_le_mul (sum_sq_outputW_sub_le w₁ w₂) hact
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    exact hcs.trans (hprod.trans_eq (by ring))
  have hS2 : S₂ ^ 2 ≤
      (layerLipConst d r a (L - 1)) ^ 2 * (r_n : ℝ) * γ ^ 2 * B_n ^ (2 * (L - 1)) *
        ‖w₁ - w₂‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r_n))
      (fun k ↦ w₂ (.outputW k))
      (fun k ↦ prunedEvalLayerNet mask w₁ (L - 1) k x -
        prunedEvalLayerNet mask w₂ (L - 1) k x)
    have hact : ∑ k : Fin r_n,
        (prunedEvalLayerNet mask w₁ (L - 1) k x -
          prunedEvalLayerNet mask w₂ (L - 1) k x) ^ 2 ≤
        (r_n : ℝ) * ((layerLipConst d r a (L - 1)) ^ 2 * B_n ^ (2 * (L - 1)) *
          ‖w₁ - w₂‖ ^ 2) := by
      calc ∑ k : Fin r_n,
            (prunedEvalLayerNet mask w₁ (L - 1) k x -
              prunedEvalLayerNet mask w₂ (L - 1) k x) ^ 2
          ≤ ∑ _ : Fin r_n, ((layerLipConst d r a (L - 1)) ^ 2 * B_n ^ (2 * (L - 1)) *
              ‖w₁ - w₂‖ ^ 2) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hsub := abs_prunedEvalLayerNet_sub_le ha hBn mask hmask w₁ w₂ hw₂_hid hx
              le_rfl k
            have hsq : (prunedEvalLayerNet mask w₁ (L - 1) k x -
                prunedEvalLayerNet mask w₂ (L - 1) k x) ^ 2 ≤
                (layerLipConst d r a (L - 1) * B_n ^ (L - 1) * ‖w₁ - w₂‖) ^ 2 := by
              rw [← sq_abs (prunedEvalLayerNet mask w₁ (L - 1) k x -
                prunedEvalLayerNet mask w₂ (L - 1) k x)]
              exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
            refine hsq.trans_eq ?_
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm (L - 1) 2]
        _ = (r_n : ℝ) * ((layerLipConst d r a (L - 1)) ^ 2 * B_n ^ (2 * (L - 1)) *
              ‖w₁ - w₂‖ ^ 2) := by simp
    have hprod := mul_le_mul hw₂_out hact (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    exact hcs.trans (hprod.trans_eq (by ring))
  have hγ_ge : 1 ≤ γ ^ 2 := one_le_pow₀ hγ
  have hBn_ge : 1 ≤ B_n ^ (2 * L) := one_le_pow₀ hBn
  have hBn_pow : B_n ^ (2 * (L - 1)) ≤ B_n ^ (2 * L) := pow_le_pow_right₀ hBn (by omega)
  have hS1' : S₁ ^ 2 ≤ (r_n : ℝ) * γ ^ 2 * B_n ^ (2 * L) * ‖w₁ - w₂‖ ^ 2 := by
    calc S₁ ^ 2 ≤ (r_n : ℝ) * ‖w₁ - w₂‖ ^ 2 := hS1
      _ = (r_n : ℝ) * (1 * 1) * ‖w₁ - w₂‖ ^ 2 := by ring
      _ ≤ (r_n : ℝ) * (γ ^ 2 * B_n ^ (2 * L)) * ‖w₁ - w₂‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hγ_ge hBn_ge zero_le_one (by positivity)) (Nat.cast_nonneg r_n))
            (sq_nonneg _)
      _ = (r_n : ℝ) * γ ^ 2 * B_n ^ (2 * L) * ‖w₁ - w₂‖ ^ 2 := by ring
  have hS2' : S₂ ^ 2 ≤
      (layerLipConst d r a (L - 1)) ^ 2 * (r_n : ℝ) * γ ^ 2 * B_n ^ (2 * L) *
        ‖w₁ - w₂‖ ^ 2 := by
    calc S₂ ^ 2 ≤ (layerLipConst d r a (L - 1)) ^ 2 * (r_n : ℝ) * γ ^ 2 *
          B_n ^ (2 * (L - 1)) * ‖w₁ - w₂‖ ^ 2 := hS2
      _ ≤ (layerLipConst d r a (L - 1)) ^ 2 * (r_n : ℝ) * γ ^ 2 * B_n ^ (2 * L) *
            ‖w₁ - w₂‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBn_pow
            (by positivity)) (sq_nonneg _)
  nlinarith [sq_nonneg (S₁ - S₂)]

/-- Active-weight gradient Lipschitz bound for `w ↦ prunedEvalNet mask w x` (`le6` in
`neurogradprun6.tex`). -/
theorem le6_prunedEvalNet_gradient_lipschitz {d L r : ℕ} (hL : 1 ≤ L) {a : ℝ} (ha : 1 ≤ a) :
    ∃ c8 : ℝ, 0 < c8 ∧
      ∀ (r_n : ℕ) (mask : PruneMask L r_n) (B_n γ : ℝ)
        (w₁ w₂ : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d)),
        IsActiveBoundedBy mask r →
        1 ≤ B_n → 1 ≤ γ →
        (∑ k : Fin r_n, (w₂ (.outputW k)) ^ 2 ≤ γ ^ 2) →
        (∀ (l : Fin (L - 1)) (i k : Fin r_n), |w₁ (.hiddenW l i k)| ≤ B_n) →
        (∀ (l : Fin (L - 1)) (i k : Fin r_n), |w₂ (.hiddenW l i k)| ≤ B_n) →
        x ∈ closedCube d a →
        ‖gradient (fun u ↦ prunedEvalNet mask u x) w₁ -
          gradient (fun u ↦ prunedEvalNet mask u x) w₂‖ ^ 2 ≤
          c8 * (r_n : ℝ) * B_n ^ (4 * L) * γ ^ 2 * ‖w₁ - w₂‖ ^ 2 := by
  let c8 : ℝ :=
    (layerLipConst d r a (L - 1)) ^ 2 +
      2 * layerGradSqConst d r a (L - 1) +
      2 * layerGradDiffConst d r a (L - 1)
  have hc8_pos : 0 < c8 := by
    have h1 := layerLipConst_pos d r (by linarith : 0 < a) (L - 1)
    have h2 := layerGradSqConst_pos d r a (L - 1)
    have h3 := layerGradDiffConst_pos d r (by linarith : 0 < a) (L - 1)
    positivity
  refine ⟨c8, hc8_pos, fun r_n mask B_n γ w₁ w₂ x hmask hBn hγ hw₂_out hw₁_hid hw₂_hid hx ↦ ?_⟩
  rw [(hasGradientAt_prunedEvalNet hL mask w₁ x).gradient,
    (hasGradientAt_prunedEvalNet hL mask w₂ x).gradient,
    PiLp.norm_sq_eq_of_L2 (fun _ : WeightIdx d L r_n ↦ ℝ)]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  let outDiff : WeightIdx d L r_n → ℝ := fun e ↦ match e with
    | .outputW k => prunedEvalLayerNet mask w₁ (L - 1) k x -
        prunedEvalLayerNet mask w₂ (L - 1) k x
    | _ => 0
  let hidDiff : WeightIdx d L r_n → ℝ := fun e ↦
    ∑ k : Fin r_n,
      (w₁ (.outputW k) * layerPartial mask w₁ x (L - 1) k e -
        w₂ (.outputW k) * layerPartial mask w₂ x (L - 1) k e)
  have hsplit : ∑ e : WeightIdx d L r_n, (netPartial mask w₁ x e - netPartial mask w₂ x e) ^ 2 =
      (∑ e : WeightIdx d L r_n, (outDiff e) ^ 2) +
        (∑ e : WeightIdx d L r_n, (hidDiff e) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases e with
    | outputW k =>
      simp only [netPartial_eq_add hL, outDiff, hidDiff, layerPartial_outputW, mul_zero,
        sub_zero, Finset.sum_const_zero, add_zero, zero_pow two_ne_zero]
    | inputW _ _ | inputB _ | hiddenW _ _ _ | hiddenB _ _ =>
      simp only [netPartial_eq_add hL, outDiff, hidDiff, zero_add, zero_pow two_ne_zero,
        ← Finset.sum_sub_distrib]
  have hout : ∑ e : WeightIdx d L r_n, (outDiff e) ^ 2 ≤
      (layerLipConst d r a (L - 1)) ^ 2 * (r_n : ℝ) * B_n ^ (2 * (L - 1)) * ‖w₁ - w₂‖ ^ 2 := by
    rw [sum_weightIdx]
    have h_inW : (∑ i : Fin r_n, ∑ j : Fin d, (outDiff (.inputW i j)) ^ 2) = 0 := by
      simp [outDiff]
    have h_inB : (∑ i : Fin r_n, (outDiff (.inputB i)) ^ 2) = 0 := by simp [outDiff]
    have h_hidW : (∑ l : Fin (L - 1), ∑ i : Fin r_n, ∑ k : Fin r_n,
        (outDiff (.hiddenW l i k)) ^ 2) = 0 := by simp [outDiff]
    have h_hidB : (∑ l : Fin (L - 1), ∑ i : Fin r_n, (outDiff (.hiddenB l i)) ^ 2) = 0 := by
      simp [outDiff]
    have h_outW : ∑ k : Fin r_n, (outDiff (.outputW k)) ^ 2 ≤
        (layerLipConst d r a (L - 1)) ^ 2 * (r_n : ℝ) * B_n ^ (2 * (L - 1)) * ‖w₁ - w₂‖ ^ 2 := by
      calc ∑ k : Fin r_n, (outDiff (.outputW k)) ^ 2
          ≤ ∑ _ : Fin r_n, ((layerLipConst d r a (L - 1)) ^ 2 * B_n ^ (2 * (L - 1)) *
              ‖w₁ - w₂‖ ^ 2) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hsub := abs_prunedEvalLayerNet_sub_le ha hBn mask hmask w₁ w₂ hw₂_hid hx
              le_rfl k
            have hsq : (outDiff (.outputW k)) ^ 2 ≤
                (layerLipConst d r a (L - 1) * B_n ^ (L - 1) * ‖w₁ - w₂‖) ^ 2 := by
              dsimp only [outDiff]
              rw [← sq_abs (prunedEvalLayerNet mask w₁ (L - 1) k x -
                prunedEvalLayerNet mask w₂ (L - 1) k x)]
              exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
            refine hsq.trans_eq ?_
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm (L - 1) 2]
        _ = (layerLipConst d r a (L - 1)) ^ 2 * (r_n : ℝ) * B_n ^ (2 * (L - 1)) *
              ‖w₁ - w₂‖ ^ 2 := by simp; ring
    linarith
  have hhid_A : ∑ e : WeightIdx d L r_n,
      (∑ k : Fin r_n, (w₁ (.outputW k) - w₂ (.outputW k)) *
        layerPartial mask w₁ x (L - 1) k e) ^ 2 ≤
      layerGradSqConst d r a (L - 1) * (r_n : ℝ) * B_n ^ (2 * (L - 1)) * ‖w₁ - w₂‖ ^ 2 := by
    have h1 := sum_sq_weighted_finset_le (Finset.univ : Finset (Fin r_n))
      (fun k ↦ w₁ (.outputW k) - w₂ (.outputW k))
      (fun k e ↦ layerPartial mask w₁ x (L - 1) k e)
      (sq_nonneg _) (sum_sq_outputW_sub_le w₁ w₂)
      (fun k _ ↦ sum_sq_layerPartial_le hBn mask hmask w₁ hw₁_hid hx le_rfl k)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans_eq (by ring)
  have hhid_B : ∑ e : WeightIdx d L r_n,
      (∑ k : Fin r_n, w₂ (.outputW k) *
        (layerPartial mask w₁ x (L - 1) k e - layerPartial mask w₂ x (L - 1) k e)) ^ 2 ≤
      layerGradDiffConst d r a (L - 1) * (r_n : ℝ) * B_n ^ (4 * (L - 1)) * γ ^ 2 *
        ‖w₁ - w₂‖ ^ 2 := by
    have h1 := sum_sq_weighted_finset_le (Finset.univ : Finset (Fin r_n))
      (fun k ↦ w₂ (.outputW k))
      (fun k e ↦ layerPartial mask w₁ x (L - 1) k e - layerPartial mask w₂ x (L - 1) k e)
      (sq_nonneg γ) hw₂_out
      (fun k _ ↦ sum_sq_layerPartial_sub_le ha hBn mask hmask w₁ w₂ hw₁_hid hw₂_hid hx le_rfl k)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans_eq (by ring)
  have hhid : ∑ e : WeightIdx d L r_n, (hidDiff e) ^ 2 ≤
      (2 * layerGradSqConst d r a (L - 1) * B_n ^ (2 * (L - 1)) +
        2 * layerGradDiffConst d r a (L - 1) * B_n ^ (4 * (L - 1)) * γ ^ 2) *
        (r_n : ℝ) * ‖w₁ - w₂‖ ^ 2 := by
    have hpt : ∀ e : WeightIdx d L r_n, hidDiff e =
        (∑ k : Fin r_n, (w₁ (.outputW k) - w₂ (.outputW k)) *
          layerPartial mask w₁ x (L - 1) k e) +
        (∑ k : Fin r_n, w₂ (.outputW k) *
          (layerPartial mask w₁ x (L - 1) k e - layerPartial mask w₂ x (L - 1) k e)) :=
      fun e ↦ by
        dsimp only [hidDiff]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    calc ∑ e : WeightIdx d L r_n, (hidDiff e) ^ 2
        ≤ ∑ e : WeightIdx d L r_n,
            (2 * (∑ k : Fin r_n, (w₁ (.outputW k) - w₂ (.outputW k)) *
                layerPartial mask w₁ x (L - 1) k e) ^ 2 +
              2 * (∑ k : Fin r_n, w₂ (.outputW k) *
                (layerPartial mask w₁ x (L - 1) k e -
                  layerPartial mask w₂ x (L - 1) k e)) ^ 2) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [hpt e]
          nlinarith [sq_nonneg
            ((∑ k : Fin r_n, (w₁ (.outputW k) - w₂ (.outputW k)) *
                layerPartial mask w₁ x (L - 1) k e) -
              (∑ k : Fin r_n, w₂ (.outputW k) *
                (layerPartial mask w₁ x (L - 1) k e -
                  layerPartial mask w₂ x (L - 1) k e)))]
      _ = 2 * (∑ e : WeightIdx d L r_n,
              (∑ k : Fin r_n, (w₁ (.outputW k) - w₂ (.outputW k)) *
                layerPartial mask w₁ x (L - 1) k e) ^ 2) +
            2 * (∑ e : WeightIdx d L r_n,
              (∑ k : Fin r_n, w₂ (.outputW k) *
                (layerPartial mask w₁ x (L - 1) k e -
                  layerPartial mask w₂ x (L - 1) k e)) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by linarith
  have hγ_ge : 1 ≤ γ ^ 2 := one_le_pow₀ hγ
  have hBn_24 : B_n ^ (2 * (L - 1)) ≤ B_n ^ (4 * L) := pow_le_pow_right₀ hBn (by omega)
  have hBn_44 : B_n ^ (4 * (L - 1)) ≤ B_n ^ (4 * L) := pow_le_pow_right₀ hBn (by omega)
  have h1_pos : 0 ≤ (layerLipConst d r a (L - 1)) ^ 2 := sq_nonneg _
  have h2_pos : 0 ≤ layerGradSqConst d r a (L - 1) := (layerGradSqConst_pos d r a (L - 1)).le
  have h3_pos : 0 ≤ layerGradDiffConst d r a (L - 1) :=
    (layerGradDiffConst_pos d r (by linarith : 0 < a) (L - 1)).le
  have hmono : ∀ C : ℝ, 0 ≤ C →
      C * (r_n : ℝ) * B_n ^ (2 * (L - 1)) * ‖w₁ - w₂‖ ^ 2 ≤
        C * (r_n : ℝ) * B_n ^ (4 * L) * γ ^ 2 * ‖w₁ - w₂‖ ^ 2 := fun C hC ↦ by
    calc C * (r_n : ℝ) * B_n ^ (2 * (L - 1)) * ‖w₁ - w₂‖ ^ 2
        = C * (r_n : ℝ) * (B_n ^ (2 * (L - 1)) * 1) * ‖w₁ - w₂‖ ^ 2 := by ring
      _ ≤ C * (r_n : ℝ) * (B_n ^ (4 * L) * γ ^ 2) * ‖w₁ - w₂‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hBn_24 hγ_ge zero_le_one (by positivity))
            (by positivity)) (sq_nonneg _)
      _ = C * (r_n : ℝ) * B_n ^ (4 * L) * γ ^ 2 * ‖w₁ - w₂‖ ^ 2 := by ring
  have hmono2 :
      2 * layerGradDiffConst d r a (L - 1) * B_n ^ (4 * (L - 1)) * γ ^ 2 *
          (r_n : ℝ) * ‖w₁ - w₂‖ ^ 2 ≤
        2 * layerGradDiffConst d r a (L - 1) * (r_n : ℝ) * B_n ^ (4 * L) * γ ^ 2 *
          ‖w₁ - w₂‖ ^ 2 := by
    calc 2 * layerGradDiffConst d r a (L - 1) * B_n ^ (4 * (L - 1)) * γ ^ 2 *
          (r_n : ℝ) * ‖w₁ - w₂‖ ^ 2
        = 2 * layerGradDiffConst d r a (L - 1) * (r_n : ℝ) * B_n ^ (4 * (L - 1)) *
            γ ^ 2 * ‖w₁ - w₂‖ ^ 2 := by ring
      _ ≤ 2 * layerGradDiffConst d r a (L - 1) * (r_n : ℝ) * B_n ^ (4 * L) *
            γ ^ 2 * ‖w₁ - w₂‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBn_44 (by positivity)) (sq_nonneg γ)) (sq_nonneg _)
  have ht1 := hmono ((layerLipConst d r a (L - 1)) ^ 2) h1_pos
  have ht2 := hmono (2 * layerGradSqConst d r a (L - 1)) (by positivity)
  rw [hsplit]
  dsimp only [c8]
  linarith

/-- Active-weight gradient Lipschitz bound for `pruneProj mask (gradient (evalNet · x) w)` when
`w₁, w₂` respect `mask` (`(le11eq3)` / `le6`). -/
theorem le6_evalNet_gradient_lipschitz_of_respectsMask {d L r : ℕ} (hL : 1 ≤ L)
    {a : ℝ} (ha : 1 ≤ a) :
    ∃ c8 : ℝ, 0 < c8 ∧
      ∀ (r_n : ℕ) (mask : PruneMask L r_n) (B_n γ : ℝ)
        (w₁ w₂ : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d)),
        IsActiveBoundedBy mask r →
        RespectsMask mask w₁ → RespectsMask mask w₂ →
        1 ≤ B_n → 1 ≤ γ →
        (∑ k : Fin r_n, (w₂ (.outputW k)) ^ 2 ≤ γ ^ 2) →
        (∀ (l : Fin (L - 1)) (i k : Fin r_n), |w₁ (.hiddenW l i k)| ≤ B_n) →
        (∀ (l : Fin (L - 1)) (i k : Fin r_n), |w₂ (.hiddenW l i k)| ≤ B_n) →
        x ∈ closedCube d a →
        ‖pruneProj mask (gradient (fun u ↦ evalNet u x) w₁) -
          pruneProj mask (gradient (fun u ↦ evalNet u x) w₂)‖ ^ 2 ≤
          c8 * (r_n : ℝ) * B_n ^ (4 * L) * γ ^ 2 * ‖w₁ - w₂‖ ^ 2 := by
  obtain ⟨c8, hc8, h⟩ := le6_prunedEvalNet_gradient_lipschitz (d := d) (r := r) hL ha
  refine ⟨c8, hc8, fun r_n mask B_n γ w₁ w₂ x hmask hw₁ hw₂ hBn hγ ho hh1 hh2 hx ↦ ?_⟩
  have h1 : pruneProj mask (gradient (fun u ↦ evalNet u x) w₁) =
      gradient (fun u ↦ prunedEvalNet mask u x) w₁ := by
    rw [gradient_prunedEvalNet_eq, pruneProj_eq_self hw₁]
  have h2 : pruneProj mask (gradient (fun u ↦ evalNet u x) w₂) =
      gradient (fun u ↦ prunedEvalNet mask u x) w₂ := by
    rw [gradient_prunedEvalNet_eq, pruneProj_eq_self hw₂]
  rw [h1, h2]
  exact h r_n mask B_n γ w₁ w₂ x hmask hBn hγ ho hh1 hh2 hx

/-- Uniform gradient norm bound for the pruned empirical risk (`le7` in `neurogradprun6.tex`). -/
theorem le7_prunedEmpiricalRisk_gradient_norm_le {d L r : ℕ} (hL : 1 ≤ L) (a : ℝ) :
    ∃ c14 : ℝ, 0 < c14 ∧
      ∀ (r_n n : ℕ) (mask : PruneMask L r_n) (X : Fin n → EuclideanSpace ℝ (Fin d))
        (Y : Fin n → ℝ) (w : WeightVec d L r_n) (β_n B_n γ : ℝ),
        IsActiveBoundedBy mask r →
        1 ≤ B_n → 1 ≤ γ →
        (∀ s : Fin n, X s ∈ closedCube d a) →
        (∀ s : Fin n, |Y s| ≤ β_n) →
        (∑ k : Fin r_n, (w (.outputW k)) ^ 2 ≤ γ ^ 2) →
        (∀ (l : Fin (L - 1)) (i k : Fin r_n), |w (.hiddenW l i k)| ≤ B_n) →
        β_n ≤ (r_n : ℝ) * γ →
        ‖gradient (prunedEmpiricalRisk mask X Y) w‖ ≤
          c14 * (r_n : ℝ) ^ ((3 : ℝ) / 2) * γ ^ 2 * B_n ^ L := by
  let c14sq : ℝ := 16 * (1 + layerGradSqConst d r a (L - 1))
  have hc14sq_pos : 0 < c14sq := by
    have hG := layerGradSqConst_pos d r a (L - 1)
    positivity
  refine ⟨Real.sqrt c14sq, Real.sqrt_pos.mpr hc14sq_pos,
    fun r_n n mask X Y w β_n B_n γ hmask hBn hγ hX hY hw_out hw_hid hβ ↦ ?_⟩
  have hsq_le : ‖gradient (prunedEmpiricalRisk mask X Y) w‖ ^ 2 ≤
      (Real.sqrt c14sq * (r_n : ℝ) ^ ((3 : ℝ) / 2) * γ ^ 2 * B_n ^ L) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : WeightIdx d L r_n ↦ ℝ)]
    simp only [Real.norm_eq_abs, sq_abs, gradient_prunedEmpiricalRisk_apply hL]
    have hstep1 : ∑ e : WeightIdx d L r_n,
        ((n : ℝ)⁻¹ * ∑ s : Fin n,
          2 * (prunedEvalNet mask w (X s) - Y s) * netPartial mask w (X s) e) ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ s : Fin n, ∑ e : WeightIdx d L r_n,
          4 * (prunedEvalNet mask w (X s) - Y s) ^ 2 * (netPartial mask w (X s) e) ^ 2 := by
      calc ∑ e : WeightIdx d L r_n,
            ((n : ℝ)⁻¹ * ∑ s : Fin n,
              2 * (prunedEvalNet mask w (X s) - Y s) * netPartial mask w (X s) e) ^ 2
          ≤ ∑ e : WeightIdx d L r_n, (n : ℝ)⁻¹ * ∑ s : Fin n,
              (2 * (prunedEvalNet mask w (X s) - Y s) * netPartial mask w (X s) e) ^ 2 :=
            Finset.sum_le_sum fun e _ ↦ sq_inv_card_sum_le n _
        _ = (n : ℝ)⁻¹ * ∑ s : Fin n, ∑ e : WeightIdx d L r_n,
              4 * (prunedEvalNet mask w (X s) - Y s) ^ 2 * (netPartial mask w (X s) e) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
    have hstep2 : ∀ s : Fin n, ∑ e : WeightIdx d L r_n,
        4 * (prunedEvalNet mask w (X s) - Y s) ^ 2 * (netPartial mask w (X s) e) ^ 2 ≤
        c14sq * (r_n : ℝ) ^ 3 * γ ^ 4 * B_n ^ (2 * L) := fun s ↦ by
      have hf : |prunedEvalNet mask w (X s)| ≤ (r_n : ℝ) * γ :=
        abs_prunedEvalNet_le_mul_of_sum_sq mask w (by linarith) hw_out (X s)
      have hdiff : |prunedEvalNet mask w (X s) - Y s| ≤ 2 * (r_n : ℝ) * γ :=
        (abs_sub _ _).trans (by linarith [hY s])
      have hdiff_sq : 4 * (prunedEvalNet mask w (X s) - Y s) ^ 2 ≤
          16 * (r_n : ℝ) ^ 2 * γ ^ 2 := by
        have hsq : (prunedEvalNet mask w (X s) - Y s) ^ 2 ≤ (2 * (r_n : ℝ) * γ) ^ 2 := by
          rw [← sq_abs (prunedEvalNet mask w (X s) - Y s)]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        nlinarith
      have hnet := sum_sq_netPartial_le hL hBn hγ mask hmask w hw_out hw_hid (hX s)
      rw [← Finset.mul_sum]
      calc 4 * (prunedEvalNet mask w (X s) - Y s) ^ 2 *
            ∑ e : WeightIdx d L r_n, (netPartial mask w (X s) e) ^ 2
          ≤ (16 * (r_n : ℝ) ^ 2 * γ ^ 2) *
              ((1 + layerGradSqConst d r a (L - 1)) * (r_n : ℝ) * γ ^ 2 * B_n ^ (2 * L)) :=
            mul_le_mul hdiff_sq hnet (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = c14sq * (r_n : ℝ) ^ 3 * γ ^ 4 * B_n ^ (2 * L) := by
            dsimp only [c14sq]
            ring
    have hstep3 := hstep1.trans (inv_card_sum_le_of_le n (by positivity) hstep2)
    refine hstep3.trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc14sq_pos.le, r_n_three_halves_sq,
      ← pow_mul, ← pow_mul, mul_comm L 2]
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- Gradient Lipschitz continuity for the pruned empirical risk (`le9` in
`neurogradprun6.tex`). -/
theorem le9_prunedEmpiricalRisk_gradient_lipschitz {d L r : ℕ} (hL : 1 ≤ L)
    {a : ℝ} (ha : 1 ≤ a) :
    ∃ c15 : ℝ, 0 < c15 ∧
      ∀ (r_n n : ℕ) (mask : PruneMask L r_n) (X : Fin n → EuclideanSpace ℝ (Fin d))
        (Y : Fin n → ℝ) (w₁ w₂ : WeightVec d L r_n) (β_n B_n γ : ℝ),
        IsActiveBoundedBy mask r →
        1 ≤ B_n → 1 ≤ γ →
        (∀ s : Fin n, X s ∈ closedCube d a) →
        (∀ s : Fin n, |Y s| ≤ β_n) →
        (∑ k : Fin r_n, (w₁ (.outputW k)) ^ 2 ≤ γ ^ 2) →
        (∑ k : Fin r_n, (w₂ (.outputW k)) ^ 2 ≤ γ ^ 2) →
        (∀ (l : Fin (L - 1)) (i k : Fin r_n), |w₁ (.hiddenW l i k)| ≤ B_n) →
        (∀ (l : Fin (L - 1)) (i k : Fin r_n), |w₂ (.hiddenW l i k)| ≤ B_n) →
        β_n ≤ (r_n : ℝ) * γ →
        ‖gradient (prunedEmpiricalRisk mask X Y) w₁ -
          gradient (prunedEmpiricalRisk mask X Y) w₂‖ ≤
          c15 * (r_n : ℝ) ^ ((3 : ℝ) / 2) * B_n ^ (2 * L) * γ ^ 2 * ‖w₁ - w₂‖ := by
  obtain ⟨c8, hc8_pos, hle6⟩ := le6_prunedEvalNet_gradient_lipschitz (d := d) (r := r) hL ha
  let cA : ℝ := 2 + 2 * (layerLipConst d r a (L - 1)) ^ 2
  let cB : ℝ := 1 + layerGradSqConst d r a (L - 1)
  let c15sq : ℝ := 8 * cA * cB + 32 * c8
  have hcA_pos : 0 < cA := by positivity
  have hcB_pos : 0 < cB := by
    have hG := layerGradSqConst_pos d r a (L - 1)
    positivity
  have hc15sq_pos : 0 < c15sq := by positivity
  refine ⟨Real.sqrt c15sq, Real.sqrt_pos.mpr hc15sq_pos,
    fun r_n n mask X Y w₁ w₂ β_n B_n γ hmask hBn hγ hX hY hw₁_out hw₂_out hw₁_hid hw₂_hid
      hβ ↦ ?_⟩
  have hsq_le : ‖gradient (prunedEmpiricalRisk mask X Y) w₁ -
        gradient (prunedEmpiricalRisk mask X Y) w₂‖ ^ 2 ≤
      (Real.sqrt c15sq * (r_n : ℝ) ^ ((3 : ℝ) / 2) * B_n ^ (2 * L) * γ ^ 2 *
        ‖w₁ - w₂‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : WeightIdx d L r_n ↦ ℝ)]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, gradient_prunedEmpiricalRisk_apply hL]
    have hstep1 : ∑ e : WeightIdx d L r_n,
        ((n : ℝ)⁻¹ * ∑ s : Fin n,
            2 * (prunedEvalNet mask w₁ (X s) - Y s) * netPartial mask w₁ (X s) e -
          (n : ℝ)⁻¹ * ∑ s : Fin n,
            2 * (prunedEvalNet mask w₂ (X s) - Y s) * netPartial mask w₂ (X s) e) ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ s : Fin n, ∑ e : WeightIdx d L r_n,
          (8 * (prunedEvalNet mask w₁ (X s) - prunedEvalNet mask w₂ (X s)) ^ 2 *
              (netPartial mask w₁ (X s) e) ^ 2 +
            8 * (prunedEvalNet mask w₂ (X s) - Y s) ^ 2 *
              (netPartial mask w₁ (X s) e - netPartial mask w₂ (X s) e) ^ 2) := by
      calc ∑ e : WeightIdx d L r_n,
            ((n : ℝ)⁻¹ * ∑ s : Fin n,
                2 * (prunedEvalNet mask w₁ (X s) - Y s) * netPartial mask w₁ (X s) e -
              (n : ℝ)⁻¹ * ∑ s : Fin n,
                2 * (prunedEvalNet mask w₂ (X s) - Y s) * netPartial mask w₂ (X s) e) ^ 2
          = ∑ e : WeightIdx d L r_n,
              ((n : ℝ)⁻¹ * ∑ s : Fin n,
                2 * ((prunedEvalNet mask w₁ (X s) - prunedEvalNet mask w₂ (X s)) *
                    netPartial mask w₁ (X s) e +
                  (prunedEvalNet mask w₂ (X s) - Y s) *
                    (netPartial mask w₁ (X s) e - netPartial mask w₂ (X s) e))) ^ 2 := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            congr 2
            refine Finset.sum_congr rfl fun s _ ↦ by ring
        _ ≤ ∑ e : WeightIdx d L r_n, (n : ℝ)⁻¹ * ∑ s : Fin n,
              (2 * ((prunedEvalNet mask w₁ (X s) - prunedEvalNet mask w₂ (X s)) *
                  netPartial mask w₁ (X s) e +
                (prunedEvalNet mask w₂ (X s) - Y s) *
                  (netPartial mask w₁ (X s) e - netPartial mask w₂ (X s) e))) ^ 2 :=
            Finset.sum_le_sum fun e _ ↦ sq_inv_card_sum_le n _
        _ ≤ ∑ e : WeightIdx d L r_n, (n : ℝ)⁻¹ * ∑ s : Fin n,
              (8 * (prunedEvalNet mask w₁ (X s) - prunedEvalNet mask w₂ (X s)) ^ 2 *
                  (netPartial mask w₁ (X s) e) ^ 2 +
                8 * (prunedEvalNet mask w₂ (X s) - Y s) ^ 2 *
                  (netPartial mask w₁ (X s) e - netPartial mask w₂ (X s) e) ^ 2) := by
            refine Finset.sum_le_sum fun e _ ↦
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_)
                (inv_nonneg.mpr (Nat.cast_nonneg n))
            set A := (prunedEvalNet mask w₁ (X s) - prunedEvalNet mask w₂ (X s)) *
              netPartial mask w₁ (X s) e
            set B := (prunedEvalNet mask w₂ (X s) - Y s) *
              (netPartial mask w₁ (X s) e - netPartial mask w₂ (X s) e)
            have hsq : (2 * (A + B)) ^ 2 ≤ 8 * A ^ 2 + 8 * B ^ 2 := by
              nlinarith [sq_nonneg (A - B)]
            refine hsq.trans_eq ?_
            dsimp only [A, B]
            ring
        _ = (n : ℝ)⁻¹ * ∑ s : Fin n, ∑ e : WeightIdx d L r_n,
              (8 * (prunedEvalNet mask w₁ (X s) - prunedEvalNet mask w₂ (X s)) ^ 2 *
                  (netPartial mask w₁ (X s) e) ^ 2 +
                8 * (prunedEvalNet mask w₂ (X s) - Y s) ^ 2 *
                  (netPartial mask w₁ (X s) e - netPartial mask w₂ (X s) e) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
    have hr_23 : (r_n : ℝ) ^ 2 ≤ (r_n : ℝ) ^ 3 := by
      cases r_n with
      | zero => simp
      | succ m => exact_mod_cast Nat.pow_le_pow_right (Nat.succ_pos m) (by omega : 2 ≤ 3)
    have hstep2 : ∀ s : Fin n, ∑ e : WeightIdx d L r_n,
        (8 * (prunedEvalNet mask w₁ (X s) - prunedEvalNet mask w₂ (X s)) ^ 2 *
            (netPartial mask w₁ (X s) e) ^ 2 +
          8 * (prunedEvalNet mask w₂ (X s) - Y s) ^ 2 *
            (netPartial mask w₁ (X s) e - netPartial mask w₂ (X s) e) ^ 2) ≤
        c15sq * (r_n : ℝ) ^ 3 * B_n ^ (4 * L) * γ ^ 4 * ‖w₁ - w₂‖ ^ 2 := fun s ↦ by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hf_diff :=
        sq_prunedEvalNet_sub_le hL ha hBn hγ mask hmask w₁ w₂ hw₂_out hw₂_hid (hX s)
      have hnet := sum_sq_netPartial_le hL hBn hγ mask hmask w₁ hw₁_out hw₁_hid (hX s)
      have hpart1 :
          8 * (prunedEvalNet mask w₁ (X s) - prunedEvalNet mask w₂ (X s)) ^ 2 *
              ∑ e : WeightIdx d L r_n, (netPartial mask w₁ (X s) e) ^ 2 ≤
            8 * cA * cB * (r_n : ℝ) ^ 3 * B_n ^ (4 * L) * γ ^ 4 * ‖w₁ - w₂‖ ^ 2 := by
        calc 8 * (prunedEvalNet mask w₁ (X s) - prunedEvalNet mask w₂ (X s)) ^ 2 *
              ∑ e : WeightIdx d L r_n, (netPartial mask w₁ (X s) e) ^ 2
            ≤ 8 * (cA * (r_n : ℝ) * γ ^ 2 * B_n ^ (2 * L) * ‖w₁ - w₂‖ ^ 2) *
                (cB * (r_n : ℝ) * γ ^ 2 * B_n ^ (2 * L)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hf_diff (by norm_num : (0 : ℝ) ≤ 8))
                hnet (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
          _ = 8 * cA * cB * (r_n : ℝ) ^ 2 * B_n ^ (4 * L) * γ ^ 4 * ‖w₁ - w₂‖ ^ 2 := by
              rw [show 4 * L = 2 * L + 2 * L by omega, pow_add]; ring
          _ ≤ 8 * cA * cB * (r_n : ℝ) ^ 3 * B_n ^ (4 * L) * γ ^ 4 * ‖w₁ - w₂‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_23 (by positivity))
                  (by positivity)) (by positivity)) (sq_nonneg _)
      have hf2 : |prunedEvalNet mask w₂ (X s)| ≤ (r_n : ℝ) * γ :=
        abs_prunedEvalNet_le_mul_of_sum_sq mask w₂ (by linarith) hw₂_out (X s)
      have hres2 : |prunedEvalNet mask w₂ (X s) - Y s| ≤ 2 * (r_n : ℝ) * γ :=
        (abs_sub _ _).trans (by linarith [hY s])
      have hres2_sq : 8 * (prunedEvalNet mask w₂ (X s) - Y s) ^ 2 ≤
          32 * (r_n : ℝ) ^ 2 * γ ^ 2 := by
        have hsq : (prunedEvalNet mask w₂ (X s) - Y s) ^ 2 ≤ (2 * (r_n : ℝ) * γ) ^ 2 := by
          rw [← sq_abs (prunedEvalNet mask w₂ (X s) - Y s)]
          exact pow_le_pow_left₀ (abs_nonneg _) hres2 2
        nlinarith
      have hgrad_diff :=
        hle6 r_n mask B_n γ w₁ w₂ (X s) hmask hBn hγ hw₂_out hw₁_hid hw₂_hid (hX s)
      rw [(hasGradientAt_prunedEvalNet hL mask w₁ (X s)).gradient,
        (hasGradientAt_prunedEvalNet hL mask w₂ (X s)).gradient,
        PiLp.norm_sq_eq_of_L2 (fun _ : WeightIdx d L r_n ↦ ℝ)] at hgrad_diff
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at hgrad_diff
      have hpart2 :
          8 * (prunedEvalNet mask w₂ (X s) - Y s) ^ 2 *
              ∑ e : WeightIdx d L r_n,
                (netPartial mask w₁ (X s) e - netPartial mask w₂ (X s) e) ^ 2 ≤
            32 * c8 * (r_n : ℝ) ^ 3 * B_n ^ (4 * L) * γ ^ 4 * ‖w₁ - w₂‖ ^ 2 := by
        calc 8 * (prunedEvalNet mask w₂ (X s) - Y s) ^ 2 *
              ∑ e : WeightIdx d L r_n,
                (netPartial mask w₁ (X s) e - netPartial mask w₂ (X s) e) ^ 2
            ≤ (32 * (r_n : ℝ) ^ 2 * γ ^ 2) *
                (c8 * (r_n : ℝ) * B_n ^ (4 * L) * γ ^ 2 * ‖w₁ - w₂‖ ^ 2) :=
              mul_le_mul hres2_sq hgrad_diff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                (by positivity)
          _ = 32 * c8 * (r_n : ℝ) ^ 3 * B_n ^ (4 * L) * γ ^ 4 * ‖w₁ - w₂‖ ^ 2 := by ring
      dsimp only [c15sq]
      linarith
    have hstep3 := hstep1.trans (inv_card_sum_le_of_le n (by positivity) hstep2)
    refine hstep3.trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc15sq_pos.le, r_n_three_halves_sq,
      ← pow_mul, ← pow_mul, show 2 * L * 2 = 4 * L by omega, show (2 : ℕ) * 2 = 4 by decide]
  exact le_of_sq_le_sq hsq_le (by positivity)

end MainGradientBounds

end Papers.arxiv_2608_25743
