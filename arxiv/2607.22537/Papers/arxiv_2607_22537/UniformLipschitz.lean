/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alekos Cecchin, Luca Di Persio, Nicola
   Fraccarolo, "A uniqueness result for finite-state mean field games with non-separable
   Hamiltonian", arXiv:2607.22537, https://arxiv.org/abs/2607.22537. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22537.CouplingEstimate
public import Papers.arxiv_2607_22537.HJBVerification
public import Papers.arxiv_2607_22537.Uniqueness

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.Normed
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Uniform-in-Time Discrete Lipschitz Estimate and Combined Uniqueness

Formalization of Corollary 1 (time-independent discrete Lipschitz bound for the value function
under uniformly positive interaction rate $b(x, m) \ge \kappa > 0$), the combined uniqueness
corollary with time-independent parameter condition `(A4)`, and non-vacuity / sharpness
witnesses on `Fin 2` from Section 2.4 of Alekos Cecchin,
Luca Di Persio, and Nicola Fraccarolo, *A uniqueness result for finite-state mean field games
with non-separable Hamiltonian* (`arXiv:2607.22537`, `Submission_arXiv.tex`).

## Main declarations

* **Corollary 1 (uniform Lipschitz bound) & combined uniqueness**:
  `Papers.arxiv_2607_22537.IsDiscreteLip`,
  `Papers.arxiv_2607_22537.abs_hjbSol_sub_le_of_lip`,
  `Papers.arxiv_2607_22537.abs_valueFun_sub_le_of_lip`,
  `Papers.arxiv_2607_22537.gradSupNorm_valueFun_le_of_lip`,
  `Papers.arxiv_2607_22537.mfg_uniqueness_of_lip_costs`.
* **Non-vacuity, sharpness, and erratum counterexample witnesses**:
  `Papers.arxiv_2607_22537.exists_synchronous_coupling_fin_two`,
  `Papers.arxiv_2607_22537.not_gradSupNorm_le_of_zero_interaction`,
  `Papers.arxiv_2607_22537.erratum_line760_control_cost_omission_fin_two`.

## Source correspondence

Read against `Submission_arXiv.tex` (`arXiv:2607.22537`):

* `\label{sec:gradient estimate}` (Corollary, lines 742–772):
  `IsDiscreteLip`, `abs_hjbSol_sub_le_of_lip`, `abs_valueFun_sub_le_of_lip`,
  `gradSupNorm_valueFun_le_of_lip`, `mfg_uniqueness_of_lip_costs`.

## Formalization Notes

In the proof of the Corollary (line 760 of `Submission_arXiv.tex`), the algebraic expansion of
$J(t, x, \alpha^*) - J(t, y, \alpha^*)$ omits the running control-cost difference
$\int_t^T [L(X_s, \alpha^*(s, X_s)) - L(Y_s, \alpha^*(s, Y_s))]\,ds$ prior to coupling
(counterexample witness `erratum_line760_control_cost_omission_fin_two`); the statement of the
Corollary itself holds unconditionally and is proved here via comparison on the backward HJB
system.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2607_22537

/-! ### 1. Corollary 1: Uniform Lipschitz bound for the value function -/

section UniformLipschitz

/-- Lipschitz continuity in the state variable with respect to `discreteRho`, uniformly over
`m ∈ Convex.probSimplex S`. -/
def IsDiscreteLip {S : Type*} [Fintype S] [DecidableEq S]
    (φ : S → EuclideanSpace ℝ S → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ m ∈ Convex.probSimplex S, ∀ x y : S, |φ x m - φ y m| ≤ L * discreteRho x y

/-- Definitional characterization of `IsDiscreteLip`. -/
theorem isDiscreteLip_def {S : Type*} [Fintype S] [DecidableEq S]
    (φ : S → EuclideanSpace ℝ S → ℝ) (L : ℝ) :
    IsDiscreteLip φ L =
      (0 ≤ L ∧ ∀ m ∈ Convex.probSimplex S, ∀ x y : S, |φ x m - φ y m| ≤ L * discreteRho x y) :=
  rfl

@[simp, grind =] theorem isDiscreteLip_iff {S : Type*} [Fintype S] [DecidableEq S]
    {φ : S → EuclideanSpace ℝ S → ℝ} {L : ℝ} :
    IsDiscreteLip φ L ↔
      0 ≤ L ∧ ∀ m ∈ Convex.probSimplex S, ∀ x y : S, |φ x m - φ y m| ≤ L * discreteRho x y :=
  Iff.rfl

private lemma ac_finset_sum_lip {ι : Type*} (s : Finset ι) {φ : ι → ℝ → ℝ} {a b : ℝ}
    (hφ : ∀ i ∈ s, AbsolutelyContinuousOnInterval (φ i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, φ i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | insert i s' hi ih =>
    exact ((hφ i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj))).congr
      fun t _ ↦ by dsimp only [Pi.add_apply]; rw [Finset.sum_insert hi]

private lemma ac_exp_linear_lip (c t₀ a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun r : ℝ ↦ Real.exp (c * (r - t₀))) a b := by
  have hderiv (r : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.exp (c * (u - t₀)))
      (Real.exp (c * (r - t₀)) * c) r := by
    have h1 : HasDerivAt (fun u : ℝ ↦ c * (u - t₀)) (c * 1) r :=
      ((hasDerivAt_id r).sub_const t₀).const_mul c
    simpa only [mul_one] using h1.exp
  have hcont : Continuous (fun r : ℝ ↦ Real.exp (c * (r - t₀)) * c) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      continuous_const
  have hcont0 : ContinuousOn (fun r : ℝ ↦ Real.exp (c * (r - t₀))) (Set.uIcc a b) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  exact hcont0.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    Set.countable_empty (fun r _ ↦ hderiv r) (hcont.intervalIntegrable a b)

private lemma ac_mono {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hsub : Set.uIcc c d ⊆ Set.uIcc a b) :
    AbsolutelyContinuousOnInterval f c d :=
  hf.mono_left (inf_le_inf_left _
    (Filter.principal_mono.2 (AbsolutelyContinuousOnInterval.disjWithin_mono hsub)))

private lemma ac_max {f g : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ max (f t) (g t)) a b := by
  have habs : AbsolutelyContinuousOnInterval (fun t ↦ |f t - g t|) a b :=
    (LipschitzWith.mk_one (f := fun r : ℝ ↦ |r|) fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_abs_sub_abs_le_abs_sub x y).comp_absolutelyContinuousOnInterval (hf.sub hg)
  have hsum :
      AbsolutelyContinuousOnInterval (fun t ↦ (1 / 2 : ℝ) * (f t + g t + |f t - g t|)) a b :=
    ((hf.add hg).add habs).const_mul (1 / 2 : ℝ)
  refine hsum.congr fun t _ ↦ ?_
  dsimp only [Function.comp_apply]
  rcases le_total (f t) (g t) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring

private lemma ac_min {f g : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ min (f t) (g t)) a b := by
  have habs : AbsolutelyContinuousOnInterval (fun t ↦ |f t - g t|) a b :=
    (LipschitzWith.mk_one (f := fun r : ℝ ↦ |r|) fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_abs_sub_abs_le_abs_sub x y).comp_absolutelyContinuousOnInterval (hf.sub hg)
  have hsum :
      AbsolutelyContinuousOnInterval (fun t ↦ (1 / 2 : ℝ) * (f t + g t - |f t - g t|)) a b :=
    ((hf.add hg).sub habs).const_mul (1 / 2 : ℝ)
  refine hsum.congr fun t _ ↦ ?_
  dsimp only [Function.comp_apply]
  rcases le_total (f t) (g t) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring

private lemma ac_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {φ : ι → ℝ → ℝ} {a b : ℝ} (hφ : ∀ i ∈ s, AbsolutelyContinuousOnInterval (φ i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ s.sup' hs (fun i ↦ φ i t)) a b := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hφ i (Finset.mem_singleton_self i)
  | cons i s' hi hs' ih =>
    have h1 := hφ i (Finset.mem_cons_self i s')
    have h2 := ih fun j hj ↦ hφ j (Finset.mem_cons_of_mem hj)
    refine (ac_max h1 h2).congr fun t _ ↦ ?_
    rw [Finset.sup'_cons]

private lemma ac_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {φ : ι → ℝ → ℝ} {a b : ℝ} (hφ : ∀ i ∈ s, AbsolutelyContinuousOnInterval (φ i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ s.inf' hs (fun i ↦ φ i t)) a b := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hφ i (Finset.mem_singleton_self i)
  | cons i s' hi hs' ih =>
    have h1 := hφ i (Finset.mem_cons_self i s')
    have h2 := ih fun j hj ↦ hφ j (Finset.mem_cons_of_mem hj)
    refine (ac_min h1 h2).congr fun t _ ↦ ?_
    rw [Finset.inf'_cons]

/-- Uniform-in-time discrete Lipschitz bound for `hjbSol` when `b(x, m) ≥ κ > 0` and `f, g` are
`Lf`- and `Lg`-Lipschitz in `x` with respect to `discreteRho`. -/
theorem abs_hjbSol_sub_le_of_lip {S : Type*} [Fintype S] [DecidableEq S]
    {T κ Lf Lg : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S}
    (hκ : 0 < κ) (hb_lo : ∀ x : S, ∀ m ∈ Convex.probSimplex S, κ ≤ b x m)
    (hf : IsDiscreteLip f Lf) (hg : IsDiscreteLip g Lg)
    (hD : IsBoundedControlFlow T f g b μ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x y : S) :
    |hjbSol T f g b μ t x - hjbSol T f g b μ t y| ≤
      max (Lf / (κ * (Fintype.card S : ℝ))) Lg * discreteRho x y := by
  by_cases hcard : 1 < Fintype.card S
  · have hT : 0 ≤ T := ht.1.trans ht.2
    have hd_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.2 (zero_lt_one.trans hcard)
    let c : ℝ := κ * (Fintype.card S : ℝ)
    have hc : 0 < c := mul_pos hκ hd_pos
    let L : ℝ := max (Lf / c) Lg
    have hL : 0 ≤ L := le_max_of_le_right hg.1
    have hL_ge_div : Lf / c ≤ L := le_max_left _ _
    have hcL : Lf ≤ c * L := by linarith [(div_le_iff₀ hc).1 hL_ge_div]
    have hne : (Finset.univ : Finset S).Nonempty := Finset.card_pos.1 (zero_lt_one.trans hcard)
    let u : ℝ → S → ℝ := hjbSol T f g b μ
    let uMax : ℝ → ℝ := fun s ↦ Finset.univ.sup' hne (fun z ↦ u s z)
    let uMin : ℝ → ℝ := fun s ↦ Finset.univ.inf' hne (fun z ↦ u s z)
    let osc : ℝ → ℝ := fun s ↦ uMax s - uMin s
    have hosc_nonneg (s : ℝ) : 0 ≤ osc s := by
      obtain ⟨z₀, hz₀⟩ := hne
      have h1 : u s z₀ ≤ uMax s := Finset.le_sup' (fun z ↦ u s z) hz₀
      have h2 : uMin s ≤ u s z₀ := Finset.inf'_le (fun z ↦ u s z) hz₀
      dsimp only [osc]; linarith
    have hosc_T : osc T ≤ L := by
      obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' hne (fun z ↦ u T z)
      obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_inf' hne (fun z ↦ u T z)
      have hT_mem : μ T ∈ Convex.probSimplex S := hD.mem_probSimplex T ⟨hT, le_rfl⟩
      have hdiff_T : u T x₀ - u T y₀ ≤ L := by
        dsimp only [u]; rw [hjbSol_terminal, hjbSol_terminal]
        calc g x₀ (μ T) - g y₀ (μ T)
            ≤ |g x₀ (μ T) - g y₀ (μ T)| := le_abs_self _
          _ ≤ Lg * discreteRho x₀ y₀ := hg.2 (μ T) hT_mem x₀ y₀
          _ ≤ Lg * 1 := mul_le_mul_of_nonneg_left (discreteRho_le_one x₀ y₀) hg.1
          _ ≤ L := by rw [mul_one]; exact le_max_right _ _
      dsimp only [osc]; linarith
    have hosc_ac : AbsolutelyContinuousOnInterval osc 0 T :=
      (ac_sup' Finset.univ hne fun z _ ↦
        absolutelyContinuousOnInterval_hjbSol hT hD.f_integrableOn hD.b_integrableOn z).sub
        (ac_inf' Finset.univ hne fun z _ ↦
          absolutelyContinuousOnInterval_hjbSol hT hD.f_integrableOn hD.b_integrableOn z)
    have hosc_deriv :
        ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), deriv osc s - c * osc s ≥ -Lf := by
      filter_upwards [ae_restrict_of_ae hosc_ac.ae_differentiableAt, hjbSol_ae_hasDerivAt hT hD,
        ae_restrict_mem measurableSet_Icc] with s hdiff_osc hd_u hs
      have hd_osc : HasDerivAt osc (deriv osc s) s :=
        (hdiff_osc (by rwa [uIcc_of_le hT])).hasDerivAt
      obtain ⟨xMax, _, hxMax⟩ := Finset.exists_mem_eq_sup' hne (fun z ↦ u s z)
      obtain ⟨xMin, _, hxMin⟩ := Finset.exists_mem_eq_inf' hne (fun z ↦ u s z)
      have hmin_at : IsLocalMin (fun r ↦ osc r - (u r xMax - u r xMin)) s := by
        refine Eventually.of_forall fun r ↦ ?_
        have h1 : u r xMax ≤ uMax r := Finset.le_sup' (fun z ↦ u r z) (Finset.mem_univ xMax)
        have h2 : uMin r ≤ u r xMin := Finset.inf'_le (fun z ↦ u r z) (Finset.mem_univ xMin)
        dsimp only [osc]; linarith
      have hd_sub : HasDerivAt (fun r ↦ osc r - (u r xMax - u r xMin))
          (deriv osc s -
            ((hamiltonian xMax b (μ s) (finDiffVec (u s) xMax) - f xMax (μ s)) -
              (hamiltonian xMin b (μ s) (finDiffVec (u s) xMin) - f xMin (μ s)))) s :=
        hd_osc.sub ((hd_u xMax).sub (hd_u xMin))
      have hd_zero := IsLocalMin.hasDerivAt_eq_zero hmin_at hd_sub
      have hderiv_eq : deriv osc s =
          (hamiltonian xMax b (μ s) (finDiffVec (u s) xMax) - f xMax (μ s)) -
            (hamiltonian xMin b (μ s) (finDiffVec (u s) xMin) - f xMin (μ s)) :=
        sub_eq_zero.1 hd_zero
      rw [hderiv_eq]
      by_cases hxx : xMax = xMin
      · have hosc0 : osc s = 0 := by dsimp only [osc]; linarith [congrArg (u s) hxx]
        rw [hxx, sub_self, hosc0, mul_zero, sub_zero]
        linarith [hf.1]
      · have hmax_le (z : S) : finDiff (u s) z xMax ≤ 0 := by
          rw [finDiff_def]
          linarith [Finset.le_sup' (fun w ↦ u s w) (Finset.mem_univ z)]
        have hmin_ge (z : S) : 0 ≤ finDiff (u s) z xMin := by
          rw [finDiff_def]
          linarith [Finset.inf'_le (fun w ↦ u s w) (Finset.mem_univ z)]
        have hH_max :
            -κ * ∑ z ∈ Finset.univ.erase xMax, finDiff (u s) z xMax ≤
              hamiltonian xMax b (μ s) (finDiffVec (u s) xMax) := by
          rw [hamiltonian_def, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun z _ ↦ ?_
          rw [finDiffVec_apply]
          have hb_ge := hb_lo xMax (μ s) (hD.mem_probSimplex s hs)
          have hq_nn : 0 ≤ (1 / 2 : ℝ) * negPart (finDiff (u s) z xMax) ^ 2 :=
            mul_nonneg (by norm_num) (sq_nonneg _)
          nlinarith [hmax_le z]
        have hH_min :
            hamiltonian xMin b (μ s) (finDiffVec (u s) xMin) ≤
              -κ * ∑ z ∈ Finset.univ.erase xMin, finDiff (u s) z xMin := by
          rw [hamiltonian_def, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun z _ ↦ ?_
          rw [finDiffVec_apply, negPart_of_nonneg (hmin_ge z), zero_pow two_ne_zero, mul_zero,
            zero_sub]
          have hb_ge := hb_lo xMin (μ s) (hD.mem_probSimplex s hs)
          nlinarith [hmin_ge z]
        have hsum_diff :
            (∑ z ∈ Finset.univ.erase xMin, finDiff (u s) z xMin) -
              (∑ z ∈ Finset.univ.erase xMax, finDiff (u s) z xMax) =
            (Fintype.card S : ℝ) * osc s := by
          have hs1 : ∑ z ∈ Finset.univ.erase xMin, finDiff (u s) z xMin =
              ∑ z : S, (u s z - u s xMin) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ xMin), sub_self, zero_add]
            exact Finset.sum_congr rfl fun _ _ ↦ rfl
          have hs2 : ∑ z ∈ Finset.univ.erase xMax, finDiff (u s) z xMax =
              ∑ z : S, (u s z - u s xMax) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ xMax), sub_self, zero_add]
            exact Finset.sum_congr rfl fun _ _ ↦ rfl
          rw [hs1, hs2, ← Finset.sum_sub_distrib]
          have hconst : ∑ _z : S, ((u s _z - u s xMin) - (u s _z - u s xMax)) =
              ∑ _z : S, osc s :=
            Finset.sum_congr rfl fun _ _ ↦ by dsimp only [osc]; linarith
          rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hf_bd : f xMax (μ s) - f xMin (μ s) ≤ Lf := by
          calc f xMax (μ s) - f xMin (μ s)
              ≤ |f xMax (μ s) - f xMin (μ s)| := le_abs_self _
            _ ≤ Lf * discreteRho xMax xMin := hf.2 (μ s) (hD.mem_probSimplex s hs) xMax xMin
            _ = Lf := by rw [discreteRho_of_ne hxx, mul_one]
        have hH_diff : c * osc s ≤
            hamiltonian xMax b (μ s) (finDiffVec (u s) xMax) -
              hamiltonian xMin b (μ s) (finDiffVec (u s) xMin) := by
          dsimp only [c]; nlinarith
        linarith
    let ψ : ℝ → ℝ := fun s ↦ Real.exp (-c * s) * (osc s - L)
    have hosc_tT : AbsolutelyContinuousOnInterval osc t T :=
      ac_mono hosc_ac
        (by rw [uIcc_of_le ht.2, uIcc_of_le hT]; exact Set.Icc_subset_Icc_left ht.1)
    have hosc_sub_ac : AbsolutelyContinuousOnInterval (fun s ↦ osc s - L) t T :=
      hosc_tT.sub (LipschitzWith.const L).lipschitzOnWith.absolutelyContinuousOnInterval
    have hψ_ac : AbsolutelyContinuousOnInterval ψ t T :=
      ((ac_exp_linear_lip (-c) 0 t T).congr fun s _ ↦ by simp).mul hosc_sub_ac
    have hψ_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc t T), 0 ≤ deriv ψ s := by
      filter_upwards [ae_restrict_of_ae hosc_ac.ae_differentiableAt,
        ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left ht.1) hosc_deriv,
        ae_restrict_mem measurableSet_Icc] with s hdiff_osc hge_s hs
      have hds : HasDerivAt osc (deriv osc s) s :=
        (hdiff_osc (by rw [uIcc_of_le hT]; exact Set.Icc_subset_Icc_left ht.1 hs)).hasDerivAt
      have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-c * r)) (Real.exp (-c * s) * (-c)) s := by
        have h1 : HasDerivAt (fun r : ℝ ↦ -c * r) (-c * 1) s := (hasDerivAt_id s).const_mul (-c)
        simpa only [mul_one] using h1.exp
      have hψ_d : HasDerivAt ψ
          (Real.exp (-c * s) * (-c) * (osc s - L) + Real.exp (-c * s) * deriv osc s) s :=
        hexp_d.fun_mul (hds.sub_const L)
      rw [hψ_d.deriv]
      have hexp_pos := Real.exp_pos (-c * s)
      nlinarith
    have hψ_sub : 0 ≤ ψ T - ψ t := by
      rw [← hψ_ac.integral_deriv_eq_sub, intervalIntegral.integral_of_le ht.2]
      exact integral_nonneg_of_ae
        (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hψ_deriv)
    have hψT : ψ T ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-c * T)).le (sub_nonpos.2 hosc_T)
    have hψt : ψ t ≤ 0 := by linarith
    have hosc_t : osc t ≤ L := by
      have hle0 : osc t - L ≤ 0 :=
        nonpos_of_mul_nonpos_right hψt (Real.exp_pos (-c * t))
      linarith
    by_cases hxy : x = y
    · subst hxy; simp [discreteRho_self]
    · rw [discreteRho_of_ne hxy, mul_one]
      have hx_le : u t x ≤ uMax t := Finset.le_sup' (fun z ↦ u t z) (Finset.mem_univ x)
      have hx_ge : uMin t ≤ u t x := Finset.inf'_le (fun z ↦ u t z) (Finset.mem_univ x)
      have hy_le : u t y ≤ uMax t := Finset.le_sup' (fun z ↦ u t z) (Finset.mem_univ y)
      have hy_ge : uMin t ≤ u t y := Finset.inf'_le (fun z ↦ u t z) (Finset.mem_univ y)
      exact abs_le.2 ⟨by dsimp only [u, osc] at *; linarith, by dsimp only [u, osc] at *; linarith⟩
  · have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.1 (not_lt.1 hcard)
    rw [Subsingleton.elim x y, sub_self, abs_zero, discreteRho_self, mul_zero]

/-- **Corollary 1 (Uniform Lipschitz bound for the value function)**: if `b(x, m) ≥ κ > 0`
and `f(·, m)`, `g(·, m)` are `Lf`- and `Lg`-Lipschitz with respect to `discreteRho`, then
`|valueFun T f g b μ t x - valueFun T f g b μ t y| ≤ max (Lf / (κ * d)) Lg * discreteRho x y`
for all `t ∈ [0, T]` and `x, y ∈ S`. -/
theorem abs_valueFun_sub_le_of_lip {S : Type*} [Fintype S] [DecidableEq S]
    {T κ Lf Lg : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S}
    (hκ : 0 < κ) (hb_lo : ∀ x : S, ∀ m ∈ Convex.probSimplex S, κ ≤ b x m)
    (hf : IsDiscreteLip f Lf) (hg : IsDiscreteLip g Lg)
    (hD : IsBoundedControlFlow T f g b μ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x y : S) :
    |valueFun T f g b μ t x - valueFun T f g b μ t y| ≤
      max (Lf / (κ * (Fintype.card S : ℝ))) Lg * discreteRho x y := by
  rw [valueFun_eq_hjbSol hD t ht x, valueFun_eq_hjbSol hD t ht y]
  exact abs_hjbSol_sub_le_of_lip hκ hb_lo hf hg hD ht x y

/-- **Corollary 1 (Uniform discrete gradient sup-norm bound)**: under the hypotheses of
`abs_valueFun_sub_le_of_lip`,
`gradSupNorm T (valueFun T f g b μ) ≤ max (Lf / (κ * d)) Lg`. -/
theorem gradSupNorm_valueFun_le_of_lip {S : Type*} [Fintype S] [DecidableEq S]
    {T κ Lf Lg : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ} {μ : ℝ → EuclideanSpace ℝ S}
    (hκ : 0 < κ) (hb_lo : ∀ x : S, ∀ m ∈ Convex.probSimplex S, κ ≤ b x m)
    (hf : IsDiscreteLip f Lf) (hg : IsDiscreteLip g Lg)
    (hD : IsBoundedControlFlow T f g b μ) :
    gradSupNorm T (valueFun T f g b μ) ≤ max (Lf / (κ * (Fintype.card S : ℝ))) Lg := by
  refine gradSupNorm_le_of_forall (le_max_of_le_right hg.1) fun t ht x y ↦ ?_
  rw [finDiff_def]
  exact (abs_valueFun_sub_le_of_lip hκ hb_lo hf hg hD ht y x).trans
    (mul_le_mul_of_nonneg_left (discreteRho_le_one y x) (le_max_of_le_right hg.1)) |>.trans_eq
    (mul_one _)

/-- Combined uniqueness theorem for finite-state MFGs with uniformly positive interaction rate
`b(x, m) ≥ κ > 0` and Lipschitz costs: if `(u, μ)` and `(uTilde, μTilde)` solve the MFG system
with `IsBoundedControlFlow T f g b μ`, `(A1)`–`(A3)`, and `(A4)` evaluated at the time-independent
gradient bound `M = max (Lf / (κ * d)) Lg`, then `(u, μ) = (uTilde, μTilde)` on `[0, T]`. -/
theorem mfg_uniqueness_of_lip_costs {S : Type*} [Fintype S] [DecidableEq S]
    {T Cf Lb κ Lf Lg : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ} {μ₀ : EuclideanSpace ℝ S}
    {u uTilde : ℝ → S → ℝ} {μ μTilde : ℝ → EuclideanSpace ℝ S}
    (hT : 0 ≤ T) (hκ : 0 < κ) (hb_lo : ∀ x : S, ∀ m ∈ Convex.probSimplex S, κ ≤ b x m)
    (hf_mono : IsStrongL1Monotone f Cf) (hg_mono : IsMonotoneTerminalCost g)
    (hb_lip : IsInteractionLip b Lb) (hf_lip : IsDiscreteLip f Lf) (hg_lip : IsDiscreteLip g Lg)
    (hD : IsBoundedControlFlow T f g b μ)
    (hA4 : IsUniquenessParamBound S Cf Lb (max (Lf / (κ * (Fintype.card S : ℝ))) Lg))
    (hsol : IsMFGSolution T f g b μ₀ u μ)
    (hsolTilde : IsMFGSolution T f g b μ₀ uTilde μTilde) :
    (∀ t ∈ Set.Icc 0 T, ∀ x : S, u t x = uTilde t x) ∧ (∀ t ∈ Set.Icc 0 T, μ t = μTilde t) := by
  rcases isMFGSolution_iff.1 hsol with ⟨hμ_sim, hu_cont, _, hu_hjb, _, hu_term, _⟩
  obtain ⟨Cb, hCb, hb_bd⟩ := hb_lip.abs_le_const
  obtain ⟨Cf_bd, hf_bd⟩ := hD.f_bdd
  let v : ℝ → S → ℝ := hjbSol T f g b μ
  have hu_eq_v : ∀ t ∈ Set.Icc 0 T, ∀ x : S, u t x = v t x := by
    let K₀ : ℝ := (1 / 2 : ℝ) * (gradSupNorm T u + gradSupNorm T v) + Cb
    have hK₀ : 0 ≤ K₀ := by
      dsimp only [K₀]; linarith [gradSupNorm_nonneg T u, gradSupNorm_nonneg T v]
    let M : ℝ := 4 * (Fintype.card S : ℝ) * K₀
    let u' (s : ℝ) (x : S) : ℝ := hamiltonian x b (μ s) (finDiffVec (u s) x) - f x (μ s)
    have hu_ac (x : S) : AbsolutelyContinuousOnInterval (fun s ↦ u s x) 0 T := by
      have hbd_rhs : ∃ B : ℝ, ∀ s ∈ Set.Ioo (min 0 T) (max 0 T), ‖u' s x‖ ≤ B := by
        refine ⟨(Fintype.card S : ℝ) *
            ((1 / 2 : ℝ) * gradSupNorm T u ^ 2 + Cb * gradSupNorm T u) +
            max Cf_bd 0, fun s hs ↦ ?_⟩
        rw [min_eq_left hT, max_eq_right hT] at hs
        have hs_cc : s ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hs
        rw [Real.norm_eq_abs]
        dsimp only [u', hamiltonian_def, finDiffVec_apply]
        have hsum_le :
            |∑ y ∈ Finset.univ.erase x,
              ((1 / 2 : ℝ) * negPart (finDiff (u s) y x) ^ 2 - b x (μ s) * finDiff (u s) y x)| ≤
              (Fintype.card S : ℝ) *
                ((1 / 2 : ℝ) * gradSupNorm T u ^ 2 + Cb * gradSupNorm T u) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm : ∀ y ∈ Finset.univ.erase x,
              |(1 / 2 : ℝ) * negPart (finDiff (u s) y x) ^ 2 - b x (μ s) * finDiff (u s) y x| ≤
                (1 / 2 : ℝ) * gradSupNorm T u ^ 2 + Cb * gradSupNorm T u := fun y _ ↦ by
            have hg := abs_finDiff_le_gradSupNorm hu_cont hs_cc y x
            have hnp : negPart (finDiff (u s) y x) ≤ gradSupNorm T u :=
              (show negPart (finDiff (u s) y x) ≤ |finDiff (u s) y x| by
                rw [negPart_def]; exact max_le (neg_le_abs _) (abs_nonneg _)).trans hg
            have h1 : |(1 / 2 : ℝ) * negPart (finDiff (u s) y x) ^ 2| ≤
                (1 / 2 : ℝ) * gradSupNorm T u ^ 2 := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
                abs_of_nonneg (sq_nonneg _)]
              gcongr; exact negPart_nonneg _
            have h2 : |b x (μ s) * finDiff (u s) y x| ≤ Cb * gradSupNorm T u := by
              rw [abs_mul]; exact mul_le_mul (hb_bd x (μ s) (hμ_sim s hs_cc)) hg (abs_nonneg _) hCb
            exact (abs_sub _ _).trans (by linarith)
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 Finset.card_erase_le)
            (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
              (mul_nonneg hCb (gradSupNorm_nonneg T u)))
        have hf_le : |f x (μ s)| ≤ max Cf_bd 0 :=
          (hf_bd x (μ s) (hμ_sim s hs_cc)).trans (le_max_left _ _)
        exact (abs_sub _ _).trans (by linarith)
      obtain ⟨B, hB⟩ := hbd_rhs
      have hu_uIcc : ContinuousOn (fun s ↦ u s x) (Set.uIcc 0 T) := by
        rw [Set.uIcc_of_le hT]; exact hu_cont x
      have hu_aem :
          ∀ z : S, AEStronglyMeasurable (fun s ↦ u s z) (volume.restrict (Set.Ioc 0 T)) :=
        fun z ↦
          ((hu_cont z).aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
      have hnp_aem : ∀ y : S,
          AEStronglyMeasurable (fun s ↦ negPart (finDiff (u s) y x))
            (volume.restrict (Set.Ioc 0 T)) := by
        intro y
        have heq : (fun s ↦ negPart (finDiff (u s) y x)) =
            (fun r : ℝ ↦ max 0 (-r)) ∘ (fun s ↦ u s y - u s x) :=
          funext fun s ↦ by simp [negPart_def, finDiff_def, max_comm]
        rw [heq]
        exact (continuous_const.max continuous_neg).comp_aestronglyMeasurable
          ((hu_aem y).sub (hu_aem x))
      have hu'_aem : AEStronglyMeasurable (fun s ↦ u' s x) (volume.restrict (Set.Ioc 0 T)) := by
        dsimp only [u', hamiltonian_def, finDiffVec_apply]
        have hsum_aem : ∀ t_s : Finset S,
            AEStronglyMeasurable
              (fun s ↦ ∑ y ∈ t_s,
                ((1 / 2 : ℝ) * negPart (finDiff (u s) y x) ^ 2 - b x (μ s) * finDiff (u s) y x))
              (volume.restrict (Set.Ioc 0 T)) := by
          intro t_s
          induction t_s using Finset.induction_on with
          | empty => simp [aestronglyMeasurable_const]
          | insert y s' hy ih =>
            have hdiff_aem : AEStronglyMeasurable (fun s ↦ finDiff (u s) y x)
                (volume.restrict (Set.Ioc 0 T)) :=
              (hu_aem y).sub (hu_aem x)
            have hterm : AEStronglyMeasurable
                (fun s ↦ (1 / 2 : ℝ) * negPart (finDiff (u s) y x) ^ 2 -
                  b x (μ s) * finDiff (u s) y x) (volume.restrict (Set.Ioc 0 T)) :=
              (((hnp_aem y).pow 2).const_mul (1 / 2 : ℝ)).sub
                ((hD.b_measurable x).aestronglyMeasurable.mul hdiff_aem)
            have hadd : AEStronglyMeasurable
                (fun s ↦ ((1 / 2 : ℝ) * negPart (finDiff (u s) y x) ^ 2 -
                  b x (μ s) * finDiff (u s) y x) +
                  ∑ z ∈ s', ((1 / 2 : ℝ) * negPart (finDiff (u s) z x) ^ 2 -
                    b x (μ s) * finDiff (u s) z x))
                (volume.restrict (Set.Ioc 0 T)) := hterm.add ih
            simpa only [Finset.sum_insert hy] using hadd
        exact (hsum_aem _).sub (hD.f_measurable x).aestronglyMeasurable
      have hu'_int : IntegrableOn (fun s ↦ u' s x) (Set.Ioc 0 T) := by
        refine MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top hu'_aem (max B 0) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (by simp [ae_iff, measure_singleton] : ∀ᵐ s : ℝ, s ≠ T)] with s hs hsT
        rw [min_eq_left hT, max_eq_right hT] at hB
        exact (hB s ⟨hs.1, hs.2.lt_of_ne hsT⟩).trans (le_max_left B 0)
      have hu'_ii : IntervalIntegrable (fun s ↦ u' s x) volume 0 T :=
        ⟨hu'_int, by rw [Set.Ioc_eq_empty (not_lt.2 hT)]; exact integrableOn_empty⟩
      exact hu_uIcc.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
        Set.countable_empty (fun s hs ↦ by
          rw [min_eq_left hT, max_eq_right hT] at hs
          exact hu_hjb s hs.1 x) hu'_ii
    let E : ℝ → ℝ := fun s ↦ Real.exp (M * s) * ∑ x : S, (u s x - v s x) ^ 2
    have hE_ac : AbsolutelyContinuousOnInterval E 0 T :=
      ((ac_exp_linear_lip M 0 0 T).congr fun s _ ↦ by simp).mul
        (ac_finset_sum_lip Finset.univ fun x _ ↦ by
          have hdiff : AbsolutelyContinuousOnInterval (fun s ↦ u s x - v s x) 0 T :=
            (hu_ac x).sub (absolutelyContinuousOnInterval_hjbSol hT hD.f_integrableOn
              hD.b_integrableOn x)
          exact (hdiff.mul hdiff).congr fun s _ ↦ by dsimp only [Pi.mul_apply]; ring)
    have hE_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), 0 ≤ deriv E s := by
      filter_upwards [hjbSol_ae_hasDerivAt hT hD,
        ae_restrict_of_ae (by simp [ae_iff, measure_singleton] : ∀ᵐ s : ℝ, s ≠ 0),
        ae_restrict_of_ae (by simp [ae_iff, measure_singleton] : ∀ᵐ s : ℝ, s ≠ T),
        ae_restrict_mem measurableSet_Icc] with s hdv hs0 hsT hs
      have hs_oo : s ∈ Set.Ioo 0 T := ⟨hs.1.lt_of_ne' hs0, hs.2.lt_of_ne hsT⟩
      let w : S → ℝ := fun x ↦ u s x - v s x
      let dw : S → ℝ := fun x ↦
        (hamiltonian x b (μ s) (finDiffVec (u s) x) - f x (μ s)) -
          (hamiltonian x b (μ s) (finDiffVec (v s) x) - f x (μ s))
      have hsum_d : HasDerivAt (fun r ↦ ∑ x : S, (u r x - v r x) ^ 2)
          (∑ x : S, 2 * w x * dw x) s := by
        refine HasDerivAt.fun_sum fun x _ ↦ ?_
        have hsub := (hu_hjb s hs_oo x).fun_sub (hdv x)
        have hmul := HasDerivAt.fun_mul hsub hsub
        simp_rw [← sq] at hmul; convert hmul using 1; ring
      have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (M * r)) (Real.exp (M * s) * M) s := by
        have h1 : HasDerivAt (fun r : ℝ ↦ M * r) (M * 1) s := (hasDerivAt_id s).const_mul M
        simpa only [mul_one] using h1.exp
      have hE_d : HasDerivAt E
          (Real.exp (M * s) * M * ∑ x : S, (u s x - v s x) ^ 2 +
            Real.exp (M * s) * ∑ x : S, 2 * w x * dw x) s :=
        hexp_d.fun_mul hsum_d
      rw [hE_d.deriv]
      have hdw_bd : ∀ x : S, |dw x| ≤ ∑ y ∈ Finset.univ.erase x, K₀ * (|w y| + |w x|) := by
        intro x
        have hdw_eq : dw x = ∑ y ∈ Finset.univ.erase x,
            ((1 / 2 : ℝ) * (negPart (finDiff (u s) y x) ^ 2 - negPart (finDiff (v s) y x) ^ 2) -
              b x (μ s) * (finDiff (u s) y x - finDiff (v s) y x)) := by
          simp only [dw, hamiltonian_def, finDiffVec_apply, sub_sub_sub_cancel_right,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
        rw [hdw_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
        have hv_cont : ∀ z : S, ContinuousOn (fun r ↦ v r z) (Set.Icc 0 T) :=
          fun z ↦ (continuous_hjbSol T f g b μ z).continuousOn
        have hnp1 : negPart (finDiff (u s) y x) ≤ gradSupNorm T u :=
          (show negPart (finDiff (u s) y x) ≤ |finDiff (u s) y x| by
            rw [negPart_def]; exact max_le (neg_le_abs _) (abs_nonneg _)).trans
            (abs_finDiff_le_gradSupNorm hu_cont hs y x)
        have hnp2 : negPart (finDiff (v s) y x) ≤ gradSupNorm T v :=
          (show negPart (finDiff (v s) y x) ≤ |finDiff (v s) y x| by
            rw [negPart_def]; exact max_le (neg_le_abs _) (abs_nonneg _)).trans
            (abs_finDiff_le_gradSupNorm hv_cont hs y x)
        have hnp_sum : |negPart (finDiff (u s) y x) + negPart (finDiff (v s) y x)| ≤
            gradSupNorm T u + gradSupNorm T v := by
          rw [abs_of_nonneg (add_nonneg (negPart_nonneg _) (negPart_nonneg _))]; linarith
        have hdiff_w : |finDiff (u s) y x - finDiff (v s) y x| ≤ |w y| + |w x| := by
          rw [show finDiff (u s) y x - finDiff (v s) y x = w y - w x by
            simp only [w, finDiff_def]; ring]
          exact abs_sub _ _
        have hterm1 : |(1 / 2 : ℝ) * (negPart (finDiff (u s) y x) ^ 2 -
              negPart (finDiff (v s) y x) ^ 2)| ≤
            (1 / 2 : ℝ) * (gradSupNorm T u + gradSupNorm T v) *
              |finDiff (u s) y x - finDiff (v s) y x| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), sq_sub_sq, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hnp_sum (abs_negPart_sub_le _ _) (abs_nonneg _)
              (add_nonneg (gradSupNorm_nonneg T u) (gradSupNorm_nonneg T v))) (by norm_num)
        have hterm2 : |b x (μ s) * (finDiff (u s) y x - finDiff (v s) y x)| ≤
            Cb * |finDiff (u s) y x - finDiff (v s) y x| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hb_bd x (μ s) (hμ_sim s hs)) (abs_nonneg _)
        calc |(1 / 2 : ℝ) * (negPart (finDiff (u s) y x) ^ 2 - negPart (finDiff (v s) y x) ^ 2) -
              b x (μ s) * (finDiff (u s) y x - finDiff (v s) y x)|
            ≤ |(1 / 2 : ℝ) * (negPart (finDiff (u s) y x) ^ 2 -
                negPart (finDiff (v s) y x) ^ 2)| +
                |b x (μ s) * (finDiff (u s) y x - finDiff (v s) y x)| := abs_sub _ _
          _ ≤ K₀ * (|w y| + |w x|) :=
              (show _ ≤ K₀ * |finDiff (u s) y x - finDiff (v s) y x| by dsimp [K₀]; linarith).trans
                (mul_le_mul_of_nonneg_left hdiff_w hK₀)
      have hquad_bd : |∑ x : S, 2 * w x * dw x| ≤ M * ∑ x : S, w x ^ 2 := by
        calc |∑ x : S, 2 * w x * dw x| ≤ ∑ x : S, 2 * |w x| * |dw x| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun x _ ↦ by
                rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
          _ ≤ ∑ x : S, ∑ y ∈ Finset.univ.erase x, 2 * K₀ * |w x| * (|w y| + |w x|) := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              have hm := mul_le_mul_of_nonneg_left (hdw_bd x)
                (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (w x)))
              rw [Finset.mul_sum] at hm
              exact hm.trans_eq (Finset.sum_congr rfl fun y _ ↦ by ring)
          _ ≤ ∑ x : S, ∑ y ∈ Finset.univ.erase x, (3 * K₀ * w x ^ 2 + K₀ * w y ^ 2) := by
              refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
              have hxy : 2 * |w x| * |w y| ≤ w x ^ 2 + w y ^ 2 := by
                nlinarith [sq_nonneg (|w x| - |w y|), sq_abs (w x), sq_abs (w y)]
              have hmul := mul_le_mul_of_nonneg_left hxy hK₀
              rw [show 2 * K₀ * |w x| * (|w y| + |w x|) =
                K₀ * (2 * |w x| * |w y|) + 2 * K₀ * w x ^ 2 by rw [← sq_abs (w x)]; ring]
              linarith
          _ ≤ ∑ x : S, ∑ y : S, (3 * K₀ * w x ^ 2 + K₀ * w y ^ 2) := Finset.sum_le_sum fun x _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x Finset.univ)
                fun y _ _ ↦ add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
                  (mul_nonneg hK₀ (sq_nonneg _))
          _ = M * ∑ x : S, w x ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Finset.mul_sum]; simp only [M]; ring
      have hring : Real.exp (M * s) * M * ∑ x : S, w x ^ 2 +
            Real.exp (M * s) * ∑ x : S, 2 * w x * dw x =
          Real.exp (M * s) * (M * ∑ x : S, w x ^ 2 + ∑ x : S, 2 * w x * dw x) := by ring
      rw [hring]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [(neg_le_abs _).trans hquad_bd])
    have hET : E T = 0 := by
      have hsum0 : ∑ x : S, (u T x - v T x) ^ 2 = 0 := Finset.sum_eq_zero fun x _ ↦ by
        dsimp only [v]; rw [hu_term x, hjbSol_terminal, sub_self, zero_pow two_ne_zero]
      simp [E, hsum0]
    intro t ht x
    have hsub : 0 ≤ E T - E t := by
      rw [← (ac_mono hE_ac
          (by rw [uIcc_of_le ht.2, uIcc_of_le hT]
              exact Set.Icc_subset_Icc_left ht.1)).integral_deriv_eq_sub,
        intervalIntegral.integral_of_le ht.2]
      exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ht.1)) hE_deriv)
    have hEt_nonneg : 0 ≤ E t :=
      mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hEt_zero : E t = 0 := by linarith
    have hsum_zero : ∑ z : S, (u t z - v t z) ^ 2 = 0 :=
      (mul_eq_zero.1 hEt_zero).resolve_left (Real.exp_pos _).ne'
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ sq_nonneg _).1 hsum_zero x (Finset.mem_univ x)))
  have hgrad_u : gradSupNorm T u ≤ max (Lf / (κ * (Fintype.card S : ℝ))) Lg := by
    have heq : gradSupNorm T u = gradSupNorm T (valueFun T f g b μ) := by
      simp only [gradSupNorm_def]
      congr 1; ext r; constructor
      · rintro ⟨t, ht, x, y, rfl⟩
        exact ⟨t, ht, x, y, by rw [finDiff_def, finDiff_def, hu_eq_v t ht y, hu_eq_v t ht x,
          valueFun_eq_hjbSol hD t ht y, valueFun_eq_hjbSol hD t ht x]⟩
      · rintro ⟨t, ht, x, y, rfl⟩
        exact ⟨t, ht, x, y, by rw [finDiff_def, finDiff_def, hu_eq_v t ht y, hu_eq_v t ht x,
          valueFun_eq_hjbSol hD t ht y, valueFun_eq_hjbSol hD t ht x]⟩
    rw [heq]
    exact gradSupNorm_valueFun_le_of_lip hκ hb_lo hf_lip hg_lip hD
  exact mfg_uniqueness_of_grad_bound hT hf_mono hg_mono hb_lip hgrad_u hA4 hsol hsolTilde

end UniformLipschitz

/-! ### 2. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Non-vacuity witness on `Fin 2`: for `b x μ = 1 + prodSqInteraction x μ` (`κ = 1 > 0`),
`Lf = 2`, `Lg = 1`, synchronous coupling achieves exponential contraction `exp(-2 s)` and
Corollary 1 bounds `gradSupNorm 1 (valueFun ...) ≤ 1` uniformly in `T`. -/
theorem exists_synchronous_coupling_fin_two :
    ∃ (T κ Lf Lg : ℝ) (f g b : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (μ : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < T ∧ 0 < κ ∧
      (∀ x : Fin 2, ∀ m ∈ Convex.probSimplex (Fin 2), κ ≤ b x m) ∧
      IsDiscreteLip f Lf ∧ IsDiscreteLip g Lg ∧
      (∫ ω, discreteRho (ω ⟨1, zero_le_one⟩).1 (ω ⟨1, zero_le_one⟩).2
        ∂(syncCouplingLaw T κ (fun _ _ _ ↦ 0) b μ 0 0 1) ≤ Real.exp (-2)) ∧
      gradSupNorm T (valueFun T f g b μ) ≤ max (Lf / (κ * 2)) Lg := by
  let b : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun x ν ↦ 1 + prodSqInteraction x ν
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun x _ ↦ (x.1 : ℝ)
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun x _ ↦ (x.1 : ℝ)
  let μ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ Convex.simplexBarycenter (Fin 2)
  have hb_lo : ∀ x : Fin 2, ∀ m ∈ Convex.probSimplex (Fin 2), (1 : ℝ) ≤ b x m := fun x m _ ↦ by
    dsimp only [b]; linarith [prodSqInteraction_nonneg x m]
  have hf_lip : IsDiscreteLip f 2 := by
    refine isDiscreteLip_iff.2 ⟨by norm_num, fun _ _ x y ↦ ?_⟩
    fin_cases x <;> fin_cases y <;> simp [f, discreteRho_def]
  have hg_lip : IsDiscreteLip g 1 := by
    refine isDiscreteLip_iff.2 ⟨by norm_num, fun _ _ x y ↦ ?_⟩
    fin_cases x <;> fin_cases y <;> simp [g, discreteRho_def]
  have hD : IsBoundedControlFlow 1 f g b μ :=
    { mem_probSimplex := fun _ _ ↦ Convex.simplexBarycenter_mem_probSimplex
      b_nonneg := fun z m hm ↦ by linarith [hb_lo z m hm]
      b_measurable := fun _ ↦ by dsimp only [μ]; exact measurable_const
      b_integrableOn := fun _ ↦ by
        dsimp only [μ]; exact integrableOn_const (hs := measure_Icc_lt_top.ne)
      f_measurable := fun _ ↦ measurable_const
      f_bdd := ⟨1, fun z _ _ ↦ by fin_cases z <;> simp [f]⟩
      g_bdd := ⟨1, fun z _ _ ↦ by fin_cases z <;> simp [g]⟩ }
  have hadm0 : IsAdmissibleFeedback 1 b μ (fun _ _ _ ↦ 0) :=
    zero_isAdmissibleFeedback hD.b_integrableOn
  refine ⟨1, 1, 2, 1, f, g, b, μ, one_pos, one_pos, hb_lo, hf_lip, hg_lip, ?_, ?_⟩
  · have hcon := integral_discreteRho_syncCouplingLaw_le zero_le_one hadm0 hD.mem_probSimplex
      hb_lo hD.b_measurable ⟨le_rfl, zero_le_one⟩ (0 : Fin 2) (1 : Fin 2)
      ⟨1, zero_le_one⟩ le_rfl
    simpa [Fintype.card_fin, discreteRho_of_ne (by decide : (0 : Fin 2) ≠ 1)] using hcon
  · simpa [Fintype.card_fin] using
      gradSupNorm_valueFun_le_of_lip one_pos hb_lo hf_lip hg_lip hD

/-- Sharpness witness on `Fin 2`: when `κ = 0` (`b ≡ 0`) and `g = 0`, `f(x, m) = x`,
`valueFun 4 f 0 0 μ 0 0 ≤ 0` while `valueFun 4 f 0 0 μ 0 1 ≥ 1`, so `gradSupNorm 4 (valueFun ...)`
exceeds `1 / 2`, showing that a `1 / (κ * d)` bound fails when `κ = 0`. -/
theorem not_gradSupNorm_le_of_zero_interaction :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun x _ ↦ (x.1 : ℝ)
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let b : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let μ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ Convex.simplexBarycenter (Fin 2)
    ¬ (gradSupNorm 4 (valueFun 4 f g b μ) ≤ 1 / 2) := by
  intro f g b μ hle
  have hT0 : (0 : ℝ) ≤ 4 := by norm_num
  have hD : IsBoundedControlFlow 4 f g b μ :=
    { mem_probSimplex := fun _ _ ↦ Convex.simplexBarycenter_mem_probSimplex
      b_nonneg := fun _ _ _ ↦ le_rfl
      b_measurable := fun _ ↦ measurable_const
      b_integrableOn := fun _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne)
      f_measurable := fun _ ↦ measurable_const
      f_bdd := ⟨1, fun z _ _ ↦ by fin_cases z <;> simp [f]⟩
      g_bdd := ⟨0, fun _ _ _ ↦ by simp [g]⟩ }
  have h0 : valueFun 4 f g b μ 0 0 ≤ 0 := by
    have hadm0 := zero_isAdmissibleFeedback hD.b_integrableOn
    have hc_int : IntegrableOn
        (fun s ↦ ∑ z : Fin 2, Matrix.markovEvolution (controlledGenerator 4 0 b μ) 0 s 0 z *
          controlCost z ((0 : ℝ → Fin 2 → Fin 2 → ℝ) s z)) (Set.Ioc 0 4) := by
      have hzero : (fun s ↦ ∑ z : Fin 2,
            Matrix.markovEvolution (controlledGenerator 4 0 b μ) 0 s 0 z *
              controlCost z ((0 : ℝ → Fin 2 → Fin 2 → ℝ) s z)) = fun _ ↦ 0 := by
        ext s; simp [controlCost_def]
      rw [hzero]
      exact integrableOn_zero
    have hcost0 : expectedCost 4 f g b μ 0 0 0 = 0 := by
      rw [expectedCost_eq_real ⟨le_rfl, hT0⟩ hadm0 hD.mem_probSimplex hD.b_nonneg hD.b_measurable
        hc_int]
      have hgen0 : controlledGenerator 4 0 b μ = fun _ ↦ 0 := by
        ext s x y
        rw [controlledGenerator_def, extendGeneratorOnIcc_def, controlledMatrix_def]
        split_ifs <;> simp [b]
      have hev0 (s : ℝ) (hs : 0 ≤ s) :
          Matrix.markovEvolution (controlledGenerator 4 0 b μ) 0 s = 1 := by
        rw [hgen0, Matrix.markovEvolution_const Matrix.isMarkovGenerator_zero le_rfl hs,
          smul_zero, NormedSpace.exp_zero]
      have h1 : (∫ s in (0 : ℝ)..4, ∑ z : Fin 2,
            Matrix.markovEvolution (controlledGenerator 4 0 b μ) 0 s 0 z *
              controlCost z ((0 : ℝ → Fin 2 → Fin 2 → ℝ) s z)) = 0 := by
        simp [controlCost_def]
      have h2 : (∫ s in (0 : ℝ)..4, ∑ z : Fin 2,
            Matrix.markovEvolution (controlledGenerator 4 0 b μ) 0 s 0 z * f z (μ s)) = 0 := by
        have hcongr : (∫ s in (0 : ℝ)..4, ∑ z : Fin 2,
              Matrix.markovEvolution (controlledGenerator 4 0 b μ) 0 s 0 z * f z (μ s)) =
            ∫ _ in (0 : ℝ)..4, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
          rw [uIoc_of_le hT0] at hs
          rw [hev0 s hs.1.le, Fin.sum_univ_two]; simp [f]
        rw [hcongr, intervalIntegral.integral_zero]
      have h3 : ∑ z : Fin 2, Matrix.markovEvolution (controlledGenerator 4 0 b μ) 0 4 0 z *
          g z (μ 4) = 0 := by simp [g]
      rw [h1, h2, h3]; norm_num
    calc valueFun 4 f g b μ 0 0
        ≤ expectedCost 4 f g b μ 0 0 0 :=
            valueFun_le_expectedCost ⟨le_rfl, hT0⟩ hadm0 hD
              (ne_top_of_le_ne_top (EReal.coe_ne_top _)
                (expectedCostEReal_zero_le_bound (0 : Fin 2) ⟨le_rfl, hT0⟩ hD))
      _ = 0 := hcost0
  have h1 : 1 ≤ valueFun 4 f g b μ 0 1 := by
    let w : ℝ → Fin 2 → ℝ := fun t x ↦ (x.1 : ℝ) * ((4 - t) / 4)
    have hw_ac (x : Fin 2) : AbsolutelyContinuousOnInterval (fun s ↦ w s x) 0 4 := by
      have hlin : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ (4 - s) / 4) 0 4 :=
        (LipschitzWith.mk_one (f := fun s : ℝ ↦ (4 - s) / 4) fun a b ↦ by
          rw [Real.dist_eq, Real.dist_eq]
          have hsub : |(4 - a) / 4 - (4 - b) / 4| = |a - b| / 4 := by
            rw [show (4 - a) / 4 - (4 - b) / 4 = -(a - b) / 4 by ring, abs_div, abs_neg,
              abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [abs_nonneg (a - b)]).lipschitzOnWith.absolutelyContinuousOnInterval
      exact (hlin.const_mul (x.1 : ℝ)).congr fun s _ ↦ by
        change (x.1 : ℝ) * ((4 - s) / 4) = w s x; rfl
    have hw_deriv (s : ℝ) (x : Fin 2) :
        HasDerivAt (fun r ↦ w r x) (-(x.1 : ℝ) / 4) s := by
      have hd : HasDerivAt (fun r : ℝ ↦ (4 - r) / 4) (-1 / 4) s :=
        ((hasDerivAt_id s).const_sub (4 : ℝ)).div_const (4 : ℝ)
      have h2 : HasDerivAt (fun r ↦ (x.1 : ℝ) * ((4 - r) / 4)) ((x.1 : ℝ) * (-1 / 4)) s :=
        hd.const_mul (x.1 : ℝ)
      convert h2 using 1; ring
    have hge_sInf : ((1 : ℝ) : EReal) ≤
        sInf {c : EReal | ∃ α, IsAdmissibleFeedback 4 b μ α ∧
          c = expectedCostEReal 4 f g b μ 0 1 α} := by
      refine le_sInf ?_
      rintro _ ⟨α, hα, rfl⟩
      have ha := isLocallyIntegrableGenerator_controlledGenerator hα hD.mem_probSimplex
        hD.b_nonneg hD.b_measurable
      let g_dyn : ℝ → ℝ := fun s ↦ ∑ z : Fin 2,
        Matrix.markovEvolution (controlledGenerator 4 α b μ) 0 s 1 z *
          (-(z.1 : ℝ) / 4 +
            ∑ y ∈ Finset.univ.erase z, controlledGenerator 4 α b μ s z y * finDiff (w s) y z)
      let g_run : ℝ → ℝ := fun s ↦ ∑ z : Fin 2,
        Matrix.markovEvolution (controlledGenerator 4 α b μ) 0 s 1 z * f z (μ s)
      let g_ctrl : ℝ → ℝ := fun s ↦ ∑ z : Fin 2,
        Matrix.markovEvolution (controlledGenerator 4 α b μ) 0 s 1 z * controlCost z (α s z)
      let ψ : ℝ → ℝ := fun s ↦ ∑ z : Fin 2,
        Matrix.markovEvolution (controlledGenerator 4 α b μ) 0 s 1 z * w s z
      let evalZ (z : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
        { toFun := fun M ↦ M 1 z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          cont := continuous_apply_apply 1 z }
      have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 4 :=
        ac_finset_sum_lip Finset.univ fun z _ ↦
          ((evalZ z).lipschitzWith.comp_absolutelyContinuousOnInterval
            (Matrix.absolutelyContinuousOnInterval_markovEvolution ha le_rfl hT0)).mul (hw_ac z)
      have hψ_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 4), HasDerivAt ψ (g_dyn s) s := by
        filter_upwards [Matrix.ae_hasDerivAt_markovEvolution ha le_rfl hT0,
          ae_restrict_mem measurableSet_Icc] with s hds hs
        have hsum_d : HasDerivAt ψ (∑ z : Fin 2,
            ((Matrix.markovEvolution (controlledGenerator 4 α b μ) 0 s *
              controlledGenerator 4 α b μ s) 1 z * w s z +
              Matrix.markovEvolution (controlledGenerator 4 α b μ) 0 s 1 z * (-(z.1 : ℝ) / 4))) s :=
          HasDerivAt.fun_sum fun z _ ↦
            ((evalZ z).hasFDerivAt.comp_hasDerivAt s hds).mul (hw_deriv s z)
        have hfirst :
            (∑ z : Fin 2, (Matrix.markovEvolution (controlledGenerator 4 α b μ) 0 s *
              controlledGenerator 4 α b μ s) 1 z * w s z) =
            ∑ z : Fin 2, Matrix.markovEvolution (controlledGenerator 4 α b μ) 0 s 1 z *
              ∑ y ∈ Finset.univ.erase z, controlledGenerator 4 α b μ s z y * finDiff (w s) y z := by
          simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
          have hrow : ∑ y : Fin 2, controlledGenerator 4 α b μ s z y * w s z = 0 := by
            rw [← Finset.sum_mul, (ha.isMarkovGenerator hs.1).row_sum z, zero_mul]
          calc ∑ y : Fin 2, controlledGenerator 4 α b μ s z y * w s y
              = (∑ y : Fin 2, controlledGenerator 4 α b μ s z y * w s y) -
                  ∑ y : Fin 2, controlledGenerator 4 α b μ s z y * w s z := by rw [hrow, sub_zero]
            _ = ∑ y : Fin 2, controlledGenerator 4 α b μ s z y * finDiff (w s) y z := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun y _ ↦ by rw [finDiff_def, mul_sub]
            _ = ∑ y ∈ Finset.univ.erase z,
                  controlledGenerator 4 α b μ s z y * finDiff (w s) y z := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), finDiff_self, mul_zero,
                  zero_add]
        have hid : (∑ z : Fin 2,
            ((Matrix.markovEvolution (controlledGenerator 4 α b μ) 0 s *
              controlledGenerator 4 α b μ s) 1 z * w s z +
              Matrix.markovEvolution (controlledGenerator 4 α b μ) 0 s 1 z * (-(z.1 : ℝ) / 4))) =
            g_dyn s := by
          rw [Finset.sum_add_distrib, hfirst, add_comm]
          simp_rw [g_dyn, mul_add, Finset.sum_add_distrib]
        exact hid ▸ hsum_d
      have hdyn_ii : IntervalIntegrable g_dyn volume 0 4 := by
        have hg_ae : deriv ψ =ᵐ[volume.restrict (Set.Ioc 0 4)] g_dyn :=
          (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hψ_deriv).mono
            fun _ hs ↦ hs.deriv
        exact ⟨hψ_ac.intervalIntegrable_deriv.1.congr_fun_ae hg_ae,
          by rw [Set.Ioc_eq_empty (by norm_num)]; exact integrableOn_empty⟩
      have hrun_ii : IntervalIntegrable g_run volume 0 4 :=
        intervalIntegrable_runningCost ha 1 ⟨le_rfl, hT0⟩ hD
      have h_le_ctrl : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 4),
          ENNReal.ofReal (max (-g_dyn s - g_run s) 0) ≤ ENNReal.ofReal (g_ctrl s) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs_cc : s ∈ Set.Icc 0 4 := Set.Ioc_subset_Icc_self hs
        have hstoc := Matrix.isStochasticMatrix_markovEvolution ha le_rfl hs.1.le
        refine ENNReal.ofReal_le_ofReal (max_le ?_ (Finset.sum_nonneg fun z _ ↦ mul_nonneg
          (hstoc.nonneg 1 z) (controlCost_nonneg z (α s z))))
        calc -g_dyn s - g_run s
            = ∑ z : Fin 2, (-(Matrix.markovEvolution (controlledGenerator 4 α b μ) 0 s 1 z *
                (-(z.1 : ℝ) / 4 +
                  ∑ y ∈ Finset.univ.erase z,
                    controlledGenerator 4 α b μ s z y * finDiff (w s) y z)) -
                Matrix.markovEvolution (controlledGenerator 4 α b μ) 0 s 1 z * f z (μ s)) := by
                simp only [g_dyn, g_run, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          _ ≤ g_ctrl s := Finset.sum_le_sum fun z _ ↦ by
                have hgreat := (isGreatest_hamiltonian z b (μ s) (finDiffVec (w s) z)).2
                  ⟨α s z, fun y hy ↦ hα.nonneg hs_cc hy, rfl⟩
                rw [hamiltonianVariational_def, ← controlCost_def] at hgreat
                have hH_le : hamiltonian z b (μ s) (finDiffVec (w s) z) - f z (μ s) ≤
                    -(z.1 : ℝ) / 4 := by
                  fin_cases z
                  · simp [hamiltonian_def, f, b, w, finDiffVec_apply, finDiff_def,
                      negPart_of_nonneg (by linarith [hs.2] : 0 ≤ (4 - s) / 4)]
                  · have hdiff10 : finDiff (w s) 0 ⟨1, by decide⟩ = -((4 - s) / 4) := by
                      simp [w, finDiff_def]
                    have hnp10 : negPart (finDiff (w s) 0 ⟨1, by decide⟩) = (4 - s) / 4 := by
                      rw [hdiff10, negPart_of_nonpos (by linarith [hs.2]), neg_neg]
                    have hsum1 : ∑ y ∈ Finset.univ.erase (⟨1, by decide⟩ : Fin 2),
                        ((1 / 2 : ℝ) * negPart (finDiff (w s) y ⟨1, by decide⟩) ^ 2 -
                          b ⟨1, by decide⟩ (μ s) * finDiff (w s) y ⟨1, by decide⟩) =
                        (1 / 2 : ℝ) * negPart (finDiff (w s) 0 ⟨1, by decide⟩) ^ 2 -
                          b ⟨1, by decide⟩ (μ s) * finDiff (w s) 0 ⟨1, by decide⟩ := by
                      have hall : ∑ y : Fin 2,
                          ((1 / 2 : ℝ) * negPart (finDiff (w s) y ⟨1, by decide⟩) ^ 2 -
                            b ⟨1, by decide⟩ (μ s) * finDiff (w s) y ⟨1, by decide⟩) =
                          ((1 / 2 : ℝ) * negPart (finDiff (w s) 0 ⟨1, by decide⟩) ^ 2 -
                            b ⟨1, by decide⟩ (μ s) * finDiff (w s) 0 ⟨1, by decide⟩) +
                          ((1 / 2 : ℝ) * negPart (finDiff (w s) ⟨1, by decide⟩ ⟨1, by decide⟩) ^ 2 -
                            b ⟨1, by decide⟩ (μ s) * finDiff (w s) ⟨1, by decide⟩ ⟨1, by decide⟩) :=
                        Fin.sum_univ_two _
                      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨1, by decide⟩ : Fin 2)),
                        finDiff_self, negPart_of_nonneg le_rfl] at hall
                      linarith
                    rw [hamiltonian_def]
                    simp only [finDiffVec_apply]
                    rw [hsum1, hnp10]
                    simp only [f, b, Nat.cast_one, zero_mul, sub_zero]
                    nlinarith [hs.1, hs.2, sq_nonneg ((4 - s) / 4)]
                have hsum_eq : ∑ y ∈ Finset.univ.erase z,
                    controlledGenerator 4 α b μ s z y * finDiff (w s) y z =
                    ∑ y ∈ Finset.univ.erase z, α s z y * finDiffVec (w s) z y :=
                  Finset.sum_congr rfl fun y hy ↦ by
                    rw [controlledGenerator_of_mem _ _ _ hs_cc,
                      controlledMatrix_of_ne _ _ _ _ (Finset.ne_of_mem_erase hy),
                      finDiffVec_apply]; simp [b]
                rw [hsum_eq]
                simp only [b] at hgreat
                have hstep : -(-(z.1 : ℝ) / 4 +
                      ∑ y ∈ Finset.univ.erase z, α s z y * finDiffVec (w s) z y) -
                    f z (μ s) ≤ controlCost z (α s z) := by
                  have hgreat' : -∑ x ∈ Finset.univ.erase z,
                      α s z x * finDiffVec (w s) z x - controlCost z (α s z) ≤
                      hamiltonian z b (μ s) (finDiffVec (w s) z) := by
                    simpa only [add_zero] using hgreat
                  linarith
                linarith [mul_le_mul_of_nonneg_left hstep (hstoc.nonneg 1 z)]
      have hpos_ii : IntegrableOn (fun s ↦ max (-g_dyn s - g_run s) 0) (Set.Ioc 0 4) := by
        rw [show (fun s ↦ max (-g_dyn s - g_run s) 0) =
            fun s ↦ ((-g_dyn s - g_run s) + |-g_dyn s - g_run s|) / 2 from funext fun s ↦ by
          rcases le_total (-g_dyn s - g_run s) 0 with h | h
          · rw [max_eq_right h, abs_of_nonpos h]; ring
          · rw [max_eq_left h, abs_of_nonneg h]; ring]
        exact ((hdyn_ii.neg.sub hrun_ii).1.add (hdyn_ii.neg.sub hrun_ii).1.norm).div_const 2
      have hψ_eval : ∫ s in Set.Ioc 0 4, (-g_dyn s - g_run s) = 1 - ∫ s in (0 : ℝ)..4, g_run s := by
        have hg_ae : deriv ψ =ᵐ[volume.restrict (Set.Ioc 0 4)] g_dyn :=
          (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hψ_deriv).mono
            fun _ hs ↦ hs.deriv
        have hψ0 : ψ 0 = 1 := by
          dsimp only [ψ]; rw [Matrix.markovEvolution_self, Finset.sum_eq_single (1 : Fin 2)]
          · norm_num [w]
          · intro z _ hz; simp [Matrix.one_apply_ne (Ne.symm hz)]
          · simp
        have hψ4 : ψ 4 = 0 := by simp [ψ, w]
        have hsub_ii : (∫ s in (0 : ℝ)..4, (-g_dyn s - g_run s)) =
            (∫ s in (0 : ℝ)..4, -g_dyn s) - ∫ s in (0 : ℝ)..4, g_run s :=
          intervalIntegral.integral_sub hdyn_ii.neg hrun_ii
        have hg_ae' : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 4 → deriv ψ s = g_dyn s := by
          rw [uIoc_of_le hT0]
          exact (ae_restrict_iff' measurableSet_Ioc).1 hg_ae
        rw [← intervalIntegral.integral_of_le hT0, hsub_ii,
          intervalIntegral.integral_neg,
          ← intervalIntegral.integral_congr_ae hg_ae', hψ_ac.integral_deriv_eq_sub, hψ4, hψ0]
        ring
      have hmax_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 4)] (fun s ↦ max (-g_dyn s - g_run s) 0) :=
        Eventually.of_forall fun _ ↦ le_max_right _ _
      have hreal_to_ereal :
          ((∫ s in Set.Ioc 0 4, (-g_dyn s - g_run s) : ℝ) : EReal) ≤
            ((∫⁻ s in Set.Ioc 0 4, ENNReal.ofReal (g_ctrl s)) : EReal) :=
        calc ((∫ s in Set.Ioc 0 4, (-g_dyn s - g_run s) : ℝ) : EReal)
            ≤ ((∫ s in Set.Ioc 0 4, max (-g_dyn s - g_run s) 0 : ℝ) : EReal) :=
                EReal.coe_le_coe_iff.2
                  (integral_mono (hdyn_ii.neg.sub hrun_ii).1 hpos_ii fun s ↦ le_max_left _ _)
          _ = ((ENNReal.ofReal (∫ s in Set.Ioc 0 4, max (-g_dyn s - g_run s) 0) : ℝ≥0∞) : EReal) :=
              by rw [EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae hmax_nn)]
          _ = ((∫⁻ s in Set.Ioc 0 4, ENNReal.ofReal (max (-g_dyn s - g_run s) 0)) : EReal) := by
                rw [ofReal_integral_eq_lintegral_ofReal hpos_ii hmax_nn]
          _ ≤ ((∫⁻ s in Set.Ioc 0 4, ENNReal.ofReal (g_ctrl s)) : EReal) :=
                EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono_ae h_le_ctrl)
      rw [hψ_eval] at hreal_to_ereal; rw [expectedCostEReal_def]
      have hterm0 : ∑ z : Fin 2, Matrix.markovEvolution (controlledGenerator 4 α b μ) 0 4 1 z *
          g z (μ 4) = 0 := by simp [g]
      rw [hterm0, EReal.coe_zero, add_zero]
      calc ((1 : ℝ) : EReal)
          = ((1 - ∫ s in (0 : ℝ)..4, g_run s : ℝ) : EReal) +
              ((∫ s in (0 : ℝ)..4, g_run s : ℝ) : EReal) := by
            rw [← EReal.coe_add]; congr 1; ring
        _ ≤ _ := add_le_add hreal_to_ereal le_rfl
    rw [← coe_valueFun_eq_sInf ⟨le_rfl, hT0⟩ hD, EReal.coe_le_coe_iff] at hge_sInf
    exact hge_sInf
  have hdiff_le : |finDiff (valueFun 4 f g b μ 0) 1 0| ≤ 1 / 2 :=
    (abs_finDiff_le_gradSupNorm
      (fun z ↦ (continuous_hjbSol 4 f g b μ z).continuousOn.congr fun t ht ↦
        valueFun_eq_hjbSol hD t ht z)
      ⟨le_rfl, hT0⟩ 1 0).trans hle
  rw [finDiff_def] at hdiff_le
  linarith [(le_abs_self _).trans hdiff_le]

/-- Counterexample witness on `Fin 2` for the omitted pre-coupling control-cost difference on
line 760 of `Submission_arXiv.tex`: with `T = 1`, `f = 0`, `g = 0`, `b = 0`, and Markov feedback
`α s 0 1 = 1`, `α s 1 0 = 0`, the running and terminal state-cost terms vanish identically while
`expectedCost 1 f g b μ 0 0 α - expectedCost 1 f g b μ 0 1 α = (1 - Real.exp (-1)) / 2 > 0`. -/
theorem erratum_line760_control_cost_omission_fin_two :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let b : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let μ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ Convex.simplexBarycenter (Fin 2)
    let α : ℝ → Fin 2 → Fin 2 → ℝ := fun _ x y ↦ if x = 0 ∧ y = 1 then 1 else 0
    IsAdmissibleFeedback 1 b μ α ∧
      expectedCost 1 f g b μ 0 0 α - expectedCost 1 f g b μ 0 1 α = (1 - Real.exp (-1)) / 2 ∧
      0 < expectedCost 1 f g b μ 0 0 α - expectedCost 1 f g b μ 0 1 α := by
  intro f g b μ α
  have hT0 : (0 : ℝ) ≤ 1 := zero_le_one
  have hμ : ∀ s ∈ Set.Icc (0 : ℝ) 1, μ s ∈ Convex.probSimplex (Fin 2) :=
    fun _ _ ↦ Convex.simplexBarycenter_mem_probSimplex
  have hb0 : ∀ z : Fin 2, ∀ m ∈ Convex.probSimplex (Fin 2), (0 : ℝ) ≤ b z m := fun _ _ _ ↦ le_rfl
  have hbm : ∀ z : Fin 2, Measurable (fun s : ℝ ↦ b z (μ s)) := fun _ ↦ measurable_const
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 0, 0]
  have hQ_mg : Q.IsMarkovGenerator := by
    rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [Q]
    · fin_cases i <;> simp [Q, Fin.sum_univ_two]
  have hgen : ∀ s ∈ Set.Icc (0 : ℝ) 1, controlledGenerator 1 α b μ s = Q := by
    intro s hs
    ext i j
    rw [controlledGenerator_of_mem _ _ _ hs, controlledMatrix_def]
    dsimp only [Matrix.of_apply]
    split_ifs <;> fin_cases i <;> fin_cases j <;> simp_all [α, b, Q]
  have hadm : IsAdmissibleFeedback 1 b μ α := by
    refine isAdmissibleFeedback_iff.2 ⟨fun x y _ ↦ ?_,
      fun _ _ _ _ _ ↦ by dsimp only [α]; split_ifs <;> norm_num, ?_⟩
    · exact measurable_const (a := if x = 0 ∧ y = 1 then (1 : ℝ) else 0)
    · have hcongr : (fun s : ℝ ↦ Matrix.totalOffDiagRate (controlledMatrix α b μ s)) =
          fun _ ↦ Matrix.totalOffDiagRate Q := by
        ext s; congr 1; ext i j
        rw [controlledMatrix_def]
        dsimp only [Matrix.of_apply]
        split_ifs <;> fin_cases i <;> fin_cases j <;> simp_all [α, b, Q]
      rw [hcongr]
      exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hQ_li : Matrix.IsLocallyIntegrableGenerator (controlledGenerator 1 α b μ) :=
    isLocallyIntegrableGenerator_controlledGenerator hadm hμ hb0 hbm
  have h00_eq (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
      Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 s 0 0 = Real.exp (-s) := by
    let p00 : ℝ → ℝ := fun r ↦ Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 r 0 0
    let eval00 : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := continuous_apply_apply 0 0 }
    have hp00_ac : AbsolutelyContinuousOnInterval p00 0 s :=
      eval00.lipschitzWith.comp_absolutelyContinuousOnInterval
        (Matrix.absolutelyContinuousOnInterval_markovEvolution hQ_li le_rfl hs)
    let φ : ℝ → ℝ := fun r ↦ Real.exp r * p00 r
    have hφ_ac : AbsolutelyContinuousOnInterval φ 0 s :=
      ((ac_exp_linear_lip 1 0 0 s).congr fun r _ ↦ by simp).mul hp00_ac
    have hφ_d0 : ∀ᵐ r ∂volume.restrict (Set.Icc 0 s), deriv φ r = 0 := by
      filter_upwards [Matrix.ae_hasDerivAt_markovEvolution hQ_li le_rfl hs,
        ae_restrict_mem measurableSet_Icc] with r hdr hr
      have hp_d : HasDerivAt p00
          ((Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 r *
            controlledGenerator 1 α b μ r) 0 0) r :=
        eval00.hasFDerivAt.comp_hasDerivAt r hdr
      have hmul_d : HasDerivAt φ
          (Real.exp r * p00 r +
            Real.exp r * (Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 r *
              controlledGenerator 1 α b μ r) 0 0) r :=
        (Real.hasDerivAt_exp r).fun_mul hp_d
      rw [hmul_d.deriv, hgen r ⟨hr.1, hr.2.trans hs1⟩, Matrix.mul_apply, Fin.sum_univ_two]
      simp [Q, p00]
    have hsub : φ s - φ 0 = 0 := by
      rw [← hφ_ac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hs,
        integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hφ_d0),
        integral_zero]
    have hφ0 : φ 0 = 1 := by simp [φ, p00, Matrix.markovEvolution_self]
    have hφs : Real.exp s * p00 s = 1 := by dsimp only [φ] at hsub; linarith
    calc p00 s
        = Real.exp (-s) * (Real.exp s * p00 s) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-s) := by rw [hφs, mul_one]
  have h10_eq (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
      Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 s 1 0 = 0 := by
    let p10 : ℝ → ℝ := fun r ↦ Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 r 1 0
    let eval10 : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M 1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := continuous_apply_apply 1 0 }
    have hp10_ac : AbsolutelyContinuousOnInterval p10 0 s :=
      eval10.lipschitzWith.comp_absolutelyContinuousOnInterval
        (Matrix.absolutelyContinuousOnInterval_markovEvolution hQ_li le_rfl hs)
    let φ : ℝ → ℝ := fun r ↦ Real.exp r * p10 r
    have hφ_ac : AbsolutelyContinuousOnInterval φ 0 s :=
      ((ac_exp_linear_lip 1 0 0 s).congr fun r _ ↦ by simp).mul hp10_ac
    have hφ_d0 : ∀ᵐ r ∂volume.restrict (Set.Icc 0 s), deriv φ r = 0 := by
      filter_upwards [Matrix.ae_hasDerivAt_markovEvolution hQ_li le_rfl hs,
        ae_restrict_mem measurableSet_Icc] with r hdr hr
      have hp_d : HasDerivAt p10
          ((Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 r *
            controlledGenerator 1 α b μ r) 1 0) r :=
        eval10.hasFDerivAt.comp_hasDerivAt r hdr
      have hmul_d : HasDerivAt φ
          (Real.exp r * p10 r +
            Real.exp r * (Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 r *
              controlledGenerator 1 α b μ r) 1 0) r :=
        (Real.hasDerivAt_exp r).fun_mul hp_d
      rw [hmul_d.deriv, hgen r ⟨hr.1, hr.2.trans hs1⟩, Matrix.mul_apply, Fin.sum_univ_two]
      simp [Q, p10]
    have hsub : φ s - φ 0 = 0 := by
      rw [← hφ_ac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hs,
        integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hφ_d0),
        integral_zero]
    have hφ0 : φ 0 = 0 := by simp [φ, p10, Matrix.markovEvolution_self]
    have hφs : Real.exp s * p10 s = 0 := by dsimp only [φ] at hsub; linarith
    exact (mul_eq_zero.mp hφs).resolve_left (Real.exp_pos s).ne'
  have hcost_ctrl_eval : ∀ x : Fin 2,
      (fun s : ℝ ↦ ∑ z : Fin 2, Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 s x z *
        controlCost z (α s z)) =
      fun s ↦ Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 s x 0 * (1 / 2 : ℝ) := by
    intro x; ext s
    rw [Fin.sum_univ_two]
    have hc0 : controlCost (0 : Fin 2) (α s 0) = 1 / 2 := by
      rw [controlCost_def]
      have hall : ∑ y : Fin 2, (α s 0 y) ^ 2 = (α s 0 0) ^ 2 + (α s 0 1) ^ 2 := Fin.sum_univ_two _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 2))] at hall
      have ha00 : α s 0 0 = 0 := by simp [α]
      have ha01 : α s 0 1 = 1 := by simp [α]
      rw [ha00, ha01] at hall
      linarith
    have hc1 : controlCost (1 : Fin 2) (α s 1) = 0 := by
      rw [controlCost_def]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ ↦ ?_)
      simp [α]
    rw [hc0, hc1, mul_zero, add_zero]
  have hint_0 : IntegrableOn (fun s : ℝ ↦ ∑ z : Fin 2,
      Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 s 0 z *
        controlCost z (α s z)) (Set.Ioc 0 1) := by
    rw [hcost_ctrl_eval 0]
    have hcongr : EqOn (fun s : ℝ ↦
        Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 s 0 0 * (1 / 2 : ℝ))
        (fun s : ℝ ↦ Real.exp (-s) * (1 / 2 : ℝ)) (Set.Ioc 0 1) := by
      intro s hs; dsimp only; rw [h00_eq s hs.1.le hs.2]
    refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioc
    have hii : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s) * (1 / 2 : ℝ)) volume 0 1 :=
      ((Real.continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable 0 1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT0] at hii
    exact hii
  have hint_1 : IntegrableOn (fun s : ℝ ↦ ∑ z : Fin 2,
      Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 s 1 z *
        controlCost z (α s z)) (Set.Ioc 0 1) := by
    rw [hcost_ctrl_eval 1]
    have hcongr : EqOn (fun s : ℝ ↦
        Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 s 1 0 * (1 / 2 : ℝ))
        (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioc 0 1) := by
      intro s hs; dsimp only; rw [h10_eq s hs.1.le hs.2, zero_mul]
    exact integrableOn_zero.congr_fun hcongr.symm measurableSet_Ioc
  have hJ0 : expectedCost 1 f g b μ 0 0 α = (1 - Real.exp (-1)) / 2 := by
    rw [expectedCost_eq_real ⟨le_rfl, hT0⟩ hadm hμ hb0 hbm hint_0, hcost_ctrl_eval 0]
    have hf0 : (∫ s in (0 : ℝ)..1, ∑ z : Fin 2,
        Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 s 0 z * f z (μ s)) = 0 := by
      simp [f]
    have hg0 : ∑ z : Fin 2, Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 1 0 z *
        g z (μ 1) = 0 := by simp [g]
    have hcongr : (∫ s in (0 : ℝ)..1,
        Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 s 0 0 * (1 / 2 : ℝ)) =
        ∫ s in (0 : ℝ)..1, Real.exp (-s) * (1 / 2 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le hT0] at hs
      rw [h00_eq s hs.1.le hs.2]
    have hFTC : (∫ s in (0 : ℝ)..1, Real.exp (-s) * (1 / 2 : ℝ)) = (1 - Real.exp (-1)) / 2 := by
      let F : ℝ → ℝ := fun r ↦ (-1 / 2 : ℝ) * Real.exp (-r)
      have hF_ac : AbsolutelyContinuousOnInterval F 0 1 :=
        ((LipschitzWith.const (-1 / 2 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval).mul
          ((ac_exp_linear_lip (-1) 0 0 1).congr fun r _ ↦ by simp)
      have hF_d : ∀ r : ℝ, HasDerivAt F (Real.exp (-r) * (1 / 2 : ℝ)) r := by
        intro r
        have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) r := (hasDerivAt_id r).neg
        have h2 := h1.exp.const_mul (-1 / 2 : ℝ)
        convert h2 using 1; ring
      have hsub := hF_ac.integral_deriv_eq_sub
      simp_rw [(hF_d _).deriv] at hsub
      rw [hsub]
      dsimp only [F]; simp only [neg_zero, Real.exp_zero]; ring
    rw [hf0, hg0, hcongr, hFTC]; ring
  have hJ1 : expectedCost 1 f g b μ 0 1 α = 0 := by
    rw [expectedCost_eq_real ⟨le_rfl, hT0⟩ hadm hμ hb0 hbm hint_1, hcost_ctrl_eval 1]
    have hf1 : (∫ s in (0 : ℝ)..1, ∑ z : Fin 2,
        Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 s 1 z * f z (μ s)) = 0 := by
      simp [f]
    have hg1 : ∑ z : Fin 2, Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 1 1 z *
        g z (μ 1) = 0 := by simp [g]
    have hcongr : (∫ s in (0 : ℝ)..1,
        Matrix.markovEvolution (controlledGenerator 1 α b μ) 0 s 1 0 * (1 / 2 : ℝ)) =
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le hT0] at hs
      rw [h10_eq s hs.1.le hs.2, zero_mul]
    rw [hf1, hg1, hcongr, intervalIntegral.integral_zero]; ring
  refine ⟨hadm, by rw [hJ0, hJ1, sub_zero], ?_⟩
  rw [hJ0, hJ1, sub_zero]
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  linarith

end Witnesses

end Papers.arxiv_2607_22537
