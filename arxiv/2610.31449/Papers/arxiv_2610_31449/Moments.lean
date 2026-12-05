module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Juškevičius and Matas Šileikis,
   "Concentration inequalities for vector-valued martingales", arXiv:2610.31449,
   https://arxiv.org/abs/2610.31449. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31449.SingleStep
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Moment Comparison for Planar Bounded-Difference Martingales

This module formalizes Section 3's main theorem (`\label{thm:moments}`) of Juškevičius and Šileikis,
*Concentration inequalities for vector-valued martingales* (`arXiv:2610.31449`, staged source
dated `2026-10-22`, licensed under CC BY 4.0):

For any discrete-time martingale $(M_k)_{k \ge 0}$ taking values in $\mathbb{R}^2$
(`EuclideanSpace ℝ (Fin 2)`) with $M_0 = 0$ almost surely and increments satisfying
$\|M_{k+1} - M_k\| \le a_k$ almost surely for $k < n$, and any even convex $C^2$ function
$f : \mathbb{R} \to \mathbb{R}$ with convex second derivative $f''$,
$$
  \mathbb{E}[f(\|M_n\|)] \le \mathbb{E}\Bigl[f\Bigl(\sum_{k=0}^{n-1} a_k \xi_k\Bigr)\Bigr]
$$
for independent Rademacher random variables $\xi_0, \dots, \xi_{n-1}$.

We also export `VectorMartingale.norm_martingale_le_sum_ae`, giving the pathwise almost-sure norm
bound $\|M_n\| \le \sum_{k=0}^{n-1} a_k$ in any normed group.

## Main declarations

* `VectorMartingale.norm_martingale_le_sum_ae`
* `VectorMartingale.integral_norm_martingale_le_rademacher`

## Source correspondence

Read against `main__3_.tex`:
* `\label{thm:moments}`: `VectorMartingale.integral_norm_martingale_le_rademacher`
* Line 147 remark ($\|M_n\| \le \sum_{i=1}^n a_i$ a.s.):
  `VectorMartingale.norm_martingale_le_sum_ae`

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace Papers.arxiv_2610_31449

namespace VectorMartingale

/-- Pathwise almost-sure bound `‖M n ω‖ ≤ ∑ k ∈ Finset.range n, a k` whenever `M 0 =ᵐ[P] 0` and
every increment `M (k + 1) - M k` for `k < n` is almost surely bounded in norm by `a k`. -/
theorem norm_martingale_le_sum_ae {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] (M : ℕ → Ω → E) (hM0 : M 0 =ᵐ[P] 0) (n : ℕ) (a : ℕ → ℝ)
    (hX_bdd : ∀ k < n, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ a k) :
    ∀ᵐ ω ∂P, ‖M n ω‖ ≤ ∑ k ∈ Finset.range n, a k := by
  have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n, ‖M (k + 1) ω - M k ω‖ ≤ a k :=
    (ae_ball_iff (Finset.range n).countable_toSet).mpr fun k hk ↦
      hX_bdd k (Finset.mem_range.mp hk)
  filter_upwards [hM0, hall] with ω hω0 hωk
  have htel : M n ω - M 0 ω = ∑ k ∈ Finset.range n, (M (k + 1) ω - M k ω) :=
    (Finset.sum_range_sub (fun k ↦ M k ω) n).symm
  have hMn : M n ω = ∑ k ∈ Finset.range n, (M (k + 1) ω - M k ω) := by
    rwa [hω0, Pi.zero_apply, sub_zero] at htel
  calc ‖M n ω‖ = ‖∑ k ∈ Finset.range n, (M (k + 1) ω - M k ω)‖ := by rw [hMn]
    _ ≤ ∑ k ∈ Finset.range n, ‖M (k + 1) ω - M k ω‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, a k := Finset.sum_le_sum fun k hk ↦ hωk k hk

private lemma nonneg_of_ae_norm_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] {X : Ω → E} {r : ℝ}
    (hX : ∀ᵐ ω ∂P, ‖X ω‖ ≤ r) : 0 ≤ r := by
  obtain ⟨ω, hω⟩ := hX.exists
  exact (norm_nonneg (X ω)).trans hω

private lemma integrable_comp_norm_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} (hM : Martingale M ℱ P) (hM0 : M 0 =ᵐ[P] 0)
    (n : ℕ) (a : ℕ → ℝ) (hX_bdd : ∀ k < n, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ a k)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun ω ↦ f ‖M n ω‖) P := by
  let R : ℝ := max (∑ k ∈ Finset.range n, a k) 0
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).bddAbove_image hf.norm.continuousOn
  have hMn_sm : StronglyMeasurable (M n) := (hM.stronglyMeasurable n).mono (ℱ.le n)
  refine Integrable.of_bound
    ((hf.comp continuous_norm).comp_stronglyMeasurable hMn_sm).aestronglyMeasurable C ?_
  filter_upwards [norm_martingale_le_sum_ae M hM0 n a hX_bdd] with ω hω
  exact hC ⟨‖M n ω‖, ⟨norm_nonneg _, hω.trans (le_max_left _ _)⟩, rfl⟩

private lemma integral_inner_cont_martingale_diff_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} (hM : Martingale M ℱ P) (k : ℕ)
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hw_cont : Continuous w)
    {C r : ℝ} (hw_bdd : ∀ᵐ ω ∂P, ‖w (M k ω)‖ ≤ C)
    (hdx_bdd : ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ r) :
    ∫ ω, inner ℝ (w (M k ω)) (M (k + 1) ω - M k ω) ∂P = 0 := by
  have hC : 0 ≤ C := nonneg_of_ae_norm_le hw_bdd
  have hw_sm : StronglyMeasurable[ℱ k] (fun ω ↦ w (M k ω)) :=
    hw_cont.comp_stronglyMeasurable (hM.stronglyAdapted k)
  have hdx_sm : StronglyMeasurable (fun ω ↦ M (k + 1) ω - M k ω) :=
    ((hM.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
      ((hM.stronglyMeasurable k).mono (ℱ.le k))
  have hdx_int : Integrable (fun ω ↦ M (k + 1) ω - M k ω) P :=
    (hM.integrable (k + 1)).sub (hM.integrable k)
  have hw_ae_sm : StronglyMeasurable (fun ω ↦ w (M k ω)) := hw_sm.mono (ℱ.le k)
  let B := innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))
  have hB_int : Integrable (fun ω ↦ B (w (M k ω)) (M (k + 1) ω - M k ω)) P := by
    have hpair : StronglyMeasurable (fun ω ↦ (w (M k ω), M (k + 1) ω - M k ω)) :=
      hw_ae_sm.prodMk hdx_sm
    refine Integrable.of_bound
      ((continuous_inner.comp_stronglyMeasurable hpair).aestronglyMeasurable) (C * r) ?_
    filter_upwards [hw_bdd, hdx_bdd] with ω hω1 hω2
    have hnorm : ‖inner ℝ (w (M k ω)) (M (k + 1) ω - M k ω)‖ ≤
        ‖w (M k ω)‖ * ‖M (k + 1) ω - M k ω‖ := by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
    exact hnorm.trans (mul_le_mul hω1 hω2 (norm_nonneg _) hC)
  have hce : P[fun ω ↦ B (w (M k ω)) (M (k + 1) ω - M k ω) | ℱ k] =ᵐ[P]
      fun ω ↦ B (w (M k ω)) (P[fun ω' ↦ M (k + 1) ω' - M k ω' | ℱ k] ω) :=
    condExp_bilin_of_stronglyMeasurable_left B hw_sm hB_int hdx_int
  have hdiff_ce : P[fun ω' ↦ M (k + 1) ω' - M k ω' | ℱ k] =ᵐ[P] 0 := by
    have hsub := condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)
    have h1 : P[M (k + 1) | ℱ k] =ᵐ[P] M k := hM.condExp_ae_eq (Nat.le_succ k)
    have h2 : P[M k | ℱ k] =ᵐ[P] M k := by
      rw [condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyAdapted k) (hM.integrable k)]
    refine hsub.trans ?_
    filter_upwards [h1, h2] with ω hω1 hω2
    simp [hω1, hω2]
  have hce0 : P[fun ω ↦ B (w (M k ω)) (M (k + 1) ω - M k ω) | ℱ k] =ᵐ[P] 0 := by
    refine hce.trans ?_
    filter_upwards [hdiff_ce] with ω hω
    change inner ℝ (w (M k ω)) (P[fun ω' ↦ M (k + 1) ω' - M k ω' | ℱ k] ω) = 0
    rw [hω, Pi.zero_apply, inner_zero_right]
  calc ∫ ω, inner ℝ (w (M k ω)) (M (k + 1) ω - M k ω) ∂P
      = ∫ ω, B (w (M k ω)) (M (k + 1) ω - M k ω) ∂P := rfl
    _ = ∫ ω, P[fun ω' ↦ B (w (M k ω')) (M (k + 1) ω' - M k ω') | ℱ k] ω ∂P :=
      (integral_condExp (ℱ.le k)).symm
    _ = ∫ _ : Ω, (0 : ℝ) ∂P := integral_congr_ae hce0
    _ = 0 := by simp

private lemma ae_abs_le_one_rademacher :
    ∀ᵐ y : ℝ ∂TauCeti.Probability.rademacherMeasure, |y| ≤ 1 := by
  have hae := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (HasLaw.id (μ := TauCeti.Probability.rademacherMeasure)).map_eq
  filter_upwards [hae] with y hy
  rcases hy with rfl | rfl <;> norm_num

private lemma ae_abs_le_one_pi_rademacher (n : ℕ) :
    ∀ᵐ x : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure),
      ∀ i : Fin n, |x i| ≤ 1 := by
  rw [ae_all_iff]
  intro i
  have hlaw : HasLaw (fun x : Fin n → ℝ ↦ x i) TauCeti.Probability.rademacherMeasure
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) :=
    (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i).hasLaw
  have hae := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hlaw.map_eq
  filter_upwards [hae] with x hx
  rcases hx with h | h <;> simp [h]

private lemma integral_rademacher_sum_range_succ {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {n : ℕ} (a : ℕ → ℝ) {ξ : ℕ → Ω' → ℝ} (hindep : iIndepFun ξ P')
    (hξ : ∀ k < n + 1, HasLaw (ξ k) TauCeti.Probability.rademacherMeasure P')
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ω', rademacherMix f (a n) (∑ k ∈ Finset.range n, a k * ξ k ω') ∂P' =
      ∫ ω', f (∑ k ∈ Finset.range (n + 1), a k * ξ k ω') ∂P' := by
  let μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  let μs : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.rademacherMeasure
  have hpi_n : HasLaw (fun ω' (i : Fin n) ↦ ξ i.1 ω') μn P' :=
    (hindep.precomp Fin.val_injective).hasLaw_pi fun i ↦ hξ i.1 (Nat.lt_succ_of_lt i.isLt)
  have hpi_s : HasLaw (fun ω' (i : Fin (n + 1)) ↦ ξ i.1 ω') μs P' :=
    (hindep.precomp Fin.val_injective).hasLaw_pi fun i ↦ hξ i.1 i.isLt
  have hmix_cont : Continuous (rademacherMix f (a n)) :=
    ((hf.comp (continuous_id.add continuous_const)).add
      (hf.comp (continuous_id.sub continuous_const))).div_const 2
  have hL : ∫ ω', rademacherMix f (a n) (∑ k ∈ Finset.range n, a k * ξ k ω') ∂P' =
      ∫ x : Fin n → ℝ, rademacherMix f (a n) (∑ i : Fin n, a i.1 * x i) ∂μn := by
    have hcont :
        Continuous (fun x : Fin n → ℝ ↦ rademacherMix f (a n) (∑ i : Fin n, a i.1 * x i)) := by
      fun_prop
    have hcomp := hpi_n.integral_comp hcont.aestronglyMeasurable
    dsimp only [Function.comp_def] at hcomp
    simp_rw [← Fin.sum_univ_eq_sum_range]
    exact hcomp
  have hR_pi : ∫ ω', f (∑ k ∈ Finset.range (n + 1), a k * ξ k ω') ∂P' =
      ∫ x : Fin (n + 1) → ℝ, f (∑ i : Fin (n + 1), a i.1 * x i) ∂μs := by
    have hcont : Continuous (fun x : Fin (n + 1) → ℝ ↦ f (∑ i : Fin (n + 1), a i.1 * x i)) := by
      fun_prop
    have hcomp := hpi_s.integral_comp hcont.aestronglyMeasurable
    dsimp only [Function.comp_def] at hcomp
    simp_rw [← Fin.sum_univ_eq_sum_range]
    exact hcomp
  have hmp : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
      (TauCeti.Probability.rademacherMeasure.prod μn) μs :=
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ TauCeti.Probability.rademacherMeasure) (Fin.last n)).symm
  have hR_prod : ∫ x : Fin (n + 1) → ℝ, f (∑ i : Fin (n + 1), a i.1 * x i) ∂μs =
      ∫ p : ℝ × (Fin n → ℝ), f ((∑ i : Fin n, a i.1 * p.2 i) + a n * p.1)
        ∂(TauCeti.Probability.rademacherMeasure.prod μn) := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun ⟨y, x⟩ ↦ congrArg f ?_)
    change ∑ i : Fin (n + 1), a i.1 *
        Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n) y x i =
      (∑ i : Fin n, a i.1 * x i) + a n * y
    rw [Fin.sum_univ_castSucc, Fin.insertNth_apply_same, Fin.val_last]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.val_castSucc, ← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
  let B : ℝ := (∑ i : Fin n, |a i.1|) + |a n|
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -B) (b := B)).bddAbove_image hf.norm.continuousOn
  have hg_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
      f ((∑ i : Fin n, a i.1 * p.2 i) + a n * p.1))
      (TauCeti.Probability.rademacherMeasure.prod μn) := by
    have hcont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦
        f ((∑ i : Fin n, a i.1 * p.2 i) + a n * p.1)) := by fun_prop
    have hp1_ae : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(TauCeti.Probability.rademacherMeasure.prod μn),
        |p.1| ≤ 1 :=
      Measure.quasiMeasurePreserving_fst.ae ae_abs_le_one_rademacher
    have hp2_ae : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(TauCeti.Probability.rademacherMeasure.prod μn),
        ∀ i : Fin n, |p.2 i| ≤ 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_abs_le_one_pi_rademacher n)
    refine Integrable.of_bound hcont.aestronglyMeasurable M ?_
    filter_upwards [hp1_ae, hp2_ae] with p hp1 hp2
    have hbd : |(∑ i : Fin n, a i.1 * p.2 i) + a n * p.1| ≤ B := by
      calc |(∑ i : Fin n, a i.1 * p.2 i) + a n * p.1|
          ≤ |∑ i : Fin n, a i.1 * p.2 i| + |a n * p.1| := abs_add_le _ _
        _ ≤ (∑ i : Fin n, |a i.1 * p.2 i|) + |a n| * |p.1| := by
          rw [abs_mul]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (∑ i : Fin n, |a i.1| * 1) + |a n| * 1 := by
          gcongr with i
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp2 i) (abs_nonneg _)
        _ = B := by simp [B]
    exact hM ⟨_, abs_le.mp hbd, rfl⟩
  rw [hL, hR_pi, hR_prod, integral_prod_symm _ hg_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact (rademacherMix_eq_integral (HasLaw.id (μ := TauCeti.Probability.rademacherMeasure))
    hf (a n) (∑ i : Fin n, a i.1 * x i)).symm

/-- **Planar martingale moment comparison (`thm:moments`)**: for any discrete-time martingale
`M : ℕ → Ω → EuclideanSpace ℝ (Fin 2)` with `M 0 =ᵐ[P] 0` and almost-sure increment bounds
`‖M (k + 1) - M k‖ ≤ a k` for `k < n`, any even convex `C²` function `f : ℝ → ℝ` with convex
second derivative `iteratedDeriv 2 f`, and any mutually independent Rademacher sequence
`ξ : ℕ → Ω' → ℝ`, `∫ ω, f ‖M n ω‖ ∂P ≤ ∫ ω', f (∑ k ∈ Finset.range n, a k * ξ k ω') ∂P'`. -/
theorem integral_norm_martingale_le_rademacher
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hM : Martingale M ℱ P) (hM0 : M 0 =ᵐ[P] 0)
    (n : ℕ) (a : ℕ → ℝ)
    (hX_bdd : ∀ k < n, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ a k)
    {f : ℝ → ℝ} (heven : Function.Even f) (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) (hconv2 : ConvexOn ℝ Set.univ (iteratedDeriv 2 f))
    {ξ : ℕ → Ω' → ℝ} (hindep : iIndepFun ξ P')
    (hξ : ∀ k < n, HasLaw (ξ k) TauCeti.Probability.rademacherMeasure P') :
    ∫ ω, f ‖M n ω‖ ∂P ≤ ∫ ω', f (∑ k ∈ Finset.range n, a k * ξ k ω') ∂P' := by
  have := hindep.isProbabilityMeasure
  induction n generalizing f with
  | zero =>
    have hL : ∫ ω, f ‖M 0 ω‖ ∂P = f 0 := by
      have hae : (fun ω ↦ f ‖M 0 ω‖) =ᵐ[P] fun _ ↦ f 0 := by
        filter_upwards [hM0] with ω hω
        rw [hω, Pi.zero_apply, norm_zero]
      rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hL]
    simp only [Finset.range_zero, Finset.sum_empty, integral_const, probReal_univ, smul_eq_mul,
      one_mul, le_rfl]
  | succ n ih =>
    have hX_n : ∀ k < n, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ a k :=
      fun k hk ↦ hX_bdd k (Nat.lt_succ_of_lt hk)
    have hdx_n : ∀ᵐ ω ∂P, ‖M (n + 1) ω - M n ω‖ ≤ a n := hX_bdd n (Nat.lt_succ_self n)
    have ha_n : 0 ≤ a n := nonneg_of_ae_norm_le hdx_n
    let R : ℝ := max (∑ k ∈ Finset.range n, a k) 0
    obtain ⟨Cw, _, hw_bdd_ball⟩ :=
      exists_norm_singleStepWeight_le heven hf (r := a n) (R := R) ha_n
    have hw_bdd : ∀ᵐ ω ∂P, ‖singleStepWeight f (a n) (M n ω)‖ ≤ Cw := by
      filter_upwards [norm_martingale_le_sum_ae M hM0 n a hX_n] with ω hω
      exact hw_bdd_ball (M n ω) (hω.trans (le_max_left _ _))
    have hw_cont : Continuous (singleStepWeight f (a n)) :=
      continuous_singleStepWeight heven hf ha_n
    have hw_int : Integrable (fun ω ↦ inner ℝ (singleStepWeight f (a n) (M n ω))
        (M (n + 1) ω - M n ω)) P := by
      have hw_sm := hw_cont.comp_stronglyMeasurable ((hM.stronglyMeasurable n).mono (ℱ.le n))
      have hdx_sm : StronglyMeasurable (fun ω ↦ M (n + 1) ω - M n ω) :=
        ((hM.stronglyMeasurable (n + 1)).mono (ℱ.le (n + 1))).sub
          ((hM.stronglyMeasurable n).mono (ℱ.le n))
      refine Integrable.of_bound
        ((continuous_inner.comp_stronglyMeasurable (hw_sm.prodMk hdx_sm)).aestronglyMeasurable)
        (Cw * a n) ?_
      filter_upwards [hw_bdd, hdx_n] with ω h1 h2
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul h1 h2 (norm_nonneg _) (nonneg_of_ae_norm_le hw_bdd))
    have hw_zero : ∫ ω, inner ℝ (singleStepWeight f (a n) (M n ω))
        (M (n + 1) ω - M n ω) ∂P = 0 :=
      integral_inner_cont_martingale_diff_eq_zero hM n hw_cont hw_bdd hdx_n
    have hmix_cont : Continuous (rademacherMix f (a n)) :=
      (contDiff_rademacherMix hf (a n)).continuous
    have hL_int : Integrable (fun ω ↦ f ‖M (n + 1) ω‖) P :=
      integrable_comp_norm_martingale hM hM0 (n + 1) a hX_bdd hf.continuous
    have hM_int : Integrable (fun ω ↦ rademacherMix f (a n) ‖M n ω‖) P :=
      integrable_comp_norm_martingale hM hM0 n a hX_n hmix_cont
    have hstep1 : ∫ ω, f ‖M (n + 1) ω‖ ∂P ≤ ∫ ω, rademacherMix f (a n) ‖M n ω‖ ∂P := by
      have hmono := integral_mono_ae hL_int (hw_int.add hM_int) ?_
      · dsimp only [Pi.add_apply] at hmono
        rw [integral_add hw_int hM_int, hw_zero, zero_add] at hmono
        exact hmono
      · filter_upwards [hdx_n] with ω hω
        have hb := planar_single_pointwise_affine_bound heven hf hconv hconv2 ha_n (M n ω)
          (M (n + 1) ω - M n ω) hω
        rwa [add_sub_cancel] at hb
    have hstep2 : ∫ ω, rademacherMix f (a n) ‖M n ω‖ ∂P ≤
        ∫ ω', rademacherMix f (a n) (∑ k ∈ Finset.range n, a k * ξ k ω') ∂P' :=
      ih hX_n (even_rademacherMix heven (a n)) (contDiff_rademacherMix hf (a n))
        (convexOn_rademacherMix hconv (a n))
        (convexOn_iteratedDeriv_two_rademacherMix hf hconv2 (a n))
        (fun k hk ↦ hξ k (Nat.lt_succ_of_lt hk))
    have hstep3 : ∫ ω', rademacherMix f (a n) (∑ k ∈ Finset.range n, a k * ξ k ω') ∂P' =
        ∫ ω', f (∑ k ∈ Finset.range (n + 1), a k * ξ k ω') ∂P' :=
      integral_rademacher_sum_range_succ a hindep hξ hf.continuous
    exact hstep1.trans (hstep2.trans_eq hstep3)

end VectorMartingale

end Papers.arxiv_2610_31449

end
