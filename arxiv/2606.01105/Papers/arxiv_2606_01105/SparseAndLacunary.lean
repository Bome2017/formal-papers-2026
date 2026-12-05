/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, "Hardy Subspaces with Sparse
   Fourier Spectrum and Muntz Space", arXiv:2606.01105, https://arxiv.org/abs/2606.01105.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01105.Defs
public import Papers.arxiv_2606_01105.RadialAndClarksonErdos

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Order.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Sparse Hardy Subspace Restrictions and Lacunary Series in $\overline{M_\Lambda}(\mathbb{D})$

This module formalizes Section 2 and Section 3.3 of `arXiv:2606.01105` (*Hardy Subspaces with
Sparse Fourier Spectrum and Müntz Spaces* by Elias Zikkos):

* `diskFunction_memLp`, `restrict_mem_muntzClosedSpan_of_mem_hardySubspaceLambda`:
  Theorem 2.1, proving that if $f \in H^2(\mathbb{D})$ has vanishing Fourier
  coefficients outside $A \subseteq \mathbb{N}$, then its restriction $t \mapsto f(t)$ to
  $(0, 1)$ belongs to $L^2(0, 1)$ and lies in the closed span $\overline{M_A}$ of
  $\{t^n\}_{n \in A}$.
* `lacunarySeries`, `analyticOnNhd_lacunarySeries`,
  `lacunarySeries_not_represented_by_hardySpace`, `lacunarySeries_memLp`,
  `lacunarySeries_mem_muntzClosedSpanSeq`, `lacunarySeries_mem_muntzAnalyticSpace`:
  Theorem 2.2, proving that for any lacunary sequence $\Lambda =
  \{\lambda_n\} \subset \mathbb{N}$ ($\lambda_{n+1} > q \lambda_n$ with $q > 1$), the lacunary
  series $g(z) = \sum_{n=0}^\infty z^{\lambda_n}$ is analytic on $\mathbb{D}$, does not belong to
  $H^2(\mathbb{D})$, restricts to an $L^2(0, 1)$ function in $\overline{M_\Lambda}$, and
  therefore lies in $\overline{M_\Lambda}(\mathbb{D})$.

## Source correspondence

In `EliasZikkos2026HardyMuntzMay31.tex`:

* Section 2 (`\label{first}`, lines 187–193): `diskFunction_memLp`,
  `restrict_mem_muntzClosedSpan_of_mem_hardySubspaceLambda`,
  `restrict_mem_muntzClosedSpanSeq_of_mem_hardySubspaceLambdaSeq`.
* Section 2 (`\label{lacunary}`, lines 213–222) and Section 3.3 (lines 382–430):
  `lacunarySeries`, `analyticOnNhd_lacunarySeries`,
  `lacunarySeries_not_represented_by_hardySpace`, `lacunarySeries_memLp`,
  `lacunarySeries_mem_muntzClosedSpanSeq`, `lacunarySeries_mem_muntzAnalyticSpace`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2606_01105

private lemma continuous_finset_sum_local {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ℕ) (f : ℕ → α → β)
    (hf : ∀ n ∈ s, Continuous (f n)) :
    Continuous fun a : α ↦ ∑ n ∈ s, f n a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x : α ↦ ∑ n ∈ insert a s, f n x) = fun x : α ↦ f a x + ∑ n ∈ s, f n x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun n hn ↦ hf n (Finset.mem_insert_of_mem hn))

private lemma integral_finset_sum_local {a b : ℝ} (s : Finset ℕ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n ∈ s, Continuous (f n)) :
    (∫ t in a..b, ∑ n ∈ s, f n t) = ∑ n ∈ s, ∫ t in a..b, f n t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have h1 : (fun t : ℝ ↦ ∑ n ∈ insert k s, f n t) = fun t : ℝ ↦ f k t + ∑ n ∈ s, f n t := by
      ext t; exact Finset.sum_insert hk
    rw [h1, Finset.sum_insert hk, intervalIntegral.integral_add
      ((hf k (Finset.mem_insert_self k s)).intervalIntegrable a b)
      ((continuous_finset_sum_local s f fun n hn ↦
        hf n (Finset.mem_insert_of_mem hn)).intervalIntegrable a b), ih]
    exact fun n hn ↦ hf n (Finset.mem_insert_of_mem hn)

/-! ### 1. Restriction of Sparse $H^2(\mathbb{D}, A)$ Functions to $(0, 1)$ (Theorem 2.1) -/

private lemma radialSlice_zero_eq_diskFunction (f : TauCeti.HardySpace) (t : ℝ) :
    radialSlice f 0 t = f.diskFunction (t : ℂ) := by
  simp [radialSlice_def]

/-- For every $f \in H^2(\mathbb{D})$, the restriction $t \mapsto f(t)$ to $(0, 1)$ belongs
to $L^2(0, 1)$. -/
theorem diskFunction_memLp (f : TauCeti.HardySpace) :
    MemLp (fun t : ℝ ↦ f.diskFunction (t : ℂ)) 2 unitIntervalMeasure := by
  have h := radial_memLp f 0
  have heq : (fun t : ℝ ↦ f.diskFunction (t : ℂ)) = radialSlice f 0 := by
    ext t; exact (radialSlice_zero_eq_diskFunction f t).symm
  rwa [heq]

/-- **Theorem 2.1**:
Suppose that the Fourier coefficients of $f \in H^2(\mathbb{D})$ vanish for all $n \notin A$
where $A \subseteq \mathbb{N}$. Then the restriction $t \mapsto f(t)$ to $(0, 1)$ belongs to
$L^2(0, 1)$ and lies in the closed span $\overline{M_A}$ of $\{t^n\}_{n \in A}$ in
$L^2(0, 1)$. -/
theorem restrict_mem_muntzClosedSpan_of_mem_hardySubspaceLambda
    {A : Set ℕ} {f : TauCeti.HardySpace} (hf : f ∈ hardySubspaceLambda A) :
    (diskFunction_memLp f).toLp (fun t : ℝ ↦ f.diskFunction (t : ℂ)) ∈
      muntzClosedSpan A := by
  let c : ℕ → ℂ := fun n ↦
    fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ)
  by_cases hA_fin : A.Finite
  · let S : Finset ℕ := hA_fin.toFinset
    let P : UnitIntervalL2 := ∑ n ∈ S, c n • muntzMonomialLp n
    have hP_mem : P ∈ muntzClosedSpan A := by
      refine Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun n hn ↦ ?_)
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨n, hA_fin.mem_toFinset.mp hn, rfl⟩
    have hP_ae : (P : ℝ → ℂ) =ᵐ[unitIntervalMeasure] fun t : ℝ ↦ ∑ n ∈ S, c n * (t : ℂ) ^ n := by
      have hgen : ∀ F : Finset ℕ, ((∑ n ∈ F, c n • muntzMonomialLp n : UnitIntervalL2) : ℝ → ℂ)
          =ᵐ[unitIntervalMeasure] fun t : ℝ ↦ ∑ n ∈ F, c n * (t : ℂ) ^ n := by
        intro F
        classical
        induction F using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero _ _ _
        | insert a F ha ih =>
          simp only [Finset.sum_insert ha]
          filter_upwards [ih,
            Lp.coeFn_add (c a • muntzMonomialLp a) (∑ n ∈ F, c n • muntzMonomialLp n),
            Lp.coeFn_smul (c a) (muntzMonomialLp a),
            coeFn_muntzMonomialLp a] with t ht1 ht2 ht3 ht4
          rw [ht2, Pi.add_apply, ht1, ht3, Pi.smul_apply, smul_eq_mul, ht4, muntzMonomial_apply]
      exact hgen S
    have h_eq_P : (diskFunction_memLp f).toLp (fun t : ℝ ↦ f.diskFunction (t : ℂ)) = P := by
      refine Lp.ext ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        (diskFunction_memLp f).coeFn_toLp, hP_ae] with t ht ht1 ht2
      rw [ht1, ht2]
      have hz : ‖(t : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
        exact ht.2
      rw [← (f.hasSum_diskFunction hz).tsum_eq]
      change (∑' n : ℕ, c n * (t : ℂ) ^ n) = ∑ n ∈ S, c n * (t : ℂ) ^ n
      refine tsum_eq_sum fun n hnS ↦ ?_
      have hnA : n ∉ A := fun hnA ↦ hnS (hA_fin.mem_toFinset.mpr hnA)
      simp [c, hf n hnA]
    rwa [h_eq_P]
  · have hA_inf : A.Infinite := hA_fin
    have : Infinite A := hA_inf.to_subtype
    let e : ℕ ≃o A := Nat.Subtype.orderIsoOfNat A
    let Λ : ℕ → ℕ := fun n ↦ (e n : ℕ)
    have hΛ_mono : StrictMono Λ := fun m n hmn ↦ e.strictMono hmn
    have hΛ_range : Set.range Λ = A := by
      ext k
      constructor
      · rintro ⟨n, rfl⟩
        exact (e n).2
      · intro hk
        exact ⟨e.symm ⟨k, hk⟩, by simp [Λ]⟩
    have hconv : TendstoLocallyUniformlyOn
        (fun N : ℕ ↦ fun t : ℝ ↦ ∑ n ∈ Finset.range N, c (Λ n) * (t : ℂ) ^ Λ n)
        (fun t : ℝ ↦ f.diskFunction (t : ℂ)) atTop (Set.Ico (0 : ℝ) 1) := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε x hx
      let ρ : ℝ := (x + 1) / 2
      have hρ0 : 0 < ρ := by dsimp [ρ]; linarith [hx.1]
      have hρ1 : ρ < 1 := by dsimp [ρ]; linarith [hx.2]
      have hM_summ : Summable fun n : ℕ ↦ ‖f‖ * ρ ^ n :=
        (summable_geometric_of_lt_one hρ0.le hρ1).mul_left ‖f‖
      have hunif := tendstoUniformlyOn_tsum hM_summ
        (f := fun n : ℕ ↦ fun t : ℝ ↦ c (Λ n) * (t : ℂ) ^ Λ n)
        fun n t (ht : t ∈ Set.Icc 0 ρ) ↦ by
          have hn1 : ‖c (Λ n)‖ ≤ ‖f‖ := f.norm_fourierCoeff_le (Λ n)
          have hle_n : n ≤ Λ n := hΛ_mono.id_le n
          have hn2 : ‖(t : ℂ) ^ Λ n‖ ≤ ρ ^ n := by
            rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
            calc t ^ Λ n ≤ ρ ^ Λ n := pow_le_pow_left₀ ht.1 ht.2 (Λ n)
              _ ≤ ρ ^ n := pow_le_pow_of_le_one hρ0.le hρ1.le hle_n
          rw [norm_mul]
          exact mul_le_mul hn1 hn2 (norm_nonneg _) (norm_nonneg f)
      have hunif_eq : TendstoUniformlyOn
          (fun s : Finset ℕ ↦ fun t : ℝ ↦ ∑ n ∈ s, c (Λ n) * (t : ℂ) ^ Λ n)
          (fun t : ℝ ↦ f.diskFunction (t : ℂ)) atTop (Set.Icc 0 ρ) := by
        refine hunif.congr_right fun t ht ↦ ?_
        have hz : ‖(t : ℂ)‖ < 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact ht.2.trans_lt hρ1
        have hdf : (∑' n : ℕ, c n * (t : ℂ) ^ n) = f.diskFunction (t : ℂ) :=
          (f.hasSum_diskFunction hz).tsum_eq
        rw [← hdf]
        refine hΛ_mono.injective.tsum_eq (f := fun m : ℕ ↦ c m * (t : ℂ) ^ m) fun m hm ↦ ?_
        rw [hΛ_range]
        by_contra hnm
        simp [c, hf m hnm] at hm
      rw [Metric.tendstoUniformlyOn_iff] at hunif_eq
      have hxρ : x < ρ := by change x < (x + 1) / 2; linarith [hx.2]
      refine ⟨Set.Ico 0 1 ∩ Set.Iio ρ, ?_, ?_⟩
      · exact inter_mem_nhdsWithin (Set.Ico 0 1) (Iio_mem_nhds hxρ)
      · obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (hunif_eq ε hε)
        refine Filter.eventually_atTop.mpr ⟨s₀.sup id + 1, fun N hN t ht ↦ ?_⟩
        refine hs₀ (Finset.range N) (fun k hk ↦ ?_) t ⟨ht.1.1, ht.2.le⟩
        have hle : k ≤ s₀.sup id := Finset.le_sup (f := id) hk
        rw [Finset.mem_range]
        omega
    have hmem_seq := mem_muntzClosedSpanSeq_of_tendstoLocallyUniformlyOn
      (diskFunction_memLp f) hconv
    rwa [muntzClosedSpanSeq_def, hΛ_range] at hmem_seq

/-- Sequence-indexed specialization of Theorem 2.1:
if $f \in H^2(\mathbb{D}, \Lambda)$, then its restriction to $(0, 1)$ lies in
$\overline{M_\Lambda}$. -/
theorem restrict_mem_muntzClosedSpanSeq_of_mem_hardySubspaceLambdaSeq
    {Λ : ℕ → ℕ} {f : TauCeti.HardySpace}
    (hf : f ∈ hardySubspaceLambdaSeq Λ) :
    (diskFunction_memLp f).toLp (fun t : ℝ ↦ f.diskFunction (t : ℂ)) ∈
      muntzClosedSpanSeq Λ :=
  restrict_mem_muntzClosedSpan_of_mem_hardySubspaceLambda hf

/-! ### 2. Lacunary Series in $\overline{M_\Lambda}(\mathbb{D})$ (Theorem 2.2) -/

/-- The lacunary power series $g(z) = \sum_{n=0}^\infty z^{\lambda_n}$ on $\mathbb{C}$. -/
def lacunarySeries (Λ : ℕ → ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ Λ n

/-- Definitional unfolding for `lacunarySeries`. -/
theorem lacunarySeries_def (Λ : ℕ → ℕ) (z : ℂ) :
    lacunarySeries Λ z = ∑' n : ℕ, z ^ Λ n := rfl

private lemma lacunarySeries_partialSum_tendstoUniformlyOn
    {Λ : ℕ → ℕ} (hΛ : StrictMono Λ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, z ^ Λ n)
      (lacunarySeries Λ) atTop (Metric.closedBall (0 : ℂ) r) := by
  have hM_summ : Summable fun n : ℕ ↦ r ^ n := summable_geometric_of_lt_one hr0.le hr1
  have hunif := tendstoUniformlyOn_tsum hM_summ
    (f := fun n : ℕ ↦ fun z : ℂ ↦ z ^ Λ n)
    fun n z (hz : z ∈ Metric.closedBall (0 : ℂ) r) ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [norm_pow]
      calc ‖z‖ ^ Λ n ≤ r ^ Λ n := pow_le_pow_left₀ (norm_nonneg _) hz (Λ n)
        _ ≤ r ^ n := pow_le_pow_of_le_one hr0.le hr1.le (hΛ.id_le n)
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (hunif ε hε)
  refine Filter.eventually_atTop.mpr ⟨s₀.sup id + 1, fun N hN z hz ↦ ?_⟩
  refine hs₀ (Finset.range N) (fun k hk ↦ ?_) z hz
  have hle : k ≤ s₀.sup id := Finset.le_sup (f := id) hk
  rw [Finset.mem_range]
  omega

/-- **Theorem 2.2, Part 1**:
For any lacunary sequence $\Lambda = \{\lambda_n\} \subset \mathbb{N}$, the series
$g(z) = \sum_{n=0}^\infty z^{\lambda_n}$ is analytic on the open unit disk $\mathbb{D}$. -/
theorem analyticOnNhd_lacunarySeries {Λ : ℕ → ℕ} (hΛ : IsLacunaryNatSeq Λ) :
    AnalyticOnNhd ℂ (lacunarySeries Λ) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  let r : ℝ := (‖z‖ + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hunif_closed := lacunarySeries_partialSum_tendstoUniformlyOn hΛ.strictMono hr0 hr1
  have hunif_open : TendstoUniformlyOn
      (fun N : ℕ ↦ fun w : ℂ ↦ ∑ n ∈ Finset.range N, w ^ Λ n)
      (lacunarySeries Λ) atTop (Metric.ball (0 : ℂ) r) :=
    hunif_closed.mono Metric.ball_subset_closedBall
  have hdiff_on : DifferentiableOn ℂ (lacunarySeries Λ) (Metric.ball (0 : ℂ) r) := by
    refine hunif_open.tendstoLocallyUniformlyOn.differentiableOn ?_ Metric.isOpen_ball
    refine Eventually.of_forall fun N ↦ ?_
    have hdiff_all : Differentiable ℂ (fun w : ℂ ↦ ∑ n ∈ Finset.range N, w ^ Λ n) := by
      intro w
      exact DifferentiableAt.fun_sum fun n _ ↦ (differentiableAt_id.pow (Λ n))
    exact hdiff_all.differentiableOn
  refine hdiff_on.analyticAt (Metric.isOpen_ball.mem_nhds ?_)
  rw [Metric.mem_ball, dist_zero_right]
  exact hzr

private lemma tsum_coeff_eq_zero_of_eq_zero_on_Ioo
    {a : ℕ → ℂ} {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ m : ℕ, ‖a m‖ ≤ B)
    (hzero : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → (∑' m : ℕ, a m * (t : ℂ) ^ m) = 0) :
    ∀ m : ℕ, a m = 0 := by
  have htail_lim : ∀ (b : ℕ → ℂ), (∀ k : ℕ, ‖b k‖ ≤ B) →
      Tendsto (fun t : ℝ ↦ ∑' k : ℕ, b (k + 1) * (t : ℂ) ^ (k + 1)) (𝓝[>] 0) (𝓝 0) := by
    intro b hb
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (2 * (B + 1)))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hδ0] with t ht
    have ht0 : 0 < t := ht.1
    have ht_half : t < 1 / 2 := ht.2.trans_le (min_le_left _ _)
    have ht1 : t < 1 := by linarith
    have hsumm : Summable fun k : ℕ ↦ B * t ^ (k + 1) := by
      have hg := (summable_geometric_of_lt_one ht0.le ht1).mul_left (B * t)
      refine hg.congr fun k ↦ ?_
      rw [pow_succ']; ring
    have hterm_le : ∀ k : ℕ, ‖b (k + 1) * (t : ℂ) ^ (k + 1)‖ ≤ B * t ^ (k + 1) := fun k ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      exact mul_le_mul_of_nonneg_right (hb (k + 1)) (pow_nonneg ht0.le _)
    have hsumm_b : Summable fun k : ℕ ↦ b (k + 1) * (t : ℂ) ^ (k + 1) :=
      Summable.of_norm_bounded hsumm hterm_le
    have hnorm_le : ‖∑' k : ℕ, b (k + 1) * (t : ℂ) ^ (k + 1)‖ ≤
        ∑' k : ℕ, B * t ^ (k + 1) :=
      (norm_tsum_le_tsum_norm hsumm_b.norm).trans (hsumm_b.norm.tsum_le_tsum hterm_le hsumm)
    have htsum_val : (∑' k : ℕ, B * t ^ (k + 1)) = B * t * (1 - t)⁻¹ := by
      have hg : (∑' k : ℕ, (B * t) * t ^ k) = (B * t) * (1 - t)⁻¹ :=
        tsum_mul_left.trans (congr_arg _ (tsum_geometric_of_lt_one ht0.le ht1))
      refine Eq.trans ?_ hg
      congr 1; funext k; rw [pow_succ']; ring
    rw [dist_zero_right]
    have hinv_le : (1 - t)⁻¹ ≤ 2 := by
      calc (1 - t)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        _ = 2 := by norm_num
    have ht_bound : t < ε / (2 * (B + 1)) := ht.2.trans_le (min_le_right _ _)
    calc ‖∑' k : ℕ, b (k + 1) * (t : ℂ) ^ (k + 1)‖
        ≤ B * t * (1 - t)⁻¹ := htsum_val ▸ hnorm_le
      _ ≤ B * t * 2 := mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hB_nn ht0.le)
      _ = 2 * B * t := by ring
      _ ≤ 2 * (B + 1) * t := by nlinarith [ht0]
      _ < 2 * (B + 1) * (ε / (2 * (B + 1))) :=
          mul_lt_mul_of_pos_left ht_bound (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hbase : ∀ (b : ℕ → ℂ), (∀ k : ℕ, ‖b k‖ ≤ B) →
      (∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → (∑' k : ℕ, b k * (t : ℂ) ^ k) = 0) →
      b 0 = 0 := by
    intro b hb hb_zero
    have hlim0 : Tendsto (fun t : ℝ ↦ ∑' k : ℕ, b k * (t : ℂ) ^ k) (𝓝[>] 0) (𝓝 (b 0)) := by
      have heq : ∀ᶠ t : ℝ in 𝓝[>] 0,
          (∑' k : ℕ, b k * (t : ℂ) ^ k) =
            b 0 + ∑' k : ℕ, b (k + 1) * (t : ℂ) ^ (k + 1) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hsumm_b : Summable fun k : ℕ ↦ b k * (t : ℂ) ^ k := by
          refine Summable.of_norm_bounded ((summable_geometric_of_lt_one ht.1.le ht.2).mul_left B)
            fun k ↦ ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
          exact mul_le_mul_of_nonneg_right (hb k) (pow_nonneg ht.1.le _)
        rw [hsumm_b.tsum_eq_zero_add]
        simp
      have hadd := (tendsto_const_nhds (x := b 0)).add (htail_lim b hb)
      rw [add_zero] at hadd
      exact hadd.congr' (heq.mono fun _ h ↦ h.symm)
    have hlim1 : Tendsto (fun t : ℝ ↦ ∑' k : ℕ, b k * (t : ℂ) ^ k) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ (hb_zero t ht).symm)
    exact tendsto_nhds_unique hlim0 hlim1
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let b : ℕ → ℂ := fun k ↦ a (m + k)
    have hb : ∀ k : ℕ, ‖b k‖ ≤ B := fun k ↦ hB (m + k)
    have hb_zero : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → (∑' k : ℕ, b k * (t : ℂ) ^ k) = 0 := by
      intro t ht
      have hsumm_a : Summable fun n : ℕ ↦ a n * (t : ℂ) ^ n := by
        refine Summable.of_norm_bounded ((summable_geometric_of_lt_one ht.1.le ht.2).mul_left B)
          fun n ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
        exact mul_le_mul_of_nonneg_right (hB n) (pow_nonneg ht.1.le _)
      have hsplit := hsumm_a.sum_add_tsum_nat_add m
      have hhead : ∑ i ∈ Finset.range m, a i * (t : ℂ) ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hzero t ht, hhead, zero_add] at hsplit
      have hfactor : (∑' k : ℕ, a (k + m) * (t : ℂ) ^ (k + m)) =
          (t : ℂ) ^ m * ∑' k : ℕ, b k * (t : ℂ) ^ k := by
        rw [← tsum_mul_left]
        congr 1; funext k
        dsimp only [b]
        rw [Nat.add_comm m k, pow_add]; ring
      rw [hfactor] at hsplit
      have ht_ne : (t : ℂ) ^ m ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr ht.1.ne')
      exact (mul_eq_zero.mp hsplit).resolve_left ht_ne
    simpa [b] using hbase b hb hb_zero

/-- **Theorem 2.2, Part 2**:
For any lacunary sequence $\Lambda = \{\lambda_n\} \subset \mathbb{N}$, the lacunary series
$g(z) = \sum_{n=0}^\infty z^{\lambda_n}$ does not belong to $H^2(\mathbb{D})$: no element of
`TauCeti.HardySpace` agrees with `lacunarySeries Λ` on the open unit disk. -/
theorem lacunarySeries_not_represented_by_hardySpace {Λ : ℕ → ℕ} (hΛ : IsLacunaryNatSeq Λ) :
    ¬ ∃ f : TauCeti.HardySpace, Set.EqOn f.diskFunction (lacunarySeries Λ) (Metric.ball 0 1) := by
  classical
  rintro ⟨f, hfeq⟩
  let c : ℕ → ℂ := fun m ↦
    fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (m : ℤ)
  let d : ℕ → ℂ := fun m ↦ if m ∈ Set.range Λ then 1 else 0
  let a : ℕ → ℂ := fun m ↦ c m - d m
  have ha_bound : ∀ m : ℕ, ‖a m‖ ≤ ‖f‖ + 1 := fun m ↦ by
    have hc : ‖c m‖ ≤ ‖f‖ := f.norm_fourierCoeff_le m
    have hd : ‖d m‖ ≤ 1 := by
      dsimp only [d]; split_ifs <;> simp
    calc ‖c m - d m‖ ≤ ‖c m‖ + ‖d m‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + 1 := add_le_add hc hd
  have ha_zero_on : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → (∑' m : ℕ, a m * (t : ℂ) ^ m) = 0 := by
    intro t ht
    have hnorm_t : ‖(t : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2
    have hz : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hnorm_t
    have hsumm_c : Summable fun m : ℕ ↦ c m * (t : ℂ) ^ m :=
      (f.hasSum_diskFunction hnorm_t).summable
    have hsumm_d : Summable fun m : ℕ ↦ d m * (t : ℂ) ^ m := by
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one ht.1.le ht.2) fun m ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      have hd : ‖d m‖ ≤ 1 := by dsimp only [d]; split_ifs <;> simp
      calc ‖d m‖ * t ^ m ≤ 1 * t ^ m := mul_le_mul_of_nonneg_right hd (pow_nonneg ht.1.le _)
        _ = t ^ m := one_mul _
    have htsum_d : (∑' m : ℕ, d m * (t : ℂ) ^ m) = lacunarySeries Λ (t : ℂ) := by
      rw [lacunarySeries_def,
        ← hΛ.strictMono.injective.tsum_eq (f := fun m : ℕ ↦ d m * (t : ℂ) ^ m) fun m hm ↦ by
          rw [Function.mem_support] at hm
          dsimp only [d] at hm
          split_ifs at hm with hmem
          · exact hmem
          · exact False.elim (hm (zero_mul _))]
      refine tsum_congr fun n ↦ ?_
      have hmem : Λ n ∈ Set.range Λ := ⟨n, rfl⟩
      dsimp only [d]
      simp [hmem]
    have hsub_eq : (∑' m : ℕ, a m * (t : ℂ) ^ m) =
        (∑' m : ℕ, c m * (t : ℂ) ^ m) - ∑' m : ℕ, d m * (t : ℂ) ^ m := by
      have heq : (fun m : ℕ ↦ a m * (t : ℂ) ^ m) =
          fun m : ℕ ↦ c m * (t : ℂ) ^ m - d m * (t : ℂ) ^ m := by
        ext m; dsimp only [a]; ring
      rw [heq]
      exact hsumm_c.tsum_sub hsumm_d
    have hdf_t : (∑' m : ℕ, c m * (t : ℂ) ^ m) = f.diskFunction (t : ℂ) :=
      (f.hasSum_diskFunction hnorm_t).tsum_eq
    have hfeq_t : f.diskFunction (t : ℂ) = lacunarySeries Λ (t : ℂ) := hfeq hz
    rw [hsub_eq, hdf_t, htsum_d, hfeq_t, sub_self]
  have ha_all_zero := tsum_coeff_eq_zero_of_eq_zero_on_Ioo (by positivity) ha_bound ha_zero_on
  have hc_one : ∀ n : ℕ, c (Λ n) = 1 := fun n ↦ by
    have h0 := ha_all_zero (Λ n)
    have hd_one : d (Λ n) = 1 := by simp [d]
    dsimp only [a] at h0
    rw [hd_one, sub_eq_zero] at h0
    exact h0
  obtain ⟨hsumm_sq, _⟩ := hardySpace_summable_and_norm_sq f
  have hlim_zero : Tendsto (fun n : ℕ ↦ ‖c (Λ n)‖ ^ 2) atTop (𝓝 0) :=
    hsumm_sq.tendsto_atTop_zero.comp hΛ.strictMono.tendsto_atTop
  have hlim_one : Tendsto (fun n : ℕ ↦ ‖c (Λ n)‖ ^ 2) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n ↦ by simp [hc_one n]
  exact zero_ne_one (tendsto_nhds_unique hlim_zero hlim_one)

private def prodSplitEquiv : (ℕ ⊕ (ℕ × ℕ)) ⊕ (ℕ × ℕ) ≃ ℕ × ℕ where
  toFun
    | Sum.inl (Sum.inl n) => (n, n)
    | Sum.inl (Sum.inr (n, j)) => (n, n + (j + 1))
    | Sum.inr (n, j) => (n + (j + 1), n)
  invFun p :=
    if p.1 = p.2 then Sum.inl (Sum.inl p.1)
    else if p.1 < p.2 then Sum.inl (Sum.inr (p.1, p.2 - p.1 - 1))
    else Sum.inr (p.2, p.1 - p.2 - 1)
  left_inv
    | Sum.inl (Sum.inl n) => by simp
    | Sum.inl (Sum.inr (n, j)) => by
      dsimp only
      split_ifs <;> simp_all
    | Sum.inr (n, j) => by
      dsimp only
      split_ifs <;> simp_all
  right_inv
    | (n, k) => by
      dsimp only
      split_ifs with heq hlt
      · simp [heq]
      · simp only [Prod.mk.injEq, true_and]
        omega
      · simp only [Prod.mk.injEq, and_true]
        omega

private lemma lacunary_double_series_summable {Λ : ℕ → ℕ} (hΛ : IsLacunaryNatSeq Λ) :
    Summable fun p : ℕ × ℕ ↦ (1 : ℝ) / ((Λ p.1 : ℝ) + (Λ p.2 : ℝ)) := by
  have hmuntz := hΛ.isMuntzSequence
  obtain ⟨q, hq1, hq⟩ := hΛ.2
  have hq0 : 0 < q := by linarith
  have hqinv : 0 ≤ q⁻¹ := inv_nonneg.mpr hq0.le
  have hdiag : Summable fun n : ℕ ↦ (1 : ℝ) / ((Λ n : ℝ) + (Λ n : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hmuntz.2.2
    have hpos : (0 : ℝ) < (Λ n : ℝ) := Nat.cast_pos.mpr (hΛ.pos n)
    exact div_le_div_of_nonneg_left zero_le_one hpos (by linarith)
  have hupper_pair : Summable fun p : ℕ × ℕ ↦
      (1 : ℝ) / ((Λ p.1 : ℝ) + (Λ (p.1 + (p.2 + 1)) : ℝ)) := by
    have hprod : Summable fun p : ℕ × ℕ ↦
        ((1 : ℝ) / (Λ p.1 : ℝ)) * (q⁻¹ ^ (p.2 + 1)) :=
      Summable.mul_of_nonneg hmuntz.2.2
        ((summable_geometric_of_lt_one hqinv (inv_lt_one_of_one_lt₀ hq1)).comp_injective
          (add_left_injective 1))
        (fun _ ↦ by positivity) (fun _ ↦ pow_nonneg hqinv _)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hprod
    have hpos1 : (0 : ℝ) < (Λ p.1 : ℝ) := Nat.cast_pos.mpr (hΛ.pos p.1)
    have hgeom : q ^ (p.2 + 1) * (Λ p.1 : ℝ) ≤ (Λ (p.1 + (p.2 + 1)) : ℝ) :=
      geom_lower_bound_of_lacunary hq1 hq p.1 (p.2 + 1)
    have hden : 0 < q ^ (p.2 + 1) * (Λ p.1 : ℝ) := by positivity
    calc (1 : ℝ) / ((Λ p.1 : ℝ) + (Λ (p.1 + (p.2 + 1)) : ℝ))
        ≤ 1 / (q ^ (p.2 + 1) * (Λ p.1 : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one hden (by linarith)
      _ = ((1 : ℝ) / (Λ p.1 : ℝ)) * (q⁻¹ ^ (p.2 + 1)) := by
          rw [inv_pow]
          field_simp [hpos1.ne', (pow_pos hq0 (p.2 + 1)).ne']
  have hlower_pair : Summable fun p : ℕ × ℕ ↦
      (1 : ℝ) / ((Λ (p.1 + (p.2 + 1)) : ℝ) + (Λ p.1 : ℝ)) := by
    refine hupper_pair.congr fun p ↦ ?_
    ring
  have hsum_elim_1 : Summable
      (Sum.elim
        (fun n : ℕ ↦ (1 : ℝ) / ((Λ n : ℝ) + (Λ n : ℝ)))
        (fun p : ℕ × ℕ ↦ (1 : ℝ) / ((Λ p.1 : ℝ) + (Λ (p.1 + (p.2 + 1)) : ℝ)))) := by
    have h1 : Summable
        (Sum.elim (fun n : ℕ ↦ (1 : ℝ) / ((Λ n : ℝ) + (Λ n : ℝ))) (0 : ℕ × ℕ → ℝ)) := by
      rw [← (Function.Injective.summable_iff Sum.inl_injective fun x hx ↦ ?_)]
      · exact hdiag
      · rcases x with n | p
        · exact False.elim (hx ⟨n, rfl⟩)
        · rfl
    have h2 : Summable
        (Sum.elim (0 : ℕ → ℝ)
          (fun p : ℕ × ℕ ↦ (1 : ℝ) / ((Λ p.1 : ℝ) + (Λ (p.1 + (p.2 + 1)) : ℝ)))) := by
      rw [← (Function.Injective.summable_iff Sum.inr_injective fun x hx ↦ ?_)]
      · exact hupper_pair
      · rcases x with n | p
        · rfl
        · exact False.elim (hx ⟨p, rfl⟩)
    refine (h1.add h2).congr fun x ↦ ?_
    rcases x with n | p <;> simp
  have hsum_elim : Summable
      (Sum.elim
        (Sum.elim
          (fun n : ℕ ↦ (1 : ℝ) / ((Λ n : ℝ) + (Λ n : ℝ)))
          (fun p : ℕ × ℕ ↦ (1 : ℝ) / ((Λ p.1 : ℝ) + (Λ (p.1 + (p.2 + 1)) : ℝ))))
        (fun p : ℕ × ℕ ↦ (1 : ℝ) / ((Λ (p.1 + (p.2 + 1)) : ℝ) + (Λ p.1 : ℝ)))) := by
    have h1 : Summable
        (Sum.elim
          (Sum.elim
            (fun n : ℕ ↦ (1 : ℝ) / ((Λ n : ℝ) + (Λ n : ℝ)))
            (fun p : ℕ × ℕ ↦ (1 : ℝ) / ((Λ p.1 : ℝ) + (Λ (p.1 + (p.2 + 1)) : ℝ))))
          (0 : ℕ × ℕ → ℝ)) := by
      rw [← (Function.Injective.summable_iff Sum.inl_injective fun x hx ↦ ?_)]
      · exact hsum_elim_1
      · rcases x with a | b
        · exact False.elim (hx ⟨a, rfl⟩)
        · rfl
    have h2 : Summable
        (Sum.elim (0 : ℕ ⊕ (ℕ × ℕ) → ℝ)
          (fun p : ℕ × ℕ ↦ (1 : ℝ) / ((Λ (p.1 + (p.2 + 1)) : ℝ) + (Λ p.1 : ℝ)))) := by
      rw [← (Function.Injective.summable_iff Sum.inr_injective fun x hx ↦ ?_)]
      · exact hlower_pair
      · rcases x with a | b
        · rfl
        · exact False.elim (hx ⟨b, rfl⟩)
    refine (h1.add h2).congr fun x ↦ ?_
    rcases x with a | b <;> simp
  have hsum_all : Summable
      ((fun p : ℕ × ℕ ↦ (1 : ℝ) / ((Λ p.1 : ℝ) + (Λ p.2 : ℝ))) ∘ prodSplitEquiv) := by
    refine hsum_elim.congr fun x ↦ ?_
    rcases x with (n | ⟨n, j⟩) | ⟨n, j⟩ <;> rfl
  exact prodSplitEquiv.summable_iff.mp hsum_all

private lemma lacunarySeries_partialSum_integral_le
    {Λ : ℕ → ℕ} (hΛ : IsLacunaryNatSeq Λ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∫ t in (0 : ℝ)..ρ, ‖∑ n ∈ Finset.range N, (t : ℂ) ^ Λ n‖ ^ 2 ≤
      ∑' p : ℕ × ℕ, (1 : ℝ) / ((Λ p.1 : ℝ) + (Λ p.2 : ℝ)) := by
  have hnorm_sq : ∀ t : ℝ,
      ‖∑ n ∈ Finset.range N, (t : ℂ) ^ Λ n‖ ^ 2 =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, t ^ (Λ n + Λ k) := by
    intro t
    have hre_sum : (∑ n ∈ Finset.range N, (t : ℂ) ^ Λ n) =
        ((∑ n ∈ Finset.range N, t ^ Λ n : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hre_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_add]
  have hint_expand :
      ∫ t in (0 : ℝ)..ρ, ‖∑ n ∈ Finset.range N, (t : ℂ) ^ Λ n‖ ^ 2 =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
        ρ ^ (Λ n + Λ k + 1) / ((Λ n + Λ k + 1 : ℕ) : ℝ) := by
    simp_rw [hnorm_sq]
    rw [integral_finset_sum_local (Finset.range N)
      (fun n t ↦ ∑ k ∈ Finset.range N, t ^ (Λ n + Λ k))
      fun n _ ↦ continuous_finset_sum_local (Finset.range N)
        (fun k t ↦ t ^ (Λ n + Λ k))
        fun k _ ↦ continuous_pow _]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_finset_sum_local (Finset.range N)
      (fun k t ↦ t ^ (Λ n + Λ k))
      fun k _ ↦ continuous_pow _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    rfl
  rw [hint_expand]
  let S_fin : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N
  have hsum_prod : (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
        ρ ^ (Λ n + Λ k + 1) / ((Λ n + Λ k + 1 : ℕ) : ℝ)) =
      ∑ p ∈ S_fin, ρ ^ (Λ p.1 + Λ p.2 + 1) / ((Λ p.1 + Λ p.2 + 1 : ℕ) : ℝ) := by
    dsimp only [S_fin]
    rw [Finset.sum_product]
  rw [hsum_prod]
  calc ∑ p ∈ S_fin, ρ ^ (Λ p.1 + Λ p.2 + 1) / ((Λ p.1 + Λ p.2 + 1 : ℕ) : ℝ)
      ≤ ∑ p ∈ S_fin, (1 : ℝ) / ((Λ p.1 : ℝ) + (Λ p.2 : ℝ)) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hpos1 : (0 : ℝ) < (Λ p.1 : ℝ) := Nat.cast_pos.mpr (hΛ.pos p.1)
        have hpos2 : (0 : ℝ) < (Λ p.2 : ℝ) := Nat.cast_pos.mpr (hΛ.pos p.2)
        have hpow : ρ ^ (Λ p.1 + Λ p.2 + 1) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
        have hden : (Λ p.1 : ℝ) + (Λ p.2 : ℝ) ≤ ((Λ p.1 + Λ p.2 + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        calc ρ ^ (Λ p.1 + Λ p.2 + 1) / ((Λ p.1 + Λ p.2 + 1 : ℕ) : ℝ)
            ≤ 1 / ((Λ p.1 + Λ p.2 + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hpow (by positivity)
          _ ≤ 1 / ((Λ p.1 : ℝ) + (Λ p.2 : ℝ)) :=
              div_le_div_of_nonneg_left zero_le_one (by linarith) hden
    _ ≤ ∑' p : ℕ × ℕ, (1 : ℝ) / ((Λ p.1 : ℝ) + (Λ p.2 : ℝ)) :=
        (lacunary_double_series_summable hΛ).sum_le_tsum S_fin fun _ _ ↦ by positivity

private lemma lacunarySeries_integral_Ioc_le
    {Λ : ℕ → ℕ} (hΛ : IsLacunaryNatSeq Λ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ t in (0 : ℝ)..ρ, ‖lacunarySeries Λ (t : ℂ)‖ ^ 2 ≤
      ∑' p : ℕ × ℕ, (1 : ℝ) / ((Λ p.1 : ℝ) + (Λ p.2 : ℝ)) := by
  let S : ℕ → ℝ → ℂ := fun N t ↦ ∑ n ∈ Finset.range N, (t : ℂ) ^ Λ n
  have hmaps : Set.MapsTo (fun t : ℝ ↦ (t : ℂ)) (Set.Icc 0 ρ) (Metric.closedBall (0 : ℂ) ρ) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact ht.2
  have hunif : TendstoUniformlyOn S (fun t : ℝ ↦ lacunarySeries Λ (t : ℂ)) atTop (Set.Icc 0 ρ) := by
    have hu := lacunarySeries_partialSum_tendstoUniformlyOn hΛ.strictMono hρ0 hρ1
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with N hN t ht
    exact hN _ (hmaps ht)
  have hcont : ContinuousOn (fun t : ℝ ↦ lacunarySeries Λ (t : ℂ)) (Set.Icc 0 ρ) :=
    hunif.continuousOn ((Eventually.of_forall fun N ↦
      (continuous_finset_sum_local _ _ fun n _ ↦
        Complex.continuous_ofReal.pow (Λ n)).continuousOn).frequently)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let K : ℝ := max B 0 + 1
  have hK : 0 < K := by positivity
  have hunif_sq : TendstoUniformlyOn (fun N t ↦ ‖S N t‖ ^ 2)
      (fun t ↦ ‖lacunarySeries Λ (t : ℂ)‖ ^ 2) atTop (Set.Icc 0 ρ) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    have hδ : 0 < min 1 (ε / (2 * K)) := lt_min zero_lt_one (div_pos hε (by positivity))
    filter_upwards [hunif (min 1 (ε / (2 * K))) hδ] with N hN t ht
    have hdist : dist (lacunarySeries Λ (t : ℂ)) (S N t) < min 1 (ε / (2 * K)) := hN t ht
    rw [Real.dist_eq, sq_sub_sq, abs_mul]
    have hsub : |‖lacunarySeries Λ (t : ℂ)‖ - ‖S N t‖| ≤
        dist (lacunarySeries Λ (t : ℂ)) (S N t) := by
      rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _
    have hgt : ‖lacunarySeries Λ (t : ℂ)‖ ≤ max B 0 := (hB t ht).trans (le_max_left _ _)
    have hsn : ‖S N t‖ ≤ max B 0 + 1 := by
      have h1 : ‖S N t‖ - ‖lacunarySeries Λ (t : ℂ)‖ ≤
          dist (lacunarySeries Λ (t : ℂ)) (S N t) := by
        rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le _ _
      linarith [lt_of_lt_of_le hdist (min_le_left _ _)]
    have hadd : |‖lacunarySeries Λ (t : ℂ)‖ + ‖S N t‖| ≤ 2 * K := by
      rw [abs_of_nonneg (by positivity)]
      dsimp only [K]; linarith
    have hsub_lt : |‖lacunarySeries Λ (t : ℂ)‖ - ‖S N t‖| < ε / (2 * K) :=
      hsub.trans_lt (lt_of_lt_of_le hdist (min_le_right _ _))
    calc |‖lacunarySeries Λ (t : ℂ)‖ + ‖S N t‖| * |‖lacunarySeries Λ (t : ℂ)‖ - ‖S N t‖|
        ≤ (2 * K) * |‖lacunarySeries Λ (t : ℂ)‖ - ‖S N t‖| :=
          mul_le_mul_of_nonneg_right hadd (abs_nonneg _)
      _ < (2 * K) * (ε / (2 * K)) := mul_lt_mul_of_pos_left hsub_lt (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hint_lim : Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..ρ, ‖S N t‖ ^ 2) atTop
      (𝓝 (∫ t in (0 : ℝ)..ρ, ‖lacunarySeries Λ (t : ℂ)‖ ^ 2)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendstoUniformlyOn_iff] at hunif_sq
    filter_upwards [hunif_sq (ε / (2 * ρ)) (div_pos hε (by positivity))] with N hN
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ ‖S N t‖ ^ 2) volume 0 ρ :=
      ((continuous_finset_sum_local _ _ fun n _ ↦
        Complex.continuous_ofReal.pow (Λ n)).norm.pow 2).intervalIntegrable 0 ρ
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ ‖lacunarySeries Λ (t : ℂ)‖ ^ 2) volume 0 ρ :=
      (hcont.norm.pow 2).intervalIntegrable_of_Icc hρ0.le
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hint1 hint2]
    have hbound : ‖∫ t in (0 : ℝ)..ρ, (‖S N t‖ ^ 2 - ‖lacunarySeries Λ (t : ℂ)‖ ^ 2)‖ ≤
        (ε / (2 * ρ)) * |ρ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [Set.uIoc_of_le hρ0.le] at ht
      have hlt := hN t ⟨ht.1.le, ht.2⟩
      rw [dist_comm, Real.dist_eq] at hlt
      exact hlt.le
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hρ0] at hbound
    calc |∫ t in (0 : ℝ)..ρ, (‖S N t‖ ^ 2 - ‖lacunarySeries Λ (t : ℂ)‖ ^ 2)|
        ≤ (ε / (2 * ρ)) * ρ := hbound
      _ = ε / 2 := by field_simp [hρ0.ne']
      _ < ε := half_lt_self hε
  refine le_of_tendsto hint_lim ?_
  exact Eventually.of_forall fun N ↦ lacunarySeries_partialSum_integral_le hΛ hρ0 hρ1 N

/-- **Theorem 2.2, Part 3**:
For any lacunary sequence $\Lambda = \{\lambda_n\} \subset \mathbb{N}$, the restriction
$t \mapsto g(t)$ of $g(z) = \sum_{n=0}^\infty z^{\lambda_n}$ belongs to $L^2(0, 1)$. -/
theorem lacunarySeries_memLp {Λ : ℕ → ℕ} (hΛ : IsLacunaryNatSeq Λ) :
    MemLp (fun t : ℝ ↦ lacunarySeries Λ (t : ℂ)) 2 unitIntervalMeasure := by
  have hcont_Ioo : ContinuousOn (fun t : ℝ ↦ lacunarySeries Λ (t : ℂ)) (Set.Ioo (0 : ℝ) 1) := by
    refine (analyticOnNhd_lacunarySeries hΛ).continuousOn.comp
      Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ lacunarySeries Λ (t : ℂ)) unitIntervalMeasure :=
    hcont_Ioo.aestronglyMeasurable measurableSet_Ioo
  let ρ : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hρ0 : ∀ m : ℕ, 0 < ρ m := fun m ↦ by
    have hden : (0 : ℝ) < (m : ℝ) + 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hlt1 : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one hden]; linarith
    dsimp [ρ]; linarith
  have hρ1 : ∀ m : ℕ, ρ m < 1 := fun m ↦ by
    have hden : (0 : ℝ) < (m : ℝ) + 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := div_pos zero_lt_one hden
    dsimp [ρ]; linarith
  have hρ_mono : Monotone ρ := fun m n hmn ↦ by
    dsimp only [ρ]
    have hle : ((m : ℝ) + 2) ≤ ((n : ℝ) + 2) := by exact_mod_cast Nat.add_le_add_right hmn 2
    linarith [div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < (m : ℝ) + 2) hle]
  let g : ℕ → ℝ → ℝ≥0∞ := fun m ↦
    (Set.Ioo (0 : ℝ) (ρ m)).indicator (fun t ↦ ‖lacunarySeries Λ (t : ℂ)‖ₑ ^ 2)
  have h_aem : AEMeasurable (fun t : ℝ ↦ ‖lacunarySeries Λ (t : ℂ)‖ₑ ^ 2)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hmeas.eNorm.pow_const 2
  have hg_aem : ∀ m : ℕ, AEMeasurable (g m) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    fun m ↦ h_aem.indicator measurableSet_Ioo
  have hg_mono : Monotone g := fun m n hmn t ↦
    Set.indicator_le_indicator_of_subset (Set.Ioo_subset_Ioo_right (hρ_mono hmn))
      (fun _ ↦ zero_le) t
  have hsup_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (⨆ m : ℕ, g m t) = ‖lacunarySeries Λ (t : ℂ)‖ₑ ^ 2 := by
    intro t ht
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - t))
    have ht_lt : t < ρ m := by
      dsimp only [ρ]
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hm2 : 1 / (1 - t) < (m : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ h1t] at hm2
      have hdiv : 1 / ((m : ℝ) + 2) < 1 - t := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    refine le_antisymm (iSup_le fun k ↦ Set.indicator_le_self _ _ t) ?_
    have hmem_m : t ∈ Set.Ioo (0 : ℝ) (ρ m) := ⟨ht.1, ht_lt⟩
    calc ‖lacunarySeries Λ (t : ℂ)‖ₑ ^ 2
        = (Set.Ioo (0 : ℝ) (ρ m)).indicator
            (fun s ↦ ‖lacunarySeries Λ (s : ℂ)‖ₑ ^ 2) t :=
          (Set.indicator_of_mem hmem_m (fun s ↦ ‖lacunarySeries Λ (s : ℂ)‖ₑ ^ 2)).symm
      _ ≤ ⨆ k : ℕ, g k t := le_iSup (fun k ↦ g k t) m
  have hae_sup : (fun t : ℝ ↦ ‖lacunarySeries Λ (t : ℂ)‖ₑ ^ 2)
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun t : ℝ ↦ ⨆ m : ℕ, g m t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hsup_eq t ht).symm
  let S : ℝ := ∑' p : ℕ × ℕ, (1 : ℝ) / ((Λ p.1 : ℝ) + (Λ p.2 : ℝ))
  have hlint_le : (∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖lacunarySeries Λ (t : ℂ)‖ₑ ^ 2) ≤
      ENNReal.ofReal S := by
    rw [lintegral_congr_ae hae_sup,
      lintegral_iSup' hg_aem (Eventually.of_forall fun t m n hmn ↦ hg_mono hmn t)]
    refine iSup_le fun m ↦ ?_
    have hset_eq : (∫⁻ t in Set.Ioo (0 : ℝ) 1, g m t) =
        ∫⁻ t in Set.Ioo (0 : ℝ) (ρ m), ‖lacunarySeries Λ (t : ℂ)‖ₑ ^ 2 := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t ↦ ?_
      by_cases htm : t ∈ Set.Ioo (0 : ℝ) (ρ m)
      · have ht1 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨htm.1, htm.2.trans (hρ1 m)⟩
        simp [g, htm, ht1]
      · simp [g, htm]
    rw [hset_eq]
    have hcont_m : ContinuousOn (fun t : ℝ ↦ ‖lacunarySeries Λ (t : ℂ)‖ ^ 2) (Set.Icc 0 (ρ m)) := by
      refine ContinuousOn.pow (Continuous.comp_continuousOn continuous_norm ?_) 2
      refine (analyticOnNhd_lacunarySeries hΛ).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2.trans_lt (hρ1 m)
    have hint_m : IntegrableOn (fun t : ℝ ↦ ‖lacunarySeries Λ (t : ℂ)‖ ^ 2)
        (Set.Ioo 0 (ρ m)) volume :=
      (hcont_m.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hofReal : (∫⁻ t in Set.Ioo (0 : ℝ) (ρ m), ‖lacunarySeries Λ (t : ℂ)‖ₑ ^ 2) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..(ρ m), ‖lacunarySeries Λ (t : ℂ)‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le (hρ0 m).le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ofReal_integral_eq_lintegral_ofReal hint_m (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hofReal]
    exact ENNReal.ofReal_le_ofReal (lacunarySeries_integral_Ioc_le hΛ (hρ0 m) (hρ1 m))
  have hnorm_mem : MemLp (fun t : ℝ ↦ ‖lacunarySeries Λ (t : ℂ)‖) 2 unitIntervalMeasure := by
    refine (memLp_two_iff_integrable_sq hmeas.norm).mpr ⟨hmeas.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_def, unitIntervalMeasure_def]
    have h_eq : (∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖‖lacunarySeries Λ (t : ℂ)‖ ^ 2‖ₑ) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖lacunarySeries Λ (t : ℂ)‖ₑ ^ 2 := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ← ofReal_norm,
        ENNReal.ofReal_pow (norm_nonneg _)]
    rw [h_eq]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  exact (memLp_norm_iff hmeas).mp hnorm_mem

/-- **Theorem 2.2, Part 4**:
For any lacunary sequence $\Lambda = \{\lambda_n\} \subset \mathbb{N}$, the restriction of
$g(z) = \sum_{n=0}^\infty z^{\lambda_n}$ to $(0, 1)$ belongs to the closed span
$\overline{M_\Lambda}$ in $L^2(0, 1)$. -/
theorem lacunarySeries_mem_muntzClosedSpanSeq {Λ : ℕ → ℕ} (hΛ : IsLacunaryNatSeq Λ) :
    (lacunarySeries_memLp hΛ).toLp (fun t : ℝ ↦ lacunarySeries Λ (t : ℂ)) ∈
      muntzClosedSpanSeq Λ := by
  have hconv : TendstoLocallyUniformlyOn
      (fun N : ℕ ↦ fun t : ℝ ↦ ∑ n ∈ Finset.range N, (1 : ℂ) * (t : ℂ) ^ Λ n)
      (fun t : ℝ ↦ lacunarySeries Λ (t : ℂ)) atTop (Set.Ico (0 : ℝ) 1) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    let ρ : ℝ := (x + 1) / 2
    have hρ0 : 0 < ρ := by dsimp [ρ]; linarith [hx.1]
    have hρ1 : ρ < 1 := by dsimp [ρ]; linarith [hx.2]
    have hmaps : Set.MapsTo (fun t : ℝ ↦ (t : ℂ)) (Set.Icc 0 ρ) (Metric.closedBall (0 : ℂ) ρ) := by
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact ht.2
    have hunif : TendstoUniformlyOn
        (fun N : ℕ ↦ fun t : ℝ ↦ ∑ n ∈ Finset.range N, (t : ℂ) ^ Λ n)
        (fun t : ℝ ↦ lacunarySeries Λ (t : ℂ)) atTop (Set.Icc 0 ρ) := by
      have hu := lacunarySeries_partialSum_tendstoUniformlyOn hΛ.strictMono hρ0 hρ1
      rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
      intro δ hδ
      filter_upwards [hu δ hδ] with N hN t ht
      exact hN _ (hmaps ht)
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    have hxρ : x < ρ := by change x < (x + 1) / 2; linarith [hx.2]
    refine ⟨Set.Ico 0 1 ∩ Set.Iio ρ, ?_, ?_⟩
    · exact inter_mem_nhdsWithin (Set.Ico 0 1) (Iio_mem_nhds hxρ)
    · filter_upwards [hunif ε hε] with N hN t ht
      simpa using hN t ⟨ht.1.1, ht.2.le⟩
  exact mem_muntzClosedSpanSeq_of_tendstoLocallyUniformlyOn
    (lacunarySeries_memLp hΛ) hconv

/-- **Theorem 2.2, Part 5**:
For any lacunary sequence $\Lambda = \{\lambda_n\} \subset \mathbb{N}$, the lacunary series
$g(z) = \sum_{n=0}^\infty z^{\lambda_n}$ belongs to the analytic Müntz space
$\overline{M_\Lambda}(\mathbb{D})$. -/
theorem lacunarySeries_mem_muntzAnalyticSpace {Λ : ℕ → ℕ} (hΛ : IsLacunaryNatSeq Λ) :
    lacunarySeries Λ ∈ muntzAnalyticSpace Λ :=
  ⟨analyticOnNhd_lacunarySeries hΛ, lacunarySeries_memLp hΛ,
    lacunarySeries_mem_muntzClosedSpanSeq hΛ⟩

end Papers.arxiv_2606_01105

end
