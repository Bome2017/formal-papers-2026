module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28503.CorrectionTail

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Full Potential Decompositions and $L^1$ Convergence

This module formalizes the full-line and periodic renormalized relative potentials $\Phi$ and
$\Phi_N$, the almost-sure
continuity and symmetric label-sum convergence, and the $L^1$ convergence
of the relative potential field on $[-R, R]^2$ in Section 4.2 of Yan Ru Pei, "Uniform
displacement bounds
and Gibbs limits for periodic one-dimensional Riesz gases" (`arXiv:2609.28503v1`), under standard
Lean axioms.

## Main declarations

- `fullLinePotential`, `fullLinePotential_def`: full-line renormalized relative potential $\Phi$.
- `fullPeriodicPotential`, `fullPeriodicPotential_def`, `fullPeriodicPotential_eq`: periodic
  relative potential $\Phi_N$ and its period-one plus correction decomposition.
- `ae_summable_rectSupNorm_corrLine`, `summable_integral_rectSupNorm_corrLine_and_integrable_tsum`,
  `summable_corrLine_of_rectSupNorm`, `continuousOn_tsum_corrLine`,
  `continuousOn_fullLinePotential_of_summable`, `continuous_fullLinePotential_of_summable`:
  almost-sure and expected-uniform-norm summability and continuity of $\Phi$.
- `tendsto_rectSupNorm_corrLine_tail_of_summable`,
  `tendsto_rectSupNorm_symmetric_label_sum_of_summable`,
  `tendsto_integral_rectSupNorm_corrLine_tail`: symmetric label-sum and $L^1$ tail convergence.
- `integrable_sq_and_bound_of_ae_tendsto`, `tendsto_integral_rectSupNorm_fullPotential`:
  Fatou second-moment preservation and full-field $L^1$ convergence.
-/

public section

namespace Papers.arxiv_2609_28503

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Interval

/-! ### 5. Full potential decompositions and $L^1$ convergence -/

/-- Full-line renormalized relative potential
$\Phi(x, x') = g_1(x - U) - g_1(x' - U) + \sum_{j \in \mathbb{Z}} D_j(x, x')$. -/
noncomputable def fullLinePotential (a U : ℝ) (q : ℤ → ℝ) (x x' : ℝ) : ℝ :=
  periodicKernel a 1 (x - U) - periodicKernel a 1 (x' - U) +
    ∑' j : ℤ, corrLine a ((j : ℝ) + U) (q j) x x'

theorem fullLinePotential_def (a U : ℝ) (q : ℤ → ℝ) (x x' : ℝ) :
    fullLinePotential a U q x x' =
      periodicKernel a 1 (x - U) - periodicKernel a 1 (x' - U) +
        ∑' j : ℤ, corrLine a ((j : ℝ) + U) (q j) x x' := by
  rfl

/-- Periodic relative potential
$\Phi_N(x, x') = \sum_{j \in I_N} \delta_N(x, x'; j + U + q_j)$. -/
noncomputable def fullPeriodicPotential (a : ℝ) (N : ℕ) (U : ℝ) (q : ℤ → ℝ) (x x' : ℝ) : ℝ :=
  ∑ j ∈ centeredBlock N, deltaPeriodic a N x x' ((j : ℝ) + U + q j)

theorem fullPeriodicPotential_def (a : ℝ) (N : ℕ) (U : ℝ) (q : ℤ → ℝ) (x x' : ℝ) :
    fullPeriodicPotential a N U q x x' =
      ∑ j ∈ centeredBlock N, deltaPeriodic a N x x' ((j : ℝ) + U + q j) := by
  rfl

/-- Exact period-one + correction decomposition. -/
theorem fullPeriodicPotential_eq {a : ℝ} (ha0 : 0 < a) {N : ℕ} (hN : 1 ≤ N)
    (U : ℝ) (q : ℤ → ℝ) (x x' : ℝ) :
    fullPeriodicPotential a N U q x x' =
      periodicKernel a 1 (x - U) - periodicKernel a 1 (x' - U) +
        ∑ j ∈ centeredBlock N, corrPeriodic a N ((j : ℝ) + U) (q j) x x' := by
  rw [fullPeriodicPotential_def]
  have hsplit : ∀ j : ℤ, deltaPeriodic a N x x' ((j : ℝ) + U + q j) =
      deltaPeriodic a N x x' ((j : ℝ) + U) + corrPeriodic a N ((j : ℝ) + U) (q j) x x' :=
    fun j ↦ by rw [corrPeriodic_def]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, deltaPeriodic_def, show ∀ j : ℤ,
    periodicKernel a N (x - ((j : ℝ) + U)) - periodicKernel a N (x' - ((j : ℝ) + U)) =
      periodicKernel a N (x - (j : ℝ) - U) - periodicKernel a N (x' - (j : ℝ) - U) from
    fun j ↦ by congr 2 <;> ring]
  rw [centeredBlock_def, referenceLattice_periodic_sum ha0 hN (-((N : ℤ) / 2)) U x x']

theorem ae_summable_rectSupNorm_corrLine {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {a K : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hK : 0 ≤ K)
    {U : Ω → ℝ} (hU : Measurable U) (hU_mem : ∀ ω, U ω ∈ Icc 0 1)
    {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) ℙ)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂ℙ ≤ K) :
    ∀ᵐ ω ∂ℙ, ∀ R : ℝ, 0 ≤ R →
      Summable fun j : ℤ ↦ rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) := by
  have hae_nat : ∀ᵐ ω ∂ℙ, ∀ n : ℕ,
      Summable fun j : ℤ ↦ rectSupNorm (n : ℝ) (corrLine a ((j : ℝ) + U ω) (q j ω)) :=
    ae_all_iff.mpr fun n ↦
      ae_summable_rectSupNorm_corrLine_of_M ha0 ha1 (Nat.cast_nonneg n) hK
        (show 16 * ((n : ℝ) + 2) ≤ ((16 * (n + 2) : ℕ) : ℝ) by push_cast; linarith)
        hU hU_mem hq hq_sq hq_bd
  filter_upwards [hae_nat] with ω hω R _
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact (hω n).of_nonneg_of_le (fun j ↦ rectSupNorm_nonneg _ _) fun j ↦
    rectSupNorm_mono_radius hn (continuous_corrLine ha0 _ _).continuousOn

/-- Absolute convergence of the full-line correction series in expected uniform norm:
$\sum_{j \in \mathbb{Z}} \mathbb{E}\|D_j\|_R < \infty$,
$\sum_{j \in \mathbb{Z}} \|D_j\|_R \in L^1(\mathbb{P})$, and
$\sum_{j \in \mathbb{Z}} \mathbb{E}\|D_j\|_R = \mathbb{E}\sum_{j \in \mathbb{Z}} \|D_j\|_R$. -/
theorem summable_integral_rectSupNorm_corrLine_and_integrable_tsum
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {a R K : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R) (hK : 0 ≤ K)
    {U : Ω → ℝ} (hU : Measurable U) (hU_mem : ∀ ω, U ω ∈ Icc 0 1)
    {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) ℙ)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂ℙ ≤ K) :
    Summable (fun j : ℤ ↦ ∫ ω, rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) ∂ℙ) ∧
      Integrable (fun ω ↦ ∑' j : ℤ, rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω))) ℙ ∧
      ∑' j : ℤ, ∫ ω, rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) ∂ℙ =
        ∫ ω, (∑' j : ℤ, rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω))) ∂ℙ := by
  obtain ⟨M, hM⟩ := exists_nat_ge (16 * (R + 2))
  let s : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let G : ℤ → Ω → ℝ := fun j ω ↦ rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω))
  let F : ℤ → Ω → ℝ := fun j ω ↦ if (M : ℤ) < |j| then G j ω else 0
  have hG_int : ∀ j : ℤ, Integrable (G j) ℙ := fun j ↦
    (integrable_const (2 * (2 * R) ^ a)).mono'
      (measurable_corrLine_rectSupNorm ha0 hU hq j).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (rectSupNorm_nonneg R _)]
        exact rectSupNorm_corrLine_le ha0 ha1 hR _ _)
  have hpack := lineTail_enorm_and_majorant ha0 ha1 hR hK hM hU hU_mem hq hq_sq hq_bd
  have hF_nn : ∀ j ω, 0 ≤ F j ω := fun j ω ↦ by
    dsimp only [F]; split_ifs <;> [exact rectSupNorm_nonneg _ _; exact le_rfl]
  have hF_sum : Summable fun j : ℤ ↦ ∫ ω, F j ω ∂ℙ :=
    hpack.2.1.of_nonneg_of_le (fun j ↦ integral_nonneg fun ω ↦ hF_nn j ω) fun j ↦ (hpack.1 j).2
  have hmem_iff : ∀ j : ℤ, (M : ℤ) < |j| ↔ j ∉ s := fun j ↦ by
    simp only [s, Finset.mem_Icc, ← abs_le, not_le]
  have hG_sum : Summable fun j : ℤ ↦ ∫ ω, G j ω ∂ℙ := by
    refine hF_sum.congr_cofinite (Filter.eventually_cofinite.mpr ?_)
    refine (Finset.finite_toSet s).subset fun j hj ↦ ?_
    by_contra hnot
    apply hj
    have hjM : (M : ℤ) < |j| := (hmem_iff j).mpr hnot
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only [F]; exact ite_eq_left_iff.mpr fun h ↦ absurd hjM h)
  have htsum_compl : ∀ (f : ℤ → ℝ),
      (∑' j : ℤ, if (M : ℤ) < |j| then f j else 0) = ∑' j : ↑(↑s : Set ℤ)ᶜ, f j.1 := fun f ↦ by
    rw [tsum_subtype (↑s : Set ℤ)ᶜ f]
    congr 1; ext j
    simp only [Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe]
    by_cases h : (M : ℤ) < |j|
    · have hnot : j ∉ s := (hmem_iff j).mp h
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, ite_eq_left_iff.mpr fun hc ↦ absurd hnot hc]
    · have hmem : j ∈ s := not_not.mp fun hnot ↦ h ((hmem_iff j).mpr hnot)
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h, ite_eq_right_iff.mpr fun hc ↦ absurd hmem hc]
  have hae_split : (fun ω ↦ (∑ j ∈ s, G j ω) + ∑' j : ℤ, F j ω) =ᵐ[ℙ]
      fun ω ↦ ∑' j : ℤ, G j ω := by
    filter_upwards [ae_summable_rectSupNorm_corrLine_of_M ha0 ha1 hR hK hM hU hU_mem hq hq_sq
      hq_bd] with ω hω
    dsimp only [F]
    rw [htsum_compl (fun j ↦ G j ω), hω.sum_add_tsum_compl (s := s)]
  have hfin_int : Integrable (fun ω ↦ ∑ j ∈ s, G j ω) ℙ :=
    MeasureTheory.integrable_finsetSum s fun j _ ↦ hG_int j
  have htail_int : Integrable (fun ω ↦ ∑' j : ℤ, F j ω) ℙ :=
    integrable_lineCorrectionTail ha0 ha1 hR hK hM hU hU_mem hq hq_sq hq_bd
  have hG_tsum_int : Integrable (fun ω ↦ ∑' j : ℤ, G j ω) ℙ :=
    (hfin_int.add htail_int).congr hae_split
  refine ⟨hG_sum, hG_tsum_int, ?_⟩
  have htail_eq : ∫ ω, (∑' j : ℤ, F j ω) ∂ℙ = ∑' j : ℤ, ∫ ω, F j ω ∂ℙ :=
    integral_tsum (fun j ↦ (hpack.1 j).1.1)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpack.2.2.2)
  have hF_int_ite : ∀ j : ℤ, ∫ ω, F j ω ∂ℙ = if (M : ℤ) < |j| then ∫ ω, G j ω ∂ℙ else 0 :=
    fun j ↦ by
      by_cases hjM : (M : ℤ) < |j|
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjM h]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
          dsimp only [F]; exact ite_eq_left_iff.mpr fun h ↦ absurd hjM h)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjM]
        have h0 : ∀ ω, F j ω = 0 := fun ω ↦ by
          dsimp only [F]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hjM
        simp_rw [h0]
        exact integral_zero Ω ℝ
  have hRHS : ∫ ω, (∑' j : ℤ, G j ω) ∂ℙ =
      (∑ j ∈ s, ∫ ω, G j ω ∂ℙ) + ∑' j : ↑(↑s : Set ℤ)ᶜ, ∫ ω, G j.1 ω ∂ℙ := by
    rw [← integral_congr_ae hae_split, integral_add hfin_int htail_int,
      MeasureTheory.integral_finsetSum s fun j _ ↦ hG_int j, htail_eq]
    simp_rw [hF_int_ite]
    rw [htsum_compl (fun j ↦ ∫ ω, G j ω ∂ℙ)]
  rw [hRHS, hG_sum.sum_add_tsum_compl (s := s)]

theorem summable_corrLine_of_rectSupNorm {R : ℝ} {a U : ℝ} {q : ℤ → ℝ}
    (hq_sum : Summable fun j : ℤ ↦ rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)))
    {x x' : ℝ} (hx : x ∈ Icc (-R) R) (hx' : x' ∈ Icc (-R) R) (ha0 : 0 < a) :
    Summable fun j : ℤ ↦ corrLine a ((j : ℝ) + U) (q j) x x' :=
  .of_norm_bounded hq_sum fun j ↦ by
    rw [Real.norm_eq_abs]
    exact abs_le_rectSupNorm (continuous_corrLine ha0 _ _).continuousOn hx hx'

theorem continuousOn_tsum_corrLine {a : ℝ} (ha0 : 0 < a) {R : ℝ} (U : ℝ) (q : ℤ → ℝ)
    (hq_sum : Summable fun j : ℤ ↦ rectSupNorm R (corrLine a ((j : ℝ) + U) (q j))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∑' j : ℤ, corrLine a ((j : ℝ) + U) (q j) p.1 p.2)
      (Icc (-R) R ×ˢ Icc (-R) R) := by
  have hunif : TendstoUniformlyOn
      (fun (s : Finset ℤ) (p : ℝ × ℝ) ↦ ∑ j ∈ s, corrLine a ((j : ℝ) + U) (q j) p.1 p.2)
      (fun p : ℝ × ℝ ↦ ∑' j : ℤ, corrLine a ((j : ℝ) + U) (q j) p.1 p.2)
      atTop (Icc (-R) R ×ˢ Icc (-R) R) :=
    tendstoUniformlyOn_tsum hq_sum fun j p hp ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le_rectSupNorm (continuous_corrLine ha0 _ _).continuousOn hp.1 hp.2
  exact hunif.continuousOn (Eventually.of_forall fun s ↦
    (continuous_finsetSum s fun j _ ↦ continuous_corrLine ha0 _ _).continuousOn).frequently

theorem continuousOn_fullLinePotential_of_summable {a : ℝ} (ha0 : 0 < a) {R : ℝ} (U : ℝ)
    (q : ℤ → ℝ) (hq_sum : Summable fun j : ℤ ↦ rectSupNorm R (corrLine a ((j : ℝ) + U) (q j))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ fullLinePotential a U q p.1 p.2)
      (Icc (-R) R ×ˢ Icc (-R) R) := by
  simp_rw [fullLinePotential_def]
  have hper : Continuous fun p : ℝ × ℝ ↦
      periodicKernel a 1 (p.1 - U) - periodicKernel a 1 (p.2 - U) :=
    ((continuous_periodicKernel ha0 1).comp (continuous_fst.sub continuous_const)).sub
      ((continuous_periodicKernel ha0 1).comp (continuous_snd.sub continuous_const))
  exact hper.continuousOn.add (continuousOn_tsum_corrLine ha0 U q hq_sum)

theorem continuous_fullLinePotential_of_summable {a : ℝ} (ha0 : 0 < a) (U : ℝ) (q : ℤ → ℝ)
    (hq_sum : ∀ R : ℝ, 0 ≤ R →
      Summable fun j : ℤ ↦ rectSupNorm R (corrLine a ((j : ℝ) + U) (q j))) :
    Continuous fun p : ℝ × ℝ ↦ fullLinePotential a U q p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  set R := max |p.1| |p.2| + 1
  have hc := continuousOn_fullLinePotential_of_summable ha0 U q (hq_sum R (by positivity))
  have hmem : Icc (-R) R ×ˢ Icc (-R) R ∈ 𝓝 p := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod
      (Icc_mem_nhds_iff.mpr ⟨by linarith [le_max_left |p.1| |p.2|, neg_abs_le p.1],
        by linarith [le_max_left |p.1| |p.2|, le_abs_self p.1]⟩)
      (Icc_mem_nhds_iff.mpr ⟨by linarith [le_max_right |p.1| |p.2|, neg_abs_le p.2],
        by linarith [le_max_right |p.1| |p.2|, le_abs_self p.2]⟩)
  exact hc.continuousAt hmem

private lemma rectSupNorm_corrLine_tail_le_tsum_ite {a : ℝ} (ha0 : 0 < a) {R : ℝ}
    (U : ℝ) (q : ℤ → ℝ)
    (hq_sum : Summable fun j : ℤ ↦ rectSupNorm R (corrLine a ((j : ℝ) + U) (q j))) (m : ℕ) :
    rectSupNorm R (fun x x' ↦
      (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), corrLine a ((j : ℝ) + U) (q j) x x') -
        ∑' j : ℤ, corrLine a ((j : ℝ) + U) (q j) x x') ≤
      ∑' j : ℤ,
        if (m : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)) else 0 := by
  let s := Finset.Icc (-(m : ℤ)) (m : ℤ)
  have h1 := tsum_subtype (↑s : Set ℤ)ᶜ (fun j ↦ rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)))
  have htsum_eq : ∑' j : ℤ,
      (if (m : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)) else 0) =
      ∑' j : ↑(↑s : Set ℤ)ᶜ, rectSupNorm R (corrLine a ((j : ℝ) + U) (q j.1)) := by
    rw [h1]; congr 1; ext j
    simp only [Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe, s, Finset.mem_Icc]
    by_cases h : (m : ℤ) < |j|
    · have hnot : ¬ (-(m : ℤ) ≤ j ∧ j ≤ (m : ℤ)) := fun hc ↦ (abs_le.mpr hc).not_gt h
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, ite_eq_left_iff.mpr fun hc ↦ absurd hnot hc]
    · have hle : -(m : ℤ) ≤ j ∧ j ≤ (m : ℤ) := abs_le.mp (le_of_not_gt h)
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
        ite_eq_right_iff.mpr fun hc ↦ absurd hle hc]
  rw [htsum_eq]
  have hsub_bd : Summable fun j : ↑(↑s : Set ℤ)ᶜ ↦
      rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)) := hq_sum.subtype _
  refine rectSupNorm_le (tsum_nonneg fun _ ↦ rectSupNorm_nonneg _ _) fun x hx x' hx' ↦ ?_
  have hxs := summable_corrLine_of_rectSupNorm hq_sum hx hx' ha0
  have hdiff : ∑ j ∈ s, corrLine a ((j : ℝ) + U) (q j) x x' -
      ∑' j : ℤ, corrLine a ((j : ℝ) + U) (q j) x x' =
      -(∑' j : ↑(↑s : Set ℤ)ᶜ, corrLine a ((j : ℝ) + U) (q j) x x') := by
    have hsub := hxs.sum_add_tsum_compl (s := s); linarith
  rw [hdiff, abs_neg, ← Real.norm_eq_abs]
  have hnorm : Summable fun j : ↑(↑s : Set ℤ)ᶜ ↦ ‖corrLine a ((j : ℝ) + U) (q j) x x'‖ :=
    (hxs.norm.subtype _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ le_rfl)
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun j ↦ by
    rw [Real.norm_eq_abs]
    exact abs_le_rectSupNorm (continuous_corrLine ha0 _ _).continuousOn hx hx') hsub_bd)

theorem tendsto_rectSupNorm_corrLine_tail_of_summable {a : ℝ} (ha0 : 0 < a) {R : ℝ}
    (U : ℝ) (q : ℤ → ℝ)
    (hq_sum : Summable fun j : ℤ ↦ rectSupNorm R (corrLine a ((j : ℝ) + U) (q j))) :
    Tendsto (fun m : ℕ ↦ rectSupNorm R (fun x x' ↦
      (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), corrLine a ((j : ℝ) + U) (q j) x x') -
        ∑' j : ℤ, corrLine a ((j : ℝ) + U) (q j) x x')) atTop (𝓝 0) := by
  have h_eq : ∀ m : ℕ,
      (∑' j : ℤ,
        if (m : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)) else 0) =
      (∑' j : ℤ, rectSupNorm R (corrLine a ((j : ℝ) + U) (q j))) -
        ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)) := by
    intro m
    let s := Finset.Icc (-(m : ℤ)) (m : ℤ)
    have h1 := tsum_subtype (↑s : Set ℤ)ᶜ (fun j ↦ rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)))
    have h2 : ∑' j : ℤ,
        (if (m : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)) else 0) =
        ∑' j : ↑(↑s : Set ℤ)ᶜ, rectSupNorm R (corrLine a ((j : ℝ) + U) (q j.1)) := by
      rw [h1]; congr 1; ext j
      simp only [Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe, s, Finset.mem_Icc]
      by_cases h : (m : ℤ) < |j|
      · have hnot : ¬ (-(m : ℤ) ≤ j ∧ j ≤ (m : ℤ)) := fun hc ↦ (abs_le.mpr hc).not_gt h
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, ite_eq_left_iff.mpr fun hc ↦ absurd hnot hc]
      · have hle : -(m : ℤ) ≤ j ∧ j ≤ (m : ℤ) := abs_le.mp (le_of_not_gt h)
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
          ite_eq_right_iff.mpr fun hc ↦ absurd hle hc]
    have hsub_eq := hq_sum.sum_add_tsum_compl (s := s)
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun m ↦ rectSupNorm_nonneg R _)
    (fun m ↦ (rectSupNorm_corrLine_tail_le_tsum_ite ha0 U q hq_sum m).trans_eq (h_eq m))
  simpa using
    (tendsto_const_nhds
      (x := ∑' j : ℤ, rectSupNorm R (corrLine a ((j : ℝ) + U) (q j)))).sub
      (tendsto_sum_Icc_of_summable hq_sum)

theorem tendsto_rectSupNorm_symmetric_label_sum_of_summable {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {R : ℝ} (U : ℝ) (q : ℤ → ℝ)
    (hq_sum : Summable fun j : ℤ ↦ rectSupNorm R (corrLine a ((j : ℝ) + U) (q j))) :
    Tendsto (fun m : ℕ ↦ rectSupNorm R (fun x x' ↦
      (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), deltaLine a x x' ((j : ℝ) + U + q j)) -
        fullLinePotential a U q x x')) atTop (𝓝 0) := by
  let L₁ : ℕ → ℝ → ℝ → ℝ := fun m x x' ↦
    (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), deltaLine a x x' ((j : ℝ) + U)) -
      (periodicKernel a 1 (x - U) - periodicKernel a 1 (x' - U))
  let L₂ : ℕ → ℝ → ℝ → ℝ := fun m x x' ↦
    (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), corrLine a ((j : ℝ) + U) (q j) x x') -
      ∑' j : ℤ, corrLine a ((j : ℝ) + U) (q j) x x'
  have hsplit : ∀ (m : ℕ) x x',
      (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), deltaLine a x x' ((j : ℝ) + U + q j)) -
        fullLinePotential a U q x x' = L₁ m x x' + L₂ m x x' := fun m x x' ↦ by
    dsimp [L₁, L₂]; rw [fullLinePotential_def]
    have hadd : ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), deltaLine a x x' ((j : ℝ) + U + q j) =
        ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), deltaLine a x x' ((j : ℝ) + U) +
          ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), corrLine a ((j : ℝ) + U) (q j) x x' := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [corrLine_def]; ring
    linarith
  have hK : IsCompact (Icc (-R) R ×ˢ (Icc (-R) R ×ˢ ({U} : Set ℝ))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  have hunif := tendstoLocallyUniformly_iff_forall_isCompact.mp
    (referenceLattice_line_tendstoLocallyUniformly ha0 ha1) _ hK
  have ht1 : Tendsto (fun m : ℕ ↦ rectSupNorm R (L₁ m)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (rectSupNorm_nonneg R _)]
    refine lt_of_le_of_lt (rectSupNorm_le (half_pos hε).le fun x hx x' hx' ↦ ?_) (half_lt_self hε)
    have hdist := hm (x, x', U) ⟨hx, hx', mem_singleton U⟩
    rw [Real.dist_eq, abs_sub_comm] at hdist
    have hsum_eq : ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), deltaLine a x x' ((j : ℝ) + U) =
        ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          (lineKernel a (x - (j : ℝ) - U) - lineKernel a (x' - (j : ℝ) - U)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [deltaLine_def]; congr 2 <;> ring
    have hL1_eq : L₁ m x x' =
        (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          (lineKernel a (x - (j : ℝ) - U) - lineKernel a (x' - (j : ℝ) - U))) -
          (periodicKernel a 1 (x - U) - periodicKernel a 1 (x' - U)) := by
      dsimp [L₁]; rw [hsum_eq]
    rw [hL1_eq]
    exact hdist.le
  have ht2 := tendsto_rectSupNorm_corrLine_tail_of_summable ha0 U q hq_sum
  have hL₁_cont : ∀ m, ContinuousOn (fun p : ℝ × ℝ ↦ L₁ m p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R) :=
    fun m ↦ ((continuous_finsetSum _ fun j _ ↦ continuous_deltaLine ha0 _).sub
      (((continuous_periodicKernel ha0 1).comp (continuous_fst.sub continuous_const)).sub
        ((continuous_periodicKernel ha0 1).comp
          (continuous_snd.sub continuous_const)))).continuousOn
  have hL₂_cont : ∀ m, ContinuousOn (fun p : ℝ × ℝ ↦ L₂ m p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R) :=
    fun m ↦ ((continuous_finsetSum _ fun j _ ↦ continuous_corrLine ha0 _ _).continuousOn).sub
      (continuousOn_tsum_corrLine ha0 U q hq_sum)
  simp_rw [show ∀ m : ℕ, (fun x x' ↦
      (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), deltaLine a x x' ((j : ℝ) + U + q j)) -
        fullLinePotential a U q x x') = fun x x' ↦ L₁ m x x' + L₂ m x x' from
    fun m ↦ funext₂ (hsplit m)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ht1.add ht2) (fun m ↦ rectSupNorm_nonneg R _)
    fun m ↦ rectSupNorm_add_le (hL₁_cont m) (hL₂_cont m)

private lemma measurable_finset_corrLine_pt {Ω : Type*} [MeasurableSpace Ω] {a : ℝ} (ha0 : 0 < a)
    {U : Ω → ℝ} (hU : Measurable U) {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (s : Finset ℤ) (x x' : ℝ) :
    Measurable fun ω ↦ ∑ j ∈ s, corrLine a ((j : ℝ) + U ω) (q j ω) x x' := by
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  simp_rw [corrLine_def, deltaLine_def, lineKernel_def]
  have hm : ∀ (c : ℝ) (g : Ω → ℝ), Measurable g → Measurable fun ω ↦ -|c - g ω| ^ a :=
    fun c g hg ↦ ((continuous_neg.comp ((continuous_abs).rpow_const
      (fun _ ↦ Or.inr ha0.le))).measurable).comp (measurable_const.sub hg)
  exact ((hm x _ ((measurable_const.add hU).add (hq j))).sub
    (hm x' _ ((measurable_const.add hU).add (hq j)))).sub
    ((hm x _ (measurable_const.add hU)).sub (hm x' _ (measurable_const.add hU)))

private lemma aemeasurable_tsum_corrLine {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {a K : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hK : 0 ≤ K)
    {U : Ω → ℝ} (hU : Measurable U) (hU_mem : ∀ ω, U ω ∈ Icc 0 1)
    {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) ℙ)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂ℙ ≤ K) (x x' : ℝ) :
    AEMeasurable (fun ω ↦ ∑' j : ℤ, corrLine a ((j : ℝ) + U ω) (q j ω) x x') ℙ := by
  have hae := ae_summable_rectSupNorm_corrLine ha0 ha1 hK hU hU_mem hq hq_sq hq_bd
  refine (aestronglyMeasurable_of_tendsto_ae atTop (fun m : ℕ ↦
    (measurable_finset_corrLine_pt ha0 hU hq (Finset.Icc (-(m : ℤ)) (m : ℤ))
      x x').aestronglyMeasurable) ?_).aemeasurable
  filter_upwards [hae] with ω hω
  set R' := max |x| |x'|
  have hx : x ∈ Icc (-R') R' :=
    ⟨by linarith [neg_abs_le x, le_max_left |x| |x'|],
      by linarith [le_abs_self x, le_max_left |x| |x'|]⟩
  have hx' : x' ∈ Icc (-R') R' :=
    ⟨by linarith [neg_abs_le x', le_max_right |x| |x'|],
      by linarith [le_abs_self x', le_max_right |x| |x'|]⟩
  exact tendsto_sum_Icc_of_summable
    (summable_corrLine_of_rectSupNorm (hω R' (by positivity)) hx hx' ha0)

theorem tendsto_integral_rectSupNorm_corrLine_tail {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {a R K : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R) (hK : 0 ≤ K)
    {U : Ω → ℝ} (hU : Measurable U) (hU_mem : ∀ ω, U ω ∈ Icc 0 1)
    {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) ℙ)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂ℙ ≤ K) :
    Tendsto (fun m : ℕ ↦ ∫ ω, rectSupNorm R (fun x x' ↦
      (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), corrLine a ((j : ℝ) + U ω) (q j ω) x x') -
        ∑' j : ℤ, corrLine a ((j : ℝ) + U ω) (q j ω) x x') ∂ℙ) atTop (𝓝 0) := by
  have hae := ae_summable_rectSupNorm_corrLine ha0 ha1 hK hU hU_mem hq hq_sq hq_bd
  let F : ℕ → Ω → ℝ → ℝ → ℝ := fun m ω x x' ↦
    (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), corrLine a ((j : ℝ) + U ω) (q j ω) x x') -
      ∑' j : ℤ, corrLine a ((j : ℝ) + U ω) (q j ω) x x'
  have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (fun ω ↦ rectSupNorm R (F m ω)) ℙ := fun m ↦
    aestronglyMeasurable_rectSupNorm_of_ae_continuous
      (hae.mono fun ω hω ↦ ((continuous_finsetSum _ fun j _ ↦
        continuous_corrLine ha0 _ _).continuousOn).sub
        (continuousOn_tsum_corrLine ha0 (U ω) (q · ω) (hω R hR)))
      fun x x' ↦ (measurable_finset_corrLine_pt ha0 hU hq _ x x').aemeasurable.sub
        (aemeasurable_tsum_corrLine ha0 ha1 hK hU hU_mem hq hq_sq hq_bd x x')
  have hbound : ∀ᶠ m : ℕ in atTop, ∫ ω, rectSupNorm R (F m ω) ∂ℙ ≤
      tailBoundConst a R * (Real.sqrt K * (m : ℝ) ^ (a - 1) + K / (m : ℝ)) := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge (16 * (R + 2))
    rw [eventually_atTop]
    refine ⟨M₀, fun m hm ↦ ?_⟩
    have hm_real : 16 * (R + 2) ≤ (m : ℝ) := hM₀.trans (Nat.cast_le.mpr hm)
    have hG_int := integrable_lineCorrectionTail ha0 ha1 hR hK hm_real hU hU_mem hq hq_sq hq_bd
    have hG_le := integral_lineCorrectionTail_le ha0 ha1 hR hK hm_real hU hU_mem hq hq_sq hq_bd
    have hFG : ∀ᵐ ω ∂ℙ, rectSupNorm R (F m ω) ≤ ∑' j : ℤ,
        if (m : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) else 0 :=
      hae.mono fun ω hω ↦ rectSupNorm_corrLine_tail_le_tsum_ite ha0 (U ω) (q · ω) (hω R hR) m
    have hF_int : Integrable (fun ω ↦ rectSupNorm R (F m ω)) ℙ := hG_int.mono' (hF_meas m)
      (hFG.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (rectSupNorm_nonneg R _)]; exact hω)
    exact (integral_mono_ae hF_int hG_int hFG).trans hG_le
  have ht_rhs : Tendsto (fun m : ℕ ↦
      tailBoundConst a R * (Real.sqrt K * (m : ℝ) ^ (a - 1) + K / (m : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (a - 1)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -(a - 1))).comp
        tendsto_natCast_atTop_atTop).congr fun m ↦ by dsimp [Function.comp_def]; rw [neg_neg]
    simpa using tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul h1).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_rhs
    (Eventually.of_forall fun m ↦ integral_nonneg fun _ ↦ rectSupNorm_nonneg R _) hbound

theorem integrable_sq_and_bound_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {K : ℝ} (hK : 0 ≤ K) {q_seq : ℕ → Ω → ℝ}
    (hq_meas : ∀ N, Measurable (q_seq N)) (hq_sq : ∀ N, Integrable (fun ω ↦ (q_seq N ω) ^ 2) ℙ)
    (hq_bd : ∀ N, ∫ ω, (q_seq N ω) ^ 2 ∂ℙ ≤ K) {q : Ω → ℝ} (hq : Measurable q)
    (hq_lim : ∀ᵐ ω ∂ℙ, Tendsto (fun N ↦ q_seq N ω) atTop (𝓝 (q ω))) :
    Integrable (fun ω ↦ (q ω) ^ 2) ℙ ∧ ∫ ω, (q ω) ^ 2 ∂ℙ ≤ K := by
  have hae_eq : ∀ᵐ ω ∂ℙ, ‖(q ω) ^ 2‖ₑ =
      Filter.liminf (fun N ↦ ‖(q_seq N ω) ^ 2‖ₑ) atTop :=
    hq_lim.mono fun ω hω ↦
      (((continuous_pow 2).eNorm.continuousAt.tendsto).comp hω).liminf_eq.symm
  have hfatou : ∫⁻ ω, ‖(q ω) ^ 2‖ₑ ∂ℙ ≤
      Filter.liminf (fun N ↦ ∫⁻ ω, ‖(q_seq N ω) ^ 2‖ₑ ∂ℙ) atTop :=
    (lintegral_congr_ae hae_eq).le.trans
      (lintegral_liminf_le fun N ↦ ((hq_meas N).pow_const 2).eNorm)
  have hle_K : ∀ N, ∫⁻ ω, ‖(q_seq N ω) ^ 2‖ₑ ∂ℙ ≤ ENNReal.ofReal K := fun N ↦ by
    have hnn : ∀ ω, 0 ≤ (q_seq N ω) ^ 2 := fun ω ↦ sq_nonneg _
    rw [show (fun ω ↦ ‖(q_seq N ω) ^ 2‖ₑ) = fun ω ↦ ENNReal.ofReal ((q_seq N ω) ^ 2) from
      funext fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn ω)],
      ← ofReal_integral_eq_lintegral_ofReal (hq_sq N) (Eventually.of_forall hnn)]
    exact ENNReal.ofReal_le_ofReal (hq_bd N)
  have hlint_le : ∫⁻ ω, ‖(q ω) ^ 2‖ₑ ∂ℙ ≤ ENNReal.ofReal K :=
    hfatou.trans (Filter.liminf_le_of_frequently_le (Eventually.of_forall hle_K).frequently
      (Filter.isBoundedUnder_of_eventually_ge (a := (0 : ℝ≥0∞))
        (Eventually.of_forall fun _ ↦ zero_le)))
  have hq2_int : Integrable (fun ω ↦ (q ω) ^ 2) ℙ :=
    ⟨(hq.pow_const 2).aestronglyMeasurable, lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩
  refine ⟨hq2_int, ?_⟩
  have hnn : ∀ ω, 0 ≤ (q ω) ^ 2 := fun ω ↦ sq_nonneg _
  have heq : ∫⁻ ω, ‖(q ω) ^ 2‖ₑ ∂ℙ = ENNReal.ofReal (∫ ω, (q ω) ^ 2 ∂ℙ) := by
    simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn _)]
    exact (ofReal_integral_eq_lintegral_ofReal hq2_int (Eventually.of_forall hnn)).symm
  rw [heq] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff hK).mp hlint_le

private lemma tendsto_rectSupNorm_corrPeriodic_sub_corrLine {a R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (j : ℤ) {U_seq q_seq : ℕ → ℝ} {U q : ℝ}
    (hU : Tendsto U_seq atTop (𝓝 U)) (hq : Tendsto q_seq atTop (𝓝 q)) :
    Tendsto (fun N ↦ rectSupNorm R (fun x x' ↦
      corrPeriodic a N ((j : ℝ) + U_seq N) (q_seq N) x x' - corrLine a ((j : ℝ) + U) q x x'))
      atTop (𝓝 0) := by
  set L₀ : ℝ := R + |(j : ℝ)| + |U| + |q| + 3
  have hL₀ : 0 < L₀ := by positivity
  have hU_bd : ∀ᶠ N in atTop, |U_seq N - U| ≤ 1 :=
    (Metric.tendsto_nhds.mp hU 1 one_pos).mono fun N h ↦ (Real.dist_eq _ _ ▸ h).le
  have hq_bd : ∀ᶠ N in atTop, |q_seq N - q| ≤ 1 :=
    (Metric.tendsto_nhds.mp hq 1 one_pos).mono fun N h ↦ (Real.dist_eq _ _ ▸ h).le
  have hN_large : ∀ᶠ N : ℕ in atTop, 4 * L₀ ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 * L₀))
  have h_pt : ∀ᶠ N : ℕ in atTop, rectSupNorm R (fun x x' ↦
      corrPeriodic a N ((j : ℝ) + U_seq N) (q_seq N) x x' - corrLine a ((j : ℝ) + U) q x x') ≤
      4 * kernelBoundConst a * L₀ ^ 2 * (N : ℝ) ^ (a - 2) +
        2 * |U_seq N - U + (q_seq N - q)| ^ a + 2 * |U_seq N - U| ^ a := by
    filter_upwards [hU_bd, hq_bd, hN_large] with N hUN hqN hLN
    refine rectSupNorm_le (by have := kernelBoundConst_pos (a := a); positivity)
      fun x hx x' hx' ↦ ?_
    have hdelta_bd : ∀ y₁ y₂ : ℝ, |y₁| ≤ |(j : ℝ)| + |U| + |q| + 3 →
        |deltaPeriodic a N x x' y₁ - deltaLine a x x' y₂| ≤
          2 * kernelBoundConst a * L₀ ^ 2 * (N : ℝ) ^ (a - 2) + 2 * |y₁ - y₂| ^ a :=
      fun y₁ y₂ hy₁ ↦ by
        have hloc1 := periodicKernel_sub_zero_sub_lineKernel_le ha0 ha1 hL₀ hLN
          ((abs_sub x y₁).trans (add_le_add (abs_le.mpr hx) hy₁ |>.trans_eq (by dsimp [L₀]; ring)))
        have hloc2 := periodicKernel_sub_zero_sub_lineKernel_le ha0 ha1 hL₀ hLN
          ((abs_sub x' y₁).trans
            (add_le_add (abs_le.mpr hx') hy₁ |>.trans_eq (by dsimp [L₀]; ring)))
        have hline1 := lineKernel_sub_le_abs_rpow ha0 ha1 (x - y₁) (x - y₂)
        have hline2 := lineKernel_sub_le_abs_rpow ha0 ha1 (x' - y₁) (x' - y₂)
        rw [show (x - y₁) - (x - y₂) = -(y₁ - y₂) by ring, abs_neg] at hline1
        rw [show (x' - y₁) - (x' - y₂) = -(y₁ - y₂) by ring, abs_neg] at hline2
        rw [deltaPeriodic_def, deltaLine_def]
        calc |(periodicKernel a N (x - y₁) - periodicKernel a N (x' - y₁)) -
                (lineKernel a (x - y₂) - lineKernel a (x' - y₂))|
            = |((periodicKernel a N (x - y₁) - periodicKernel a N 0 - lineKernel a (x - y₁)) -
                  (periodicKernel a N (x' - y₁) - periodicKernel a N 0 - lineKernel a (x' - y₁))) +
                ((lineKernel a (x - y₁) - lineKernel a (x - y₂)) -
                  (lineKernel a (x' - y₁) - lineKernel a (x' - y₂)))| := by congr 1; ring
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
          _ ≤ _ := by linarith
    have hU_bd' : |U_seq N| ≤ |U| + 1 := by
      rw [show U_seq N = U + (U_seq N - U) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have hq_bd' : |q_seq N| ≤ |q| + 1 := by
      rw [show q_seq N = q + (q_seq N - q) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have h1 := abs_add_le ((j : ℝ) + U_seq N) (q_seq N)
    have h2 := abs_add_le (j : ℝ) (U_seq N)
    have hy_bd : |(j : ℝ) + U_seq N + q_seq N| ≤ |(j : ℝ)| + |U| + |q| + 3 := by linarith
    have hl_bd : |(j : ℝ) + U_seq N| ≤ |(j : ℝ)| + |U| + |q| + 3 := by linarith [abs_nonneg q]
    have hb1 := hdelta_bd ((j : ℝ) + U_seq N + q_seq N) ((j : ℝ) + U + q) hy_bd
    have hb2 := hdelta_bd ((j : ℝ) + U_seq N) ((j : ℝ) + U) hl_bd
    rw [show ((j : ℝ) + U_seq N + q_seq N) - ((j : ℝ) + U + q) = U_seq N - U + (q_seq N - q) by
      ring] at hb1
    rw [show ((j : ℝ) + U_seq N) - ((j : ℝ) + U) = U_seq N - U by ring] at hb2
    rw [corrPeriodic_def, corrLine_def]
    calc |(deltaPeriodic a N x x' ((j : ℝ) + U_seq N + q_seq N) -
            deltaPeriodic a N x x' ((j : ℝ) + U_seq N)) -
            (deltaLine a x x' ((j : ℝ) + U + q) - deltaLine a x x' ((j : ℝ) + U))|
        = |(deltaPeriodic a N x x' ((j : ℝ) + U_seq N + q_seq N) -
              deltaLine a x x' ((j : ℝ) + U + q)) -
            (deltaPeriodic a N x x' ((j : ℝ) + U_seq N) -
              deltaLine a x x' ((j : ℝ) + U))| := by
          congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by linarith
  have h1 : Tendsto (fun N : ℕ ↦ 4 * kernelBoundConst a * L₀ ^ 2 * (N : ℝ) ^ (a - 2))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (a - 2)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -(a - 2))).comp
        tendsto_natCast_atTop_atTop).congr fun N ↦ by dsimp [Function.comp_def]; rw [neg_neg]
    simpa using tendsto_const_nhds.mul ht
  have hcont : Continuous fun r : ℝ ↦ 2 * |r| ^ a :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr ha0.le)
  have h0_rpow : (2 : ℝ) * (0 : ℝ) ^ a = 0 := by
    rw [Real.zero_rpow ha0.ne', mul_zero]
  have h2_arg : Tendsto (fun N : ℕ ↦ U_seq N - U + (q_seq N - q)) atTop (𝓝 0) := by
    simpa [sub_self, add_zero] using
      (hU.sub (tendsto_const_nhds (x := U))).add (hq.sub (tendsto_const_nhds (x := q)))
  have h2 : Tendsto (fun N : ℕ ↦ 2 * |U_seq N - U + (q_seq N - q)| ^ a) atTop (𝓝 0) := by
    simpa [Function.comp_def, h0_rpow] using (hcont.continuousAt.tendsto).comp h2_arg
  have h3_arg : Tendsto (fun N : ℕ ↦ U_seq N - U) atTop (𝓝 0) := by
    simpa [sub_self] using hU.sub (tendsto_const_nhds (x := U))
  have h3 : Tendsto (fun N : ℕ ↦ 2 * |U_seq N - U| ^ a) atTop (𝓝 0) := by
    simpa [Function.comp_def, h0_rpow] using (hcont.continuousAt.tendsto).comp h3_arg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (h1.add h2).add h3) (Eventually.of_forall fun N ↦ rectSupNorm_nonneg R _) h_pt

theorem tendsto_integral_rectSupNorm_fullPotential {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {a R K : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 ≤ R) (hK : 0 ≤ K)
    {U_seq : ℕ → Ω → ℝ} (hU_meas : ∀ N, Measurable (U_seq N))
    (hU_mem : ∀ N ω, U_seq N ω ∈ Icc 0 1)
    {q_seq : ℕ → ℤ → Ω → ℝ} (hq_meas : ∀ N j, Measurable (q_seq N j))
    (hq_sq : ∀ N j, Integrable (fun ω ↦ (q_seq N j ω) ^ 2) ℙ)
    (hq_bd : ∀ N j, ∫ ω, (q_seq N j ω) ^ 2 ∂ℙ ≤ K)
    {U : Ω → ℝ} (hU : Measurable U) (hU_lim_mem : ∀ ω, U ω ∈ Icc 0 1)
    {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hU_tendsto : ∀ᵐ ω ∂ℙ, Tendsto (fun N ↦ U_seq N ω) atTop (𝓝 (U ω)))
    (hq_tendsto : ∀ j : ℤ, ∀ᵐ ω ∂ℙ, Tendsto (fun N ↦ q_seq N j ω) atTop (𝓝 (q j ω))) :
    Tendsto (fun N ↦ ∫ ω, rectSupNorm R (fun x x' ↦
      fullPeriodicPotential a N (U_seq N ω) (q_seq N · ω) x x' -
        fullLinePotential a (U ω) (q · ω) x x') ∂ℙ) atTop (𝓝 0) := by
  have hq_lim_mom : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) ℙ ∧ ∫ ω, (q j ω) ^ 2 ∂ℙ ≤ K :=
    fun j ↦ integrable_sq_and_bound_of_ae_tendsto hK (fun N ↦ hq_meas N j) (fun N ↦ hq_sq N j)
      (fun N ↦ hq_bd N j) (hq j) (hq_tendsto j)
  have hq_lim_sq := fun j ↦ (hq_lim_mom j).1
  have hq_lim_bd := fun j ↦ (hq_lim_mom j).2
  have hae := ae_summable_rectSupNorm_corrLine ha0 ha1 hK hU hU_lim_mem hq hq_lim_sq hq_lim_bd
  rw [Metric.tendsto_nhds]; intro ε hε
  have ht_tail : Tendsto (fun M : ℕ ↦
      tailBoundConst a R * (Real.sqrt K * (M : ℝ) ^ (a - 1) + K / (M : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (a - 1)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -(a - 1))).comp
        tendsto_natCast_atTop_atTop).congr fun M ↦ by dsimp [Function.comp_def]; rw [neg_neg]
    simpa using tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul h1).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (16 * (R + 2))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht_tail (ε / 4) (by linarith))
  set M := max M₀ M₁
  have hM_far : 16 * (R + 2) ≤ (M : ℝ) := hM₀.trans (Nat.cast_le.mpr (le_max_left _ _))
  have hM_eps : tailBoundConst a R * (Real.sqrt K * (M : ℝ) ^ (a - 1) + K / (M : ℝ)) < ε / 4 := by
    have hd := hM₁ M (le_max_right _ _); rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hd
    · exact hd
    · have := tailBoundConst_pos a R; positivity
  have hae_q_Icc : ∀ᵐ ω ∂ℙ, ∀ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      Tendsto (fun N ↦ q_seq N j ω) atTop (𝓝 (q j ω)) :=
    (ae_ball_iff (Finset.Icc (-(M : ℤ)) (M : ℤ)).countable_toSet).mpr fun j _ ↦ hq_tendsto j
  let B₁ : ℕ → Ω → ℝ := fun N ω ↦ 2 * kernelBoundConst a * |U_seq N ω - U ω| ^ a
  have hB₁_bd : ∀ N ω, ‖B₁ N ω‖ ≤ 2 * kernelBoundConst a := fun N ω ↦ by
    have hU_diff : |U_seq N ω - U ω| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hU_mem N ω).1, (hU_lim_mem ω).2],
        by linarith [(hU_mem N ω).2, (hU_lim_mem ω).1]⟩
    have := kernelBoundConst_pos (a := a)
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow := (Real.rpow_le_rpow (abs_nonneg _) hU_diff ha0.le).trans_eq (Real.one_rpow a)
    nlinarith
  have hB₁_int : ∀ N, Integrable (B₁ N) ℙ := fun N ↦
    (integrable_const (2 * kernelBoundConst a)).mono'
      (((continuous_const.mul ((continuous_abs).rpow_const
        (fun _ ↦ Or.inr ha0.le))).measurable).comp ((hU_meas N).sub hU)).aestronglyMeasurable
      (Eventually.of_forall (hB₁_bd N))
  have hB₁_tendsto : Tendsto (fun N ↦ ∫ ω, B₁ N ω ∂ℙ) atTop (𝓝 0) := by
    have hpt_lim : ∀ᵐ ω ∂ℙ, Tendsto (fun N ↦ B₁ N ω) atTop (𝓝 0) :=
      hU_tendsto.mono fun ω hω ↦ by
        have hcont : Continuous fun r : ℝ ↦ 2 * kernelBoundConst a * |r - U ω| ^ a :=
          continuous_const.mul
            ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
              fun _ ↦ Or.inr ha0.le)
        have h0 : 2 * kernelBoundConst a * (0 : ℝ) ^ a = 0 := by
          rw [Real.zero_rpow ha0.ne', mul_zero]
        simpa [B₁, Function.comp_def, h0] using (hcont.continuousAt.tendsto).comp hω
    have ht := tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * kernelBoundConst a)
      (fun N ↦ (hB₁_int N).aestronglyMeasurable) (integrable_const _)
      (fun N ↦ Eventually.of_forall (hB₁_bd N)) hpt_lim
    simpa using ht
  let B₂ : ℕ → Ω → ℝ := fun N ω ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    rectSupNorm R (fun x x' ↦ corrPeriodic a N ((j : ℝ) + U_seq N ω) (q_seq N j ω) x x' -
      corrLine a ((j : ℝ) + U ω) (q j ω) x x')
  have hB₂_meas : ∀ N, AEStronglyMeasurable (B₂ N) ℙ := fun N ↦ by
    refine (Finset.measurable_sum _ fun j _ ↦ measurable_rectSupNorm_of_continuous (fun ω ↦
      ((continuous_corrPeriodic ha0 N _ _).sub (continuous_corrLine ha0 _ _)).continuousOn)
      fun x x' ↦ ?_).aestronglyMeasurable
    simp_rw [corrPeriodic_def, deltaPeriodic_def, corrLine_def, deltaLine_def, lineKernel_def]
    have hcP := (continuous_periodicKernel ha0 N).measurable
    have hmL : ∀ (c : ℝ) (g : Ω → ℝ), Measurable g → Measurable fun ω ↦ -|c - g ω| ^ a :=
      fun c g hg ↦ ((continuous_neg.comp ((continuous_abs).rpow_const
        (fun _ ↦ Or.inr ha0.le))).measurable).comp (measurable_const.sub hg)
    exact (((hcP.comp (measurable_const.sub ((measurable_const.add (hU_meas N)).add
      (hq_meas N j)))).sub (hcP.comp (measurable_const.sub ((measurable_const.add
      (hU_meas N)).add (hq_meas N j))))).sub ((hcP.comp (measurable_const.sub
      (measurable_const.add (hU_meas N)))).sub (hcP.comp (measurable_const.sub
      (measurable_const.add (hU_meas N)))))).sub
      (((hmL x _ ((measurable_const.add hU).add (hq j))).sub
        (hmL x' _ ((measurable_const.add hU).add (hq j)))).sub
        ((hmL x _ (measurable_const.add hU)).sub (hmL x' _ (measurable_const.add hU))))
  set C_fin : ℝ := ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) *
    (2 * kernelBoundConst a * (2 * R) ^ a + 2 * (2 * R) ^ a)
  have hB₂_bd : ∀ N : ℕ, 1 ≤ N → ∀ ω, ‖B₂ N ω‖ ≤ C_fin := fun N hN ω ↦ by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ rectSupNorm_nonneg R _)]
    refine (Finset.sum_le_sum fun j _ ↦ (rectSupNorm_sub_le
      (continuous_corrPeriodic ha0 N _ _).continuousOn
      (continuous_corrLine ha0 _ _).continuousOn).trans
      (add_le_add (rectSupNorm_corrPeriodic_le ha0 ha1 hN hR _ _)
        (rectSupNorm_corrLine_le ha0 ha1 hR _ _))).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hB₂_tendsto : Tendsto (fun N ↦ ∫ ω, B₂ N ω ∂ℙ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ ∫ ω, (if 1 ≤ N then B₂ N ω else 0) ∂ℙ) atTop (𝓝 0) := by
      have ht := tendsto_integral_of_dominated_convergence
        (F := fun N ω ↦ if 1 ≤ N then B₂ N ω else 0) (fun _ ↦ C_fin)
        (fun N ↦ by
          split_ifs
          · exact hB₂_meas N
          · exact aestronglyMeasurable_const)
        (integrable_const _) (fun N ↦ Eventually.of_forall fun ω ↦ by
          split_ifs with hN
          · exact hB₂_bd N hN ω
          · rw [norm_zero]; positivity [kernelBoundConst_pos (a := a)])
        (by filter_upwards [hU_tendsto, hae_q_Icc] with ω hωU hωq
            have hsum_t : Tendsto (fun N ↦ B₂ N ω) atTop (𝓝 0) := by
              rw [show (0 : ℝ) = ∑ _ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (0 : ℝ) by simp]
              exact tendsto_finsetSum _ fun j hj ↦
                tendsto_rectSupNorm_corrPeriodic_sub_corrLine ha0 ha1 hR j hωU (hωq j hj)
            exact hsum_t.congr' (by filter_upwards [eventually_ge_atTop 1] with N hN
                                    rw [ite_eq_left_iff.mpr fun h ↦ absurd hN h]))
      simpa using ht
    exact h1.congr' (by filter_upwards [eventually_ge_atTop 1] with N hN
                        congr 1; ext ω; rw [ite_eq_left_iff.mpr fun h ↦ absurd hN h])
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hB₁_tendsto (ε / 4) (by linarith))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hB₂_tendsto (ε / 4) (by linarith))
  rw [eventually_atTop]
  refine ⟨max (2 * M + 2) (max N₁ N₂), fun N hN ↦ ?_⟩
  have hMN2 : 2 * M + 2 ≤ N := (le_max_left _ _).trans hN
  have hMN : 2 * M ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  let B₃ : Ω → ℝ := fun ω ↦ ∑ j ∈ centeredBlock N with (M : ℤ) < |j|,
    rectSupNorm R (corrPeriodic a N ((j : ℝ) + U_seq N ω) (q_seq N j ω))
  let B₄ : Ω → ℝ := fun ω ↦ ∑' j : ℤ,
    if (M : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) else 0
  have hB₃_int := integrable_periodicCorrectionTail (ℙ := ℙ) ha0 ha1 hR hM_far hMN
    (hU_meas N) (hq_meas N)
  have hB₃_le := integral_periodicCorrectionTail_le ha0 ha1 hR hK hM_far hMN
    (hU_meas N) (hU_mem N) (hq_meas N) (hq_sq N) (hq_bd N)
  have hB₄_int := integrable_lineCorrectionTail ha0 ha1 hR hK hM_far hU hU_lim_mem hq
    hq_lim_sq hq_lim_bd
  have hB₄_le := integral_lineCorrectionTail_le ha0 ha1 hR hK hM_far hU hU_lim_mem hq
    hq_lim_sq hq_lim_bd
  have hB₂_int : Integrable (B₂ N) ℙ :=
    (integrable_const C_fin).mono' (hB₂_meas N) (Eventually.of_forall (hB₂_bd N hN1))
  let D : Ω → ℝ → ℝ → ℝ := fun ω x x' ↦
    fullPeriodicPotential a N (U_seq N ω) (q_seq N · ω) x x' -
      fullLinePotential a (U ω) (q · ω) x x'
  have hD_meas : AEStronglyMeasurable (fun ω ↦ rectSupNorm R (D ω)) ℙ := by
    refine aestronglyMeasurable_rectSupNorm_of_ae_continuous
      (hae.mono fun ω hω ↦ (continuous_finsetSum _ fun j _ ↦
        continuous_deltaPeriodic ha0 N _).continuousOn.sub
        (continuousOn_fullLinePotential_of_summable ha0 _ _ (hω R hR))) fun x x' ↦ ?_
    have hm_per : Measurable fun ω ↦ fullPeriodicPotential a N (U_seq N ω) (q_seq N · ω) x x' := by
      simp_rw [fullPeriodicPotential_def, deltaPeriodic_def]
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      have hc := (continuous_periodicKernel ha0 N).measurable
      exact (hc.comp (measurable_const.sub ((measurable_const.add (hU_meas N)).add
        (hq_meas N j)))).sub (hc.comp (measurable_const.sub ((measurable_const.add
        (hU_meas N)).add (hq_meas N j))))
    have hm_lin : AEMeasurable (fun ω ↦ fullLinePotential a (U ω) (q · ω) x x') ℙ := by
      simp_rw [fullLinePotential_def]
      have hc := (continuous_periodicKernel ha0 1).measurable
      exact ((hc.comp (measurable_const.sub hU)).sub
        (hc.comp (measurable_const.sub hU))).aemeasurable.add
        (aemeasurable_tsum_corrLine ha0 ha1 hK hU hU_lim_mem hq hq_lim_sq hq_lim_bd x x')
    exact hm_per.aemeasurable.sub hm_lin
  have hD_ae_bd : ∀ᵐ ω ∂ℙ, rectSupNorm R (D ω) ≤ B₁ N ω + B₂ N ω + B₃ ω + B₄ ω := by
    filter_upwards [hae] with ω hω
    refine rectSupNorm_le (by
      have := kernelBoundConst_pos (a := a)
      have h1 : 0 ≤ B₁ N ω := by positivity
      have h2 : 0 ≤ B₂ N ω := Finset.sum_nonneg fun _ _ ↦ rectSupNorm_nonneg _ _
      have h3 : 0 ≤ B₃ ω := Finset.sum_nonneg fun _ _ ↦ rectSupNorm_nonneg _ _
      have h4 : 0 ≤ B₄ ω := tsum_nonneg fun j ↦ by
        split_ifs <;> [exact rectSupNorm_nonneg _ _; exact le_rfl]
      linarith) fun x hx x' hx' ↦ ?_
    have hsplit_cen :
        ∑ j ∈ centeredBlock N, corrPeriodic a N ((j : ℝ) + U_seq N ω) (q_seq N j ω) x x' =
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          corrPeriodic a N ((j : ℝ) + U_seq N ω) (q_seq N j ω) x x' +
        ∑ j ∈ centeredBlock N with (M : ℤ) < |j|,
          corrPeriodic a N ((j : ℝ) + U_seq N ω) (q_seq N j ω) x x' := by
      have hpart := Finset.sum_sdiff (Icc_subset_centeredBlock hMN2) (f := fun j : ℤ ↦
        corrPeriodic a N ((j : ℝ) + U_seq N ω) (q_seq N j ω) x x')
      have hsdiff : centeredBlock N \ Finset.Icc (-(M : ℤ)) (M : ℤ) =
          (centeredBlock N).filter (fun j ↦ (M : ℤ) < |j|) := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_filter, and_congr_right_iff]
        intro _
        rw [← abs_le, not_le]
      rw [hsdiff] at hpart; linarith
    have hD_eq : D ω x x' =
        ((periodicKernel a 1 (x - U_seq N ω) - periodicKernel a 1 (x - U ω)) -
          (periodicKernel a 1 (x' - U_seq N ω) - periodicKernel a 1 (x' - U ω))) +
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (corrPeriodic a N ((j : ℝ) + U_seq N ω) (q_seq N j ω) x x' -
            corrLine a ((j : ℝ) + U ω) (q j ω) x x') +
        ∑ j ∈ centeredBlock N with (M : ℤ) < |j|,
          corrPeriodic a N ((j : ℝ) + U_seq N ω) (q_seq N j ω) x x' -
        (∑' j : ℤ, corrLine a ((j : ℝ) + U ω) (q j ω) x x' -
          ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), corrLine a ((j : ℝ) + U ω) (q j ω) x x') := by
      dsimp [D]
      rw [fullPeriodicPotential_eq ha0 hN1, fullLinePotential_def, hsplit_cen,
        Finset.sum_sub_distrib]
      ring
    have hb_p1 : |(periodicKernel a 1 (x - U_seq N ω) - periodicKernel a 1 (x - U ω)) -
        (periodicKernel a 1 (x' - U_seq N ω) - periodicKernel a 1 (x' - U ω))| ≤ B₁ N ω := by
      have hp1 := periodicKernel_sub_le_abs_rpow ha0 ha1 le_rfl (x - U_seq N ω) (x - U ω)
      have hp2 := periodicKernel_sub_le_abs_rpow ha0 ha1 le_rfl (x' - U_seq N ω) (x' - U ω)
      rw [show (x - U_seq N ω) - (x - U ω) = -(U_seq N ω - U ω) by ring, abs_neg] at hp1
      rw [show (x' - U_seq N ω) - (x' - U ω) = -(U_seq N ω - U ω) by ring, abs_neg] at hp2
      exact (abs_sub _ _).trans (by dsimp [B₁]; linarith)
    have hb_fin : |∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (corrPeriodic a N ((j : ℝ) + U_seq N ω) (q_seq N j ω) x x' -
          corrLine a ((j : ℝ) + U ω) (q j ω) x x')| ≤ B₂ N ω :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
        abs_le_rectSupNorm
          (f := fun y y' ↦ corrPeriodic a N ((j : ℝ) + U_seq N ω) (q_seq N j ω) y y' -
            corrLine a ((j : ℝ) + U ω) (q j ω) y y')
          ((continuous_corrPeriodic ha0 N ((j : ℝ) + U_seq N ω) (q_seq N j ω)).sub
            (continuous_corrLine ha0 ((j : ℝ) + U ω) (q j ω))).continuousOn hx hx')
    have hb_per : |∑ j ∈ centeredBlock N with (M : ℤ) < |j|,
        corrPeriodic a N ((j : ℝ) + U_seq N ω) (q_seq N j ω) x x'| ≤ B₃ ω :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
        abs_le_rectSupNorm (continuous_corrPeriodic ha0 N _ _).continuousOn hx hx')
    have hb_lin : |∑' j : ℤ, corrLine a ((j : ℝ) + U ω) (q j ω) x x' -
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), corrLine a ((j : ℝ) + U ω) (q j ω) x x'| ≤ B₄ ω := by
      have hcont_lin : ContinuousOn (fun p : ℝ × ℝ ↦
          (∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), corrLine a ((j : ℝ) + U ω) (q j ω) p.1 p.2) -
            ∑' j : ℤ, corrLine a ((j : ℝ) + U ω) (q j ω) p.1 p.2)
          (Icc (-R) R ×ˢ Icc (-R) R) :=
        ((continuous_finsetSum (Finset.Icc (-(M : ℤ)) (M : ℤ)) fun j _ ↦
          continuous_corrLine ha0 ((j : ℝ) + U ω) (q j ω)).continuousOn).sub
          (continuousOn_tsum_corrLine ha0 (U ω) (q · ω) (hω R hR))
      have h1 := abs_le_rectSupNorm
        (f := fun y y' ↦
          (∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), corrLine a ((j : ℝ) + U ω) (q j ω) y y') -
            ∑' j : ℤ, corrLine a ((j : ℝ) + U ω) (q j ω) y y')
        hcont_lin hx hx'
      rw [abs_sub_comm] at h1
      exact h1.trans (rectSupNorm_corrLine_tail_le_tsum_ite ha0 (U ω) (q · ω) (hω R hR) M)
    rw [hD_eq]
    have ha := abs_sub
      (((periodicKernel a 1 (x - U_seq N ω) - periodicKernel a 1 (x - U ω)) -
        (periodicKernel a 1 (x' - U_seq N ω) - periodicKernel a 1 (x' - U ω))) +
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (corrPeriodic a N ((j : ℝ) + U_seq N ω) (q_seq N j ω) x x' -
            corrLine a ((j : ℝ) + U ω) (q j ω) x x') +
        ∑ j ∈ centeredBlock N with (M : ℤ) < |j|,
          corrPeriodic a N ((j : ℝ) + U_seq N ω) (q_seq N j ω) x x')
      (∑' j : ℤ, corrLine a ((j : ℝ) + U ω) (q j ω) x x' -
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), corrLine a ((j : ℝ) + U ω) (q j ω) x x')
    have hb := abs_add_le ((periodicKernel a 1 (x - U_seq N ω) - periodicKernel a 1 (x - U ω)) -
        (periodicKernel a 1 (x' - U_seq N ω) - periodicKernel a 1 (x' - U ω)) +
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (corrPeriodic a N ((j : ℝ) + U_seq N ω) (q_seq N j ω) x x' -
            corrLine a ((j : ℝ) + U ω) (q j ω) x x'))
      (∑ j ∈ centeredBlock N with (M : ℤ) < |j|,
        corrPeriodic a N ((j : ℝ) + U_seq N ω) (q_seq N j ω) x x')
    have hc := abs_add_le ((periodicKernel a 1 (x - U_seq N ω) - periodicKernel a 1 (x - U ω)) -
        (periodicKernel a 1 (x' - U_seq N ω) - periodicKernel a 1 (x' - U ω)))
      (∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (corrPeriodic a N ((j : ℝ) + U_seq N ω) (q_seq N j ω) x x' -
          corrLine a ((j : ℝ) + U ω) (q j ω) x x'))
    linarith
  have hB12 : Integrable (fun ω ↦ B₁ N ω + B₂ N ω) ℙ := (hB₁_int N).add hB₂_int
  have hB123 : Integrable (fun ω ↦ B₁ N ω + B₂ N ω + B₃ ω) ℙ := hB12.add hB₃_int
  have hBsum_int : Integrable (fun ω ↦ B₁ N ω + B₂ N ω + B₃ ω + B₄ ω) ℙ := hB123.add hB₄_int
  have hD_int : Integrable (fun ω ↦ rectSupNorm R (D ω)) ℙ :=
    hBsum_int.mono' hD_meas (hD_ae_bd.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (rectSupNorm_nonneg R _)]; exact hω)
  have hint_le : ∫ ω, rectSupNorm R (D ω) ∂ℙ ≤
      ∫ ω, B₁ N ω ∂ℙ + ∫ ω, B₂ N ω ∂ℙ + ∫ ω, B₃ ω ∂ℙ + ∫ ω, B₄ ω ∂ℙ := by
    refine (integral_mono_ae hD_int hBsum_int hD_ae_bd).trans_eq ?_
    rw [integral_add hB123 hB₄_int, integral_add hB12 hB₃_int, integral_add (hB₁_int N) hB₂_int]
  have hd1 := hN₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hd2 := hN₂ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by
    have := kernelBoundConst_pos (a := a); positivity)] at hd1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ rectSupNorm_nonneg R _)] at hd2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ rectSupNorm_nonneg R _)]
  change ∫ ω, rectSupNorm R (D ω) ∂ℙ < ε
  linarith [hint_le, hd1, hd2, hB₃_le, hB₄_le, hM_eps]

end Papers.arxiv_2609_28503
