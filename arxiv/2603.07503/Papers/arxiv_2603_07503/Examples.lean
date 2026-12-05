module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cheban, "The Integration of Stepanov
   Remotely Almost Periodic Functions", arXiv:2603.07503, https://arxiv.org/abs/2603.07503.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.MinimalSet
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Instances.Rat
public import Papers.arxiv_2603_07503.MildSolutions

/-!
# Examples Illustrating Minimality vs. Non-Minimality of $\omega$-Limit Sets of Primitives

This module formalizes Section 4 (Examples `exIC1` and `exIC2`) of David Cheban's paper
*The Integration of Stepanov Remotely Almost Periodic Functions* (`arXiv:2603.07503`), illustrating
that the $\omega$-limit set $\omega_F$ of a bounded primitive $F(t) = \int_0^t \varphi(s)\,ds$ of
a remotely almost periodic (or remotely stationary) function $\varphi \in C(\mathbb{R}_{\ge 0},
\mathbb{R})$ can be either minimal or non-minimal:

1. **Example `exIC1` (minimal $\omega_F$)**:
   - $\varphi(t) = \cos(t + \ln(1 + t))$, $\psi(t) = \sin(t + \ln(1 + t))$, and
     $\mu(t) = (1 + \frac{1}{1+t})\cos(t + \ln(1 + t))$ on $\mathbb{R}_{\ge 0}$.
   - $\varphi$, $\psi$, and $\mu$ are remotely $2\pi$-periodic and positively Lagrange stable in
     `continuousMapShiftFlow`, with minimal $\omega$-limit sets
     $\omega^+(\varphi) = \omega^+(\mu) = \{t \mapsto \cos(t + h) \mid h \in \mathbb{R}\}$ and
     $\omega^+(\psi) = \{t \mapsto \sin(t + h) \mid h \in \mathbb{R}\}$, neither is
     asymptotically $2\pi$-periodic, and $\psi$ is a bounded primitive of $\mu$.
2. **Example `exIC2` (non-minimal $\omega_F$)**:
   - $\varphi(t) = \frac{2t}{(\pi^3 + t^2)^{2/3}} \cos((\pi^3 + t^2)^{1/3})$ and
     $F(t) = \sin((\pi^3 + t^2)^{1/3})$ on $\mathbb{R}_{\ge 0}$.
   - $\varphi$ is asymptotically stationary with $\omega^+(\varphi) = \{0\}$ (minimal), whereas
     $F$ satisfies $F(t) = F(0) + \frac{1}{3}\int_0^t \varphi(s)\,ds$ (repaired scaling factor
     from the unscaled formula in `exIC2`(2), with counterexample at $t = 1$), is remotely
     stationary and positively Lagrange stable, and has the non-minimal $\omega$-limit set
     $\omega^+(F) = \{t \mapsto c \mid c \in [-1, 1]\}$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal omegaLimit Topology

namespace Papers.arxiv_2603_07503

/-- Local compact-open metric space structure on `C(ℝ≥0, ℝ)`. -/
noncomputable local instance instMetricSpaceContinuousMapNNRealReal : MetricSpace C(ℝ≥0, ℝ) :=
  have _hlc : LocallyCompactSpace ℝ≥0 := TimeAxis.isClosedEmbedding_toReal.locallyCompactSpace
  have _hsc : SecondCountableTopology ℝ≥0 :=
    TimeAxis.isClosedEmbedding_toReal.secondCountableTopology
  UniformSpace.metricSpace C(ℝ≥0, ℝ)

/-! ### Analytical Helpers for Shift Flows and Primitives on $\mathbb{R}_{\ge 0}$ -/

section ShiftAnalysisHelpers

private lemma continuousMapShiftFlow_apply (h : ℝ≥0) (f : C(ℝ≥0, ℝ)) :
    continuousMapShiftFlow h f = continuousMapTranslate h f :=
  rfl

private lemma tendsto_uniformity_iff_tendsto_dist_zero {ι : Type*} {l : Filter ι}
    {u v : ι → C(ℝ≥0, ℝ)} :
    Tendsto (fun i ↦ (u i, v i)) l (uniformity C(ℝ≥0, ℝ)) ↔
      Tendsto (fun i ↦ dist (u i) (v i)) l (𝓝 0) := by
  rw [(Metric.uniformity_basis_dist (α := C(ℝ≥0, ℝ))).tendsto_right_iff, Metric.tendsto_nhds]
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  rfl

private lemma tendsto_eval_sub_zero_of_tendsto_dist_zero {ι : Type*} {l : Filter ι}
    {u v : ι → C(ℝ≥0, ℝ)} (t₀ : ℝ≥0)
    (h : Tendsto (fun i ↦ dist (u i) (v i)) l (𝓝 0)) :
    Tendsto (fun i ↦ u i t₀ - v i t₀) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev := (ContinuousMap.hasBasis_compactConvergenceUniformity.tendsto_right_iff.mp
    (tendsto_uniformity_iff_tendsto_dist_zero.mpr h))
    ({t₀}, {p : ℝ × ℝ | dist p.1 p.2 < ε}) ⟨isCompact_singleton, Metric.dist_mem_uniformity hε⟩
  filter_upwards [hev] with i hi
  simpa [Real.dist_eq] using hi t₀ rfl

private lemma tendsto_dist_zero_of_forall_box {ι : Type*} {l : Filter ι}
    {u v : ι → C(ℝ≥0, ℝ)}
    (h : ∀ ℓ : ℝ, 0 < ℓ → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      ∀ t ∈ TimeAxis.box ℝ≥0 ℓ, dist (u i t) (v i t) < ε) :
    Tendsto (fun i ↦ dist (u i) (v i)) l (𝓝 0) := by
  refine tendsto_uniformity_iff_tendsto_dist_zero.mp ?_
  rw [ContinuousMap.hasBasis_compactConvergenceUniformity.tendsto_right_iff]
  rintro ⟨K, V⟩ ⟨hK, hV⟩
  obtain ⟨δ, hδ, hδV⟩ := Metric.uniformity_basis_dist.mem_iff.mp hV
  obtain ⟨ℓ, hℓ, hsub⟩ := exists_box_superset_of_isCompact (T := ℝ≥0) hK
  filter_upwards [h ℓ hℓ δ hδ] with i hi t ht
  exact hδV (hi t (hsub ht))

private lemma tendsto_real_unique_dist {f : ℕ → ℝ} {a b : ℝ}
    (ha : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, dist (f n) a < ε)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, dist (f n) b < ε) : a = b := by
  by_contra hne
  have hpos : 0 < dist a b / 2 := half_pos (dist_pos.mpr hne)
  obtain ⟨N₁, hN₁⟩ := ha (dist a b / 2) hpos
  obtain ⟨N₂, hN₂⟩ := hb (dist a b / 2) hpos
  have h1 := hN₁ (max N₁ N₂) (le_max_left N₁ N₂)
  have h2 := hN₂ (max N₁ N₂) (le_max_right N₁ N₂)
  have htri := dist_triangle_left a b (f (max N₁ N₂))
  linarith

private lemma cos_add_int_mul_two_pi (x : ℝ) (m : ℤ) :
    Real.cos (x + (m : ℝ) * (2 * Real.pi)) = Real.cos x := by simp

private lemma sin_add_int_mul_two_pi (x : ℝ) (m : ℤ) :
    Real.sin (x + (m : ℝ) * (2 * Real.pi)) = Real.sin x := by simp

private lemma abs_cos_sub_cos_le_abs (x y : ℝ) :
    |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (Real.hasDerivAt_cos z).hasDerivWithinAt)
    (fun z _ ↦ by rw [Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one z)
    (mem_univ y) (mem_univ x)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h

private lemma abs_sin_sub_sin_le_abs (x y : ℝ) :
    |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (Real.hasDerivAt_sin z).hasDerivWithinAt)
    (fun z _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one z)
    (mem_univ y) (mem_univ x)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h

private lemma tendsto_nnreal_coe_atTop :
    Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
  NNReal.tendsto_coe_atTop.mpr tendsto_id

private lemma abs_log_one_add_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.log (1 + x) - Real.log (1 + y)| ≤ |x - y| := by
  have hle : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |Real.log (1 + b) - Real.log (1 + a)| ≤ |b - a| := by
    intro a b ha hab
    have h1a : 0 < 1 + a := by linarith
    have h1b : 0 < 1 + b := by linarith
    have hratio : 1 ≤ (1 + b) / (1 + a) := (one_le_div h1a).mpr (by linarith)
    have hsub_eq : Real.log (1 + b) - Real.log (1 + a) = Real.log ((1 + b) / (1 + a)) :=
      (Real.log_div h1b.ne' h1a.ne').symm
    have hnonneg : 0 ≤ Real.log ((1 + b) / (1 + a)) := Real.log_nonneg hratio
    have hbound : Real.log ((1 + b) / (1 + a)) ≤ (1 + b) / (1 + a) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hdiv_le : (1 + b) / (1 + a) - 1 ≤ b - a := by
      have hid : (1 + b) / (1 + a) - 1 = (b - a) / (1 + a) := by
        field_simp [h1a.ne']
        ring
      rw [hid]
      exact div_le_self (by linarith) (by linarith)
    rw [hsub_eq, abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hbound.trans hdiv_le
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact hle x y hx hxy
  · exact hle y x hy hyx

/-- Every bounded, uniformly continuous function in `C(ℝ≥0, ℝ)` is positively Lagrange stable
under `continuousMapShiftFlow`. -/
private lemma isPosLagrangeStable_of_bounded_uniformContinuous
    {f : C(ℝ≥0, ℝ)} (hbdd : ∃ R : ℝ, ∀ t : ℝ≥0, |f t| ≤ R)
    (huc : UniformContinuous f) :
    (continuousMapShiftFlow (T := ℝ≥0) (X := ℝ)).IsPosLagrangeStable f := by
  have : Countable ℚ≥0 := Subtype.countable
  obtain ⟨R₀, hR₀⟩ := hbdd
  let R : ℝ := max R₀ 0
  have hR : ∀ t : ℝ≥0, |f t| ≤ R := fun t ↦ (hR₀ t).trans (le_max_left _ _)
  refine isCompact_closure_range_of_subseq_tendsto isCompact_Icc
    (fun h t ↦ abs_le.mp (hR (t + h.1))) fun idx ↦ ?_
  let qPt : ℚ≥0 → ℝ≥0 := fun q ↦ ⟨(q : ℝ), Rat.cast_nonneg.mpr q.2⟩
  let seqQ : ℕ → ℚ≥0 → ℝ := fun n q ↦ f (qPt q + idx n)
  have hseqQ_mem : ∀ n : ℕ, seqQ n ∈ {x : ℚ≥0 → ℝ | ∀ q : ℚ≥0, x q ∈ Icc (-R) R} :=
    fun n q ↦ abs_le.mp (hR (qPt q + idx n))
  obtain ⟨_, _, θ, hθ_mono, hθ_lim⟩ :=
    (isCompact_pi_infinite fun _ : ℚ≥0 ↦ isCompact_Icc (a := -R) (b := R)).tendsto_subseq hseqQ_mem
  have hcau_q : ∀ q : ℚ≥0, CauchySeq (fun k ↦ f (qPt q + idx (θ k))) := fun q ↦
    ((continuous_apply q).continuousAt.tendsto.comp hθ_lim).cauchySeq
  have h_ex : ∃ gLim, Tendsto
      (fun k ↦ (continuousMapShiftFlow (T := ℝ≥0) (X := ℝ)) (idx (θ k)) f) atTop (𝓝 gLim) := by
    refine exists_tendsto_of_uniformCauchy_box (T := ℝ≥0) (E := ℝ) (fun N ε hε ↦ ?_)
    obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc (ε / 3) (by positivity)
    let B : Set ℝ≥0 := TimeAxis.box ℝ≥0 ((N : ℝ) + 1)
    have hB_cpt : IsCompact B := TimeAxis.isCompact_box ((N : ℝ) + 1)
    have hcov : B ⊆ ⋃ t ∈ B, Metric.ball t (δ / 2) := fun x hx ↦
      mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (by positivity)⟩
    obtain ⟨s, _, hs_fin, hs_cov⟩ :=
      hB_cpt.elim_finite_subcover_image (fun t _ ↦ Metric.isOpen_ball) hcov
    have hq_ex : ∀ t : ℝ≥0, ∃ q : ℚ≥0, dist (qPt q) t < δ / 2 := by
      intro t
      obtain ⟨r, hr_lt, hr_gt⟩ := exists_rat_btwn
        (show (t : ℝ) < (t : ℝ) + δ / 2 by linarith)
      by_cases hr0 : 0 ≤ r
      · refine ⟨(⟨r, hr0⟩ : ℚ≥0), ?_⟩
        rw [NNReal.dist_eq]
        change |(r : ℝ) - (t : ℝ)| < δ / 2
        rw [abs_lt]
        constructor <;> linarith
      · push Not at hr0
        refine ⟨0, ?_⟩
        rw [NNReal.dist_eq, abs_lt]
        dsimp [qPt]
        have ht0 : 0 ≤ (t : ℝ) := t.2
        have hr_cast : (r : ℝ) < 0 := Rat.cast_lt_zero.mpr hr0
        constructor <;> linarith
    choose qOf hqOf using hq_ex
    have hKOf_ex : ∀ t : ℝ≥0, ∃ K₀ : ℕ, ∀ m ≥ K₀, ∀ n ≥ K₀,
        dist (f (qPt (qOf t) + idx (θ m))) (f (qPt (qOf t) + idx (θ n))) < ε / 3 :=
      fun t ↦ Metric.cauchySeq_iff.mp (hcau_q (qOf t)) (ε / 3) (by positivity)
    choose KOf hKOf using hKOf_ex
    let K : ℕ := hs_fin.toFinset.sup KOf
    refine ⟨K, fun m hm n hn x hx ↦ ?_⟩
    obtain ⟨t, hts, hxt⟩ := mem_iUnion₂.mp (hs_cov hx)
    have hxt' : dist x t < δ / 2 := Metric.mem_ball.mp hxt
    have hxq : dist x (qPt (qOf t)) < δ :=
      (dist_triangle_right x (qPt (qOf t)) t).trans_lt (by linarith [hqOf t, hxt'])
    have h_shift_dist : ∀ h : ℝ≥0, dist (x + h) (qPt (qOf t) + h) < δ := fun h ↦ by
      simpa [NNReal.dist_eq, Real.dist_eq] using hxq
    have h1 : |f (x + idx (θ m)) - f (qPt (qOf t) + idx (θ m))| < ε / 3 := by
      simpa [Real.dist_eq] using hδ_uc (h_shift_dist (idx (θ m)))
    have h2 : |f (qPt (qOf t) + idx (θ m)) - f (qPt (qOf t) + idx (θ n))| < ε / 3 := by
      have hK_le : KOf t ≤ K := Finset.le_sup (hs_fin.mem_toFinset.mpr hts)
      simpa [Real.dist_eq] using hKOf t m (hK_le.trans hm) n (hK_le.trans hn)
    have h3 : |f (qPt (qOf t) + idx (θ n)) - f (x + idx (θ n))| < ε / 3 := by
      rw [abs_sub_comm]
      simpa [Real.dist_eq] using hδ_uc (h_shift_dist (idx (θ n)))
    have htri1 := abs_sub_le (f (x + idx (θ m)))
      (f (qPt (qOf t) + idx (θ m))) (f (qPt (qOf t) + idx (θ n)))
    have htri2 := abs_sub_le (f (x + idx (θ m)))
      (f (qPt (qOf t) + idx (θ n))) (f (x + idx (θ n)))
    change |f (x + idx (θ m)) - f (x + idx (θ n))| < ε
    linarith
  obtain ⟨gLim, hgLim⟩ := h_ex
  exact ⟨θ, gLim, hθ_mono, hgLim⟩

/-- Expressing `LocLp.intervalIntegral (ContinuousMap.toLocLp p g) 0 t` on `ℝ≥0` via the
Fundamental Theorem of Calculus on `[0, (t : ℝ)]`. -/
private lemma continuousMap_intervalIntegral_eq_sub_of_hasDerivAt
    {g : C(ℝ≥0, ℝ)} {F_real G : ℝ → ℝ}
    (hg : ∀ s : ℝ≥0, g s = G s)
    (hG_cont : ContinuousOn G (Ici (0 : ℝ)))
    (hderiv : ∀ x : ℝ, 0 ≤ x → HasDerivAt F_real (G x) x)
    (p : ℝ) [Fact (1 ≤ p)] (t : ℝ≥0) :
    LocLp.intervalIntegral (ContinuousMap.toLocLp p g) 0 t = F_real t - F_real 0 := by
  have ht0 : (0 : ℝ≥0) ≤ t := t.2
  rw [LocLp.intervalIntegral_of_le (ContinuousMap.toLocLp p g) ht0]
  have hae : ((ContinuousMap.toLocLp p g).1 : ℝ≥0 → ℝ) =ᵐ[
      (TimeAxis.measure ℝ≥0).restrict (Icc (0 : ℝ≥0) t)] g :=
    ae_restrict_of_ae (ContinuousMap.coeFn_toLocLp p g)
  rw [integral_congr_ae hae]
  have hsub_eq : (fun s : ℝ≥0 ↦ g s) = fun s : ℝ≥0 ↦ G (TimeAxis.toReal s) := by
    ext s
    exact hg s
  rw [hsub_eq]
  have hIcc : TimeAxis.toReal '' Icc (0 : ℝ≥0) t = Icc (0 : ℝ) (t : ℝ) :=
    TimeAxis.toReal_image_Icc ht0
  have hG_aestr : AEStronglyMeasurable G
      (Measure.map (TimeAxis.toReal (T := ℝ≥0))
        ((TimeAxis.measure ℝ≥0).restrict (Icc (0 : ℝ≥0) t))) := by
    rw [TimeAxis.map_toReal_restrict measurableSet_Icc, hIcc]
    exact (hG_cont.mono fun x hx ↦ (mem_Icc.mp hx).1).aestronglyMeasurable measurableSet_Icc
  rw [← integral_map TimeAxis.measurableEmbedding_toReal.measurable.aemeasurable hG_aestr,
    TimeAxis.map_toReal_restrict measurableSet_Icc, hIcc]
  change ∫ x in Icc (0 : ℝ) (t : ℝ), G x = F_real t - F_real 0
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (a := (0 : ℝ)) (b := (t : ℝ)) t.2]
  have huIcc : uIcc (0 : ℝ) (t : ℝ) = Icc (0 : ℝ) (t : ℝ) := uIcc_of_le t.2
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_) ?_
  · rw [huIcc] at hx
    exact hderiv x (mem_Icc.mp hx).1
  · refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact hG_cont.mono fun x hx ↦ (mem_Icc.mp hx).1

/-- Sequential convergence along $h_n \to +\infty$ places the limit in $\omega^+(f)$. -/
private lemma mem_omegaLimit_of_tendsto_seq {f g : C(ℝ≥0, ℝ)}
    {h : ℕ → ℝ≥0} (hh_top : Tendsto h atTop atTop)
    (hh_lim : Tendsto (fun n : ℕ ↦ continuousMapShiftFlow (h n) f) atTop (𝓝 g)) :
    g ∈ ω⁺ continuousMapShiftFlow {f} := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently]
  intro U hU
  rw [Filter.frequently_atTop]
  intro L
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hh_lim hU)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_atTop.mp hh_top L)
  let n : ℕ := max N₁ N₂
  exact ⟨h n, hN₂ n (le_max_right N₁ N₂), hN₁ n (le_max_left N₁ N₂)⟩

/-- Sequential extraction for points of $\omega^+(f)$ in `C(ℝ≥0, ℝ)`. -/
private lemma exists_seq_tendsto_of_mem_omegaLimit {f g : C(ℝ≥0, ℝ)}
    (hg : g ∈ ω⁺ continuousMapShiftFlow {f}) :
    ∃ h : ℕ → ℝ≥0, Tendsto h atTop atTop ∧
      Tendsto (fun n : ℕ ↦ continuousMapShiftFlow (h n) f) atTop (𝓝 g) := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently] at hg
  have hex : ∀ n : ℕ, ∃ t : ℝ≥0, (⟨(n : ℝ), Nat.cast_nonneg n⟩ : ℝ≥0) ≤ t ∧
      continuousMapShiftFlow t f ∈ Metric.ball g (1 / ((n : ℝ) + 1)) := fun n ↦
    Filter.frequently_atTop.mp (hg _ (Metric.ball_mem_nhds g (by positivity)))
      ⟨(n : ℝ), Nat.cast_nonneg n⟩
  choose h hh_ge hh_ball using hex
  refine ⟨h, tendsto_atTop.mpr fun b ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge (b : ℝ)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    exact (Subtype.mk_le_mk.mpr (hN.trans (Nat.cast_le.mpr hn))).trans (hh_ge n)
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ (hh_ball n).trans ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hn_pos]
    have h1 : 1 / ε < (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith

/-- Asymptotically equivalent trajectories in `C(ℝ≥0, ℝ)` share the same forward $\omega$-limit set
under `continuousMapShiftFlow`. -/
private lemma omegaLimit_eq_of_tendsto_dist_zero {f g : C(ℝ≥0, ℝ)}
    (hlim : Tendsto (fun t : ℝ≥0 ↦ dist (continuousMapShiftFlow t f) (continuousMapShiftFlow t g))
      atTop (𝓝 0)) :
    ω⁺ continuousMapShiftFlow {f} = ω⁺ continuousMapShiftFlow {g} := by
  have hsub : ∀ {u v : C(ℝ≥0, ℝ)},
      Tendsto (fun t : ℝ≥0 ↦ dist (continuousMapShiftFlow t u) (continuousMapShiftFlow t v))
        atTop (𝓝 0) →
      ω⁺ continuousMapShiftFlow {u} ⊆ ω⁺ continuousMapShiftFlow {v} := by
    intro u v huv w hw
    rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently] at hw ⊢
    intro U hU
    rw [Filter.frequently_atTop]
    intro L
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
    obtain ⟨L₂, hL₂⟩ := Metric.tendsto_atTop.mp huv (ε / 2) (half_pos hε)
    obtain ⟨t, ht_ge, ht_ball⟩ :=
      Filter.frequently_atTop.mp (hw _ (Metric.ball_mem_nhds w (half_pos hε))) (max L L₂)
    have hdist : dist (continuousMapShiftFlow t u) (continuousMapShiftFlow t v) < ε / 2 := by
      simpa [Real.dist_eq] using hL₂ t ((le_max_right L L₂).trans ht_ge)
    have hlt : dist (continuousMapShiftFlow t v) w < ε :=
      (dist_triangle_left (continuousMapShiftFlow t v) w (continuousMapShiftFlow t u)).trans_lt
        (by linarith [Metric.mem_ball.mp ht_ball])
    exact ⟨t, (le_max_left L L₂).trans ht_ge, hball hlt⟩
  exact Subset.antisymm (hsub hlim) (hsub (hlim.congr fun t ↦ dist_comm _ _))

end ShiftAnalysisHelpers

/-! ### Section 4, Example `exIC1`: Minimal $\omega$-Limit Set of a Bounded Primitive -/

section Example1

lemma one_add_nnreal_ne_zero (t : ℝ≥0) : 1 + (t : ℝ) ≠ 0 := by
  have ht0 : 0 ≤ (t : ℝ) := t.2
  linarith

/-- The function $\varphi(t) = \cos(t + \ln(1 + t))$ for $t \in \mathbb{R}_{\ge 0}$ (`exIC1`). -/
noncomputable def example1Phi : C(ℝ≥0, ℝ) :=
  ⟨fun t : ℝ≥0 ↦ Real.cos ((t : ℝ) + Real.log (1 + (t : ℝ))),
    Real.continuous_cos.comp (continuous_subtype_val.add
      (Real.continuousOn_log.comp_continuous (continuous_const.add continuous_subtype_val)
        one_add_nnreal_ne_zero))⟩

/-- The function $\psi(t) = \sin(t + \ln(1 + t))$ for $t \in \mathbb{R}_{\ge 0}$ (`exIC1`). -/
noncomputable def example1Psi : C(ℝ≥0, ℝ) :=
  ⟨fun t : ℝ≥0 ↦ Real.sin ((t : ℝ) + Real.log (1 + (t : ℝ))),
    Real.continuous_sin.comp (continuous_subtype_val.add
      (Real.continuousOn_log.comp_continuous (continuous_const.add continuous_subtype_val)
        one_add_nnreal_ne_zero))⟩

/-- The forcing function $\mu(t) = (1 + \frac{1}{1 + t}) \cos(t + \ln(1 + t))$ for
$t \in \mathbb{R}_{\ge 0}$ (`exIC1`, `(eqF8)`). -/
noncomputable def example1Mu : C(ℝ≥0, ℝ) :=
  ⟨fun t : ℝ≥0 ↦ (1 + 1 / (1 + (t : ℝ))) * Real.cos ((t : ℝ) + Real.log (1 + (t : ℝ))),
    (continuous_const.add (continuous_const.div (continuous_const.add continuous_subtype_val)
      one_add_nnreal_ne_zero)).mul example1Phi.continuous⟩

@[simp]
lemma example1Phi_apply (t : ℝ≥0) :
    example1Phi t = Real.cos ((t : ℝ) + Real.log (1 + (t : ℝ))) :=
  rfl

@[simp]
lemma example1Psi_apply (t : ℝ≥0) :
    example1Psi t = Real.sin ((t : ℝ) + Real.log (1 + (t : ℝ))) :=
  rfl

@[simp]
lemma example1Mu_apply (t : ℝ≥0) :
    example1Mu t = (1 + 1 / (1 + (t : ℝ))) * Real.cos ((t : ℝ) + Real.log (1 + (t : ℝ))) :=
  rfl

private lemma tendsto_log_shift_sub_atTop (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun t : ℝ≥0 ↦ Real.log (1 + (t : ℝ) + c) - Real.log (1 + (t : ℝ))) atTop (𝓝 0) := by
  refine squeeze_zero (fun t ↦ sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith)))
    (g := fun t : ℝ≥0 ↦ c / (1 + (t : ℝ))) (fun t ↦ ?_) ?_
  · have h1 : 0 < 1 + (t : ℝ) := by positivity
    have h2 : 0 < 1 + (t : ℝ) + c := by positivity
    rw [← Real.log_div h2.ne' h1.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp [h1.ne']
    ring
  · have hlim : Tendsto (fun t : ℝ≥0 ↦ 1 + (t : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_nnreal_coe_atTop
    simpa using tendsto_const_nhds.div_atTop hlim

private lemma isContinuousRemotelyPeriodic_trig_phase {trig : ℝ → ℝ}
    (htrig_cont : Continuous trig)
    (htrig_per : ∀ x : ℝ, ∀ m : ℤ, trig (x + (m : ℝ) * (2 * Real.pi)) = trig x)
    (htrig_lip : ∀ x y : ℝ, |trig x - trig y| ≤ |x - y|) :
    IsContinuousRemotelyPeriodic ⟨2 * Real.pi, by positivity⟩
      ⟨fun t : ℝ≥0 ↦ trig ((t : ℝ) + Real.log (1 + (t : ℝ))),
        htrig_cont.comp (continuous_subtype_val.add
          (Real.continuousOn_log.comp_continuous (continuous_const.add continuous_subtype_val)
            one_add_nnreal_ne_zero))⟩ := by
  let τ : ℝ≥0 := ⟨2 * Real.pi, by positivity⟩
  refine ⟨by exact_mod_cast Real.two_pi_pos, ?_⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun t : ℝ≥0 ↦ Real.log (1 + (t : ℝ) + 2 * Real.pi) - Real.log (1 + (t : ℝ)))
    (fun t ↦ ?_) (tendsto_log_shift_sub_atTop (2 * Real.pi) (by positivity))
  rw [Real.norm_eq_abs]
  change |trig (((t + τ : ℝ≥0) : ℝ) + Real.log (1 + ((t + τ : ℝ≥0) : ℝ))) -
    trig ((t : ℝ) + Real.log (1 + (t : ℝ)))| ≤ _
  have htrig_shift : trig (((t + τ : ℝ≥0) : ℝ) + Real.log (1 + ((t + τ : ℝ≥0) : ℝ))) =
      trig ((t : ℝ) + Real.log (1 + (t : ℝ) + 2 * Real.pi)) := by
    have hrew : ((t + τ : ℝ≥0) : ℝ) + Real.log (1 + ((t + τ : ℝ≥0) : ℝ)) =
        ((t : ℝ) + Real.log (1 + (t : ℝ) + 2 * Real.pi)) + (1 : ℤ) * (2 * Real.pi) := by
      have hτ : (τ : ℝ) = 2 * Real.pi := rfl
      rw [NNReal.coe_add, hτ, Int.cast_one, one_mul, ← add_assoc (1 : ℝ)]
      ring
    rw [hrew, htrig_per]
  rw [htrig_shift]
  refine (htrig_lip _ _).trans (le_of_eq ?_)
  have hdiff : ((t : ℝ) + Real.log (1 + (t : ℝ) + 2 * Real.pi)) -
      ((t : ℝ) + Real.log (1 + (t : ℝ))) =
      Real.log (1 + (t : ℝ) + 2 * Real.pi) - Real.log (1 + (t : ℝ)) := by ring
  rw [hdiff, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity)
    (by linarith [Real.two_pi_pos])))]

private lemma isPosLagrangeStable_trig_phase {trig : ℝ → ℝ}
    (htrig_cont : Continuous trig)
    (htrig_bdd : ∀ x : ℝ, |trig x| ≤ 1)
    (htrig_lip : ∀ x y : ℝ, |trig x - trig y| ≤ |x - y|) :
    (continuousMapShiftFlow (T := ℝ≥0) (X := ℝ)).IsPosLagrangeStable
      ⟨fun t : ℝ≥0 ↦ trig ((t : ℝ) + Real.log (1 + (t : ℝ))),
        htrig_cont.comp (continuous_subtype_val.add
          (Real.continuousOn_log.comp_continuous (continuous_const.add continuous_subtype_val)
            one_add_nnreal_ne_zero))⟩ := by
  refine isPosLagrangeStable_of_bounded_uniformContinuous
    ⟨1, fun t ↦ htrig_bdd _⟩ ?_
  refine LipschitzWith.uniformContinuous (K := 2) fun s t ↦ ?_
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [edist_dist, edist_dist, ENNReal.coe_ofNat, h2, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  change |trig ((s : ℝ) + Real.log (1 + (s : ℝ))) - trig ((t : ℝ) + Real.log (1 + (t : ℝ)))| ≤
    2 * |(s : ℝ) - (t : ℝ)|
  refine (htrig_lip _ _).trans ?_
  have hdiff : ((s : ℝ) + Real.log (1 + (s : ℝ))) - ((t : ℝ) + Real.log (1 + (t : ℝ))) =
      ((s : ℝ) - (t : ℝ)) + (Real.log (1 + (s : ℝ)) - Real.log (1 + (t : ℝ))) := by ring
  rw [hdiff]
  have htri : |((s : ℝ) - (t : ℝ)) + (Real.log (1 + (s : ℝ)) - Real.log (1 + (t : ℝ)))| ≤
      |(s : ℝ) - (t : ℝ)| + |Real.log (1 + (s : ℝ)) - Real.log (1 + (t : ℝ))| :=
    abs_add_le _ _
  have hlog : |Real.log (1 + (s : ℝ)) - Real.log (1 + (t : ℝ))| ≤ |(s : ℝ) - (t : ℝ)| :=
    abs_log_one_add_sub_le s.2 t.2
  linarith

/-- **Example `exIC1`(1)**: $\varphi(t) = \cos(t + \ln(1 + t))$ is remotely $2\pi$-periodic. -/
theorem isContinuousRemotelyPeriodic_example1Phi :
    IsContinuousRemotelyPeriodic ⟨2 * Real.pi, by positivity⟩ example1Phi :=
  isContinuousRemotelyPeriodic_trig_phase Real.continuous_cos
    cos_add_int_mul_two_pi abs_cos_sub_cos_le_abs

/-- **Example `exIC1`**: $\psi(t) = \sin(t + \ln(1 + t))$ is remotely $2\pi$-periodic. -/
theorem isContinuousRemotelyPeriodic_example1Psi :
    IsContinuousRemotelyPeriodic ⟨2 * Real.pi, by positivity⟩ example1Psi :=
  isContinuousRemotelyPeriodic_trig_phase Real.continuous_sin
    sin_add_int_mul_two_pi abs_sin_sub_sin_le_abs

/-- **Example `exIC1`(2)–(4)**: $\varphi$ is bounded and uniformly continuous on
$\mathbb{R}_{\ge 0}$, so $\varphi$ is positively Lagrange stable in `continuousMapShiftFlow`. -/
theorem isPosLagrangeStable_example1Phi :
    continuousMapShiftFlow.IsPosLagrangeStable example1Phi :=
  isPosLagrangeStable_trig_phase Real.continuous_cos Real.abs_cos_le_one abs_cos_sub_cos_le_abs

/-- **Example `exIC1`**: $\psi(t) = \sin(t + \ln(1 + t))$ is positively Lagrange stable in
`continuousMapShiftFlow`. -/
theorem isPosLagrangeStable_example1Psi :
    continuousMapShiftFlow.IsPosLagrangeStable example1Psi :=
  isPosLagrangeStable_trig_phase Real.continuous_sin Real.abs_sin_le_one abs_sin_sub_sin_le_abs

private lemma exists_add_log_eq (y : ℝ) (hy : 0 ≤ y) :
    ∃ s : ℝ, 0 ≤ s ∧ s + Real.log (1 + s) = y := by
  let f : ℝ → ℝ := fun x ↦ x + Real.log (1 + x)
  have hf_cont : ContinuousOn f (Icc 0 y) :=
    continuousOn_id.add (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
      fun x hx ↦ by
        have hx0 : 0 ≤ x := (mem_Icc.mp hx).1
        change 1 + x ≠ 0
        linarith)
  have hf0 : f 0 = 0 := by simp [f]
  have hfy : y ≤ f y := by
    dsimp [f]
    linarith [Real.log_nonneg (show 1 ≤ 1 + y by linarith)]
  have hy_mem : y ∈ Icc (f 0) (f y) := ⟨hf0.symm ▸ hy, hfy⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hy hf_cont hy_mem
  exact ⟨s, hs_mem.1, hs_eq⟩

private lemma exists_seq_phase_mod_two_pi (h : ℝ) :
    ∃ (M : ℕ) (s : ℕ → ℝ≥0),
      Tendsto s atTop atTop ∧
      ∀ n : ℕ, (s n : ℝ) + Real.log (1 + (s n : ℝ)) =
        h + ((M + n : ℕ) : ℝ) * (2 * Real.pi) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (-h / (2 * Real.pi))
  have hy_nonneg : ∀ n : ℕ, 0 ≤ h + ((M + n : ℕ) : ℝ) * (2 * Real.pi) := by
    intro n
    have h1 : -h ≤ (M : ℝ) * (2 * Real.pi) := (div_le_iff₀ Real.two_pi_pos).mp hM
    have h2 : (M : ℝ) * (2 * Real.pi) ≤ ((M + n : ℕ) : ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right M n) Real.two_pi_pos.le
    linarith
  choose raw hs_nonneg hs_eq using fun n : ℕ ↦
    exists_add_log_eq (h + ((M + n : ℕ) : ℝ) * (2 * Real.pi)) (hy_nonneg n)
  let s : ℕ → ℝ≥0 := fun n ↦ ⟨raw n, hs_nonneg n⟩
  refine ⟨M, s, tendsto_atTop.mpr fun b ↦ ?_, hs_eq⟩
  have h_y_top : Tendsto (fun n : ℕ ↦ h + ((M + n : ℕ) : ℝ) * (2 * Real.pi)) atTop atTop := by
    have hnat : Tendsto (fun n : ℕ ↦ ((M + n : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat M).congr fun n ↦ Nat.add_comm n M)
    exact tendsto_atTop_add_const_left atTop h
      (Tendsto.atTop_mul_const Real.two_pi_pos hnat)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp h_y_top (2 * (b : ℝ)))
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hlog_le : Real.log (1 + raw n) ≤ raw n :=
    (Real.log_le_sub_one_of_pos (by linarith [hs_nonneg n])).trans (by linarith)
  have hy_n := hN n hn
  have h_eq_n := hs_eq n
  have hb_le : (b : ℝ) ≤ raw n := by linarith
  exact Subtype.mk_le_mk.mpr hb_le

private lemma omegaLimit_trig_phase_eq {trig : ℝ → ℝ}
    (htrig_cont : Continuous trig)
    (htrig_per : ∀ x : ℝ, ∀ m : ℤ, trig (x + (m : ℝ) * (2 * Real.pi)) = trig x)
    (htrig_lip : ∀ x y : ℝ, |trig x - trig y| ≤ |x - y|) :
    ω⁺ continuousMapShiftFlow
        {⟨fun t : ℝ≥0 ↦ trig ((t : ℝ) + Real.log (1 + (t : ℝ))),
          htrig_cont.comp (continuous_subtype_val.add
            (Real.continuousOn_log.comp_continuous (continuous_const.add continuous_subtype_val)
              one_add_nnreal_ne_zero))⟩} =
      range (fun h : ℝ ↦ ⟨fun t : ℝ≥0 ↦ trig ((t : ℝ) + h), by fun_prop⟩) := by
  let f₀ : C(ℝ≥0, ℝ) :=
    ⟨fun t : ℝ≥0 ↦ trig ((t : ℝ) + Real.log (1 + (t : ℝ))),
      htrig_cont.comp (continuous_subtype_val.add
        (Real.continuousOn_log.comp_continuous (continuous_const.add continuous_subtype_val)
          one_add_nnreal_ne_zero))⟩
  change ω⁺ continuousMapShiftFlow {f₀} = _
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨h, hh_top, hh_lim⟩ := exists_seq_tendsto_of_mem_omegaLimit hg
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hh_top (1 : ℝ≥0))
    let m : ℕ → ℤ := fun n ↦ ⌊((h (n + N₀) : ℝ) + Real.log (h (n + N₀) : ℝ)) / (2 * Real.pi)⌋
    let τ : ℕ → ℝ := fun n ↦
      ((h (n + N₀) : ℝ) + Real.log (h (n + N₀) : ℝ)) - (m n : ℝ) * (2 * Real.pi)
    have hτ_mem : ∀ n : ℕ, τ n ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      intro n
      dsimp [τ, m]
      constructor
      · have h1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le
          (((h (n + N₀) : ℝ) + Real.log (h (n + N₀) : ℝ)) / (2 * Real.pi)))
        linarith
      · have h2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one
          (((h (n + N₀) : ℝ) + Real.log (h (n + N₀) : ℝ)) / (2 * Real.pi)))
        linarith
    obtain ⟨τ₀, _, θ, hθ_mono, hθ_lim⟩ := isCompact_Icc.tendsto_subseq hτ_mem
    refine ⟨τ₀, ?_⟩
    ext t
    have h_idx_top : Tendsto (fun k : ℕ ↦ θ k + N₀) atTop atTop :=
      (tendsto_add_atTop_nat N₀).comp hθ_mono.tendsto_atTop
    have h_eval_dist : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
        dist (f₀ (t + h (θ k + N₀))) (g t) < ε := by
      have hunif := Metric.tendstoUniformlyOn_iff.mp
        (tendsto_continuousMap_iff_forall_box.mp hh_lim (t.1 + 1)
          (add_pos_of_nonneg_of_pos t.2 zero_lt_one))
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif ε hε)
      obtain ⟨K, hK⟩ := eventually_atTop.mp (tendsto_atTop.mp h_idx_top N)
      refine ⟨K, fun k hk ↦ ?_⟩
      have ht_box : t ∈ TimeAxis.box ℝ≥0 (t.1 + 1) := by
        rw [TimeAxis.mem_box]
        exact (abs_of_nonneg t.2).trans_le (le_add_of_nonneg_right zero_le_one)
      have hdist := hN (θ k + N₀) (hK k hk) t ht_box
      rwa [dist_comm] at hdist
    have h_h_top : Tendsto (fun k : ℕ ↦ (h (θ k + N₀) : ℝ)) atTop atTop :=
      tendsto_nnreal_coe_atTop.comp (hh_top.comp h_idx_top)
    have h_log_lim : Tendsto
        (fun k : ℕ ↦ Real.log (1 + (1 + (t : ℝ)) / (h (θ k + N₀) : ℝ))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun k : ℕ ↦ 1 + (1 + (t : ℝ)) / (h (θ k + N₀) : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h_h_top)
      have h1 : Real.log 1 = 0 := Real.log_one
      rw [← h1]
      exact (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
    have h_eq_k : ∀ k : ℕ, f₀ (t + h (θ k + N₀)) =
        trig ((t : ℝ) + τ (θ k) + Real.log (1 + (1 + (t : ℝ)) / (h (θ k + N₀) : ℝ))) := by
      intro k
      have hh1 : (1 : ℝ) ≤ (h (θ k + N₀) : ℝ) :=
        Subtype.mk_le_mk.mp (hN₀ (θ k + N₀) (Nat.le_add_left N₀ (θ k)))
      have hhpos : 0 < (h (θ k + N₀) : ℝ) := by linarith
      have hlog_split : Real.log (1 + (t : ℝ) + (h (θ k + N₀) : ℝ)) =
          Real.log (h (θ k + N₀) : ℝ) + Real.log (1 + (1 + (t : ℝ)) / (h (θ k + N₀) : ℝ)) := by
        have hprod : 1 + (t : ℝ) + (h (θ k + N₀) : ℝ) =
            (h (θ k + N₀) : ℝ) * (1 + (1 + (t : ℝ)) / (h (θ k + N₀) : ℝ)) := by
          field_simp [hhpos.ne']
          ring
        rw [hprod, Real.log_mul hhpos.ne' (by positivity)]
      have harg : ((t + h (θ k + N₀) : ℝ≥0) : ℝ) +
          Real.log (1 + ((t + h (θ k + N₀) : ℝ≥0) : ℝ)) =
          ((t : ℝ) + τ (θ k) + Real.log (1 + (1 + (t : ℝ)) / (h (θ k + N₀) : ℝ))) +
            (m (θ k) : ℝ) * (2 * Real.pi) := by
        simp only [NNReal.coe_add, ← add_assoc]
        rw [hlog_split]
        dsimp [τ]
        ring
      change trig (((t + h (θ k + N₀) : ℝ≥0) : ℝ) +
        Real.log (1 + ((t + h (θ k + N₀) : ℝ≥0) : ℝ))) = _
      rw [harg, htrig_per]
    have h_trig_lim : Tendsto (fun k : ℕ ↦ f₀ (t + h (θ k + N₀))) atTop
        (𝓝 (trig ((t : ℝ) + τ₀))) := by
      refine Tendsto.congr (fun k ↦ (h_eq_k k).symm) ?_
      have harg_lim : Tendsto
          (fun k : ℕ ↦ (t : ℝ) + τ (θ k) +
            Real.log (1 + (1 + (t : ℝ)) / (h (θ k + N₀) : ℝ)))
          atTop (𝓝 ((t : ℝ) + τ₀)) := by
        simpa using (tendsto_const_nhds.add hθ_lim).add h_log_lim
      exact htrig_cont.continuousAt.tendsto.comp harg_lim
    have h_trig_dist : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
        dist (f₀ (t + h (θ k + N₀))) (trig ((t : ℝ) + τ₀)) < ε :=
      Metric.tendsto_atTop.mp h_trig_lim
    exact tendsto_real_unique_dist h_trig_dist h_eval_dist
  · rintro ⟨h, rfl⟩
    obtain ⟨M, s, hs_top, hs_eq⟩ := exists_seq_phase_mod_two_pi h
    refine mem_omegaLimit_of_tendsto_seq hs_top (tendsto_continuousMap_iff_forall_box.mpr ?_)
    intro ℓ hℓ
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h_s_top : Tendsto (fun n : ℕ ↦ (s n : ℝ)) atTop atTop :=
      tendsto_nnreal_coe_atTop.comp hs_top
    have h_bound_lim : Tendsto (fun n : ℕ ↦ ℓ / (1 + (s n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1 h_s_top)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_bound_lim ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
    have ht_le : (t : ℝ) ≤ ℓ := (abs_le.mp (TimeAxis.mem_box.mp ht)).2
    have h1s : 0 < 1 + (s n : ℝ) := by positivity
    have hlog_split : Real.log (1 + (t : ℝ) + (s n : ℝ)) =
        Real.log (1 + (s n : ℝ)) + Real.log (1 + (t : ℝ) / (1 + (s n : ℝ))) := by
      have hprod : 1 + (t : ℝ) + (s n : ℝ) =
          (1 + (s n : ℝ)) * (1 + (t : ℝ) / (1 + (s n : ℝ))) := by
        field_simp [h1s.ne']
        ring
      rw [hprod, Real.log_mul h1s.ne' (by positivity)]
    have harg : ((t + s n : ℝ≥0) : ℝ) + Real.log (1 + ((t + s n : ℝ≥0) : ℝ)) =
        ((t : ℝ) + h + Real.log (1 + (t : ℝ) / (1 + (s n : ℝ)))) +
          ((M + n : ℕ) : ℤ) * (2 * Real.pi) := by
      simp only [NNReal.coe_add, Int.cast_natCast, ← add_assoc]
      rw [hlog_split]
      linarith [hs_eq n]
    rw [Real.dist_eq, ContinuousMap.coe_mk, continuousMapShiftFlow_apply,
      continuousMapTranslate_apply, abs_sub_comm]
    change |trig (((t + s n : ℝ≥0) : ℝ) + Real.log (1 + ((t + s n : ℝ≥0) : ℝ))) -
      trig ((t : ℝ) + h)| < ε
    rw [harg, htrig_per]
    have hle1 : |trig ((t : ℝ) + h + Real.log (1 + (t : ℝ) / (1 + (s n : ℝ)))) -
        trig ((t : ℝ) + h)| ≤ Real.log (1 + (t : ℝ) / (1 + (s n : ℝ))) := by
      refine (htrig_lip _ _).trans (le_of_eq ?_)
      have hsub : ((t : ℝ) + h + Real.log (1 + (t : ℝ) / (1 + (s n : ℝ)))) - ((t : ℝ) + h) =
          Real.log (1 + (t : ℝ) / (1 + (s n : ℝ))) := by ring
      rw [hsub, abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))]
    have hle2 : Real.log (1 + (t : ℝ) / (1 + (s n : ℝ))) ≤ (t : ℝ) / (1 + (s n : ℝ)) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hle3 : (t : ℝ) / (1 + (s n : ℝ)) ≤ ℓ / (1 + (s n : ℝ)) :=
      div_le_div_of_nonneg_right ht_le h1s.le
    have hN' : ℓ / (1 + (s n : ℝ)) < ε := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact (hle1.trans (hle2.trans hle3)).trans_lt hN'

private lemma isMinimalSet_range_trig_shift {trig : ℝ → ℝ}
    (htrig_cont : Continuous trig)
    (htrig_per : ∀ x : ℝ, ∀ m : ℤ, trig (x + (m : ℝ) * (2 * Real.pi)) = trig x)
    {M : Set C(ℝ≥0, ℝ)}
    (hM_eq : M = range (fun h : ℝ ↦ ⟨fun t : ℝ≥0 ↦ trig ((t : ℝ) + h), by fun_prop⟩))
    (hM_cl : IsClosed M) :
    (continuousMapShiftFlow (T := ℝ≥0) (X := ℝ)).IsMinimalSet M := by
  rw [continuousMapShiftFlow.isMinimalSet_iff_forall_closure_orbit_eq]
  refine ⟨hM_cl, ?_, fun x hx ↦ ?_⟩
  · rw [hM_eq]
    exact ⟨_, 0, rfl⟩
  · rw [hM_eq] at hx ⊢
    obtain ⟨h, rfl⟩ := hx
    refine Subset.antisymm (closure_minimal ?_ (hM_eq ▸ hM_cl)) ?_
    · rintro _ ⟨s, rfl⟩
      refine ⟨h + (s : ℝ), ?_⟩
      ext t
      change trig ((t : ℝ) + (h + (s : ℝ))) = trig (((t + s : ℝ≥0) : ℝ) + h)
      rw [NNReal.coe_add]
      ring_nf
    · rintro _ ⟨h', rfl⟩
      obtain ⟨k, hk⟩ := exists_nat_ge ((h - h') / (2 * Real.pi))
      have hs_nonneg : 0 ≤ (h' - h) + (k : ℝ) * (2 * Real.pi) := by
        have h1 : h - h' ≤ (k : ℝ) * (2 * Real.pi) := (div_le_iff₀ Real.two_pi_pos).mp hk
        linarith
      let s : ℝ≥0 := ⟨(h' - h) + (k : ℝ) * (2 * Real.pi), hs_nonneg⟩
      refine subset_closure ⟨s, ?_⟩
      ext t
      change trig (((t + s : ℝ≥0) : ℝ) + h) = trig ((t : ℝ) + h')
      have hs_val : (s : ℝ) = (h' - h) + (k : ℝ) * (2 * Real.pi) := rfl
      have harg : ((t + s : ℝ≥0) : ℝ) + h = ((t : ℝ) + h') + (k : ℤ) * (2 * Real.pi) := by
        rw [NNReal.coe_add, hs_val, Int.cast_natCast]
        ring
      rw [harg, htrig_per]

/-- **Example `exIC1`(5)**:
$\omega^+(\varphi) = \{t \mapsto \cos(t + h) \mid h \in \mathbb{R}\}$. -/
theorem omegaLimit_example1Phi_eq :
    ω⁺ continuousMapShiftFlow {example1Phi} =
      range (fun h : ℝ ↦ ⟨fun t : ℝ≥0 ↦ Real.cos (t + h), by fun_prop⟩) :=
  omegaLimit_trig_phase_eq Real.continuous_cos cos_add_int_mul_two_pi abs_cos_sub_cos_le_abs

/-- **Example `exIC1`**:
$\omega^+(\psi) = \{t \mapsto \sin(t + h) \mid h \in \mathbb{R}\}$. -/
theorem omegaLimit_example1Psi_eq :
    ω⁺ continuousMapShiftFlow {example1Psi} =
      range (fun h : ℝ ↦ ⟨fun t : ℝ≥0 ↦ Real.sin (t + h), by fun_prop⟩) :=
  omegaLimit_trig_phase_eq Real.continuous_sin sin_add_int_mul_two_pi abs_sin_sub_sin_le_abs

/-- **Example `exIC1`(5)**: $\omega^+(\varphi)$ is a minimal set of `continuousMapShiftFlow`. -/
theorem isMinimalSet_omegaLimit_example1Phi :
    continuousMapShiftFlow.IsMinimalSet (ω⁺ continuousMapShiftFlow {example1Phi}) :=
  isMinimalSet_range_trig_shift Real.continuous_cos cos_add_int_mul_two_pi
    omegaLimit_example1Phi_eq (isClosed_omegaLimit atTop continuousMapShiftFlow {example1Phi})

/-- **Example `exIC1`**: $\omega^+(\psi)$ is a minimal set of `continuousMapShiftFlow`. -/
theorem isMinimalSet_omegaLimit_example1Psi :
    continuousMapShiftFlow.IsMinimalSet (ω⁺ continuousMapShiftFlow {example1Psi}) :=
  isMinimalSet_range_trig_shift Real.continuous_sin sin_add_int_mul_two_pi
    omegaLimit_example1Psi_eq (isClosed_omegaLimit atTop continuousMapShiftFlow {example1Psi})

/-- **Example `exIC1`(6)**: $\varphi$ is not asymptotically $2\pi$-periodic. -/
theorem not_isAsymptoticallyPeriodicPt_example1Phi :
    ¬ continuousMapShiftFlow.IsAsymptoticallyPeriodicPt
      ⟨2 * Real.pi, by positivity⟩ example1Phi := by
  rintro ⟨_, y, hy_per, hy_lim⟩
  let τ : ℝ≥0 := ⟨2 * Real.pi, by positivity⟩
  have hy_nsmul : ∀ k : ℕ, continuousMapShiftFlow (k • τ) y = y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul', continuousMapShiftFlow.map_add, ih, hy_per.2]
  have hτ_top : Tendsto (fun k : ℕ ↦ k • τ) atTop atTop := by
    refine tendsto_atTop.mpr fun b ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ((b : ℝ) / (2 * Real.pi))
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ Subtype.mk_le_mk.mpr ?_⟩
    have h1 : (b : ℝ) ≤ (k : ℝ) * (2 * Real.pi) :=
      (div_le_iff₀ Real.two_pi_pos).mp (hN.trans (Nat.cast_le.mpr hk))
    simpa [τ, nsmul_eq_mul] using h1
  have hy_omega : y ∈ ω⁺ continuousMapShiftFlow {example1Phi} := by
    refine mem_omegaLimit_of_tendsto_seq hτ_top ?_
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (g := fun k : ℕ ↦ dist (continuousMapShiftFlow (k • τ) example1Phi)
        (continuousMapShiftFlow (k • τ) y))
      (fun k ↦ by rw [hy_nsmul k]) (hy_lim.comp hτ_top)
  rw [omegaLimit_example1Phi_eq] at hy_omega
  obtain ⟨α, rfl⟩ := hy_omega
  have hev0 : Tendsto
      (fun s : ℝ≥0 ↦ Real.cos ((s : ℝ) + Real.log (1 + (s : ℝ))) - Real.cos ((s : ℝ) + α))
      atTop (𝓝 0) := by
    have h0 := tendsto_eval_sub_zero_of_tendsto_dist_zero (0 : ℝ≥0) hy_lim
    refine h0.congr fun s ↦ ?_
    change Real.cos (((0 + s : ℝ≥0) : ℝ) + Real.log (1 + ((0 + s : ℝ≥0) : ℝ))) -
      Real.cos (((0 + s : ℝ≥0) : ℝ) + α) = _
    simp
  let hpi2 : ℝ≥0 := ⟨Real.pi / 2, by positivity⟩
  have hshift_top : Tendsto (fun s : ℝ≥0 ↦ s + hpi2) atTop atTop :=
    tendsto_atTop_mono (fun s ↦ le_add_of_nonneg_right hpi2.2) (tendsto_id (α := ℝ≥0))
  have hev_pi2 : Tendsto
      (fun s : ℝ≥0 ↦ Real.sin ((s : ℝ) + Real.log (1 + (s : ℝ))) - Real.sin ((s : ℝ) + α))
      atTop (𝓝 0) := by
    have h1 := hev0.comp hshift_top
    have hlog_pi2 : Tendsto
        (fun s : ℝ≥0 ↦ Real.sin ((s : ℝ) + Real.log (1 + (s : ℝ))) -
          Real.sin ((s : ℝ) + Real.log (1 + (s : ℝ) + Real.pi / 2)))
        atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (g := fun s : ℝ≥0 ↦ Real.log (1 + (s : ℝ) + Real.pi / 2) - Real.log (1 + (s : ℝ)))
        (fun s ↦ ?_) (tendsto_log_shift_sub_atTop (Real.pi / 2) (by positivity))
      rw [sub_zero, Real.norm_eq_abs]
      refine (abs_sin_sub_sin_le_abs _ _).trans (le_of_eq ?_)
      have hsub : ((s : ℝ) + Real.log (1 + (s : ℝ))) -
          ((s : ℝ) + Real.log (1 + (s : ℝ) + Real.pi / 2)) =
          -(Real.log (1 + (s : ℝ) + Real.pi / 2) - Real.log (1 + (s : ℝ))) := by ring
      rw [hsub, abs_neg, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity)
        (by linarith [Real.pi_pos])))]
    have h1' : Tendsto
        (fun s : ℝ≥0 ↦ Real.sin ((s : ℝ) + Real.log (1 + (s : ℝ) + Real.pi / 2)) -
          Real.sin ((s : ℝ) + α))
        atTop (𝓝 0) := by
      have hneg := h1.neg
      rw [neg_zero] at hneg
      refine hneg.congr fun s ↦ ?_
      dsimp only [Function.comp_apply]
      have hpi2_val : (hpi2 : ℝ) = Real.pi / 2 := rfl
      have ha : ((s + hpi2 : ℝ≥0) : ℝ) + Real.log (1 + ((s + hpi2 : ℝ≥0) : ℝ)) =
          ((s : ℝ) + Real.log (1 + (s : ℝ) + Real.pi / 2)) + Real.pi / 2 := by
        rw [NNReal.coe_add, hpi2_val, ← add_assoc (1 : ℝ)]
        ring
      have hb : ((s + hpi2 : ℝ≥0) : ℝ) + α = ((s : ℝ) + α) + Real.pi / 2 := by
        rw [NNReal.coe_add, hpi2_val]
        ring
      rw [ha, hb, Real.cos_add_pi_div_two, Real.cos_add_pi_div_two]
      ring
    simpa using hlog_pi2.add h1'
  have h_one_sub_cos : Tendsto
      (fun s : ℝ≥0 ↦ 1 - Real.cos (Real.log (1 + (s : ℝ)) - α)) atTop (𝓝 0) := by
    have hsq : Tendsto
        (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) *
          ((Real.cos ((s : ℝ) + Real.log (1 + (s : ℝ))) - Real.cos ((s : ℝ) + α)) ^ 2 +
           (Real.sin ((s : ℝ) + Real.log (1 + (s : ℝ))) - Real.sin ((s : ℝ) + α)) ^ 2))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((hev0.pow 2).add (hev_pi2.pow 2))
    refine hsq.congr fun s ↦ ?_
    set A : ℝ := (s : ℝ) + Real.log (1 + (s : ℝ))
    set B : ℝ := (s : ℝ) + α
    have hAB : Real.log (1 + (s : ℝ)) - α = A - B := by dsimp [A, B]; ring
    rw [hAB, Real.cos_sub]
    have hid1 := Real.sin_sq_add_cos_sq A
    have hid2 := Real.sin_sq_add_cos_sq B
    linarith [show (Real.cos A - Real.cos B) ^ 2 + (Real.sin A - Real.sin B) ^ 2 =
      (Real.sin A ^ 2 + Real.cos A ^ 2) + (Real.sin B ^ 2 + Real.cos B ^ 2) -
        2 * (Real.cos A * Real.cos B + Real.sin A * Real.sin B) by ring]
  obtain ⟨M, hM⟩ := exists_nat_ge (-(α + Real.pi) / (2 * Real.pi))
  have hx_nonneg : ∀ n : ℕ, 0 ≤ α + Real.pi + ((M + n : ℕ) : ℝ) * (2 * Real.pi) := by
    intro n
    have h1 : -(α + Real.pi) ≤ (M : ℝ) * (2 * Real.pi) := (div_le_iff₀ Real.two_pi_pos).mp hM
    have h2 : (M : ℝ) * (2 * Real.pi) ≤ ((M + n : ℕ) : ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right M n) Real.two_pi_pos.le
    linarith
  let sSeq : ℕ → ℝ≥0 := fun n ↦
    ⟨Real.exp (α + Real.pi + ((M + n : ℕ) : ℝ) * (2 * Real.pi)) - 1,
      sub_nonneg.mpr (Real.one_le_exp (hx_nonneg n))⟩
  have hsSeq_top : Tendsto sSeq atTop atTop := by
    refine tendsto_atTop.mpr fun b ↦ ?_
    have h_x_top : Tendsto
        (fun n : ℕ ↦ α + Real.pi + ((M + n : ℕ) : ℝ) * (2 * Real.pi)) atTop atTop := by
      have hnat : Tendsto (fun n : ℕ ↦ ((M + n : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat M).congr fun n ↦ Nat.add_comm n M)
      exact tendsto_atTop_add_const_left atTop (α + Real.pi)
        (Tendsto.atTop_mul_const Real.two_pi_pos hnat)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp h_x_top b.1)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hexp := Real.add_one_le_exp (α + Real.pi + ((M + n : ℕ) : ℝ) * (2 * Real.pi))
    have hb_n : b.1 ≤ α + Real.pi + ((M + n : ℕ) : ℝ) * (2 * Real.pi) := hN n hn
    refine Subtype.mk_le_mk.mpr ?_
    change b.1 ≤ Real.exp (α + Real.pi + ((M + n : ℕ) : ℝ) * (2 * Real.pi)) - 1
    linarith
  have h_two : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 0) := by
    refine (h_one_sub_cos.comp hsSeq_top).congr fun n ↦ ?_
    change 1 - Real.cos (Real.log (1 + (sSeq n : ℝ)) - α) = 2
    have hval : (sSeq n : ℝ) =
        Real.exp (α + Real.pi + ((M + n : ℕ) : ℝ) * (2 * Real.pi)) - 1 := rfl
    have h1s : 1 + (sSeq n : ℝ) =
        Real.exp (α + Real.pi + ((M + n : ℕ) : ℝ) * (2 * Real.pi)) := by
      rw [hval]
      ring
    rw [h1s, Real.log_exp]
    have harg : α + Real.pi + ((M + n : ℕ) : ℝ) * (2 * Real.pi) - α =
        Real.pi + ((M + n : ℕ) : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, cos_add_int_mul_two_pi, Real.cos_pi]
    norm_num
  have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h_two
  norm_num at h20

/-- **Example `exIC1`(7)**: $\psi$ is a bounded primitive of $\mu$, i.e.,
$\psi(t) = \psi(0) + \int_0^t \mu(s)\,ds$ for all $t \in \mathbb{R}_{\ge 0}$ and all
$1 \le p < \infty$. -/
theorem example1Psi_primitive_example1Mu :
    ∀ (p : ℝ) [Fact (1 ≤ p)] (t : ℝ≥0),
      example1Psi t =
        example1Psi 0 + LocLp.intervalIntegral (ContinuousMap.toLocLp p example1Mu) 0 t := by
  intro p _ t
  let F_real : ℝ → ℝ := fun x ↦ Real.sin (x + Real.log (1 + x))
  let G : ℝ → ℝ := fun x ↦ (1 + 1 / (1 + x)) * Real.cos (x + Real.log (1 + x))
  have hint := continuousMap_intervalIntegral_eq_sub_of_hasDerivAt
    (g := example1Mu) (F_real := F_real) (G := G)
    (fun _ ↦ rfl)
    ((continuousOn_const.add (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun x hx ↦ by
        have hx0 : 0 ≤ x := (mem_Ici.mp hx)
        change 1 + x ≠ 0
        linarith)).mul (Real.continuous_cos.comp_continuousOn
      (continuousOn_id.add (Real.continuousOn_log.comp
        (continuousOn_const.add continuousOn_id) fun x hx ↦ by
          have hx0 : 0 ≤ x := (mem_Ici.mp hx)
          change 1 + x ≠ 0
          linarith))))
    (fun x hx ↦ ?_) p t
  · change F_real t = F_real 0 + LocLp.intervalIntegral (ContinuousMap.toLocLp p example1Mu) 0 t
    linarith
  · have h1x : 1 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 x := (hasDerivAt_id x).const_add 1
    have hd2 : HasDerivAt (fun r : ℝ ↦ Real.log (1 + r)) (1 / (1 + x)) x :=
      ((Real.hasDerivAt_log h1x).comp x hd1).congr_deriv (by simp [one_div])
    have hd3 : HasDerivAt (fun r : ℝ ↦ r + Real.log (1 + r)) (1 + 1 / (1 + x)) x :=
      (hasDerivAt_id x).add hd2
    have hsin : HasDerivAt (Real.sin ∘ fun r : ℝ ↦ r + Real.log (1 + r))
        (Real.cos (x + Real.log (1 + x)) * (1 + 1 / (1 + x))) x :=
      (Real.hasDerivAt_sin (x + Real.log (1 + x))).comp x hd3
    exact hsin.congr_deriv (by dsimp [G]; ring)

/-- **Example `exIC1`(7)**: $\mu$ is remotely $2\pi$-periodic. -/
theorem isContinuousRemotelyPeriodic_example1Mu :
    IsContinuousRemotelyPeriodic ⟨2 * Real.pi, by positivity⟩ example1Mu := by
  refine ⟨by exact_mod_cast Real.two_pi_pos, ?_⟩
  have hdiff_lim : Tendsto (fun t : ℝ≥0 ↦ ‖example1Mu t - example1Phi t‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun t : ℝ≥0 ↦ 1 / (1 + (t : ℝ))) (fun t ↦ ?_) ?_
    · rw [Real.norm_eq_abs, example1Mu_apply, example1Phi_apply]
      have hsub : (1 + 1 / (1 + (t : ℝ))) * Real.cos ((t : ℝ) + Real.log (1 + (t : ℝ))) -
          Real.cos ((t : ℝ) + Real.log (1 + (t : ℝ))) =
          (1 / (1 + (t : ℝ))) * Real.cos ((t : ℝ) + Real.log (1 + (t : ℝ))) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    · exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop 1 tendsto_nnreal_coe_atTop)
  let τ : ℝ≥0 := ⟨2 * Real.pi, by positivity⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun t : ℝ≥0 ↦ ‖example1Mu (t + τ) - example1Phi (t + τ)‖ +
      (‖example1Phi (t + τ) - example1Phi t‖ + ‖example1Mu t - example1Phi t‖))
    (fun t ↦ ?_) ?_
  · have hsplit : example1Mu (t + τ) - example1Mu t =
        (example1Mu (t + τ) - example1Phi (t + τ)) +
          ((example1Phi (t + τ) - example1Phi t) - (example1Mu t - example1Phi t)) := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      (norm_sub_le (example1Phi (t + τ) - example1Phi t) (example1Mu t - example1Phi t)))
  · have hshift : Tendsto (fun t : ℝ≥0 ↦ t + τ) atTop atTop :=
      tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_right τ.2) (tendsto_id (α := ℝ≥0))
    have h1 := (hdiff_lim.comp hshift).add
      (isContinuousRemotelyPeriodic_example1Phi.2.add hdiff_lim)
    simpa [τ] using h1

/-- **Example `exIC1`(7)**: $\omega^+(\mu) = \omega^+(\varphi)$ is minimal. -/
theorem omegaLimit_example1Mu_eq :
    ω⁺ continuousMapShiftFlow {example1Mu} = ω⁺ continuousMapShiftFlow {example1Phi} := by
  refine omegaLimit_eq_of_tendsto_dist_zero (tendsto_dist_zero_of_forall_box fun ℓ hℓ ε hε ↦ ?_)
  have hlim : Tendsto (fun h : ℝ≥0 ↦ 1 / (1 + (h : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left atTop 1 tendsto_nnreal_coe_atTop)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine eventually_atTop.mpr ⟨N, fun h hh t _ ↦ ?_⟩
  rw [Real.dist_eq, continuousMapShiftFlow_apply, continuousMapShiftFlow_apply,
    continuousMapTranslate_apply, continuousMapTranslate_apply, example1Mu_apply, example1Phi_apply]
  have hsub : (1 + 1 / (1 + ((t + h : ℝ≥0) : ℝ))) *
      Real.cos (((t + h : ℝ≥0) : ℝ) + Real.log (1 + ((t + h : ℝ≥0) : ℝ))) -
      Real.cos (((t + h : ℝ≥0) : ℝ) + Real.log (1 + ((t + h : ℝ≥0) : ℝ))) =
      (1 / (1 + ((t + h : ℝ≥0) : ℝ))) *
        Real.cos (((t + h : ℝ≥0) : ℝ) + Real.log (1 + ((t + h : ℝ≥0) : ℝ))) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
  have hle1 : (1 / (1 + ((t + h : ℝ≥0) : ℝ))) *
      |Real.cos (((t + h : ℝ≥0) : ℝ) + Real.log (1 + ((t + h : ℝ≥0) : ℝ)))| ≤
      1 / (1 + (h : ℝ)) := by
    refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by simp)
  have hN' : 1 / (1 + (h : ℝ)) < ε := by
    have h1 := hN h hh
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  exact hle1.trans_lt hN'

/-- **Example `exIC1`(7)**: $\omega^+(\mu)$ is minimal. -/
theorem isMinimalSet_omegaLimit_example1Mu :
    continuousMapShiftFlow.IsMinimalSet (ω⁺ continuousMapShiftFlow {example1Mu}) := by
  rw [omegaLimit_example1Mu_eq]
  exact isMinimalSet_omegaLimit_example1Phi

end Example1

/-! ### Section 4, Example `exIC2`: Non-Minimal $\omega$-Limit Set of a Bounded Primitive -/

section Example2

private lemma pi_cube_add_sq_pos (x : ℝ) : 0 < Real.pi ^ 3 + x ^ 2 := by
  have hpi3 : 0 < Real.pi ^ 3 := pow_pos Real.pi_pos 3
  positivity

/-- The forcing function
$\varphi(t) = \frac{2t}{(\pi^3 + t^2)^{2/3}} \cos((\pi^3 + t^2)^{1/3})$
for $t \in \mathbb{R}_{\ge 0}$ (`exIC2`, `(eqF9)`). -/
noncomputable def example2Phi : C(ℝ≥0, ℝ) where
  toFun t :=
    (2 * (t : ℝ) / (Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((2 : ℝ) / 3)) *
      Real.cos ((Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((1 : ℝ) / 3))
  continuous_toFun := by
    have hcont (r : ℝ) : Continuous (fun t : ℝ≥0 ↦ (Real.pi ^ 3 + (t : ℝ) ^ 2) ^ r) :=
      Continuous.rpow_const (continuous_const.add (continuous_subtype_val.pow 2))
        fun t ↦ Or.inl (pi_cube_add_sq_pos (t : ℝ)).ne'
    refine Continuous.mul (Continuous.div (continuous_const.mul continuous_subtype_val)
      (hcont ((2 : ℝ) / 3))
      fun t ↦ (Real.rpow_pos_of_pos (pi_cube_add_sq_pos (t : ℝ)) _).ne')
      (Real.continuous_cos.comp (hcont ((1 : ℝ) / 3)))

/-- The function $F(t) = \sin((\pi^3 + t^2)^{1/3})$ for $t \in \mathbb{R}_{\ge 0}$ (`exIC2`). -/
noncomputable def example2F : C(ℝ≥0, ℝ) where
  toFun t := Real.sin ((Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((1 : ℝ) / 3))
  continuous_toFun := by
    have hpos : ∀ t : ℝ≥0, Real.pi ^ 3 + (t : ℝ) ^ 2 ≠ 0 :=
      fun t ↦ (pi_cube_add_sq_pos (t : ℝ)).ne'
    fun_prop

@[simp] lemma example2Phi_apply (t : ℝ≥0) :
    example2Phi t =
      (2 * (t : ℝ) / (Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((2 : ℝ) / 3)) *
        Real.cos ((Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((1 : ℝ) / 3)) := rfl

@[simp] lemma example2F_apply (t : ℝ≥0) :
    example2F t = Real.sin ((Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((1 : ℝ) / 3)) := rfl

private lemma le_rpow_pi_cube_add_sq_half {x : ℝ} (hx : 0 ≤ x) :
    x ≤ (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 2) := by
  calc x = (x ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
        norm_num
    _ ≤ (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (sq_nonneg x) (by linarith [pow_pos Real.pi_pos 3]) (by positivity)

private lemma rpow_pi_cube_add_sq_two_thirds_eq (x : ℝ) :
    (Real.pi ^ 3 + x ^ 2) ^ ((2 : ℝ) / 3) =
      (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 2) * (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 6) := by
  rw [← Real.rpow_add (pi_cube_add_sq_pos x)]
  norm_num

private lemma tendsto_pi_cube_add_sq_rpow_one_sixth_atTop {ι : Type*} {l : Filter ι}
    {u : ι → ℝ} (hu : Tendsto u l atTop) :
    Tendsto (fun i : ι ↦ (Real.pi ^ 3 + (u i) ^ 2) ^ ((1 : ℝ) / 6)) l atTop := by
  have h2 : Tendsto (fun i : ι ↦ (u i) ^ 2) l atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp hu
  exact (tendsto_rpow_atTop (by positivity)).comp
    (tendsto_atTop_add_const_left l (Real.pi ^ 3) h2)

private lemma norm_example2Phi_le_rpow (x : ℝ) (hx : 0 ≤ x) :
    |(2 * x / (Real.pi ^ 3 + x ^ 2) ^ ((2 : ℝ) / 3)) *
        Real.cos ((Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 3))| ≤
      2 / (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 6) := by
  have hu : 0 < Real.pi ^ 3 + x ^ 2 := pi_cube_add_sq_pos x
  have hx_rpow := le_rpow_pi_cube_add_sq_half hx
  have hpos16 : 0 < (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hu _
  have hpos12 : 0 < (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hu _
  have hfrac_nonneg : 0 ≤ 2 * x / (Real.pi ^ 3 + x ^ 2) ^ ((2 : ℝ) / 3) := by positivity
  rw [abs_mul, abs_of_nonneg hfrac_nonneg]
  refine (mul_le_of_le_one_right hfrac_nonneg (Real.abs_cos_le_one _)).trans ?_
  rw [rpow_pi_cube_add_sq_two_thirds_eq x, div_le_div_iff₀ (mul_pos hpos12 hpos16) hpos16]
  nlinarith

private lemma tendsto_example2Phi_atTop : Tendsto example2Phi atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun t : ℝ≥0 ↦ 2 / (Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((1 : ℝ) / 6))
    (fun t ↦ by
      rw [sub_zero, Real.norm_eq_abs, example2Phi_apply]
      exact norm_example2Phi_le_rpow (t : ℝ) t.2) ?_
  exact tendsto_const_nhds.div_atTop
    (tendsto_pi_cube_add_sq_rpow_one_sixth_atTop tendsto_nnreal_coe_atTop)

private lemma tendsto_shift_example2Phi_atTop :
    Tendsto (fun t : ℝ≥0 ↦ continuousMapShiftFlow t example2Phi) atTop (𝓝 0) := by
  rw [tendsto_continuousMap_iff_forall_box]
  intro ℓ hℓ
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp tendsto_example2Phi_atTop ε hε
  refine eventually_atTop.mpr ⟨L, fun t ht r _ ↦ ?_⟩
  rw [Real.dist_eq, ContinuousMap.zero_apply, zero_sub, abs_neg]
  have h := hL (r + t) (ht.trans (le_add_of_nonneg_left r.2))
  rwa [Real.dist_eq, sub_zero] at h

/-- **Example `exIC2`(1)**: $\varphi(t) \to 0$ as $t \to +\infty$, so $\varphi$ is asymptotically
stationary in `continuousMapShiftFlow`. -/
theorem isAsymptoticallyStationaryPt_example2Phi :
    continuousMapShiftFlow.IsAsymptoticallyStationaryPt example2Phi :=
  ⟨0, fun _ ↦ by ext; rfl, by
    simpa [tendsto_iff_dist_tendsto_zero] using tendsto_shift_example2Phi_atTop⟩

/-- **Example `exIC2`(1)**: $\omega^+(\varphi) = \{0\}$. -/
theorem omegaLimit_example2Phi_eq :
    ω⁺ continuousMapShiftFlow {example2Phi} = {0} := by
  ext g
  simp only [mem_singleton_iff, mem_omegaLimit_singleton_iff_mapClusterPt]
  exact ⟨fun hg ↦ eq_of_nhds_neBot (ClusterPt.mono hg tendsto_shift_example2Phi_atTop),
    fun h0 ↦ h0 ▸ tendsto_shift_example2Phi_atTop.mapClusterPt⟩

/-- **Example `exIC2`(1)**: $\omega^+(\varphi) = \{0\}$ is minimal. -/
theorem isMinimalSet_omegaLimit_example2Phi :
    continuousMapShiftFlow.IsMinimalSet (ω⁺ continuousMapShiftFlow {example2Phi}) := by
  rw [omegaLimit_example2Phi_eq]
  exact (show continuousMapShiftFlow.IsStationaryPt (0 : C(ℝ≥0, ℝ)) from fun _ ↦ by ext; rfl)
    |>.isMinimalSet_singleton

/-- **Example `exIC2`(2) (sharp repaired primitive identity)**:
$F(t) = F(0) + \frac{1}{3} \int_0^t \varphi(s)\,ds$ for all $t \in \mathbb{R}_{\ge 0}$ and all
$1 \le p < \infty$ (the paper's display in `exIC2`(2) omitted the chain-rule factor $1/3$ from
$\frac{d}{du}(u^{1/3}) = \frac{1}{3}u^{-2/3}$). -/
theorem example2F_primitive_example2Phi :
    ∀ (p : ℝ) [Fact (1 ≤ p)] (t : ℝ≥0),
      example2F t = example2F 0 +
        (1 / 3 : ℝ) * LocLp.intervalIntegral (ContinuousMap.toLocLp p example2Phi) 0 t := by
  intro p _ t
  let F_real : ℝ → ℝ := fun x ↦ 3 * Real.sin ((Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 3))
  let G : ℝ → ℝ := fun x ↦
    (2 * x / (Real.pi ^ 3 + x ^ 2) ^ ((2 : ℝ) / 3)) *
      Real.cos ((Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 3))
  have hint := continuousMap_intervalIntegral_eq_sub_of_hasDerivAt
    (g := example2Phi) (F_real := F_real) (G := G)
    (fun _ ↦ rfl)
    ((((continuousOn_const.mul continuousOn_id).div
      ((continuousOn_const.add (continuousOn_id.pow 2)).rpow_const
        fun x _ ↦ Or.inl (pi_cube_add_sq_pos x).ne')
      fun x _ ↦ (Real.rpow_pos_of_pos (pi_cube_add_sq_pos x) _).ne')).mul
      (Real.continuous_cos.comp_continuousOn
        ((continuousOn_const.add (continuousOn_id.pow 2)).rpow_const
          fun x _ ↦ Or.inl (pi_cube_add_sq_pos x).ne')))
    (fun x _ ↦ ?_) p t
  · change Real.sin ((Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((1 : ℝ) / 3)) =
      Real.sin ((Real.pi ^ 3 + (0 : ℝ) ^ 2) ^ ((1 : ℝ) / 3)) +
        (1 / 3 : ℝ) * LocLp.intervalIntegral (ContinuousMap.toLocLp p example2Phi) 0 t
    dsimp [F_real] at hint
    linarith
  · have hu : 0 < Real.pi ^ 3 + x ^ 2 := pi_cube_add_sq_pos x
    have hd1 : HasDerivAt (fun r : ℝ ↦ Real.pi ^ 3 + r ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add (Real.pi ^ 3))
    have hd2 : HasDerivAt ((fun u : ℝ ↦ u ^ ((1 : ℝ) / 3)) ∘ fun r : ℝ ↦ Real.pi ^ 3 + r ^ 2)
        (((1 : ℝ) / 3) * (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 3 - 1) * (2 * x)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).comp x hd1
    have hd3 := ((Real.hasDerivAt_sin ((Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 3))).comp x hd2)
      |>.const_mul 3
    refine hd3.congr_deriv ?_
    have hexp : (1 : ℝ) / 3 - 1 = -((2 : ℝ) / 3) := by norm_num
    rw [hexp, Real.rpow_neg hu.le]
    dsimp [G]
    ring

/-- **Source erratum counterexample for `exIC2`(2)**: without the factor $1/3$, the identity
$F(t) = F(0) + \int_0^t \varphi(s)\,ds$ fails at $p = 1$, $t = 1$. -/
theorem not_example2F_primitive_example2Phi_unscaled :
    ¬ (∀ (p : ℝ) [Fact (1 ≤ p)] (t : ℝ≥0),
        example2F t =
          example2F 0 + LocLp.intervalIntegral (ContinuousMap.toLocLp p example2Phi) 0 t) := by
  intro hunscaled
  have : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  have h1 := example2F_primitive_example2Phi (1 : ℝ) 1
  have h2 := hunscaled (1 : ℝ) 1
  have h0 : example2F 0 = 0 := by
    rw [example2F_apply]
    have hpi : (Real.pi ^ 3 + ((0 : ℝ≥0) : ℝ) ^ 2) ^ ((1 : ℝ) / 3) = Real.pi := by
      simp only [NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      rw [← Real.rpow_natCast Real.pi 3, ← Real.rpow_mul Real.pi_pos.le]
      norm_num
    rw [hpi, Real.sin_pi]
  have hval1 : example2F 1 = Real.sin ((Real.pi ^ 3 + 1) ^ ((1 : ℝ) / 3)) := by
    simp [example2F_apply]
  have hsin_zero : Real.sin ((Real.pi ^ 3 + 1) ^ ((1 : ℝ) / 3)) = 0 := by
    linarith
  have hgt_pi : Real.pi < (Real.pi ^ 3 + 1) ^ ((1 : ℝ) / 3) := by
    calc Real.pi = (Real.pi ^ 3) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast Real.pi 3, ← Real.rpow_mul Real.pi_pos.le]
          norm_num
      _ < (Real.pi ^ 3 + 1) ^ ((1 : ℝ) / 3) :=
          Real.rpow_lt_rpow (pow_nonneg Real.pi_pos.le 3) (by linarith) (by positivity)
  have hlt_2pi : (Real.pi ^ 3 + 1) ^ ((1 : ℝ) / 3) < 2 * Real.pi := by
    calc (Real.pi ^ 3 + 1) ^ ((1 : ℝ) / 3) < ((2 * Real.pi) ^ 3) ^ ((1 : ℝ) / 3) := by
          refine Real.rpow_lt_rpow (by positivity) ?_ (by positivity)
          have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
          nlinarith [sq_nonneg Real.pi]
      _ = 2 * Real.pi := by
          rw [← Real.rpow_natCast (2 * Real.pi) 3, ← Real.rpow_mul (by positivity)]
          norm_num
  have hsin_neg : Real.sin ((Real.pi ^ 3 + 1) ^ ((1 : ℝ) / 3)) < 0 := by
    have hpos : 0 < Real.sin ((Real.pi ^ 3 + 1) ^ ((1 : ℝ) / 3) - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hpos
    linarith
  linarith

private lemma cbrt_pi_cube_add_sq_sub_le (x τ : ℝ) (hx : 0 ≤ x) (hτ : 0 ≤ τ) :
    0 ≤ (Real.pi ^ 3 + (x + τ) ^ 2) ^ ((1 : ℝ) / 3) - (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 3) ∧
      (Real.pi ^ 3 + (x + τ) ^ 2) ^ ((1 : ℝ) / 3) - (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 3) ≤
        τ * (2 * x + τ) / (2 * (Real.pi ^ 3 + x ^ 2) ^ ((2 : ℝ) / 3)) := by
  let a : ℝ := (Real.pi ^ 3 + (x + τ) ^ 2) ^ ((1 : ℝ) / 3)
  let b : ℝ := (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 3)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (pi_cube_add_sq_pos (x + τ)) _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (pi_cube_add_sq_pos x) _
  have hba : b ≤ a := Real.rpow_le_rpow (pi_cube_add_sq_pos x).le
    (by nlinarith) (by positivity)
  have ha3 : a ^ 3 = Real.pi ^ 3 + (x + τ) ^ 2 := by
    dsimp [a]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (pi_cube_add_sq_pos (x + τ)).le]
    norm_num
  have hb3 : b ^ 3 = Real.pi ^ 3 + x ^ 2 := by
    dsimp [b]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (pi_cube_add_sq_pos x).le]
    norm_num
  have hb2 : b ^ 2 = (Real.pi ^ 3 + x ^ 2) ^ ((2 : ℝ) / 3) := by
    dsimp [b]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (pi_cube_add_sq_pos x).le]
    norm_num
  have hdenom_ge : 2 * (Real.pi ^ 3 + x ^ 2) ^ ((2 : ℝ) / 3) ≤ a ^ 2 + a * b + b ^ 2 := by
    rw [← hb2]
    nlinarith
  have hdenom_pos : 0 < a ^ 2 + a * b + b ^ 2 := by positivity
  have hdiff_id : a - b = (a ^ 3 - b ^ 3) / (a ^ 2 + a * b + b ^ 2) := by
    have hfac : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    rw [hfac, mul_div_cancel_right₀ _ hdenom_pos.ne']
  have hnum_eq : a ^ 3 - b ^ 3 = τ * (2 * x + τ) := by
    rw [ha3, hb3]
    ring
  refine ⟨sub_nonneg.mpr hba, ?_⟩
  change a - b ≤ τ * (2 * x + τ) / (2 * (Real.pi ^ 3 + x ^ 2) ^ ((2 : ℝ) / 3))
  rw [hdiff_id, hnum_eq]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom_ge

/-- **Example `exIC2`(3)**: $F(t) = \sin((\pi^3 + t^2)^{1/3})$ is remotely stationary on
$\mathbb{R}_{\ge 0}$. -/
theorem isContinuousRemotelyStationary_example2F :
    IsContinuousRemotelyStationary example2F := by
  intro τ hτ
  refine ⟨hτ, ?_⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun t : ℝ≥0 ↦
      (τ : ℝ) * (2 * (t : ℝ) + (τ : ℝ)) / (2 * (Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((2 : ℝ) / 3)))
    (fun t ↦ ?_) ?_
  · rw [Real.norm_eq_abs, example2F_apply, example2F_apply]
    obtain ⟨h0, hle⟩ := cbrt_pi_cube_add_sq_sub_le (t : ℝ) (τ : ℝ) t.2 τ.2
    refine (abs_sin_sub_sin_le_abs _ _).trans ?_
    rw [NNReal.coe_add, abs_of_nonneg h0]
    exact hle
  · have hdom_lim : Tendsto
        (fun t : ℝ≥0 ↦ (3 * (τ : ℝ)) / (2 * (Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((1 : ℝ) / 6)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop zero_lt_two
          (tendsto_pi_cube_add_sq_rpow_one_sixth_atTop tendsto_nnreal_coe_atTop))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hdom_lim
    filter_upwards [Ici_mem_atTop τ] with t ht
    have hu : 0 < Real.pi ^ 3 + (t : ℝ) ^ 2 := pi_cube_add_sq_pos (t : ℝ)
    have ht_rpow := le_rpow_pi_cube_add_sq_half (x := (t : ℝ)) t.2
    have hpos16 : 0 < (Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hu _
    rw [rpow_pi_cube_add_sq_two_thirds_eq (t : ℝ), div_le_div_iff₀ (by positivity) (by positivity)]
    have hτt : (τ : ℝ) ≤ (t : ℝ) := Subtype.mk_le_mk.mp ht
    have hlin : 2 * (t : ℝ) + (τ : ℝ) ≤ 3 * (Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
      linarith
    have hnum : (τ : ℝ) * (2 * (t : ℝ) + (τ : ℝ)) ≤
        (τ : ℝ) * (3 * (Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hlin τ.2
    calc (τ : ℝ) * (2 * (t : ℝ) + (τ : ℝ)) * (2 * (Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((1 : ℝ) / 6))
        ≤ (τ : ℝ) * (3 * (Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) *
            (2 * (Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((1 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = 3 * (τ : ℝ) * (2 * ((Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
            (Real.pi ^ 3 + (t : ℝ) ^ 2) ^ ((1 : ℝ) / 6))) := by ring

/-- **Example `exIC2`(4)**: $F(t) = \sin((\pi^3 + t^2)^{1/3})$ is bounded and Lipschitz (hence
uniformly continuous) on $\mathbb{R}_{\ge 0}$, so $F$ is positively Lagrange stable in
`continuousMapShiftFlow`. -/
theorem isPosLagrangeStable_example2F :
    continuousMapShiftFlow.IsPosLagrangeStable example2F := by
  refine isPosLagrangeStable_of_bounded_uniformContinuous
    ⟨1, fun t ↦ Real.abs_sin_le_one _⟩ ?_
  refine LipschitzWith.uniformContinuous (K := 1) fun s t ↦ ?_
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  change |example2F s - example2F t| ≤ |(s : ℝ) - (t : ℝ)|
  rw [example2F_apply, example2F_apply]
  refine (abs_sin_sub_sin_le_abs _ _).trans ?_
  let g : ℝ → ℝ := fun x ↦ (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 3)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt g
      (((1 : ℝ) / 3) * (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 3 - 1) * (2 * x)) (Ici (0 : ℝ)) x := by
    intro x _
    have hu : 0 < Real.pi ^ 3 + x ^ 2 := pi_cube_add_sq_pos x
    have hd1 : HasDerivAt (fun r : ℝ ↦ Real.pi ^ 3 + r ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add (Real.pi ^ 3))
    exact ((Real.hasDerivAt_rpow_const (Or.inl hu.ne')).comp x hd1).hasDerivWithinAt
  have hbound : ∀ x ∈ Ici (0 : ℝ),
      ‖((1 : ℝ) / 3) * (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 3 - 1) * (2 * x)‖ ≤ (1 : ℝ) := by
    intro x hx
    have hu : 0 < Real.pi ^ 3 + x ^ 2 := pi_cube_add_sq_pos x
    have hu1 : 1 ≤ Real.pi ^ 3 + x ^ 2 := by
      have h1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      linarith [one_le_pow₀ h1 (n := 3), sq_nonneg x]
    have hexp : (1 : ℝ) / 3 - 1 = -((2 : ℝ) / 3) := by norm_num
    rw [Real.norm_eq_abs, hexp, Real.rpow_neg hu.le]
    have hnn : 0 ≤ (1 : ℝ) / 3 * ((Real.pi ^ 3 + x ^ 2) ^ ((2 : ℝ) / 3))⁻¹ * (2 * x) :=
      mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg hu.le _)))
        (mul_nonneg (by positivity) hx)
    rw [abs_of_nonneg hnn]
    have hrew : (1 : ℝ) / 3 * ((Real.pi ^ 3 + x ^ 2) ^ ((2 : ℝ) / 3))⁻¹ * (2 * x) =
        (1 / 3) * (2 * x / (Real.pi ^ 3 + x ^ 2) ^ ((2 : ℝ) / 3)) := by ring
    rw [hrew]
    have hx_rpow := le_rpow_pi_cube_add_sq_half hx
    have hpos16 : 0 < (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hu _
    have hpos12 : 0 < (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hu _
    have hge16 : 1 ≤ (Real.pi ^ 3 + x ^ 2) ^ ((1 : ℝ) / 6) := Real.one_le_rpow hu1 (by positivity)
    have hfrac_le : 2 * x / (Real.pi ^ 3 + x ^ 2) ^ ((2 : ℝ) / 3) ≤ 2 := by
      rw [rpow_pi_cube_add_sq_two_thirds_eq x, div_le_iff₀ (mul_pos hpos12 hpos16)]
      nlinarith
    linarith
  simpa [g, Real.norm_eq_abs] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound t.2 s.2

/-- **Example `exIC2`(5)**: $\omega^+(F) = \{t \mapsto c \mid c \in [-1, 1]\}$. -/
theorem omegaLimit_example2F_eq :
    ω⁺ continuousMapShiftFlow {example2F} =
      range (fun c : Icc (-1 : ℝ) 1 ↦ ContinuousMap.const ℝ≥0 c.1) := by
  ext f
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨h, hh_top, hh_lim⟩ := exists_seq_tendsto_of_mem_omegaLimit hf
    have heval_dist : ∀ s : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        dist (example2F (s + h n)) (f s) < ε := by
      intro s
      have hunif := Metric.tendstoUniformlyOn_iff.mp
        (tendsto_continuousMap_iff_forall_box.mp hh_lim (s.1 + 1)
          (add_pos_of_nonneg_of_pos s.2 zero_lt_one))
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif ε hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hs_box : s ∈ TimeAxis.box ℝ≥0 (s.1 + 1) := by
        rw [TimeAxis.mem_box]
        exact (abs_of_nonneg s.2).trans_le (le_add_of_nonneg_right zero_le_one)
      have hdist := hN n hn s hs_box
      rwa [dist_comm] at hdist
    have heval0 : Tendsto (fun n : ℕ ↦ example2F (h n)) atTop (𝓝 (f 0)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := heval_dist 0 ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      simpa only [zero_add] using hN n hn
    have hf0_mem : f 0 ∈ Icc (-1 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto heval0
        (Eventually.of_forall fun n ↦ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
    refine ⟨⟨f 0, hf0_mem⟩, ?_⟩
    ext t
    rcases eq_or_lt_of_le t.2 with ht0 | ht_pos
    · have ht_eq : t = 0 := Subtype.ext ht0.symm
      rw [ht_eq]
      rfl
    · have hrem := (isContinuousRemotelyStationary_example2F t ht_pos).2
      have hdiff0 : Tendsto (fun n : ℕ ↦ ‖example2F (h n + t) - example2F (h n)‖) atTop (𝓝 0) :=
        hrem.comp hh_top
      have hdiff_lim : Tendsto (fun n : ℕ ↦ example2F (t + h n) - example2F (h n)) atTop (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine hdiff0.congr fun n ↦ ?_
        rw [sub_zero, add_comm t (h n)]
      have ht_lim : Tendsto (fun n : ℕ ↦ example2F (t + h n)) atTop (𝓝 (f 0)) := by
        simpa using hdiff_lim.add heval0
      have ht_dist : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
          dist (example2F (t + h n)) (f 0) < ε :=
        Metric.tendsto_atTop.mp ht_lim
      exact tendsto_real_unique_dist ht_dist (heval_dist t)
  · rintro ⟨⟨c, hc1, hc2⟩, hc_eq⟩
    rw [← hc_eq]
    let θ : ℝ := Real.arcsin c
    have hsinθ : Real.sin θ = c := Real.sin_arcsin hc1 hc2
    obtain ⟨M, hM⟩ := exists_nat_ge ((Real.pi - θ) / (2 * Real.pi))
    have hy_ge_pi : ∀ n : ℕ, Real.pi ≤ θ + ((M + n : ℕ) : ℝ) * (2 * Real.pi) := by
      intro n
      have h1 : Real.pi - θ ≤ (M : ℝ) * (2 * Real.pi) := (div_le_iff₀ Real.two_pi_pos).mp hM
      have h2 : (M : ℝ) * (2 * Real.pi) ≤ ((M + n : ℕ) : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right M n) Real.two_pi_pos.le
      linarith
    let y : ℕ → ℝ := fun n ↦ θ + ((M + n : ℕ) : ℝ) * (2 * Real.pi)
    have hdiff_nonneg : ∀ n : ℕ, 0 ≤ (y n) ^ 3 - Real.pi ^ 3 := fun n ↦
      sub_nonneg.mpr (pow_le_pow_left₀ Real.pi_pos.le (hy_ge_pi n) 3)
    let h : ℕ → ℝ≥0 := fun n ↦ ⟨Real.sqrt ((y n) ^ 3 - Real.pi ^ 3), Real.sqrt_nonneg _⟩
    have hy_top : Tendsto y atTop atTop := by
      have hnat : Tendsto (fun n : ℕ ↦ ((M + n : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat M).congr fun n ↦ Nat.add_comm n M)
      exact tendsto_atTop_add_const_left atTop θ
        (Tendsto.atTop_mul_const Real.two_pi_pos hnat)
    have hh_top : Tendsto h atTop atTop := by
      refine tendsto_atTop.mpr fun b ↦ ?_
      have h_cube_top : Tendsto (fun n : ℕ ↦ (y n) ^ 3 - Real.pi ^ 3) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-(Real.pi ^ 3))
          ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hy_top)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp h_cube_top ((b : ℝ) ^ 2))
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ Subtype.mk_le_mk.mpr ?_⟩
      exact Real.le_sqrt_of_sq_le (hN n hn)
    have hcbrt_hn : ∀ n : ℕ, (Real.pi ^ 3 + (h n : ℝ) ^ 2) ^ ((1 : ℝ) / 3) = y n := by
      intro n
      have hsq : (h n : ℝ) ^ 2 = (y n) ^ 3 - Real.pi ^ 3 :=
        Real.sq_sqrt (hdiff_nonneg n)
      rw [hsq, add_sub_cancel, ← Real.rpow_natCast (y n) 3,
        ← Real.rpow_mul (Real.pi_pos.le.trans (hy_ge_pi n))]
      norm_num
      dsimp [y]
      push_cast
      ring
    refine mem_omegaLimit_of_tendsto_seq hh_top (tendsto_continuousMap_iff_forall_box.mpr ?_)
    intro ℓ hℓ
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hh_real_top : Tendsto (fun n : ℕ ↦ (h n : ℝ)) atTop atTop :=
      tendsto_nnreal_coe_atTop.comp hh_top
    have hdom_lim : Tendsto
        (fun n : ℕ ↦ (3 * ℓ) / (2 * (Real.pi ^ 3 + (h n : ℝ) ^ 2) ^ ((1 : ℝ) / 6)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop zero_lt_two
          (tendsto_pi_cube_add_sq_rpow_one_sixth_atTop hh_real_top))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hh_real_top ℓ)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hdom_lim ε hε
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn t ht ↦ ?_⟩
    have ht_le : (t : ℝ) ≤ ℓ := (abs_le.mp (TimeAxis.mem_box.mp ht)).2
    have hfn : example2F (h n) = c := by
      rw [example2F_apply, hcbrt_hn n]
      dsimp [y]
      have harg : θ + ((M + n : ℕ) : ℝ) * (2 * Real.pi) =
          θ + ((M + n : ℕ) : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [harg, sin_add_int_mul_two_pi, hsinθ]
    rw [Real.dist_eq, ContinuousMap.const_apply, continuousMapShiftFlow_apply,
      continuousMapTranslate_apply]
    have hsub_eq : c - example2F (t + h n) = example2F (h n) - example2F (t + h n) := by
      rw [← hfn]
    rw [hsub_eq, example2F_apply, example2F_apply, abs_sub_comm]
    obtain ⟨h0, hle⟩ := cbrt_pi_cube_add_sq_sub_le (h n : ℝ) (t : ℝ) (h n).2 t.2
    have hdiff_le :
        |Real.sin ((Real.pi ^ 3 + ((t + h n : ℝ≥0) : ℝ) ^ 2) ^ ((1 : ℝ) / 3)) -
          Real.sin ((Real.pi ^ 3 + (h n : ℝ) ^ 2) ^ ((1 : ℝ) / 3))| ≤
        (t : ℝ) * (2 * (h n : ℝ) + (t : ℝ)) /
          (2 * (Real.pi ^ 3 + (h n : ℝ) ^ 2) ^ ((2 : ℝ) / 3)) := by
      refine (abs_sin_sub_sin_le_abs _ _).trans ?_
      have hcomm : ((t + h n : ℝ≥0) : ℝ) = (h n : ℝ) + (t : ℝ) := by
        simp only [NNReal.coe_add]
        ring
      rw [hcomm, abs_of_nonneg h0]
      exact hle
    have hu : 0 < Real.pi ^ 3 + (h n : ℝ) ^ 2 := pi_cube_add_sq_pos (h n : ℝ)
    have hh_rpow := le_rpow_pi_cube_add_sq_half (x := (h n : ℝ)) (h n).2
    have hpos16 : 0 < (Real.pi ^ 3 + (h n : ℝ) ^ 2) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hu _
    have hℓ_le_h : ℓ ≤ (h n : ℝ) := hN₁ n ((le_max_left N₁ N₂).trans hn)
    have hlin : 2 * (h n : ℝ) + (t : ℝ) ≤ 3 * (Real.pi ^ 3 + (h n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
      linarith
    have hnum : (t : ℝ) * (2 * (h n : ℝ) + (t : ℝ)) ≤
        ℓ * (3 * (Real.pi ^ 3 + (h n : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) :=
      mul_le_mul ht_le hlin (by positivity) (by linarith [t.2])
    have hbound :
        (t : ℝ) * (2 * (h n : ℝ) + (t : ℝ)) /
          (2 * (Real.pi ^ 3 + (h n : ℝ) ^ 2) ^ ((2 : ℝ) / 3)) ≤
          (3 * ℓ) / (2 * (Real.pi ^ 3 + (h n : ℝ) ^ 2) ^ ((1 : ℝ) / 6)) := by
      rw [rpow_pi_cube_add_sq_two_thirds_eq (h n : ℝ),
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc (t : ℝ) * (2 * (h n : ℝ) + (t : ℝ)) *
            (2 * (Real.pi ^ 3 + (h n : ℝ) ^ 2) ^ ((1 : ℝ) / 6))
          ≤ ℓ * (3 * (Real.pi ^ 3 + (h n : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) *
              (2 * (Real.pi ^ 3 + (h n : ℝ) ^ 2) ^ ((1 : ℝ) / 6)) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = 3 * ℓ * (2 * ((Real.pi ^ 3 + (h n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
              (Real.pi ^ 3 + (h n : ℝ) ^ 2) ^ ((1 : ℝ) / 6))) := by ring
    have hN2' : (3 * ℓ) / (2 * (Real.pi ^ 3 + (h n : ℝ) ^ 2) ^ ((1 : ℝ) / 6)) < ε := by
      have h := hN₂ n ((le_max_right N₁ N₂).trans hn)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact (hdiff_le.trans hbound).trans_lt hN2'

/-- **Example `exIC2`(5)**: $\omega^+(F)$ is not a minimal set of `continuousMapShiftFlow`. -/
theorem not_isMinimalSet_omegaLimit_example2F :
    ¬ continuousMapShiftFlow.IsMinimalSet (ω⁺ continuousMapShiftFlow {example2F}) := by
  intro hmin
  have h0_mem : (0 : C(ℝ≥0, ℝ)) ∈ ω⁺ continuousMapShiftFlow {example2F} := by
    rw [omegaLimit_example2F_eq]
    refine ⟨⟨0, by norm_num, by norm_num⟩, ?_⟩
    ext t
    rfl
  have h1_mem : ContinuousMap.const ℝ≥0 (1 : ℝ) ∈ ω⁺ continuousMapShiftFlow {example2F} := by
    rw [omegaLimit_example2F_eq]
    exact ⟨⟨1, by norm_num, le_rfl⟩, rfl⟩
  have hstat0 : continuousMapShiftFlow.IsStationaryPt (0 : C(ℝ≥0, ℝ)) := fun _ ↦ by ext; rfl
  have heq : ({0} : Set C(ℝ≥0, ℝ)) = ω⁺ continuousMapShiftFlow {example2F} :=
    hmin.eq_of_subset (singleton_subset_iff.mpr h0_mem) isClosed_singleton
      (singleton_nonempty 0) hstat0.isInvariant_singleton
  have h1_eq : ContinuousMap.const ℝ≥0 (1 : ℝ) = 0 :=
    mem_singleton_iff.mp (heq ▸ h1_mem)
  have hval := congrArg (fun g : C(ℝ≥0, ℝ) ↦ g 0) h1_eq
  simp at hval

end Example2

end Papers.arxiv_2603_07503
