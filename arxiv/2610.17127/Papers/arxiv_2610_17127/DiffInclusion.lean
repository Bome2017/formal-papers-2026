module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "Last-Iterate Convergence of
   Frank--Wolfe for Nonlinear Variational Inequalities on Polytopes", arXiv:2610.17127,
   https://arxiv.org/abs/2610.17127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.ODE.DifferentialInclusion
public import Papers.arxiv_2610_17127.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Compactness for Approximate Differential Inclusions and Continuous Gap Decay

This module formalizes upper semicontinuous set-valued maps, compactness for approximate
differential inclusions, one-sided Danskin envelope derivatives, and exponential Frank--Wolfe gap
decay along continuous-time trajectories for `arXiv:2610.17127` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_17127.IsUpperSemicontinuousSetValued`,
  `Papers.arxiv_2610_17127.isUpperSemicontinuousSetValued_of_closedGraph_compact`,
  `Papers.arxiv_2610_17127.isUpperSemicontinuousSetValued_lmoSet_sub`,
  `Papers.arxiv_2610_17127.exists_dist_lt_sSup_inner_le_of_isUpperSemicontinuousSetValued`:
  neighborhood upper semicontinuity of set-valued maps and support functions.
- `Papers.arxiv_2610_17127.tendsto_sSup_norm_sub_zero_iff_forall`,
  `Papers.arxiv_2610_17127.tendsto_sSup_norm_sub_iff_tendstoUniformlyOn`,
  `Papers.arxiv_2610_17127.exists_subseq_tendsto_approx_diffInclusion_Icc`,
  `Papers.arxiv_2610_17127.exists_subseq_tendsto_approx_diffInclusion_exhausting`: compactness
  for approximate differential inclusions on compact intervals and exhausting intervals.
- `Papers.arxiv_2610_17127.tendsto_nhdsGT_slope_sInf_inner`,
  `Papers.arxiv_2610_17127.tendsto_nhdsLT_slope_sInf_inner`,
  `Papers.arxiv_2610_17127.hasDerivAt_inf_inner_eq_of_differentiable`: one-sided Danskin envelope
  formulas and constancy of $\langle \dot p(t), r \rangle$ across $r \in \mathcal{B}(p(t))$.
- `Papers.arxiv_2610_17127.fwGap_continuous_decay`: exponential decay
  $V(x(t)) \le e^{-(t - r)} V(x(r))$ along solutions of $\dot x \in \mathcal{B}(\Phi(x)) - x$.

## Source correspondence

- `fw_nonlinear_polytopes.tex`, L624–632, `\eqref{eq:hough-gap-decay}` (L638–649),
  `sec:gap-decay` (L1612–1644), and `thm:appendix-di-compactness` (L1652–1751).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_17127

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal Pointwise

/-! ### Upper Semicontinuous Set-Valued Maps and Support Functions -/

section UpperSemicontinuousSetValued

/-- A set-valued map `G : E → Set F` is upper semicontinuous on `X : Set E` if for every `x ∈ X`
and every open neighborhood `V` of `G x`, there exists `U ∈ 𝓝[X] x` such that `G y ⊆ V` for all
`y ∈ U`. -/
def IsUpperSemicontinuousSetValued {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (X : Set E) (G : E → Set F) : Prop :=
  ∀ x ∈ X, ∀ V : Set F, IsOpen V → G x ⊆ V → ∃ U ∈ 𝓝[X] x, ∀ y ∈ U, G y ⊆ V

/-- Definitional equality for `IsUpperSemicontinuousSetValued`. -/
theorem isUpperSemicontinuousSetValued_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (X : Set E) (G : E → Set F) :
    IsUpperSemicontinuousSetValued X G =
      (∀ x ∈ X, ∀ V : Set F, IsOpen V → G x ⊆ V → ∃ U ∈ 𝓝[X] x, ∀ y ∈ U, G y ⊆ V) := by rfl

/-- Neighborhood characterization of `IsUpperSemicontinuousSetValued`. -/
@[simp, grind =]
theorem isUpperSemicontinuousSetValued_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {X : Set E} {G : E → Set F} :
    IsUpperSemicontinuousSetValued X G ↔
      ∀ x ∈ X, ∀ V : Set F, IsOpen V → G x ⊆ V → ∃ U ∈ 𝓝[X] x, ∀ y ∈ U, G y ⊆ V := by rfl

/-- Sequential closed-graph criterion for upper semicontinuity: if `G` maps `X` into subsets of a
fixed compact set `K₀` and its graph over `X` is sequentially closed, then `G` is upper
semicontinuous on `X`. -/
theorem isUpperSemicontinuousSetValued_of_closedGraph_compact
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {X : Set E} {G : E → Set F} {K₀ : Set F}
    (hK₀ : IsCompact K₀) (hsub : ∀ x ∈ X, G x ⊆ K₀)
    (hclosed : ∀ (xs : ℕ → E) (vs : ℕ → F) (x : E) (v : F),
      (∀ n, xs n ∈ X) → x ∈ X → Tendsto xs atTop (𝓝 x) →
      (∀ n, vs n ∈ G (xs n)) → Tendsto vs atTop (𝓝 v) → v ∈ G x) :
    IsUpperSemicontinuousSetValued X G := by
  rw [isUpperSemicontinuousSetValued_iff]
  intro x hx V hV hGxV
  by_contra hnot; push Not at hnot
  have hseq : ∀ n : ℕ, ∃ y ∈ X, dist y x < 1 / ((n : ℝ) + 1) ∧ ∃ v ∈ G y, v ∉ V := fun n ↦ by
    let rn : ℝ := 1 / ((n : ℝ) + 1)
    obtain ⟨y, ⟨hyX, hy_ball⟩, hGyV⟩ :=
      hnot (X ∩ ball x rn) (inter_mem_nhdsWithin X (ball_mem_nhds x (by positivity)))
    obtain ⟨v, hvG, hvV⟩ := Set.not_subset.mp hGyV
    exact ⟨y, hyX, mem_ball.mp hy_ball, v, hvG, hvV⟩
  choose xs hxsX hxs_dist vs hvsG hvsV using hseq
  have hxs_lim : Tendsto xs atTop (𝓝 x) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hxs_dist n).trans_le ?_⟩
    have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
  obtain ⟨v, ⟨_, hv_notV⟩, φ, hφ_mono, hv_lim⟩ :=
    (hK₀.diff hV).tendsto_subseq fun n ↦ ⟨hsub (xs n) (hxsX n) (hvsG n), hvsV n⟩
  exact hv_notV <| hGxV <| hclosed (xs ∘ φ) (vs ∘ φ) x v (fun n ↦ hxsX (φ n)) hx
    (hxs_lim.comp hφ_mono.tendsto_atTop) (fun n ↦ hvsG (φ n)) hv_lim

/-- Upper semicontinuity of the Frank--Wolfe differential-inclusion set-valued map
$x \mapsto \{s - x : s \in \mathcal{B}(\Phi(x))\}$ on a compact set $K$ for continuous $\Phi$. -/
theorem isUpperSemicontinuousSetValued_lmoSet_sub
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {Φ : E → E} (hΦ : ContinuousOn Φ K) :
    IsUpperSemicontinuousSetValued K (fun x ↦ (fun s ↦ s - x) '' lmoSet K (Φ x)) := by
  refine isUpperSemicontinuousSetValued_of_closedGraph_compact
    ((hK.prod hK).image (continuous_fst.sub continuous_snd))
    (by rintro x hx _ ⟨s, hs, rfl⟩; exact ⟨(s, x), ⟨lmoSet_subset K (Φ x) hs, hx⟩, rfl⟩) ?_
  intro xs gs x g hxsK hxK hxs_lim hgs hgs_lim
  choose ss hss hss_eq using hgs
  obtain ⟨s, hsK, φ, hφ_mono, hs_lim⟩ :=
    hK.tendsto_subseq fun n ↦ lmoSet_subset K (Φ (xs n)) (hss n)
  have hΦ_lim : Tendsto (fun j ↦ Φ (xs (φ j))) atTop (𝓝 (Φ x)) :=
    (hΦ.continuousWithinAt hxK).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hxs_lim.comp hφ_mono.tendsto_atTop,
        Filter.Eventually.of_forall fun j ↦ hxsK (φ j)⟩)
  have hs_lmo : s ∈ lmoSet K (Φ x) := mem_lmoSet_iff.mpr ⟨hsK, fun v hv ↦
    le_of_tendsto_of_tendsto (hΦ_lim.inner (𝕜 := ℝ) hs_lim)
      (hΦ_lim.inner (𝕜 := ℝ) tendsto_const_nhds)
      (Filter.Eventually.of_forall fun j ↦ (mem_lmoSet_iff.mp (hss (φ j))).2 v hv)⟩
  have hg_lim' : Tendsto (fun j ↦ gs (φ j)) atTop (𝓝 (s - x)) := by
    rw [show (fun j ↦ gs (φ j)) = fun j ↦ ss (φ j) - xs (φ j) from
      funext fun j ↦ (hss_eq (φ j)).symm]
    exact hs_lim.sub (hxs_lim.comp hφ_mono.tendsto_atTop)
  exact ⟨s, hs_lmo, (tendsto_nhds_unique (hgs_lim.comp hφ_mono.tendsto_atTop) hg_lim').symm⟩

/-- Upper semicontinuity of the support function $x \mapsto \sup_{v \in G(x)} \langle p, v \rangle$
for an upper semicontinuous set-valued map `G` with nonempty compact values on `X`. -/
theorem exists_dist_lt_sSup_inner_le_of_isUpperSemicontinuousSetValued
    {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Set E} {G : E → Set F} (hG_usc : IsUpperSemicontinuousSetValued X G)
    (hG_val : ∀ x ∈ X, (G x).Nonempty ∧ IsCompact (G x))
    (p : F) {x : E} (hx : x ∈ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ X, dist y x < δ →
      sSup ((fun v ↦ ⟪p, v⟫_ℝ) '' G y) ≤ sSup ((fun v ↦ ⟪p, v⟫_ℝ) '' G x) + ε := by
  let c : ℝ := sSup ((fun v ↦ ⟪p, v⟫_ℝ) '' G x)
  have hcont_p : Continuous (fun v : F ↦ ⟪p, v⟫_ℝ) :=
    (continuous_const (y := p)).inner (𝕜 := ℝ) continuous_id
  have hbdd_x : BddAbove ((fun v ↦ ⟪p, v⟫_ℝ) '' G x) := ((hG_val x hx).2.image hcont_p).bddAbove
  let V : Set F := {v : F | ⟪p, v⟫_ℝ < c + ε}
  have hGxV : G x ⊆ V := fun v hv ↦
    (le_csSup hbdd_x (mem_image_of_mem _ hv)).trans_lt (lt_add_of_pos_right c hε)
  obtain ⟨U, hU, hGyV⟩ := isUpperSemicontinuousSetValued_iff.mp hG_usc x hx V
    (isOpen_lt hcont_p continuous_const) hGxV
  obtain ⟨δ, hδ, hballU⟩ := Metric.mem_nhdsWithin_iff.mp hU
  refine ⟨δ, hδ, fun y hy hdist ↦ csSup_le ((hG_val y hy).1.image _) ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (hGyV y (hballU ⟨mem_ball.mpr hdist, hy⟩) hv).le

end UpperSemicontinuousSetValued

/-! ### Compactness for Approximate Differential Inclusions -/

section ApproxDiffInclusionCompactness

private lemma mem_of_forall_inner_le_sSup
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hne : S.Nonempty) (hcomp : IsCompact S) (hconv : Convex ℝ S) {w : E}
    (hsup : ∀ p : E, ⟪p, w⟫_ℝ ≤ sSup ((fun v ↦ ⟪p, v⟫_ℝ) '' S)) : w ∈ S := by
  let z : E := GameTheory.hilbertProjection S hne hcomp.isComplete hconv w
  have hz_mem : z ∈ S := GameTheory.hilbertProjection_mem S hne hcomp.isComplete hconv w
  have hsup_le : sSup ((fun v ↦ ⟪w - z, v⟫_ℝ) '' S) ≤ ⟪w - z, z⟫_ℝ := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hob := GameTheory.inner_hilbertProjection_le_zero hne hcomp.isComplete hconv w hv
    change ⟪w - z, v - z⟫_ℝ ≤ 0 at hob
    rw [inner_sub_right] at hob
    linarith
  have hw_le : ⟪w - z, w⟫_ℝ ≤ ⟪w - z, z⟫_ℝ := (hsup (w - z)).trans hsup_le
  have hself : ⟪w - z, w - z⟫_ℝ ≤ 0 := by rw [inner_sub_right]; linarith
  exact (sub_eq_zero.mp (real_inner_self_nonpos.mp hself)) ▸ hz_mem

/-- Equivalence between supremum-norm discrepancy decay to zero and uniform pointwise convergence
on a nonempty domain `S` when both sequences eventually map `S` into a bounded set `X`. -/
theorem tendsto_sSup_norm_sub_zero_iff_forall
    {E : Type*} [NormedAddCommGroup E] {S : Set ℝ} (hS : S.Nonempty)
    {X : Set E} (hX : Bornology.IsBounded X) {f g : ℕ → ℝ → E}
    (hf : ∀ᶠ n in atTop, MapsTo (f n) S X) (hg : ∀ᶠ n in atTop, MapsTo (g n) S X) :
    Tendsto (fun n ↦ sSup ((fun t ↦ ‖f n t - g n t‖) '' S)) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ S, dist (f n t) (g n t) < ε := by
  rw [Metric.tendsto_nhds]
  have ⟨t₀, ht₀⟩ := hS
  have hbdd : ∀ᶠ n in atTop, BddAbove ((fun t ↦ ‖f n t - g n t‖) '' S) := by
    filter_upwards [hf, hg] with n hfn hgn
    refine ⟨Metric.diam X, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hX (hfn ht) (hgn ht)
  constructor
  · intro h ε hε
    filter_upwards [h ε hε, hbdd] with n hn hnbdd t ht
    rw [Real.dist_eq, sub_zero] at hn
    rw [dist_eq_norm]
    exact (le_csSup hnbdd (mem_image_of_mem _ ht)).trans_lt ((le_abs_self _).trans_lt hn)
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε)] with n hn
    have hnbdd' : BddAbove ((fun s ↦ ‖f n s - g n s‖) '' S) := by
      refine ⟨ε / 2, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      simpa [dist_eq_norm] using (hn t ht).le
    have hnonneg : 0 ≤ sSup ((fun s ↦ ‖f n s - g n s‖) '' S) :=
      (norm_nonneg _).trans (le_csSup hnbdd' (mem_image_of_mem _ ht₀))
    have hle : sSup ((fun s ↦ ‖f n s - g n s‖) '' S) ≤ ε / 2 := by
      refine csSup_le (hS.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      simpa [dist_eq_norm] using (hn t ht).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hle.trans_lt (half_lt_self hε)

/-- Equivalence between supremum-norm convergence to zero and `TendstoUniformlyOn` toward a fixed
limit `fLim` on a nonempty domain `S` when `f n` and `fLim` map `S` into a bounded set `X`. -/
theorem tendsto_sSup_norm_sub_iff_tendstoUniformlyOn
    {E : Type*} [NormedAddCommGroup E] {S : Set ℝ} (hS : S.Nonempty)
    {X : Set E} (hX : Bornology.IsBounded X) {f : ℕ → ℝ → E} {fLim : ℝ → E}
    (hf : ∀ᶠ n in atTop, MapsTo (f n) S X) (hg : MapsTo fLim S X) :
    Tendsto (fun n ↦ sSup ((fun t ↦ ‖f n t - fLim t‖) '' S)) atTop (𝓝 0) ↔
      TendstoUniformlyOn f fLim atTop S := by
  rw [tendsto_sSup_norm_sub_zero_iff_forall hS hX hf (Filter.Eventually.of_forall fun _ ↦ hg),
    Metric.tendstoUniformlyOn_iff]
  simp_rw [dist_comm]

private lemma inner_sub_le_of_approx_diffInclusion_Icc
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} {G : E → Set E} (hG_comp : ∀ x ∈ X, IsCompact (G x))
    {a b t r B : ℝ} (hab : a ≤ b) (hr : 0 < r) (ht : t ∈ Set.Icc a b)
    (htr : t + r ∈ Set.Icc a b) {L : ℝ≥0} {fn fHatn : ℝ → E} (p : E)
    (hfn_lip : LipschitzOnWith L fn (Set.Icc a b)) (hfHat_mem : MapsTo fHatn (Set.Icc a b) X)
    (hincl : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), deriv fn s ∈ G (fHatn s))
    (hsup : ∀ s ∈ Set.Icc t (t + r), sSup ((fun v ↦ ⟪p, v⟫_ℝ) '' G (fHatn s)) ≤ B) :
    ⟪p, fn (t + r) - fn t⟫_ℝ ≤ r * B := by
  obtain ⟨vn, hvn_int, hvn_rep, hvn_ae⟩ :=
    ODE.lipschitzOnWith_isAbsolutelyContinuousOn hab hfn_lip
  have hsub_tr : Set.Icc t (t + r) ⊆ Set.Icc a b :=
    fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.trans htr.2⟩
  have huIcc_t : Set.uIcc a t ⊆ Set.uIcc a b :=
    Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab])
  have huIcc_tr : Set.uIcc t (t + r) ⊆ Set.uIcc a b :=
    Set.uIcc_subset_uIcc (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])
  have hsub_eq : fn (t + r) - fn t = ∫ s in t..(t + r), vn s := by
    rw [hvn_rep (t + r) htr, hvn_rep t ht, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hvn_int.mono_set huIcc_t) (hvn_int.mono_set huIcc_tr),
      add_sub_cancel_left]
  have hpair_eq : ⟪p, fn (t + r) - fn t⟫_ℝ = ∫ s in t..(t + r), ⟪p, vn s⟫_ℝ := by
    rw [hsub_eq]
    simpa [innerSL_apply_apply] using
      ((innerSL ℝ p).intervalIntegral_comp_comm (hvn_int.mono_set huIcc_tr)).symm
  have hae_le : (fun s ↦ ⟪p, vn s⟫_ℝ) ≤ᵐ[volume.restrict (Set.Icc t (t + r))] fun _ ↦ B := by
    have hae_sub := ae_restrict_of_ae_restrict_of_subset hsub_tr (hvn_ae.and hincl)
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_sub] with s hs_mem ⟨⟨hdv, _⟩, hincl_s⟩
    rw [hdv.deriv] at hincl_s
    have hs_ab : s ∈ Set.Icc a b := hsub_tr hs_mem
    have hbdd_hat : BddAbove ((fun v ↦ ⟪p, v⟫_ℝ) '' G (fHatn s)) :=
      ((hG_comp (fHatn s) (hfHat_mem hs_ab)).image
        ((continuous_const (y := p)).inner (𝕜 := ℝ) continuous_id)).bddAbove
    exact (le_csSup hbdd_hat (mem_image_of_mem _ hincl_s)).trans (hsup s hs_mem)
  have hvn_pair_int : IntervalIntegrable (fun s ↦ ⟪p, vn s⟫_ℝ) volume t (t + r) := by
    refine ⟨?_, ?_⟩
    · change Integrable _ _
      simpa [innerSL_apply_apply] using
        (innerSL ℝ p).integrable_comp (hvn_int.mono_set huIcc_tr).1
    · change Integrable _ _
      simpa [innerSL_apply_apply] using
        (innerSL ℝ p).integrable_comp (hvn_int.mono_set huIcc_tr).2
  rw [hpair_eq]
  calc (∫ s in t..(t + r), ⟪p, vn s⟫_ℝ)
      ≤ ∫ _ in t..(t + r), B :=
        intervalIntegral.integral_mono_ae_restrict (by linarith) hvn_pair_int
          intervalIntegrable_const hae_le
    _ = r * B := by simp [add_sub_cancel_left, smul_eq_mul]

/-- Compactness for approximate differential inclusions on a compact interval `Set.Icc a b`
(`a ≤ b`): if `f n` are equi-Lipschitz paths into compact `X`, `fHat n` map `Set.Icc a b` into
`X` with uniform discrepancy tending to `0`, and `deriv (f n) t ∈ G (fHat n t)` almost everywhere
for an upper semicontinuous map `G` with nonempty compact convex values, then a subsequence
converges uniformly on `Set.Icc a b` to an absolutely continuous `L`-Lipschitz solution `fLim` of
`deriv fLim t ∈ G (fLim t)`. -/
theorem exists_subseq_tendsto_approx_diffInclusion_Icc
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} (hX : IsCompact X) {G : E → Set E}
    (hG_usc : IsUpperSemicontinuousSetValued X G)
    (hG_val : ∀ x ∈ X, (G x).Nonempty ∧ IsCompact (G x) ∧ Convex ℝ (G x))
    {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0} {f fHat : ℕ → ℝ → E}
    (hf_mem : ∀ n, MapsTo (f n) (Set.Icc a b) X)
    (hf_lip : ∀ n, LipschitzOnWith L (f n) (Set.Icc a b))
    (hfHat_mem : ∀ n, MapsTo (fHat n) (Set.Icc a b) X)
    (herr : Tendsto (fun n ↦ sSup ((fun t ↦ ‖f n t - fHat n t‖) '' Set.Icc a b)) atTop (𝓝 0))
    (hincl : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), deriv (f n) t ∈ G (fHat n t)) :
    ∃ (φ : ℕ → ℕ) (fLim : ℝ → E),
      StrictMono φ ∧ MapsTo fLim (Set.Icc a b) X ∧
      ODE.IsAbsolutelyContinuousOn fLim a b ∧ LipschitzOnWith L fLim (Set.Icc a b) ∧
      Tendsto (fun j ↦ sSup ((fun t ↦ ‖f (φ j) t - fLim t‖) '' Set.Icc a b)) atTop (𝓝 0) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc a b)), deriv fLim t ∈ G (fLim t)) := by
  let g : ℕ → C(Set.Icc a b, E) := fun n ↦
    ⟨(Set.Icc a b).domRestrict (f n),
      continuousOn_iff_continuous_domRestrict.mp (hf_lip n).continuousOn⟩
  have hequi : Equicontinuous fun n ↦ ⇑(g n) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun d : ℝ ↦ (L : ℝ) * d) ?_
      (fun n ↦ ⇑(g n)) fun x y n ↦
        (lipschitzOnWith_iff_dist_le_mul.mp (hf_lip n)) x.1 x.2 y.1 y.2
    simpa using (tendsto_const_nhds (x := (L : ℝ))).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hrel_comp : IsCompact (closure (range g)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi
      fun x ↦ ⟨X, hX, fun n ↦ hf_mem n x.2⟩
  obtain ⟨gLim, _, φ, hφ_mono, hg_lim⟩ :=
    hrel_comp.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  have hg_unif : TendstoUniformly (fun j x ↦ g (φ j) x) gLim atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp hg_lim
  let fLim : ℝ → E := Set.IccExtend hab gLim
  have hf_unif : TendstoUniformlyOn (fun j ↦ f (φ j)) fLim atTop (Set.Icc a b) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      filter_upwards [Metric.tendstoUniformly_iff.mp hg_unif ε hε] with j hj t ht
      dsimp only [fLim]; rw [Set.IccExtend_of_mem hab gLim ht]; exact hj ⟨t, ht⟩
  have hfLim_mem : MapsTo fLim (Set.Icc a b) X := fun t ht ↦
    hX.isClosed.mem_of_tendsto (hf_unif.tendsto_at ht)
      (Filter.Eventually.of_forall fun j ↦ hf_mem (φ j) ht)
  have hfLim_lip : LipschitzOnWith L fLim (Set.Icc a b) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦
      le_of_tendsto ((hf_unif.tendsto_at hs).dist (hf_unif.tendsto_at ht))
        (Filter.Eventually.of_forall fun j ↦
          (lipschitzOnWith_iff_dist_le_mul.mp (hf_lip (φ j))) s hs t ht)
  have hf_ssup :
      Tendsto (fun j ↦ sSup ((fun t ↦ ‖f (φ j) t - fLim t‖) '' Set.Icc a b)) atTop (𝓝 0) :=
    (tendsto_sSup_norm_sub_iff_tendstoUniformlyOn (Set.nonempty_Icc.mpr hab) hX.isBounded
      (Filter.Eventually.of_forall fun j ↦ hf_mem (φ j)) hfLim_mem).mpr hf_unif
  have herr_forall :=
    (tendsto_sSup_norm_sub_zero_iff_forall (Set.nonempty_Icc.mpr hab) hX.isBounded
      (Filter.Eventually.of_forall hf_mem) (Filter.Eventually.of_forall hfHat_mem)).mp herr
  obtain ⟨vLim, hvLim_int, hvLim_rep, hvLim_ae⟩ :=
    ODE.lipschitzOnWith_isAbsolutelyContinuousOn hab hfLim_lip
  refine ⟨φ, fLim, hφ_mono, hfLim_mem, ⟨vLim, hvLim_int, hvLim_rep⟩, hfLim_lip, hf_ssup, ?_⟩
  have hae_b : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), t ≠ b := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff, measure_singleton]] with t ht _
    exact ht
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_b, hvLim_ae] with t ht_mem htb ⟨hdt, _⟩
  rw [hdt.deriv]
  have hval_t := hG_val (fLim t) (hfLim_mem ht_mem)
  refine mem_of_forall_inner_le_sSup hval_t.1 hval_t.2.1 hval_t.2.2 fun p ↦ ?_
  let c : ℝ := sSup ((fun v ↦ ⟪p, v⟫_ℝ) '' G (fLim t))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hsup_δ⟩ := exists_dist_lt_sSup_inner_le_of_isUpperSemicontinuousSetValued
    hG_usc (fun y hy ↦ ⟨(hG_val y hy).1, (hG_val y hy).2.1⟩) p (hfLim_mem ht_mem) hε
  obtain ⟨r₁, hr₁, hcont_t⟩ := Metric.continuousAt_iff.mp hdt.continuousAt (δ / 2) (half_pos hδ)
  let r₀ : ℝ := min r₁ (b - t)
  have hr₀_pos : 0 < r₀ := lt_min hr₁ (sub_pos.mpr (ht_mem.2.lt_of_ne htb))
  refine le_of_tendsto (tendsto_const_nhds.inner (𝕜 := ℝ) hdt.tendsto_slope_zero_right) ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr₀_pos)] with r ⟨hr_pos, hr_lt⟩
  have hr_le_b : t + r ≤ b := by
    have : r < b - t := hr_lt.trans_le ((half_le_self hr₀_pos.le).trans (min_le_right _ _))
    linarith
  have htr_mem : t + r ∈ Set.Icc a b := ⟨ht_mem.1.trans (by linarith), hr_le_b⟩
  have hfLim_close : ∀ s ∈ Set.Icc t (t + r), dist (fLim s) (fLim t) < δ / 2 := fun s hs ↦ by
    apply hcont_t; rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    exact (show s - t ≤ r by linarith [hs.2]).trans_lt
      (hr_lt.trans_le ((half_le_self hr₀_pos.le).trans (min_le_left _ _)))
  have hj_event := (Metric.tendstoUniformlyOn_iff.mp hf_unif (δ / 4) (by positivity)).and
    (hφ_mono.tendsto_atTop.eventually (herr_forall (δ / 4) (by positivity)))
  have hdiff_le : ⟪p, fLim (t + r) - fLim t⟫_ℝ ≤ r * (c + ε) := by
    refine le_of_tendsto (tendsto_const_nhds.inner (𝕜 := ℝ)
      ((hf_unif.tendsto_at htr_mem).sub (hf_unif.tendsto_at ht_mem))) ?_
    filter_upwards [hj_event] with j ⟨hj_f, hj_err⟩
    refine inner_sub_le_of_approx_diffInclusion_Icc (fun x hx ↦ (hG_val x hx).2.1) hab hr_pos
      ht_mem htr_mem p (hf_lip (φ j)) (hfHat_mem (φ j)) (hincl (φ j)) fun s hs ↦ ?_
    have hs_ab : s ∈ Set.Icc a b := ⟨ht_mem.1.trans hs.1, hs.2.trans hr_le_b⟩
    have h1 : dist (fHat (φ j) s) (f (φ j) s) < δ / 4 := by rw [dist_comm]; exact hj_err s hs_ab
    have h2 : dist (f (φ j) s) (fLim s) < δ / 4 := by rw [dist_comm]; exact hj_f s hs_ab
    exact hsup_δ (fHat (φ j) s) (hfHat_mem (φ j) hs_ab) <|
      (dist_triangle4 _ (f (φ j) s) (fLim s) _).trans_lt (by linarith [hfLim_close s hs])
  rw [inner_smul_right]
  exact (mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr hr_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hr_pos.ne' (c + ε))

/-- Compactness for approximate differential inclusions on intervals `I n` exhausting `ℝ`: if on
every compact interval `Set.Icc a b` (`a ≤ b`) the paths `f n` are eventually equi-Lipschitz,
`f n` and `fHat n` map `I n` into compact `X` with uniform error tending to `0`, and
`deriv (f n) t ∈ G (fHat n t)` almost everywhere, then a diagonal subsequence converges uniformly on
every compact interval to a global `X`-valued solution `fLim : ℝ → E` of
`deriv fLim t ∈ G (fLim t)`. -/
theorem exists_subseq_tendsto_approx_diffInclusion_exhausting
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} (hX : IsCompact X) {G : E → Set E}
    (hG_usc : IsUpperSemicontinuousSetValued X G)
    (hG_val : ∀ x ∈ X, (G x).Nonempty ∧ IsCompact (G x) ∧ Convex ℝ (G x))
    {I : ℕ → Set ℝ} (hI : ∀ a b : ℝ, a ≤ b → ∀ᶠ n in atTop, Set.Icc a b ⊆ I n)
    {f fHat : ℕ → ℝ → E} (hf_mem : ∀ n, MapsTo (f n) (I n) X)
    (hf_lip : ∀ a b : ℝ, a ≤ b → ∃ L : ℝ≥0, ∀ᶠ n in atTop, LipschitzOnWith L (f n) (Set.Icc a b))
    (hfHat_mem : ∀ n, MapsTo (fHat n) (I n) X)
    (herr : ∀ a b : ℝ, a ≤ b →
      Tendsto (fun n ↦ sSup ((fun t ↦ ‖f n t - fHat n t‖) '' Set.Icc a b)) atTop (𝓝 0))
    (hincl : ∀ a b : ℝ, a ≤ b →
      ∀ᶠ n in atTop, ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), deriv (f n) t ∈ G (fHat n t)) :
    ∃ (φ : ℕ → ℕ) (fLim : ℝ → E),
      StrictMono φ ∧ (∀ t : ℝ, fLim t ∈ X) ∧
      (∀ a b : ℝ, a ≤ b → ODE.IsAbsolutelyContinuousOn fLim a b) ∧
      (∀ a b : ℝ, a ≤ b →
        Tendsto (fun j ↦ sSup ((fun t ↦ ‖f (φ j) t - fLim t‖) '' Set.Icc a b)) atTop (𝓝 0)) ∧
      (∀ᵐ t ∂volume, deriv fLim t ∈ G (fLim t)) := by
  classical
  let am : ℕ → ℝ := fun m ↦ -(m : ℝ) - 1
  let bm : ℕ → ℝ := fun m ↦ (m : ℝ) + 1
  let Jm : ℕ → Set ℝ := fun m ↦ Set.Icc (am m) (bm m)
  have habm : ∀ m : ℕ, am m ≤ bm m := fun m ↦ by
    dsimp [am, bm]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (τ : ℕ → ℕ) (g : ℝ → E) (Lm : ℝ≥0),
        StrictMono τ ∧ (∀ k, k < τ k) ∧ MapsTo g (Jm m) X ∧ LipschitzOnWith Lm g (Jm m) ∧
        TendstoUniformlyOn (fun k ↦ f (ψ (τ k))) g atTop (Jm m) ∧
        (∀ᵐ t ∂(volume.restrict (Jm m)), deriv g t ∈ G (g t)) := by
    intro m ψ hψ
    obtain ⟨Lm, hLm⟩ := hf_lip (am m) (bm m) (habm m)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp <| hψ.tendsto_atTop.eventually
      ((hI (am m) (bm m) (habm m)).and (hLm.and (hincl (am m) (bm m) (habm m))))
    let ψ₀ : ℕ → ℕ := fun k ↦ ψ (k + K + 1)
    have hψ₀ : StrictMono ψ₀ := fun i j hij ↦ hψ (by omega)
    have hf_m : ∀ k, MapsTo (f (ψ₀ k)) (Jm m) X :=
      fun k ↦ (hf_mem (ψ₀ k)).mono_left (hK (k + K + 1) (by omega)).1
    have hfHat_m : ∀ k, MapsTo (fHat (ψ₀ k)) (Jm m) X :=
      fun k ↦ (hfHat_mem (ψ₀ k)).mono_left (hK (k + K + 1) (by omega)).1
    obtain ⟨α, g, hα, hg_mem, _, hg_lip, hg_ssup, hg_incl⟩ :=
      exists_subseq_tendsto_approx_diffInclusion_Icc hX hG_usc hG_val (habm m)
        hf_m (fun k ↦ (hK (k + K + 1) (by omega)).2.1) hfHat_m
        ((herr (am m) (bm m) (habm m)).comp hψ₀.tendsto_atTop)
        (fun k ↦ (hK (k + K + 1) (by omega)).2.2)
    have hg_unif : TendstoUniformlyOn (fun k ↦ f (ψ₀ (α k))) g atTop (Jm m) :=
      (tendsto_sSup_norm_sub_iff_tendstoUniformlyOn (Set.nonempty_Icc.mpr (habm m)) hX.isBounded
        (Filter.Eventually.of_forall fun k ↦ hf_m (α k)) hg_mem).mp hg_ssup
    refine ⟨fun k ↦ α k + K + 1, g, Lm, fun i j hij ↦ by linarith [hα hij], fun k ↦ ?_,
      hg_mem, hg_lip, hg_unif, hg_incl⟩
    dsimp only; have hk : k ≤ α k := hα.id_le k; omega
  let tower : ∀ m : ℕ, { ψ : ℕ → ℕ // StrictMono ψ } :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev ↦
      let h := hstep m prev.1 prev.2
      ⟨prev.1 ∘ h.choose, prev.2.comp h.choose_spec.choose_spec.choose_spec.1⟩
  let ψ : ℕ → ℕ → ℕ := fun m ↦ (tower m).1
  let τ : ℕ → ℕ → ℕ := fun m ↦ (hstep m (tower m).1 (tower m).2).choose
  let gm : ℕ → ℝ → E := fun m ↦ (hstep m (tower m).1 (tower m).2).choose_spec.choose
  let Lm : ℕ → ℝ≥0 := fun m ↦ (hstep m (tower m).1 (tower m).2).choose_spec.choose_spec.choose
  have hspec := fun m ↦ (hstep m (tower m).1 (tower m).2).choose_spec.choose_spec.choose_spec
  let φ : ℕ → ℕ := fun j ↦ ψ j j
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
    ((tower j).2 (Nat.lt_succ_self j)).trans ((tower j).2 ((hspec j).2.1 (j + 1)))
  let idx : ℕ → ℕ → ℕ → ℕ := fun m ↦ Nat.rec id fun d prev k ↦ prev (τ (m + d) k)
  have hidx_eq : ∀ m d k, ψ (m + d) k = ψ m (idx m d k) := by
    intro m d; induction d with
    | zero => intro k; rfl
    | succ d ih => intro k; exact ih (τ (m + d) k)
  have hidx_mono : ∀ m d, StrictMono (idx m d) := by
    intro m d; induction d with
    | zero => exact strictMono_id
    | succ d ih => exact ih.comp (hspec (m + d)).1
  have hgm_unif : ∀ m, TendstoUniformlyOn (fun j ↦ f (φ j)) (gm m) atTop (Jm m) := fun m ↦ by
    let η : ℕ → ℕ := fun d ↦ idx (m + 1) d (m + 1 + d)
    have hη_mono : StrictMono η := strictMono_nat_of_lt_succ fun d ↦
      (hidx_mono (m + 1) d (by omega)).trans (hidx_mono (m + 1) d ((hspec (m + 1 + d)).2.1 _))
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    obtain ⟨D, hD⟩ := Filter.eventually_atTop.mp <| hη_mono.tendsto_atTop.eventually
      (Metric.tendstoUniformlyOn_iff.mp (hspec m).2.2.2.2.1 ε hε)
    refine Filter.eventually_atTop.mpr ⟨D + (m + 1), fun j hj t ht ↦ ?_⟩
    have hjeq : φ j = ψ (m + 1) (η (j - (m + 1))) := by
      have hj_split : j = (m + 1) + (j - (m + 1)) := by omega
      conv_lhs => rw [hj_split]
      exact hidx_eq (m + 1) (j - (m + 1)) _
    rw [hjeq]; exact hD (j - (m + 1)) (by omega) t ht
  have ht_mem_Jm : ∀ t : ℝ, t ∈ Set.Ioo (am ⌊|t|⌋₊) (bm ⌊|t|⌋₊) := fun t ↦ by
    have hlt := abs_lt.mp (Nat.lt_floor_add_one |t|)
    exact ⟨by dsimp [am]; linarith, by dsimp [bm]; linarith⟩
  let fLim : ℝ → E := fun t ↦ gm ⌊|t|⌋₊ t
  have hfLim_eq_gm : ∀ m : ℕ, ∀ t ∈ Jm m, fLim t = gm m t := fun m t ht ↦
    tendsto_nhds_unique
      ((hgm_unif ⌊|t|⌋₊).tendsto_at (Set.Ioo_subset_Icc_self (ht_mem_Jm t)))
      ((hgm_unif m).tendsto_at ht)
  have hfLim_mem : ∀ t : ℝ, fLim t ∈ X :=
    fun t ↦ (hspec ⌊|t|⌋₊).2.2.1 (Set.Ioo_subset_Icc_self (ht_mem_Jm t))
  have hIcc_sub_Jm : ∀ a b : ℝ, a ≤ b → ∃ m : ℕ, Set.Icc a b ⊆ Jm m := fun a b _ ↦ by
    let m : ℕ := max ⌊|a|⌋₊ ⌊|b|⌋₊
    refine ⟨m, fun t ht ↦ ?_⟩
    have ha_le : (⌊|a|⌋₊ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    have hb_le : (⌊|b|⌋₊ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have ha_lt : |a| < (m : ℝ) + 1 := by linarith [Nat.lt_floor_add_one |a|]
    have hb_lt : |b| < (m : ℝ) + 1 := by linarith [Nat.lt_floor_add_one |b|]
    rw [abs_lt] at ha_lt hb_lt
    exact ⟨by dsimp [am]; linarith [ht.1], by dsimp [bm]; linarith [ht.2]⟩
  have hfLim_ac : ∀ a b : ℝ, a ≤ b → ODE.IsAbsolutelyContinuousOn fLim a b := fun a b hab ↦ by
    obtain ⟨m, hm⟩ := hIcc_sub_Jm a b hab
    have hlip : LipschitzOnWith (Lm m) fLim (Set.Icc a b) :=
      lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦ by
        rw [hfLim_eq_gm m s (hm hs), hfLim_eq_gm m t (hm ht)]
        exact (lipschitzOnWith_iff_dist_le_mul.mp (hspec m).2.2.2.1) s (hm hs) t (hm ht)
    obtain ⟨v, hv_int, hv_rep, _⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hab hlip
    exact ⟨v, hv_int, hv_rep⟩
  have hfLim_ssup : ∀ a b : ℝ, a ≤ b →
      Tendsto (fun j ↦ sSup ((fun t ↦ ‖f (φ j) t - fLim t‖) '' Set.Icc a b)) atTop (𝓝 0) :=
    fun a b hab ↦ by
      obtain ⟨m, hm⟩ := hIcc_sub_Jm a b hab
      have hf_ev : ∀ᶠ j in atTop, MapsTo (f (φ j)) (Set.Icc a b) X :=
        (hφ_mono.tendsto_atTop.eventually (hI a b hab)).mono fun j hj ↦
          (hf_mem (φ j)).mono_left hj
      rw [tendsto_sSup_norm_sub_iff_tendstoUniformlyOn (Set.nonempty_Icc.mpr hab) hX.isBounded
        hf_ev (fun t _ ↦ hfLim_mem t)]
      exact ((hgm_unif m).mono hm).congr_right fun t ht ↦ (hfLim_eq_gm m t (hm ht)).symm
  have hfLim_incl : ∀ᵐ t ∂volume, deriv fLim t ∈ G (fLim t) := by
    let bad : ℕ → Set ℝ := fun m ↦ {t ∈ Set.Ioo (am m) (bm m) | deriv fLim t ∉ G (fLim t)}
    have hnull_m : ∀ m : ℕ, volume (bad m) = 0 := fun m ↦ by
      have hae_ioo := ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Icc_self
        (hspec m).2.2.2.2.2
      have hae_fLim : ∀ᵐ t ∂(volume.restrict (Set.Ioo (am m) (bm m))),
          deriv fLim t ∈ G (fLim t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ioo] with t ht hgm_t
        have heq_nhds : fLim =ᶠ[𝓝 t] gm m :=
          Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
            fun s hs ↦ hfLim_eq_gm m s (Set.Ioo_subset_Icc_self hs)
        rwa [heq_nhds.deriv_eq, hfLim_eq_gm m t (Set.Ioo_subset_Icc_self ht)]
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae_fLim
      convert hae_fLim using 2; ext t; exact and_comm
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) (measure_iUnion_null hnull_m)
    exact mem_iUnion.mpr ⟨⌊|t|⌋₊, show t ∈ bad ⌊|t|⌋₊ from ⟨ht_mem_Jm t, ht⟩⟩
  exact ⟨φ, fLim, hφ_mono, hfLim_mem, hfLim_ac, hfLim_ssup, hfLim_incl⟩

end ApproxDiffInclusionCompactness

/-! ### Danskin Envelope Derivatives and Continuous Frank--Wolfe Gap Decay -/

section EnvelopeAndGapDecay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any point `r ∈ lmoSet K p` attains the infimum `sInf ((fun s ↦ ⟪p, s⟫_ℝ) '' K)`. -/
theorem sInf_inner_eq_of_mem_lmoSet {K : Set E} {p r : E} (hr : r ∈ lmoSet K p) :
    sInf ((fun s ↦ ⟪p, s⟫_ℝ) '' K) = ⟪p, r⟫_ℝ := by
  rw [mem_lmoSet_iff] at hr
  have hbdd : BddBelow ((fun s ↦ ⟪p, s⟫_ℝ) '' K) := by
    refine ⟨⟪p, r⟫_ℝ, ?_⟩; rintro _ ⟨v, hv, rfl⟩; exact hr.2 v hv
  apply le_antisymm (csInf_le hbdd (mem_image_of_mem _ hr.1))
  refine le_csInf (Set.Nonempty.image _ ⟨r, hr.1⟩) ?_
  rintro _ ⟨v, hv, rfl⟩; exact hr.2 v hv

/-- Representation of `fwGap K Φ x` as `⟪Φ x, x⟫_ℝ - sInf ((fun s ↦ ⟪Φ x, s⟫_ℝ) '' K)` on a
nonempty compact set `K`. -/
theorem fwGap_eq_inner_sub_sInf {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (Φ : E → E) (x : E) :
    fwGap K Φ x = ⟪Φ x, x⟫_ℝ - sInf ((fun s ↦ ⟪Φ x, s⟫_ℝ) '' K) := by
  obtain ⟨r, hr⟩ := lmoSet_nonempty hK hne (Φ x)
  rw [fwGap_eq_inner_of_mem_lmoSet hK Φ hr, sInf_inner_eq_of_mem_lmoSet hr, inner_sub_right]

/-- Right-hand directional derivative formula for the linear-minimum envelope
$q(\tau) = \inf_{s \in K} \langle p(\tau), s \rangle$ on a nonempty compact set $K$. -/
theorem tendsto_nhdsGT_slope_sInf_inner {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    {p : ℝ → E} {p' : E} {t : ℝ} (hp : HasDerivAt p p' t) :
    Tendsto
      (fun h : ℝ ↦
        h⁻¹ * (sInf ((fun s ↦ ⟪p (t + h), s⟫_ℝ) '' K) - sInf ((fun s ↦ ⟪p t, s⟫_ℝ) '' K)))
      (𝓝[>] 0)
      (𝓝 (sInf ((fun r ↦ ⟪p', r⟫_ℝ) '' lmoSet K (p t)))) := by
  let q : ℝ → ℝ := fun τ ↦ sInf ((fun s ↦ ⟪p τ, s⟫_ℝ) '' K)
  let m : ℝ := sInf ((fun r ↦ ⟪p', r⟫_ℝ) '' lmoSet K (p t))
  have hlmo_comp : IsCompact (lmoSet K (p t)) := isCompact_lmoSet hK (p t)
  have hlmo_ne : (lmoSet K (p t)).Nonempty := lmoSet_nonempty hK hne (p t)
  have hcont_p' : Continuous (fun r : E ↦ ⟪p', r⟫_ℝ) :=
    (continuous_const (y := p')).inner (𝕜 := ℝ) continuous_id
  obtain ⟨r₀, hr₀, hr₀_eq⟩ := (mem_image _ _ _).mp
    ((hlmo_comp.image hcont_p').sInf_mem (hlmo_ne.image _))
  have hbdd_q : ∀ τ, BddBelow ((fun s ↦ ⟪p τ, s⟫_ℝ) '' K) := fun τ ↦
    (hK.image ((continuous_const (y := p τ)).inner (𝕜 := ℝ) continuous_id)).bddBelow
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hupper : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ * (q (t + h) - q t) < m + ε := by
    have hlim : Tendsto (fun h : ℝ ↦ ⟪h⁻¹ • (p (t + h) - p t), r₀⟫_ℝ) (𝓝[>] 0) (𝓝 m) := by
      change Tendsto _ _ (𝓝 (sInf ((fun r ↦ ⟪p', r⟫_ℝ) '' lmoSet K (p t))))
      rw [← hr₀_eq]
      exact hp.tendsto_slope_zero_right.inner (𝕜 := ℝ) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp hlim).2 (m + ε) (by linarith)]
      with h (hh : 0 < h) hlt
    have hq_th : q (t + h) ≤ ⟪p (t + h), r₀⟫_ℝ :=
      csInf_le (hbdd_q (t + h)) (mem_image_of_mem _ (lmoSet_subset K (p t) hr₀))
    have hdiff : q (t + h) - q t ≤ ⟪p (t + h) - p t, r₀⟫_ℝ := by
      have hqt : q t = ⟪p t, r₀⟫_ℝ := sInf_inner_eq_of_mem_lmoSet hr₀
      rw [hqt, inner_sub_left]; linarith
    have hmul : h⁻¹ * (q (t + h) - q t) ≤ ⟪h⁻¹ • (p (t + h) - p t), r₀⟫_ℝ := by
      rw [inner_smul_left, RCLike.conj_to_real]
      exact mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hh.le)
    exact hmul.trans_lt hlt
  have hlower : ∀ᶠ h in 𝓝[>] (0 : ℝ), m - ε < h⁻¹ * (q (t + h) - q t) := by
    by_contra hnot
    have hseq : ∀ n : ℕ, ∃ h : ℝ, 0 < h ∧ h < 1 / ((n : ℝ) + 1) ∧
        h⁻¹ * (q (t + h) - q t) ≤ m - ε := fun n ↦ by
      have hmem : Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT (by positivity)
      by_contra hall; push Not at hall
      exact hnot (Filter.mem_of_superset hmem fun h ⟨hh0, hhn⟩ ↦ hall h hh0 hhn)
    choose hs hhs_pos hhs_lt hhs_le using hseq
    have hhs_lim : Tendsto hs atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨Metric.tendsto_atTop.mpr fun η hη ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (hhs_pos n)]
        have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
        exact (hhs_lt n).trans_le ((one_div_le_one_div_of_le (by positivity) hle).trans hN.le),
       Filter.Eventually.of_forall hhs_pos⟩
    choose rs hrs using fun n ↦ lmoSet_nonempty hK hne (p (t + hs n))
    obtain ⟨rStar, hrStarK, φ, hφ_mono, hr_lim⟩ :=
      hK.tendsto_subseq fun n ↦ lmoSet_subset K _ (hrs n)
    have hp_lim : Tendsto (fun j ↦ p (t + hs (φ j))) atTop (𝓝 (p t)) :=
      hp.continuousAt.tendsto.comp <| by
        simpa using tendsto_const_nhds.add
          ((hhs_lim.mono_right nhdsWithin_le_nhds).comp hφ_mono.tendsto_atTop)
    have hrStar_lmo : rStar ∈ lmoSet K (p t) := mem_lmoSet_iff.mpr ⟨hrStarK, fun v hv ↦
      le_of_tendsto_of_tendsto (hp_lim.inner (𝕜 := ℝ) hr_lim)
        (hp_lim.inner (𝕜 := ℝ) tendsto_const_nhds)
        (Filter.Eventually.of_forall fun j ↦ (mem_lmoSet_iff.mp (hrs (φ j))).2 v hv)⟩
    have hslope_lim : Tendsto
        (fun j ↦ ⟪(hs (φ j))⁻¹ • (p (t + hs (φ j)) - p t), rs (φ j)⟫_ℝ)
        atTop (𝓝 ⟪p', rStar⟫_ℝ) :=
      (hp.tendsto_slope_zero_right.comp (hhs_lim.comp hφ_mono.tendsto_atTop)).inner (𝕜 := ℝ) hr_lim
    have hineq_j : ∀ j,
        ⟪(hs (φ j))⁻¹ • (p (t + hs (φ j)) - p t), rs (φ j)⟫_ℝ ≤ m - ε := fun j ↦ by
      have hq_t : q t ≤ ⟪p t, rs (φ j)⟫_ℝ :=
        csInf_le (hbdd_q t) (mem_image_of_mem _ (lmoSet_subset K _ (hrs (φ j))))
      have hq_th : q (t + hs (φ j)) = ⟪p (t + hs (φ j)), rs (φ j)⟫_ℝ :=
        sInf_inner_eq_of_mem_lmoSet (hrs (φ j))
      have hdiff : ⟪p (t + hs (φ j)) - p t, rs (φ j)⟫_ℝ ≤ q (t + hs (φ j)) - q t := by
        rw [hq_th, inner_sub_left]; linarith
      rw [inner_smul_left, RCLike.conj_to_real]
      exact (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (hhs_pos (φ j)).le)).trans
        (hhs_le (φ j))
    have hle_m : ⟪p', rStar⟫_ℝ ≤ m - ε :=
      le_of_tendsto hslope_lim (Filter.Eventually.of_forall hineq_j)
    have hm_le : m ≤ ⟪p', rStar⟫_ℝ :=
      csInf_le (hlmo_comp.image hcont_p').bddBelow (mem_image_of_mem _ hrStar_lmo)
    linarith
  filter_upwards [hupper, hlower] with h hup hlow
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Left-hand directional derivative formula for the linear-minimum envelope
$q(\tau) = \inf_{s \in K} \langle p(\tau), s \rangle$ on a nonempty compact set $K$. -/
theorem tendsto_nhdsLT_slope_sInf_inner {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    {p : ℝ → E} {p' : E} {t : ℝ} (hp : HasDerivAt p p' t) :
    Tendsto (fun h : ℝ ↦
      h⁻¹ * (sInf ((fun s ↦ ⟪p (t + h), s⟫_ℝ) '' K) - sInf ((fun s ↦ ⟪p t, s⟫_ℝ) '' K)))
      (𝓝[<] 0) (𝓝 (sSup ((fun r ↦ ⟪p', r⟫_ℝ) '' lmoSet K (p t)))) := by
  have hp' : HasDerivAt p p' (- -t) := by simpa only [neg_neg] using hp
  have hp_neg : HasDerivAt (fun τ ↦ p (-τ)) (-p') (-t) := by
    simpa only [Function.comp_def, neg_one_smul] using hp'.scomp (-t) (hasDerivAt_neg (-t))
  have hgt := tendsto_nhdsGT_slope_sInf_inner hK hne hp_neg
  have hneg_nhds : Tendsto (fun h : ℝ ↦ -h) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using continuous_neg.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds,
       Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : h < 0) ↦ neg_pos.mpr hh⟩
  have hcomp := (continuous_neg.tendsto _).comp (hgt.comp hneg_nhds)
  have hval : -(sInf ((fun r ↦ ⟪-p', r⟫_ℝ) '' lmoSet K (p (- -t)))) =
      sSup ((fun r ↦ ⟪p', r⟫_ℝ) '' lmoSet K (p t)) := by
    rw [neg_neg]
    have hS_comp : IsCompact (lmoSet K (p t)) := isCompact_lmoSet hK (p t)
    have hS_ne : (lmoSet K (p t)).Nonempty := lmoSet_nonempty hK hne (p t)
    apply le_antisymm
    · have : -sSup ((fun r ↦ ⟪p', r⟫_ℝ) '' lmoSet K (p t)) ≤
          sInf ((fun r ↦ ⟪-p', r⟫_ℝ) '' lmoSet K (p t)) := by
        refine le_csInf (hS_ne.image _) ?_; rintro _ ⟨r, hr, rfl⟩
        have hle : ⟪p', r⟫_ℝ ≤ sSup ((fun w ↦ ⟪p', w⟫_ℝ) '' lmoSet K (p t)) :=
          le_csSup (hS_comp.image ((continuous_const (y := p')).inner (𝕜 := ℝ)
            continuous_id)).bddAbove (mem_image_of_mem _ hr)
        dsimp only; rw [inner_neg_left]; linarith
      linarith
    · refine csSup_le (hS_ne.image _) ?_; rintro _ ⟨r, hr, rfl⟩
      have hle : sInf ((fun w ↦ ⟪-p', w⟫_ℝ) '' lmoSet K (p t)) ≤ ⟪-p', r⟫_ℝ :=
        csInf_le (hS_comp.image ((continuous_const (y := -p')).inner (𝕜 := ℝ)
          continuous_id)).bddBelow (mem_image_of_mem _ hr)
      dsimp only; rw [inner_neg_left] at hle; linarith
  rw [← hval]
  refine hcomp.congr fun h ↦ ?_
  dsimp only [Function.comp_def]
  rw [show -t + -h = -(t + h) by ring, neg_neg, neg_neg]; ring

/-- Envelope derivative identity at differentiability points: if `p` has derivative `p'` at `t`
and $q(\tau) = \inf_{s \in K} \langle p(\tau), s \rangle$ has derivative `q'` at `t` for compact
`K`, then `q' = ⟪p', r⟫_ℝ` for every minimizer `r ∈ lmoSet K (p t)`. -/
theorem hasDerivAt_inf_inner_eq_of_differentiable {K : Set E} (hK : IsCompact K)
    {p : ℝ → E} {p' : E} {q' t : ℝ} (hp : HasDerivAt p p' t)
    (hq : HasDerivAt (fun τ ↦ sInf ((fun s ↦ ⟪p τ, s⟫_ℝ) '' K)) q' t)
    {r : E} (hr : r ∈ lmoSet K (p t)) : q' = ⟪p', r⟫_ℝ := by
  have hne : K.Nonempty := ⟨r, lmoSet_subset K (p t) hr⟩
  have hgt_q : Tendsto (fun h : ℝ ↦
      h⁻¹ * (sInf ((fun s ↦ ⟪p (t + h), s⟫_ℝ) '' K) - sInf ((fun s ↦ ⟪p t, s⟫_ℝ) '' K)))
      (𝓝[>] 0) (𝓝 q') := by simpa [smul_eq_mul] using hq.tendsto_slope_zero_right
  have hlt_q : Tendsto (fun h : ℝ ↦
      h⁻¹ * (sInf ((fun s ↦ ⟪p (t + h), s⟫_ℝ) '' K) - sInf ((fun s ↦ ⟪p t, s⟫_ℝ) '' K)))
      (𝓝[<] 0) (𝓝 q') := by simpa [smul_eq_mul] using hq.tendsto_slope_zero_left
  have hq_inf := tendsto_nhds_unique hgt_q (tendsto_nhdsGT_slope_sInf_inner hK hne hp)
  have hq_sup := tendsto_nhds_unique hlt_q (tendsto_nhdsLT_slope_sInf_inner hK hne hp)
  have hlmo_comp := (isCompact_lmoSet hK (p t)).image
    ((continuous_const (y := p')).inner (𝕜 := ℝ) continuous_id)
  exact le_antisymm (hq_inf ▸ csInf_le hlmo_comp.bddBelow (mem_image_of_mem _ hr))
    (hq_sup ▸ le_csSup hlmo_comp.bddAbove (mem_image_of_mem _ hr))

private lemma exists_lipschitzWith_sInf_inner {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ C : ℝ≥0, LipschitzWith C (fun p : E ↦ sInf ((fun s ↦ ⟪p, s⟫_ℝ) '' K)) := by
  obtain ⟨D, hD0, hD⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨Real.toNNReal D, lipschitzWith_iff_dist_le_mul.mpr fun p₁ p₂ ↦ ?_⟩
  have hhalf : ∀ a b : E,
      sInf ((fun s ↦ ⟪a, s⟫_ℝ) '' K) - sInf ((fun s ↦ ⟪b, s⟫_ℝ) '' K) ≤ D * ‖a - b‖ := fun a b ↦ by
    obtain ⟨s, hs⟩ := lmoSet_nonempty hK hne b
    have ha : sInf ((fun v ↦ ⟪a, v⟫_ℝ) '' K) ≤ ⟪a, s⟫_ℝ :=
      csInf_le (hK.image ((continuous_const (y := a)).inner (𝕜 := ℝ) continuous_id)).bddBelow
        (mem_image_of_mem _ (lmoSet_subset K b hs))
    have hb := sInf_inner_eq_of_mem_lmoSet hs
    calc sInf ((fun v ↦ ⟪a, v⟫_ℝ) '' K) - sInf ((fun v ↦ ⟪b, v⟫_ℝ) '' K)
        ≤ ⟪a - b, s⟫_ℝ := by rw [inner_sub_left]; linarith
      _ ≤ ‖a - b‖ * D := (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hD s (lmoSet_subset K b hs)) (norm_nonneg _))
      _ = D * ‖a - b‖ := mul_comm _ _
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal D hD0.le, abs_le]
  have h21 := hhalf p₂ p₁; rw [norm_sub_rev] at h21
  exact ⟨by linarith, hhalf p₁ p₂⟩

private lemma exists_lipschitzOnWith_exp_mul_fwGap
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) {Φ : E → E} {LΦ Lx : ℝ≥0}
    (hLΦ : LipschitzOnWith LΦ Φ K) (hΦ_cont : ContinuousOn Φ K)
    {r t : ℝ} {x : ℝ → E} (hx_mem : MapsTo x (Set.Icc r t) K)
    (hx_lip : LipschitzOnWith Lx x (Set.Icc r t)) :
    ∃ Lg : ℝ≥0, LipschitzOnWith Lg (fun τ ↦ Real.exp (τ - r) * fwGap K Φ (x τ)) (Set.Icc r t) := by
  obtain ⟨D, hD0, hD⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨MΦ, hMΦ0, hMΦ⟩ := (hK.image_of_continuousOn hΦ_cont).isBounded.exists_pos_norm_le
  let cLV : ℝ := (LΦ : ℝ) * (2 * D) + MΦ
  have hcLV : 0 ≤ cLV := by positivity
  let LV : ℝ≥0 := Real.toNNReal cLV
  have hfw_lip : LipschitzOnWith LV (fwGap K Φ) K := lipschitzOnWith_iff_dist_le_mul.mpr
    fun a ha b hb ↦ by
      have hstep : ∀ u ∈ K, ∀ w ∈ K, fwGap K Φ u - fwGap K Φ w ≤ (LV : ℝ) * dist u w :=
        fun u hu w hw ↦ by
          have hΦuw : ‖Φ u - Φ w‖ ≤ (LΦ : ℝ) * ‖u - w‖ := by
            simpa [dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.mp hLΦ) u hu w hw
          rw [dist_eq_norm, Real.coe_toNNReal cLV hcLV]
          calc fwGap K Φ u - fwGap K Φ w
              ≤ ‖Φ u - Φ w‖ * (2 * D) + ‖Φ w‖ * ‖u - w‖ := fwGap_sub_fwGap_le hK hne Φ hD hu w
            _ ≤ ((LΦ : ℝ) * ‖u - w‖) * (2 * D) + MΦ * ‖u - w‖ :=
                add_le_add (mul_le_mul_of_nonneg_right hΦuw (by positivity))
                  (mul_le_mul_of_nonneg_right (hMΦ _ (mem_image_of_mem Φ hw)) (norm_nonneg _))
            _ = cLV * ‖u - w‖ := by dsimp [cLV]; ring
      rw [Real.dist_eq, abs_le]
      have hba := hstep b hb a ha; rw [dist_comm] at hba
      exact ⟨by linarith, hstep a ha b hb⟩
  have hV_lip : LipschitzOnWith (LV * Lx) (fun τ ↦ fwGap K Φ (x τ)) (Set.Icc r t) :=
    hfw_lip.comp hx_lip hx_mem
  let Lexp : ℝ≥0 := Real.toNNReal (Real.exp (t - r))
  have hexp_lip : LipschitzOnWith Lexp (fun τ ↦ Real.exp (τ - r)) (Set.Icc r t) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc r t)
      (fun τ _ ↦ (((hasDerivAt_id τ).sub_const r).exp).hasDerivWithinAt) fun τ hτ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (Real.exp_pos _).le]
    simp only [id_eq, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [hτ.2])
  let MV : ℝ≥0 := Real.toNNReal (MΦ * (2 * D))
  refine ⟨Lexp * (LV * Lx) + MV * Lexp, lipschitzOnWith_iff_dist_le_mul.mpr fun τ₁ hτ₁ τ₂ hτ₂ ↦ ?_⟩
  have hV_bdd : ∀ τ ∈ Set.Icc r t, |fwGap K Φ (x τ)| ≤ MV := fun τ hτ ↦ by
    rw [abs_of_nonneg (fwGap_nonneg hK Φ (hx_mem hτ)),
      Real.coe_toNNReal _ (by positivity : 0 ≤ MΦ * (2 * D))]
    refine (fwGap_le_iff hK hne Φ).mpr fun s hs ↦
      (real_inner_le_norm _ _).trans <| (mul_le_mul (hMΦ _ (mem_image_of_mem Φ (hx_mem hτ)))
        ((norm_sub_le _ _).trans (add_le_add (hD _ (hx_mem hτ)) (hD _ hs)))
        (norm_nonneg _) hMΦ0.le).trans_eq (by ring)
  have hexp_bdd : |Real.exp (τ₁ - r)| ≤ Lexp := by
    rw [abs_of_pos (Real.exp_pos _), Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [hτ₁.2])
  have hdV := (lipschitzOnWith_iff_dist_le_mul.mp hV_lip) τ₁ hτ₁ τ₂ hτ₂
  have hdexp := (lipschitzOnWith_iff_dist_le_mul.mp hexp_lip) τ₁ hτ₁ τ₂ hτ₂
  rw [Real.dist_eq] at hdV hdexp ⊢
  calc |Real.exp (τ₁ - r) * fwGap K Φ (x τ₁) - Real.exp (τ₂ - r) * fwGap K Φ (x τ₂)|
      = |Real.exp (τ₁ - r) * (fwGap K Φ (x τ₁) - fwGap K Φ (x τ₂)) +
          fwGap K Φ (x τ₂) * (Real.exp (τ₁ - r) - Real.exp (τ₂ - r))| := by ring_nf
    _ ≤ |Real.exp (τ₁ - r)| * |fwGap K Φ (x τ₁) - fwGap K Φ (x τ₂)| +
          |fwGap K Φ (x τ₂)| * |Real.exp (τ₁ - r) - Real.exp (τ₂ - r)| := by
        simpa only [abs_mul] using abs_add_le
          (Real.exp (τ₁ - r) * (fwGap K Φ (x τ₁) - fwGap K Φ (x τ₂)))
          (fwGap K Φ (x τ₂) * (Real.exp (τ₁ - r) - Real.exp (τ₂ - r)))
    _ ≤ (Lexp : ℝ) * ((LV * Lx : ℝ≥0) * dist τ₁ τ₂) +
          (MV : ℝ) * ((Lexp : ℝ) * dist τ₁ τ₂) :=
        add_le_add (mul_le_mul hexp_bdd hdV (abs_nonneg _) (by positivity))
          (mul_le_mul (hV_bdd τ₂ hτ₂) hdexp (abs_nonneg _) (by positivity))
    _ = ((Lexp * (LV * Lx) + MV * Lexp : ℝ≥0) : ℝ) * dist τ₁ τ₂ := by push_cast; ring

/-- Exponential decay of the Frank--Wolfe gap along any absolutely continuous $K$-valued solution
of $\dot x(\tau) \in \mathcal{B}(\Phi(x(\tau))) - x(\tau)$ on $[r, t]$ ($r \le t$) for a monotone
operator $\Phi$ that is $C^1$ near the compact convex set $K$. -/
theorem fwGap_continuous_decay [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) {Φ : E → E}
    (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {r t : ℝ} (hrt : r ≤ t) {x : ℝ → E}
    (hx_mem : MapsTo x (Set.Icc r t) K)
    (hx_ac : ODE.IsAbsolutelyContinuousOn x r t)
    (hx_incl : ∀ᵐ τ ∂(volume.restrict (Set.Icc r t)), deriv x τ + x τ ∈ lmoSet K (Φ (x τ))) :
    fwGap K Φ (x t) ≤ Real.exp (-(t - r)) * fwGap K Φ (x r) := by
  have hne : K.Nonempty := ⟨x r, hx_mem (left_mem_Icc.mpr hrt)⟩
  obtain ⟨vx, hvx_int, hvx_rep⟩ := hx_ac
  have hvx_ae : ∀ᵐ τ ∂(volume.restrict (Set.Icc r t)), HasDerivAt x (vx τ) τ :=
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hrt hvx_int hvx_rep
  let Lx : ℝ≥0 := Real.toNNReal (Metric.diam K)
  have hx_lip : LipschitzOnWith Lx x (Set.Icc r t) := by
    refine ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hvx_int hvx_rep ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hvx_ae, hx_incl] with τ hτ hdx hincl_τ
    rw [hdx.deriv] at hincl_τ
    have hd : ‖vx τ‖ ≤ Metric.diam K := by
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hK.isBounded
        (lmoSet_subset K (Φ (x τ)) hincl_τ) (hx_mem hτ)
    exact hd.trans (Real.le_coe_toNNReal (Metric.diam K))
  obtain ⟨LΦ, hLΦ⟩ := hΦ.exists_lipschitzOnWith hK hconv
  obtain ⟨Cq, hCq⟩ := exists_lipschitzWith_sInf_inner hK hne
  let qCurve : ℝ → ℝ := fun τ ↦ sInf ((fun s ↦ ⟪Φ (x τ), s⟫_ℝ) '' K)
  have hq_lip : LipschitzOnWith (Cq * (LΦ * Lx)) qCurve (Set.Icc r t) :=
    hCq.comp_lipschitzOnWith (hLΦ.comp hx_lip hx_mem)
  obtain ⟨vq, _, _, hvq_ae⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hrt hq_lip
  obtain ⟨Lg, hg_lip⟩ := exists_lipschitzOnWith_exp_mul_fwGap hK hne hLΦ hΦ.continuousOn hx_mem
    hx_lip
  let g : ℝ → ℝ := fun τ ↦ Real.exp (τ - r) * fwGap K Φ (x τ)
  obtain ⟨vg, hvg_int, hvg_rep, hvg_ae⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hrt hg_lip
  have hvg_nonpos : vg ≤ᵐ[volume.restrict (Set.Icc r t)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hvx_ae, hvq_ae, hvg_ae, hx_incl] with
      τ hτ hdx ⟨hdq, _⟩ ⟨hdg, _⟩ hincl_τ
    rw [hdx.deriv] at hincl_τ
    let s : E := vx τ + x τ
    have hsK : s ∈ K := lmoSet_subset K (Φ (x τ)) hincl_τ
    have hxK : x τ ∈ K := hx_mem hτ
    have hdΦx : HasDerivAt (fun u ↦ Φ (x u)) (fderiv ℝ Φ (x τ) (vx τ)) τ :=
      (hΦ.differentiableAt hxK).hasFDerivAt.comp_hasDerivAt τ hdx
    have hvq_eq : vq τ = ⟪fderiv ℝ Φ (x τ) (vx τ), s⟫_ℝ :=
      hasDerivAt_inf_inner_eq_of_differentiable hK hdΦx hdq hincl_τ
    have hdV : HasDerivAt (fun u ↦ fwGap K Φ (x u))
        ((⟪Φ (x τ), vx τ⟫_ℝ + ⟪fderiv ℝ Φ (x τ) (vx τ), x τ⟫_ℝ) - vq τ) τ := by
      rw [show (fun u ↦ fwGap K Φ (x u)) = fun u ↦ ⟪Φ (x u), x u⟫_ℝ - qCurve u from
        funext fun u ↦ fwGap_eq_inner_sub_sInf hK hne Φ (x u)]
      exact (HasDerivAt.inner ℝ hdΦx hdx).sub hdq
    have hdexp : HasDerivAt (fun u ↦ Real.exp (u - r)) (Real.exp (τ - r) * 1) τ :=
      ((hasDerivAt_id τ).sub_const r).exp
    have hvg_eq := hdg.unique (hdexp.mul hdV)
    have hV_val : fwGap K Φ (x τ) = ⟪Φ (x τ), x τ - s⟫_ℝ :=
      fwGap_eq_inner_of_mem_lmoSet hK Φ hincl_τ
    have hmono_deriv : 0 ≤ ⟪fderiv ℝ Φ (x τ) (vx τ), vx τ⟫_ℝ := by
      have hline : HasLineDerivAt ℝ Φ (fderiv ℝ Φ (x τ) (vx τ)) (x τ) (vx τ) :=
        (hΦ.differentiableAt hxK).hasFDerivAt.hasLineDerivAt (vx τ)
      refine le_of_tendsto_of_tendsto tendsto_const_nhds
        (hline.tendsto_slope_zero_right.inner (𝕜 := ℝ) tendsto_const_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ ⟨hθ0, hθ1⟩
      have hyθ_eq : x τ + θ • vx τ = (1 - θ) • x τ + θ • s := by
        dsimp [s]; rw [sub_smul, smul_add, one_smul]; abel
      have hyθK : x τ + θ • vx τ ∈ K := by
        rw [hyθ_eq]
        exact hconv hxK hsK (sub_nonneg.mpr hθ1.le) hθ0.le (sub_add_cancel 1 θ)
      have hm := hmono (x τ + θ • vx τ) hyθK (x τ) hxK
      change 0 ≤ ⟪Φ (x τ + θ • vx τ) - Φ (x τ), (x τ + θ • vx τ) - x τ⟫_ℝ at hm
      rw [add_sub_cancel_left, inner_smul_right] at hm
      rw [inner_smul_left, RCLike.conj_to_real]
      exact mul_nonneg (inv_nonneg.mpr hθ0.le) (nonneg_of_mul_nonneg_right hm hθ0)
    have hvg_simp : vg τ = -(Real.exp (τ - r) * ⟪fderiv ℝ Φ (x τ) (vx τ), vx τ⟫_ℝ) := by
      have hsx : x τ - s = -vx τ := by dsimp [s]; abel
      have h1 : ⟪fderiv ℝ Φ (x τ) (vx τ), s⟫_ℝ =
          ⟪fderiv ℝ Φ (x τ) (vx τ), vx τ⟫_ℝ + ⟪fderiv ℝ Φ (x τ) (vx τ), x τ⟫_ℝ := by
        dsimp [s]; rw [inner_add_right]
      rw [hvg_eq, hV_val, hsx, hvq_eq, inner_neg_right, h1]
      ring
    rw [hvg_simp, neg_nonpos]
    exact mul_nonneg (Real.exp_pos _).le hmono_deriv
  have hint_nonpos : (∫ τ in r..t, vg τ) ≤ 0 :=
    (intervalIntegral.integral_mono_ae_restrict hrt hvg_int intervalIntegrable_const
      hvg_nonpos).trans_eq intervalIntegral.integral_zero
  have hgt_le_gr : g t ≤ fwGap K Φ (x r) := by
    have hrep := hvg_rep t (right_mem_Icc.mpr hrt)
    have hgr : g r = fwGap K Φ (x r) := by dsimp [g]; simp
    linarith
  calc fwGap K Φ (x t)
      = Real.exp (-(t - r)) * g t := by
          dsimp [g]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(t - r)) * fwGap K Φ (x r) :=
          mul_le_mul_of_nonneg_left hgt_le_gr (Real.exp_pos _).le

end EnvelopeAndGapDecay

end Papers.arxiv_2610_17127
