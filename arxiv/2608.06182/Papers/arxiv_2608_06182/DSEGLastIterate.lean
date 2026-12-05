module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "On Same-Sample and Independent-Sample Stochastic Extragradient
for Monotone Variational Inequalities", arXiv:2608.06182 (v1),
https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2608_06182.Setup

import Mathlib.Analysis.PSeries
import Papers.arxiv_2608_06182.SequenceLemma

/-!
# Almost-Sure Last-Iterate Convergence of Independent-Sample SEG with DSEG Step Sizes

Formalizes almost-sure last-iterate convergence of Independent-Sample Stochastic Extragradient
(`I-SEG`) on unconstrained proper real Hilbert spaces under double step-size extragradient
(`DSEG`) schedules for general monotone Lipschitz variational inequalities without quasi-strict
monotonicity.

## Main declarations

- `Papers.arxiv_2608_06182.isMintyVIPSol_univ_iff_eq_zero`: `IsMintyVIPSol Set.univ F x ↔ F x = 0`
  for monotone continuous `F`.
- `Papers.arxiv_2608_06182.iseg_univ_condExp_sq_dist_le`: one-step conditional squared-distance
  Robbins–Siegmund bound on `Set.univ` relative to any Minty solution `z`.
- `Papers.arxiv_2608_06182.iseg_almost_sure_dseg`, `iseg_almost_sure_dseg_euclidean`:
  almost-sure last-iterate convergence of `I-SEG` under `DSEG` step sizes.
- `Papers.arxiv_2608_06182.iseg_almost_sure_dseg_poly`: polynomial `DSEG` schedule corollary.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2608.06182v1`):
`\label{proposition:I-SEG-almost-sure-DSEG}` (lines 691–711) and `\label{eqn:DSEG}`
(lines 702–709) correspond to `isMintyVIPSol_univ_iff_eq_zero`, `iseg_univ_condExp_sq_dist_le`,
`iseg_almost_sure_dseg`, `iseg_almost_sure_dseg_euclidean`, and `iseg_almost_sure_dseg_poly`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2608_06182

/-! ### Unconstrained Minty Solutions and Deterministic Convergence Criterion -/

section DeterministicDSEG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On the unconstrained space `Set.univ`, a point `x` solves the Minty variational inequality for
a monotone continuous operator `F : E → E` if and only if `F x = 0`. -/
theorem isMintyVIPSol_univ_iff_eq_zero {F : E → E}
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F) (hcont : ContinuousOn F Set.univ)
    {x : E} :
    IsMintyVIPSol Set.univ F x ↔ F x = 0 := by
  constructor
  · intro hx
    have hvi := (isMintyVIPSol_iff_isVariationalInequalitySol convex_univ hmono hcont).mp hx
    have hle : 0 ≤ inner ℝ (F x) ((x - F x) - x) := hvi.inner_nonneg (Set.mem_univ _)
    rw [show (x - F x) - x = -F x by abel, inner_neg_right, real_inner_self_eq_norm_sq] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  · intro hFx
    refine ⟨Set.mem_univ x, fun u _ ↦ ?_⟩
    have hm := hmono u (Set.mem_univ u) x (Set.mem_univ x)
    rwa [hFx, sub_zero, show u - x = -(x - u) by abel, inner_neg_right, neg_nonneg] at hm

private lemma frequently_lt_of_summable_mul_of_not_summable {α φ : ℕ → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_not_sum : ¬ Summable α)
    (hsum : Summable (fun k ↦ α k * φ k)) :
    ∀ ε > 0, ∃ᶠ k in atTop, φ k < ε := by
  intro ε hε
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  simp only [not_lt] at hnot
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hnot
  have hshift := ((summable_nat_add_iff N).mpr hsum).mul_left ε⁻¹
  have hα_shift : Summable (fun j ↦ α (j + N)) := by
    refine Summable.of_nonneg_of_le (fun j ↦ (hα_pos _).le) (fun j ↦ ?_) hshift
    have hge : ε ≤ φ (j + N) := hN (j + N) (Nat.le_add_left N j)
    calc α (j + N) = ε⁻¹ * (ε * α (j + N)) := by field_simp [hε.ne']
      _ ≤ ε⁻¹ * (α (j + N) * φ (j + N)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [hα_pos (j + N)]) (inv_nonneg.mpr hε.le)
  exact hα_not_sum ((summable_nat_add_iff N).mp hα_shift)

private lemma exists_strictMono_tendsto_zero_of_frequently_lt {φ : ℕ → ℝ} (hφ_nn : ∀ k, 0 ≤ φ k)
    (hfreq : ∀ ε > 0, ∃ᶠ k in atTop, φ k < ε) :
    ∃ nSeq : ℕ → ℕ, StrictMono nSeq ∧ Tendsto (fun j ↦ φ (nSeq j)) atTop (𝓝 0) := by
  have hstep : ∀ m : ℕ, ∃ k ≥ m, φ k < 1 / ((m : ℝ) + 1) := fun m ↦
    Filter.frequently_atTop.mp (hfreq (1 / ((m : ℝ) + 1)) (by positivity)) m
  let nSeq : ℕ → ℕ :=
    fun j ↦ Nat.recOn j (hstep 0).choose fun _ prev ↦ (hstep (prev + 1)).choose
  have hn_mono : StrictMono nSeq :=
    strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le (hstep (nSeq j + 1)).choose_spec.1
  have hφ_bound : ∀ j, φ (nSeq (j + 1)) ≤ 1 / ((j : ℝ) + 1) := fun j ↦ by
    have hj_le : (j : ℝ) + 1 ≤ ((nSeq j + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (Nat.le_succ_of_le (hn_mono.id_le j))
    exact (hstep (nSeq j + 1)).choose_spec.2.le.trans
      (one_div_le_one_div_of_le (by positivity) hj_le)
  exact ⟨nSeq, hn_mono, (tendsto_add_atTop_iff_nat 1).mp <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun j ↦ hφ_nn (nSeq (j + 1))) (Eventually.of_forall hφ_bound)⟩

omit [InnerProductSpace ℝ E] in
private lemma exists_norm_sub_le_of_tendsto_sq {u : ℕ → E} {z0 : E} {v0 : ℝ}
    (hv0 : Tendsto (fun k ↦ ‖u k - z0‖ ^ 2) atTop (𝓝 v0)) :
    ∃ R : ℝ, ∀ k, ‖u k - z0‖ ≤ R := by
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hv0 1 zero_lt_one
  let M_sq : ℝ := (v0 + 1) + ∑ j ∈ Finset.range N0, ‖u j - z0‖ ^ 2
  refine ⟨Real.sqrt M_sq, fun k ↦ ?_⟩
  have hsq_le : ‖u k - z0‖ ^ 2 ≤ M_sq := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N0, ‖u j - z0‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hk : k < N0
    · have := Finset.single_le_sum (f := fun j ↦ ‖u j - z0‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_range.mpr hk)
      have := le_of_tendsto_of_tendsto' tendsto_const_nhds hv0 fun _ ↦ sq_nonneg _
      dsimp only [M_sq]; linarith
    · have hd := hN0 k (not_lt.mp hk); rw [Real.dist_eq] at hd
      dsimp only [M_sq]; linarith [(abs_lt.mp hd).2]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq_le

private theorem exists_univ_sol_tendsto_of_proper_and_dense_norms [ProperSpace E]
    {F : E → E} (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F)
    (hcont : ContinuousOn F Set.univ)
    {zSeq : ℕ → {z : E | IsMintyVIPSol Set.univ F z}} (hdense : DenseRange zSeq)
    {α : ℕ → ℝ} (hα_pos : ∀ k, 0 < α k) (hα_not_sum : ¬ Summable α)
    {u : ℕ → E} (hsum_F : Summable (fun k ↦ α k * ‖F (u k)‖ ^ 2))
    (hconv_norm : ∀ m : ℕ, ∃ v ≥ 0, Tendsto (fun k ↦ ‖u k - (zSeq m).1‖ ^ 2) atTop (𝓝 v)) :
    ∃ xInf : E, IsMintyVIPSol Set.univ F xInf ∧ F xInf = 0 ∧ Tendsto u atTop (𝓝 xInf) := by
  obtain ⟨_, _, hv0⟩ := hconv_norm 0
  obtain ⟨R, hR⟩ := exists_norm_sub_le_of_tendsto_sq hv0
  have hu_K : ∀ k, u k ∈ Metric.closedBall (zSeq 0).1 R := fun k ↦
    Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hR k)
  obtain ⟨nSeq, hn_mono, hF_zero⟩ := exists_strictMono_tendsto_zero_of_frequently_lt
    (fun _ ↦ sq_nonneg _) (frequently_lt_of_summable_mul_of_not_summable hα_pos hα_not_sum hsum_F)
  obtain ⟨xInf, _, ψ, hψ_mono, hu_sub⟩ :=
    (isCompact_closedBall (zSeq 0).1 R).tendsto_subseq fun j ↦ hu_K (nSeq j)
  have hFxInf_zero : F xInf = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| tendsto_nhds_unique
    ((((continuousOn_univ.mp hcont).norm.pow 2).tendsto xInf).comp hu_sub)
    (hF_zero.comp hψ_mono.tendsto_atTop)
  have hxInfSol : IsMintyVIPSol Set.univ F xInf :=
    (isMintyVIPSol_univ_iff_eq_zero hmono hcont).mpr hFxInf_zero
  refine ⟨xInf, hxInfSol, hFxInf_zero, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ :=
    Metric.mem_closure_range_iff.mp (hdense ⟨xInf, hxInfSol⟩) (ε / 4) (by positivity)
  have hm_norm : ‖xInf - (zSeq m).1‖ < ε / 4 := by simpa [Subtype.dist_eq, dist_eq_norm] using hm
  obtain ⟨v, _, hv⟩ := hconv_norm m
  have hnorm_tend : Tendsto (fun k ↦ ‖u k - (zSeq m).1‖) atTop (𝓝 (Real.sqrt v)) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hv)
  have hv_eq : Real.sqrt v = ‖xInf - (zSeq m).1‖ := tendsto_nhds_unique
    (hnorm_tend.comp (hn_mono.comp hψ_mono).tendsto_atTop)
    (((continuous_id.sub continuous_const).norm.tendsto xInf).comp hu_sub)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_tend (ε / 4) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_close : ‖u k - (zSeq m).1‖ < ε / 2 := by
    have hd := hN k hk; rw [Real.dist_eq, hv_eq] at hd; linarith [(abs_lt.mp hd).2]
  have htri := norm_sub_le_norm_sub_add_norm_sub (u k) (zSeq m).1 xInf
  rw [norm_sub_rev (zSeq m).1 xInf] at htri
  rw [dist_eq_norm]; linarith

end DeterministicDSEG

/-! ### Conditional Moment and Robbins–Siegmund Estimates on `Set.univ` -/

section ConditionalEstimates

private lemma stronglyMeasurable_sampleEval
    {E Ω ι : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {m : MeasurableSpace Ω}
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {F_samp : ι → E → E} (hF : ∀ i, Measurable (F_samp i))
    {idx : Ω → ι} (hidx : Measurable[m] idx) {x : Ω → E} (hx : StronglyMeasurable[m] x) :
    StronglyMeasurable[m] (fun ω ↦ F_samp (idx ω) (x ω)) := by
  have hm : Measurable[m] (fun ω ↦ F_samp (idx ω) (x ω)) := fun s hs ↦ by
    have hpre : (fun ω ↦ F_samp (idx ω) (x ω)) ⁻¹' s =
        ⋃ i : ι, (idx ⁻¹' {i} ∩ x ⁻¹' (F_samp i ⁻¹' s)) := by ext ω; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun i ↦
      (hidx (measurableSet_singleton i)).inter (hx.measurable (hF i hs))
  exact hm.stronglyMeasurable

private lemma condExp_add_fun {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    μ[fun ω ↦ f ω + g ω | m] =ᵐ[μ] fun ω ↦ μ[f | m] ω + μ[g | m] ω :=
  (condExp_congr_ae (ae_of_all _ fun _ ↦ rfl)).trans (condExp_add hf hg m)

private lemma condExp_sub_fun {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    μ[fun ω ↦ f ω - g ω | m] =ᵐ[μ] fun ω ↦ μ[f | m] ω - μ[g | m] ω :=
  (condExp_congr_ae (ae_of_all _ fun _ ↦ rfl)).trans (condExp_sub hf hg m)

private lemma condExp_const_mul_fun {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (c : ℝ) {f : Ω → ℝ} :
    μ[fun ω ↦ c * f ω | m] =ᵐ[μ] fun ω ↦ c * μ[f | m] ω :=
  (condExp_congr_ae (ae_of_all _ fun ω ↦ (smul_eq_mul c (f ω)).symm)).trans (condExp_smul c f m)

private lemma integrable_inner_of_memLp_two
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ inner ℝ (f ω) (g ω)) μ := by
  refine (((hf.integrable_norm_pow (by norm_num)).add
    (hg.integrable_norm_pow (by norm_num))).const_mul (1 / 2 : ℝ)).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have hin : |inner ℝ (f ω) (g ω)| ≤ ‖f ω‖ * ‖g ω‖ := abs_real_inner_le_norm _ _
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]

private lemma condExp_inner_left_ae_eq
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g Z : Ω → E} (hf_meas : StronglyMeasurable[m] f) (hf_L2 : MemLp f 2 μ)
    (hg_L2 : MemLp g 2 μ) (hunb : μ[g | m] =ᵐ[μ] Z) :
    μ[fun ω ↦ inner ℝ (f ω) (g ω) | m] =ᵐ[μ] fun ω ↦ inner ℝ (f ω) (Z ω) := by
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hf_meas
    (integrable_inner_of_memLp_two hf_L2 hg_L2) (hg_L2.integrable one_le_two)
  filter_upwards [hpull, hunb] with ω hp hu
  exact hp.trans (by rw [hu]; rfl)

private lemma condExp_tower_le
    {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ mΩ) {U V : Ω → ℝ} (hV : Integrable V μ)
    (hUV : μ[U | m₂] ≤ᵐ[μ] V) :
    μ[U | m₁] ≤ᵐ[μ] μ[V | m₁] :=
  (condExp_condExp_of_le h12 h2).symm.trans_le (condExp_mono integrable_condExp hV hUV)

private lemma condExp_tower_nonneg
    {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ mΩ) {U : Ω → ℝ} (hU : 0 ≤ᵐ[μ] μ[U | m₂]) :
    0 ≤ᵐ[μ] μ[U | m₁] := by
  have h0 : μ[(0 : Ω → ℝ) | m₁] ≤ᵐ[μ] μ[μ[U | m₂] | m₁] :=
    condExp_mono (integrable_zero _ _ _) integrable_condExp hU
  rw [condExp_zero] at h0
  exact h0.trans_eq (condExp_condExp_of_le h12 h2)

private lemma condExp_norm_sub_smul_sq
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {u v : Ω → E} (a : ℝ) (hu_meas : StronglyMeasurable[m] u)
    (hu_L2 : MemLp u 2 μ) (hv_L2 : MemLp v 2 μ) :
    μ[fun ω ↦ ‖u ω - a • v ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ ‖u ω‖ ^ 2 - 2 * a * μ[fun ω' ↦ inner ℝ (u ω') (v ω') | m] ω +
        a ^ 2 * μ[fun ω' ↦ ‖v ω'‖ ^ 2 | m] ω := by
  have hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ := hu_L2.integrable_norm_pow (by norm_num)
  have hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ := hv_L2.integrable_norm_pow (by norm_num)
  have huv : Integrable (fun ω ↦ inner ℝ (u ω) (v ω)) μ :=
    integrable_inner_of_memLp_two hu_L2 hv_L2
  let P : Ω → ℝ := fun ω ↦ ‖u ω‖ ^ 2 - 2 * a * inner ℝ (u ω) (v ω)
  have hP_int : Integrable P μ := hu_sq.sub (huv.const_mul (2 * a))
  have hce_u : μ[fun ω ↦ ‖u ω‖ ^ 2 | m] = fun ω ↦ ‖u ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable hm (hu_meas.norm.pow 2) hu_sq
  rw [show (fun ω ↦ ‖u ω - a • v ω‖ ^ 2) = fun ω ↦ P ω + a ^ 2 * ‖v ω‖ ^ 2 by
    ext ω; dsimp only [P]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring]
  filter_upwards [condExp_add_fun hP_int (hv_sq.const_mul (a ^ 2)) (m := m),
    condExp_sub_fun hu_sq (huv.const_mul (2 * a)) (m := m),
    condExp_const_mul_fun (m := m) (2 * a) (f := fun ω ↦ inner ℝ (u ω) (v ω)),
    condExp_const_mul_fun (m := m) (a ^ 2) (f := fun ω ↦ ‖v ω‖ ^ 2)] with
    ω ha hs hsm1 hsm2
  rw [ha, hs, hce_u, hsm1, hsm2]

private lemma memLp_two_sample_of_memLp_two
    {E Ω : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : E → E} {L : ℝ} (hlip : IsLipschitzOn Set.univ L F)
    {xStar : E} (hxStar_zero : F xStar = 0)
    {u Y : Ω → E} (hu : MemLp u 2 μ) (hY_meas : AEStronglyMeasurable Y μ)
    (hdiff : Integrable (fun ω ↦ ‖F (u ω) - Y ω‖ ^ 2) μ) :
    MemLp (fun ω ↦ F (u ω)) 2 μ ∧ MemLp Y 2 μ := by
  have hFu_meas : AEStronglyMeasurable (fun ω ↦ F (u ω)) μ :=
    (continuousOn_univ.mp hlip.continuousOn).comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hFu_L2 : MemLp (fun ω ↦ F (u ω)) 2 μ := by
    refine ((hu.sub (memLp_const xStar)).norm.const_mul L).mono' hFu_meas
      (ae_of_all _ fun ω ↦ ?_)
    have hle := hlip.norm_sub_le (Set.mem_univ (u ω)) (Set.mem_univ xStar)
    simpa only [Pi.sub_apply, hxStar_zero, sub_zero, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg hlip.pos.le] using hle
  have hdiff_L2 := (memLp_two_iff_integrable_sq_norm (hFu_meas.sub hY_meas)).mpr hdiff
  refine ⟨hFu_L2, ?_⟩
  rw [show Y = fun ω ↦ F (u ω) - (F (u ω) - Y ω) by ext ω; abel]
  exact hFu_L2.sub hdiff_L2

private lemma memLp_two_iseg_univ
    {E Ω ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ ℱHat : Filtration ℕ mΩ}
    {F : E → E} {F_samp : ι → E → E} {L : ℝ} (hlip : IsLipschitzOn Set.univ L F)
    {xStar : E} (hxStar_zero : F xStar = 0) {γHat γ : ℕ → ℝ}
    {iSeq iHatSeq : ℕ → Ω → ι} (x0 : E)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq iHatSeq
        (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq iHatSeq
        (fun _ ↦ x0)) iHatSeq)
    {A σ : ℝ}
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq iHatSeq
        (fun _ ↦ x0)) iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq iHatSeq
        (fun _ ↦ x0)) iHatSeq xStar A σ)
    (k : ℕ) :
    let x := segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq
      iHatSeq (fun _ ↦ x0)
    let xHat := segExtrap Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ
      iSeq iHatSeq (fun _ ↦ x0)
    MemLp (x k) 2 μ ∧ MemLp (fun ω ↦ F_samp (iSeq k ω) (x k ω)) 2 μ ∧
      MemLp (xHat k) 2 μ ∧ MemLp (fun ω ↦ F_samp (iHatSeq k ω) (xHat k ω)) 2 μ := by
  intro x xHat
  have hstep : ∀ j, MemLp (x j) 2 μ →
      MemLp (fun ω ↦ F_samp (iSeq j ω) (x j ω)) 2 μ ∧ MemLp (xHat j) 2 μ ∧
      MemLp (fun ω ↦ F_samp (iHatSeq j ω) (xHat j ω)) 2 μ ∧ MemLp (x (j + 1)) 2 μ := by
    intro j hx_j
    have hG := (memLp_two_sample_of_memLp_two hlip hxStar_zero hx_j
      (hunb.integrable_sample j).aestronglyMeasurable (hvar.integrable_sq j)).2
    have hxHat_eq : xHat j = fun ω ↦ x j ω - γHat j • F_samp (iSeq j ω) (x j ω) := by
      ext ω; exact GameTheory.hilbertProjection_eq_self Set.univ_nonempty isComplete_univ
        convex_univ (mem_univ _)
    have hxHat_j : MemLp (xHat j) 2 μ := by rw [hxHat_eq]; exact hx_j.sub (hG.const_smul _)
    have hGhat := (memLp_two_sample_of_memLp_two hlip hxStar_zero hxHat_j
      (hunbHat.integrable_sample j).aestronglyMeasurable (hvarHat.integrable_sq j)).2
    have hxnext_eq : x (j + 1) = fun ω ↦ x j ω - γ j • F_samp (iHatSeq j ω) (xHat j ω) := by
      ext ω; exact GameTheory.hilbertProjection_eq_self Set.univ_nonempty isComplete_univ
        convex_univ (mem_univ _)
    exact ⟨hG, hxHat_j, hGhat, by rw [hxnext_eq]; exact hx_j.sub (hGhat.const_smul _)⟩
  have hx_L2 : ∀ m, MemLp (x m) 2 μ := fun m ↦ by
    induction m with | zero => exact memLp_const x0 | succ j ih => exact (hstep j ih).2.2.2
  exact ⟨hx_L2 k, (hstep k (hx_L2 k)).1, (hstep k (hx_L2 k)).2.1, (hstep k (hx_L2 k)).2.2.1⟩

private lemma condExp_norm_sq_sample_le_lip
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {F : E → E} {L : ℝ} (hlip : IsLipschitzOn Set.univ L F)
    {xStar : E} (hxStar_zero : F xStar = 0) {A σ : ℝ}
    {u Y : Ω → E} (hFu_meas : StronglyMeasurable[m] (fun ω ↦ F (u ω)))
    (hFu_L2 : MemLp (fun ω ↦ F (u ω)) 2 μ) (hY_L2 : MemLp Y 2 μ)
    (hdiff_int : Integrable (fun ω ↦ ‖F (u ω) - Y ω‖ ^ 2) μ)
    (hunb : μ[Y | m] =ᵐ[μ] fun ω ↦ F (u ω))
    (hvar : μ[fun ω ↦ ‖F (u ω) - Y ω‖ ^ 2 | m] ≤ᵐ[μ]
      fun ω ↦ A * ‖u ω - xStar‖ ^ 2 + σ ^ 2) :
    (μ[fun ω ↦ ‖Y ω‖ ^ 2 | m] ≤ᵐ[μ] fun ω ↦ ‖F (u ω)‖ ^ 2 + (A * ‖u ω - xStar‖ ^ 2 + σ ^ 2)) ∧
      (μ[fun ω ↦ ‖Y ω‖ ^ 2 | m] ≤ᵐ[μ] fun ω ↦ (L ^ 2 + A) * ‖u ω - xStar‖ ^ 2 + σ ^ 2) := by
  have hFu_sq : Integrable (fun ω ↦ ‖F (u ω)‖ ^ 2) μ := hFu_L2.integrable_norm_pow (by norm_num)
  have hFuY_int : Integrable (fun ω ↦ inner ℝ (F (u ω)) (Y ω)) μ :=
    integrable_inner_of_memLp_two hFu_L2 hY_L2
  let S : Ω → ℝ := fun ω ↦ ‖F (u ω) - Y ω‖ ^ 2 + 2 * inner ℝ (F (u ω)) (Y ω)
  have hS_int : Integrable S μ := hdiff_int.add (hFuY_int.const_mul 2)
  have hce_Fu : μ[fun ω ↦ ‖F (u ω)‖ ^ 2 | m] = fun ω ↦ ‖F (u ω)‖ ^ 2 :=
    condExp_of_stronglyMeasurable hm (hFu_meas.norm.pow 2) hFu_sq
  have hce_FuY : μ[fun ω ↦ 2 * inner ℝ (F (u ω)) (Y ω) | m] =ᵐ[μ]
      fun ω ↦ 2 * ‖F (u ω)‖ ^ 2 := by
    filter_upwards [condExp_const_mul_fun (m := m) 2 (f := fun ω ↦ inner ℝ (F (u ω)) (Y ω)),
      condExp_inner_left_ae_eq hFu_meas hFu_L2 hY_L2 hunb] with ω h2 hi
    rw [h2, hi, real_inner_self_eq_norm_sq]
  have h0 : μ[fun ω ↦ ‖Y ω‖ ^ 2 | m] ≤ᵐ[μ]
      fun ω ↦ ‖F (u ω)‖ ^ 2 + (A * ‖u ω - xStar‖ ^ 2 + σ ^ 2) := by
    rw [show (fun ω ↦ ‖Y ω‖ ^ 2) = fun ω ↦ S ω - ‖F (u ω)‖ ^ 2 by
      ext ω; dsimp only [S]; rw [norm_sub_sq_real]; ring]
    filter_upwards [condExp_sub_fun hS_int hFu_sq (m := m),
      condExp_add_fun hdiff_int (hFuY_int.const_mul 2) (m := m),
      hce_FuY, hvar] with ω hs ha hi hv
    rw [hs, ha, hce_Fu, hi]; linarith
  refine ⟨h0, ?_⟩
  filter_upwards [h0] with ω hω
  have h1 := hlip.norm_sub_le (Set.mem_univ (u ω)) (Set.mem_univ xStar)
  rw [hxStar_zero, sub_zero] at h1
  nlinarith [norm_nonneg (F (u ω))]

/-- One-step conditional squared-distance Robbins–Siegmund inequality for independent-sample
stochastic extragradient (`I-SEG`) on `Set.univ` relative to any Minty solution `z`, under mean
monotonicity, mean `L`-Lipschitzness, conditional unbiasedness, a generalized variance bound at
`xStar`, and extrapolation step sizes `0 < γHat k < 1 / (3 * max L (Real.sqrt A))`. -/
theorem iseg_univ_condExp_sq_dist_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {F : E → E} {F_samp : ι → E → E} {L : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F) (hlip : IsLipschitzOn Set.univ L F)
    {γHat γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγHat_pos : ∀ k, 0 < γHat k)
    {xStar : E} (hxStar : IsMintyVIPSol Set.univ F xStar) {A σ : ℝ}
    (hγHat_lt : ∀ k, γHat k < 1 / (3 * max L (Real.sqrt A)))
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) (x0 : E)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq iHatSeq
        (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq iHatSeq
        (fun _ ↦ x0)) iHatSeq)
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq iHatSeq
        (fun _ ↦ x0)) iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq iHatSeq
        (fun _ ↦ x0)) iHatSeq xStar A σ)
    {z : E} (hz : IsMintyVIPSol Set.univ F z) (k : ℕ) :
    let x := segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq
      iHatSeq (fun _ ↦ x0)
    let d_k := 4 * L * A * γ k * (γHat k) ^ 2 + 4 * (L ^ 2 + A) * (γ k) ^ 2
    let c_k :=
      2 * L * γ k * (γHat k) ^ 2 * (2 * A * ‖z - xStar‖ ^ 2 + σ ^ 2) +
        (γ k) ^ 2 * (4 * (L ^ 2 + A) * ‖z - xStar‖ ^ 2 + 2 * σ ^ 2)
    μ[fun ω ↦ ‖x (k + 1) ω - z‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 + d_k) * ‖x k ω - z‖ ^ 2 -
        (4 / 3 : ℝ) * γ k * γHat k * ‖F (x k ω)‖ ^ 2 + c_k := by
  intro x d_k c_k
  let xHat := segExtrap Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq
    iHatSeq (fun _ ↦ x0)
  let G : Ω → E := fun ω ↦ F_samp (iSeq k ω) (x k ω)
  let Ghat : Ω → E := fun ω ↦ F_samp (iHatSeq k ω) (xHat k ω)
  have hL_pos := hlip.pos; have hA_nn := hvar.nonneg_A
  have hγk := hγ_pos k; have hγHatk := hγHat_pos k
  have hF_cont := hlip.continuousOn
  have hxStar_zero : F xStar = 0 := (isMintyVIPSol_univ_iff_eq_zero hmono hF_cont).mp hxStar
  have hz_zero : F z = 0 := (isMintyVIPSol_univ_iff_eq_zero hmono hF_cont).mp hz
  have hx_adp : StronglyAdapted ℱ x := stronglyAdapted_segIter hle1 hle2 Set.univ_nonempty
    isComplete_univ convex_univ hF_meas γHat γ hi hiHat stronglyMeasurable_const
  have hxHat_adp : StronglyAdapted ℱHat xHat := stronglyAdapted_segExtrap hle1 hle2
    Set.univ_nonempty isComplete_univ convex_univ hF_meas γHat γ hi hiHat stronglyMeasurable_const
  have hFx_meas : StronglyMeasurable[ℱ k] (fun ω ↦ F (x k ω)) :=
    (continuousOn_univ.mp hF_cont).comp_stronglyMeasurable (hx_adp k)
  have hFxHat_meas : StronglyMeasurable[ℱHat k] (fun ω ↦ F (xHat k ω)) :=
    (continuousOn_univ.mp hF_cont).comp_stronglyMeasurable (hxHat_adp k)
  have hG_meas := stronglyMeasurable_sampleEval hF_meas (hi k) ((hx_adp k).mono (hle1 k))
  obtain ⟨hxk_L2, hG_L2, hxHat_L2, hGhat_L2⟩ :=
    memLp_two_iseg_univ hlip hxStar_zero x0 hunb hunbHat hvar hvarHat k
  have hFx_L2 := (memLp_two_sample_of_memLp_two hlip hxStar_zero hxk_L2
    (hunb.integrable_sample k).aestronglyMeasurable (hvar.integrable_sq k)).1
  have hFxHat_L2 := (memLp_two_sample_of_memLp_two hlip hxStar_zero hxHat_L2
    (hunbHat.integrable_sample k).aestronglyMeasurable (hvarHat.integrable_sq k)).1
  have hxHat_eq : ∀ ω, xHat k ω = x k ω - γHat k • G ω := fun ω ↦
    GameTheory.hilbertProjection_eq_self Set.univ_nonempty isComplete_univ convex_univ (mem_univ _)
  have hxnext_eq : ∀ ω, x (k + 1) ω = x k ω - γ k • Ghat ω := fun ω ↦
    GameTheory.hilbertProjection_eq_self Set.univ_nonempty isComplete_univ convex_univ (mem_univ _)
  have hM_pos : 0 < max L (Real.sqrt A) := lt_of_lt_of_le hL_pos (le_max_left _ _)
  have hγHat_M : γHat k * max L (Real.sqrt A) < 1 / 3 :=
    (mul_lt_mul_of_pos_right (hγHat_lt k) hM_pos).trans_eq (by field_simp [hM_pos.ne'])
  have hLγHat : L * γHat k < 1 / 3 := by
    have := mul_le_mul_of_nonneg_right (le_max_left L (Real.sqrt A)) hγHatk.le
    linarith [mul_comm (γHat k) (max L (Real.sqrt A))]
  have hγHat_sq_LA : (γHat k) ^ 2 * (L ^ 2 + A) ≤ 1 := by
    have hL2 : L ^ 2 ≤ (max L (Real.sqrt A)) ^ 2 := by nlinarith [le_max_left L (Real.sqrt A)]
    have hA2 : A ≤ (max L (Real.sqrt A)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg A, Real.sq_sqrt hA_nn, le_max_right L (Real.sqrt A)]
    have hM_sq : (γHat k * max L (Real.sqrt A)) ^ 2 < 1 / 9 := by
      nlinarith [show 0 ≤ γHat k * max L (Real.sqrt A) by positivity]
    nlinarith [sq_nonneg (γHat k)]
  obtain ⟨hce_G_sq0, hce_G_sq1⟩ := condExp_norm_sq_sample_le_lip (ℱ.le k) hlip hxStar_zero
    hFx_meas hFx_L2 hG_L2 (hvar.integrable_sq k) (hunb.condExp_ae_eq k) (hvar.condExp_le k)
  have hxstar_meas : StronglyMeasurable[ℱ k] (fun ω ↦ x k ω - xStar) :=
    (hx_adp k).sub stronglyMeasurable_const
  have hxstar_L2 := hxk_L2.sub (memLp_const xStar)
  have hce_xHat_star : μ[fun ω ↦ ‖xHat k ω - xStar‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ 2 * ‖x k ω - xStar‖ ^ 2 + (γHat k) ^ 2 * σ ^ 2 := by
    rw [show (fun ω ↦ ‖xHat k ω - xStar‖ ^ 2) = fun ω ↦ ‖(x k ω - xStar) - γHat k • G ω‖ ^ 2 by
      ext ω; rw [hxHat_eq]; congr 1; abel]
    filter_upwards [condExp_norm_sub_smul_sq (ℱ.le k) (γHat k) hxstar_meas hxstar_L2 hG_L2,
      condExp_inner_left_ae_eq hxstar_meas hxstar_L2 hG_L2 (hunb.condExp_ae_eq k),
      hce_G_sq1] with ω hsq hin hg
    rw [hsq, hin]
    have hmono_x : 0 ≤ inner ℝ (x k ω - xStar) (F (x k ω)) := by
      have hm := hmono (x k ω) (mem_univ _) xStar (mem_univ _)
      rwa [hxStar_zero, sub_zero, real_inner_comm] at hm
    have hG_mul := mul_le_mul_of_nonneg_left hg (sq_nonneg (γHat k))
    have hcoef_le : (γHat k) ^ 2 * (L ^ 2 + A) * ‖x k ω - xStar‖ ^ 2 ≤ ‖x k ω - xStar‖ ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hγHat_sq_LA (sq_nonneg _)
    nlinarith
  have hce_Ghat_sq_hat := (condExp_norm_sq_sample_le_lip (ℱHat.le k) hlip hxStar_zero
    hFxHat_meas hFxHat_L2 hGhat_L2 (hvarHat.integrable_sq k) (hunbHat.condExp_ae_eq k)
    (hvarHat.condExp_le k)).2
  have hce_Ghat_sq : μ[fun ω ↦ ‖Ghat ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ 2 * (L ^ 2 + A) * ‖x k ω - xStar‖ ^ 2 + 2 * σ ^ 2 := by
    have hxHat_star_sq_int : Integrable (fun ω ↦ ‖xHat k ω - xStar‖ ^ 2) μ :=
      (hxHat_L2.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
    have hrhs_int : Integrable (fun ω ↦ (L ^ 2 + A) * ‖xHat k ω - xStar‖ ^ 2 + σ ^ 2) μ :=
      (hxHat_star_sq_int.const_mul (L ^ 2 + A)).add (integrable_const (σ ^ 2))
    have hce_c : μ[(fun _ : Ω ↦ σ ^ 2) | ℱ k] = fun _ ↦ σ ^ 2 := condExp_const (ℱ.le k) _
    filter_upwards [condExp_tower_le (hle1 k) (ℱHat.le k) hrhs_int hce_Ghat_sq_hat,
      condExp_add_fun (hxHat_star_sq_int.const_mul (L ^ 2 + A)) (integrable_const (σ ^ 2))
        (m := ℱ k),
      condExp_const_mul_fun (m := ℱ k) (L ^ 2 + A) (f := fun ω ↦ ‖xHat k ω - xStar‖ ^ 2),
      hce_xHat_star] with ω hw ha hs hx
    rw [ha, hs, hce_c] at hw
    have hmul := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ L ^ 2 + A)
    have hσ_le : (L ^ 2 + A) * (γHat k) ^ 2 * σ ^ 2 ≤ σ ^ 2 := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (by linarith : (L ^ 2 + A) * (γHat k) ^ 2 ≤ 1) (sq_nonneg σ)
    linarith
  have hxHat_sub_meas : StronglyMeasurable[ℱHat k] (fun ω ↦ xHat k ω - z) :=
    (hxHat_adp k).sub stronglyMeasurable_const
  have hxHat_sub_L2 := hxHat_L2.sub (memLp_const z)
  have hU_int := integrable_inner_of_memLp_two hxHat_sub_L2 hGhat_L2
  have hW_int := integrable_inner_of_memLp_two hG_L2 hGhat_L2
  have hce_U_nonneg : 0 ≤ᵐ[μ] μ[fun ω ↦ inner ℝ (xHat k ω - z) (Ghat ω) | ℱ k] := by
    refine condExp_tower_nonneg (hle1 k) (ℱHat.le k) ?_
    filter_upwards [condExp_inner_left_ae_eq hxHat_sub_meas hxHat_sub_L2 hGhat_L2
      (hunbHat.condExp_ae_eq k)] with ω hi
    simp only [Pi.zero_apply]; rw [hi]
    have hm := hmono (xHat k ω) (mem_univ _) z (mem_univ _)
    rwa [hz_zero, sub_zero, real_inner_comm] at hm
  have hce_W_ge : (fun ω ↦ (1 - L * γHat k) * ‖F (x k ω)‖ ^ 2 -
      L * γHat k * (A * ‖x k ω - xStar‖ ^ 2 + σ ^ 2)) ≤ᵐ[μ]
      μ[fun ω ↦ inner ℝ (G ω) (Ghat ω) | ℱ k] := by
    have hFG_int := integrable_inner_of_memLp_two hFx_L2 hG_L2
    have hG_sq_int := hG_L2.integrable_norm_pow (by norm_num)
    have hLW_le_hat : (fun ω ↦ inner ℝ (F (x k ω)) (G ω) - L * γHat k * ‖G ω‖ ^ 2) ≤ᵐ[μ]
        μ[fun ω ↦ inner ℝ (G ω) (Ghat ω) | ℱHat k] := by
      filter_upwards [condExp_inner_left_ae_eq hG_meas hG_L2 hGhat_L2
          (hunbHat.condExp_ae_eq k)] with ω hi
      rw [hi]
      have hsp : inner ℝ (G ω) (F (xHat k ω)) =
          inner ℝ (F (x k ω)) (G ω) + inner ℝ (G ω) (F (xHat k ω) - F (x k ω)) := by
        rw [real_inner_comm (G ω) (F (x k ω)), ← inner_add_right, add_sub_cancel]
      have hlip_diff : ‖F (xHat k ω) - F (x k ω)‖ ≤ L * γHat k * ‖G ω‖ := by
        refine (hlip.norm_sub_le (mem_univ _) (mem_univ _)).trans_eq ?_
        rw [show xHat k ω - x k ω = -(γHat k • G ω) by rw [hxHat_eq]; abel, norm_neg,
          norm_smul, Real.norm_of_nonneg hγHatk.le]; ring
      have hcs : -inner ℝ (G ω) (F (xHat k ω) - F (x k ω)) ≤ L * γHat k * ‖G ω‖ ^ 2 := by
        have h1 := real_inner_le_norm (G ω) (-(F (xHat k ω) - F (x k ω)))
        rw [inner_neg_right, norm_neg] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left hlip_diff (norm_nonneg _)).trans_eq (by ring))
      linarith
    have hLW_int : Integrable (fun ω ↦ inner ℝ (F (x k ω)) (G ω) - L * γHat k * ‖G ω‖ ^ 2) μ :=
      hFG_int.sub (hG_sq_int.const_mul _)
    have htw := (condExp_mono hLW_int integrable_condExp hLW_le_hat).trans_eq
      (condExp_condExp_of_le (hle1 k) (ℱHat.le k))
    filter_upwards [htw, condExp_sub_fun hFG_int (hG_sq_int.const_mul (L * γHat k)) (m := ℱ k),
      condExp_inner_left_ae_eq hFx_meas hFx_L2 hG_L2 (hunb.condExp_ae_eq k),
      condExp_const_mul_fun (m := ℱ k) (L * γHat k) (f := fun ω ↦ ‖G ω‖ ^ 2), hce_G_sq0] with
      ω h1 hs hi hsm hg
    rw [hs, hsm, hi, real_inner_self_eq_norm_sq] at h1
    have hmul := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ L * γHat k)
    linarith
  have hxz_meas : StronglyMeasurable[ℱ k] (fun ω ↦ x k ω - z) :=
    (hx_adp k).sub stronglyMeasurable_const
  have hin_split_eq : (fun ω ↦ inner ℝ (x k ω - z) (Ghat ω)) =
      fun ω ↦ inner ℝ (xHat k ω - z) (Ghat ω) + γHat k * inner ℝ (G ω) (Ghat ω) := by
    ext ω; rw [show x k ω - z = (xHat k ω - z) + γHat k • G ω by rw [hxHat_eq]; abel,
      inner_add_left, real_inner_smul_left]
  rw [show (fun ω ↦ ‖x (k + 1) ω - z‖ ^ 2) = fun ω ↦ ‖(x k ω - z) - γ k • Ghat ω‖ ^ 2 by
    ext ω; rw [hxnext_eq]; congr 1; abel]
  filter_upwards [condExp_norm_sub_smul_sq (ℱ.le k) (γ k) hxz_meas (hxk_L2.sub (memLp_const z))
      hGhat_L2,
    (condExp_congr_ae (ae_of_all _ fun ω ↦ congrFun hin_split_eq ω)).trans
      (condExp_add_fun hU_int (hW_int.const_mul (γHat k)) (m := ℱ k)),
    condExp_const_mul_fun (m := ℱ k) (γHat k) (f := fun ω ↦ inner ℝ (G ω) (Ghat ω)),
    hce_U_nonneg, hce_W_ge, hce_Ghat_sq] with ω hsq hsp hsm hu_nn hw_ge hghat
  rw [hsq, hsp, hsm]
  have hU_drop := mul_nonneg (by positivity : 0 ≤ 2 * γ k) hu_nn
  have hW_mul := neg_le_neg (mul_le_mul_of_nonneg_left hw_ge (by positivity : 0 ≤ 2 * γ k * γHat k))
  have h43 : (4 / 3 : ℝ) * γ k * γHat k * ‖F (x k ω)‖ ^ 2 ≤
      2 * γ k * γHat k * (1 - L * γHat k) * ‖F (x k ω)‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (4 / 3 : ℝ) ≤ 2 * (1 - L * γHat k))
      (by positivity : 0 ≤ γ k * γHat k)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hGhat_mul := mul_le_mul_of_nonneg_left hghat (sq_nonneg (γ k))
  have hdist_split : ‖x k ω - xStar‖ ^ 2 ≤ 2 * ‖x k ω - z‖ ^ 2 + 2 * ‖z - xStar‖ ^ 2 := by
    have htri : ‖x k ω - xStar‖ ≤ ‖x k ω - z‖ + ‖z - xStar‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x k ω - z) (z - xStar)
    nlinarith [norm_nonneg (x k ω - xStar), sq_nonneg (‖x k ω - z‖ - ‖z - xStar‖)]
  have hsplit1 := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
    hdist_split hA_nn) (σ ^ 2)) (by positivity : 0 ≤ 2 * L * γ k * (γHat k) ^ 2)
  have hsplit2 := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
    hdist_split (by positivity : 0 ≤ 2 * (L ^ 2 + A))) (2 * σ ^ 2)) (sq_nonneg (γ k))
  dsimp only [d_k, c_k]; linarith

end ConditionalEstimates

/-! ### Almost-Sure Last-Iterate Convergence under DSEG Step Sizes -/

section AlmostSureDSEG

/-- Almost-sure last-iterate convergence of independent-sample stochastic extragradient (`I-SEG`)
on an unconstrained proper real Hilbert space `E` under monotonicity, `L`-Lipschitzness,
conditional unbiasedness, a generalized variance bound at a solution `xStar`, and `DSEG` step
sizes `0 < γ k ≤ γHat k < 1 / (3 * max L (Real.sqrt A))` with `¬ Summable (γ * γHat)`,
`Summable (γ ^ 2)`, and `Summable (γ * γHat ^ 2)`. -/
theorem iseg_almost_sure_dseg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {F : E → E} {F_samp : ι → E → E} {L : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F) (hlip : IsLipschitzOn Set.univ L F)
    {γHat γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_le : ∀ k, γ k ≤ γHat k)
    {xStar : E} (hxStar : IsMintyVIPSol Set.univ F xStar) {A σ : ℝ}
    (hγHat_lt : ∀ k, γHat k < 1 / (3 * max L (Real.sqrt A)))
    (hγ_γHat_not_sum : ¬ Summable (fun k ↦ γ k * γHat k))
    (hγ_sq : Summable (fun k ↦ (γ k) ^ 2))
    (hγ_γHat_sq : Summable (fun k ↦ γ k * (γHat k) ^ 2))
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) (x0 : E)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq iHatSeq
        (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq iHatSeq
        (fun _ ↦ x0)) iHatSeq)
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq iHatSeq
        (fun _ ↦ x0)) iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq iHatSeq
        (fun _ ↦ x0)) iHatSeq xStar A σ) :
    ∀ᵐ ω ∂μ, ∃ xInf : E, IsMintyVIPSol Set.univ F xInf ∧ F xInf = 0 ∧
      Tendsto (fun k ↦ segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp
        γHat γ iSeq iHatSeq (fun _ ↦ x0) k ω) atTop (𝓝 xInf) := by
  let x := segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq
    iHatSeq (fun _ ↦ x0)
  have hL_pos := hlip.pos; have hA_nn := hvar.nonneg_A; have hσ_nn := hvar.nonneg_sigma
  have hF_cont := hlip.continuousOn
  have hxStar_zero : F xStar = 0 := (isMintyVIPSol_univ_iff_eq_zero hmono hF_cont).mp hxStar
  have hγHat_pos : ∀ k, 0 < γHat k := fun k ↦ lt_of_lt_of_le (hγ_pos k) (hγ_le k)
  have hx_adp : StronglyAdapted ℱ x := stronglyAdapted_segIter hle1 hle2 Set.univ_nonempty
    isComplete_univ convex_univ hF_meas γHat γ hi hiHat stronglyMeasurable_const
  have hFx_adp : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ F (x k ω)) := fun k ↦
    (continuousOn_univ.mp hF_cont).comp_stronglyMeasurable (hx_adp k)
  have hRS_for_sol : ∀ z : E, IsMintyVIPSol Set.univ F z →
      (∀ᵐ ω ∂μ, ∃ v ≥ 0, Tendsto (fun k ↦ ‖x k ω - z‖ ^ 2) atTop (𝓝 v)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k ↦ (4 / 3 : ℝ) * γ k * γHat k * ‖F (x k ω)‖ ^ 2)) := by
    intro z hz
    let d : ℕ → ℝ := fun k ↦ 4 * L * A * γ k * (γHat k) ^ 2 + 4 * (L ^ 2 + A) * (γ k) ^ 2
    let c : ℕ → ℝ := fun k ↦ 2 * L * γ k * (γHat k) ^ 2 * (2 * A * ‖z - xStar‖ ^ 2 + σ ^ 2) +
      (γ k) ^ 2 * (4 * (L ^ 2 + A) * ‖z - xStar‖ ^ 2 + 2 * σ ^ 2)
    exact almostSureSequenceLemma_part1 (ℱ := ℱ) (a := fun k ω ↦ ‖x k ω - z‖ ^ 2)
      (b := fun k ω ↦ (4 / 3 : ℝ) * γ k * γHat k * ‖F (x k ω)‖ ^ 2)
      (c := fun k _ ↦ c k) (d := fun k _ ↦ d k)
      (fun k ↦ ((hx_adp k).sub stronglyMeasurable_const).norm.pow 2)
      (fun k ↦ ((hFx_adp k).norm.pow 2).const_mul ((4 / 3 : ℝ) * γ k * γHat k))
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
      (fun k ↦ ((memLp_two_iseg_univ hlip hxStar_zero x0 hunb hunbHat hvar hvarHat k).1.sub
        (memLp_const z)).integrable_norm_pow (by norm_num))
      (fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _)
      (fun k ↦ ae_of_all _ fun _ ↦ by have := hγ_pos k; have := hγHat_pos k; positivity)
      (fun k ↦ ae_of_all _ fun _ ↦ by have := hγ_pos k; have := hγHat_pos k; dsimp [c]; positivity)
      (fun k ↦ ae_of_all _ fun _ ↦ by have := hγ_pos k; have := hγHat_pos k; dsimp [d]; positivity)
      (fun k ↦ iseg_univ_condExp_sq_dist_le hle1 hle2 hF_meas hmono hlip hγ_pos hγHat_pos
        hxStar hγHat_lt hi hiHat x0 hunb hunbHat hvar hvarHat hz k)
      (ae_of_all _ fun _ ↦ ((hγ_γHat_sq.mul_left (2 * L * (2 * A * ‖z - xStar‖ ^ 2 + σ ^ 2))).add
        (hγ_sq.mul_left (4 * (L ^ 2 + A) * ‖z - xStar‖ ^ 2 + 2 * σ ^ 2))).congr
        fun k ↦ by dsimp [c]; ring)
      (ae_of_all _ fun _ ↦ ((hγ_γHat_sq.mul_left (4 * L * A)).add
        (hγ_sq.mul_left (4 * (L ^ 2 + A)))).congr fun k ↦ by dsimp [d]; ring)
  let S : Set E := {z : E | IsMintyVIPSol Set.univ F z}
  have : Nonempty ↥S := ⟨⟨xStar, hxStar⟩⟩
  let zSeq : ℕ → ↥S := TopologicalSpace.denseSeq ↥S
  have hα_pos : ∀ k, 0 < (4 / 3 : ℝ) * γ k * γHat k := fun k ↦ by
    have := hγ_pos k; have := hγHat_pos k; positivity
  have hα_not_sum : ¬ Summable (fun k ↦ (4 / 3 : ℝ) * γ k * γHat k) := fun hsum ↦
    hγ_γHat_not_sum ((hsum.mul_left (3 / 4 : ℝ)).congr fun k ↦ by ring)
  filter_upwards [ae_all_iff.mpr fun m ↦ (hRS_for_sol (zSeq m).1 (zSeq m).2).1,
    (hRS_for_sol (zSeq 0).1 (zSeq 0).2).2] with ω hω_norms hω_sum
  exact exists_univ_sol_tendsto_of_proper_and_dense_norms hmono hF_cont
    (TopologicalSpace.denseRange_denseSeq ↥S) hα_pos hα_not_sum
    (hω_sum.congr fun k ↦ by ring) hω_norms

/-- Specialization of `iseg_almost_sure_dseg` to `EuclideanSpace ℝ (Fin d)`. -/
theorem iseg_almost_sure_dseg_euclidean
    {d : ℕ} {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F_samp : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hF_meas : ∀ i, Measurable (F_samp i))
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F) (hlip : IsLipschitzOn Set.univ L F)
    {γHat γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_le : ∀ k, γ k ≤ γHat k)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMintyVIPSol Set.univ F xStar) {A σ : ℝ}
    (hγHat_lt : ∀ k, γHat k < 1 / (3 * max L (Real.sqrt A)))
    (hγ_γHat_not_sum : ¬ Summable (fun k ↦ γ k * γHat k))
    (hγ_sq : Summable (fun k ↦ (γ k) ^ 2))
    (hγ_γHat_sq : Summable (fun k ↦ γ k * (γHat k) ^ 2))
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) (x0 : EuclideanSpace ℝ (Fin d))
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq iHatSeq
        (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq iHatSeq
        (fun _ ↦ x0)) iHatSeq)
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq iHatSeq
        (fun _ ↦ x0)) iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp γHat γ iSeq iHatSeq
        (fun _ ↦ x0)) iHatSeq xStar A σ) :
    ∀ᵐ ω ∂μ, ∃ xInf : EuclideanSpace ℝ (Fin d),
      IsMintyVIPSol Set.univ F xInf ∧ F xInf = 0 ∧
      Tendsto (fun k ↦ segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp
        γHat γ iSeq iHatSeq (fun _ ↦ x0) k ω) atTop (𝓝 xInf) :=
  iseg_almost_sure_dseg hle1 hle2 hF_meas hmono hlip hγ_pos hγ_le hxStar hγHat_lt
    hγ_γHat_not_sum hγ_sq hγ_γHat_sq hi hiHat x0 hunb hunbHat hvar hvarHat

private lemma summable_nat_add_one_rpow_iff {p : ℝ} :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p) ↔ p < -1 := by
  have heq : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ p) = fun k : ℕ ↦ ((k : ℝ) + 1) ^ p := by
    ext k; simp [Nat.cast_add, Nat.cast_one]
  rw [← heq, summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ p) 1, Real.summable_nat_rpow]

/-- Polynomial `DSEG` step-size corollary for `iseg_almost_sure_dseg`: taking
`γ k = γ0 * ((k : ℝ) + 1) ^ (-a)` and `γHat k = γHat0 * ((k : ℝ) + 1) ^ (-b)` with
`0 < γ0 ≤ γHat0 < 1 / (3 * max L (Real.sqrt A))`, `1 / 2 < a`, `a + b ≤ 1`, and `1 < a + 2 * b`
(which imply `0 < b < a < 1`, for example `a = 2 / 3`, `b = 1 / 3`) yields almost-sure
last-iterate convergence of `I-SEG` on `Set.univ`. -/
theorem iseg_almost_sure_dseg_poly
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {F : E → E} {F_samp : ι → E → E} {L : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F) (hlip : IsLipschitzOn Set.univ L F)
    {xStar : E} (hxStar : IsMintyVIPSol Set.univ F xStar) {A σ : ℝ}
    {γ0 γHat0 a b : ℝ} (hγ0 : 0 < γ0) (hγ_le0 : γ0 ≤ γHat0)
    (hγHat0 : γHat0 < 1 / (3 * max L (Real.sqrt A)))
    (ha0 : (1 / 2 : ℝ) < a) (hab1 : a + b ≤ 1) (hab2 : 1 < a + 2 * b)
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) (x0 : E)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp
        (fun k ↦ γHat0 * ((k : ℝ) + 1) ^ (-b)) (fun k ↦ γ0 * ((k : ℝ) + 1) ^ (-a))
        iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp
        (fun k ↦ γHat0 * ((k : ℝ) + 1) ^ (-b)) (fun k ↦ γ0 * ((k : ℝ) + 1) ^ (-a))
        iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp
        (fun k ↦ γHat0 * ((k : ℝ) + 1) ^ (-b)) (fun k ↦ γ0 * ((k : ℝ) + 1) ^ (-a))
        iSeq iHatSeq (fun _ ↦ x0)) iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp
        (fun k ↦ γHat0 * ((k : ℝ) + 1) ^ (-b)) (fun k ↦ γ0 * ((k : ℝ) + 1) ^ (-a))
        iSeq iHatSeq (fun _ ↦ x0)) iHatSeq xStar A σ) :
    ∀ᵐ ω ∂μ, ∃ xInf : E, IsMintyVIPSol Set.univ F xInf ∧ F xInf = 0 ∧
      Tendsto (fun k ↦ segIter Set.univ Set.univ_nonempty isComplete_univ convex_univ F_samp
        (fun k ↦ γHat0 * ((k : ℝ) + 1) ^ (-b)) (fun k ↦ γ0 * ((k : ℝ) + 1) ^ (-a))
        iSeq iHatSeq (fun _ ↦ x0) k ω) atTop (𝓝 xInf) := by
  let γ : ℕ → ℝ := fun k ↦ γ0 * ((k : ℝ) + 1) ^ (-a)
  let γHat : ℕ → ℝ := fun k ↦ γHat0 * ((k : ℝ) + 1) ^ (-b)
  have hk_one : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) + 1 := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk_pos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k ↦ by positivity
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ mul_pos hγ0 (Real.rpow_pos_of_pos (hk_pos k) _)
  have hγ_le : ∀ k, γ k ≤ γHat k := fun k ↦
    mul_le_mul hγ_le0 (Real.rpow_le_rpow_of_exponent_le (hk_one k) (by linarith))
      (Real.rpow_nonneg (hk_pos k).le _) (le_trans hγ0.le hγ_le0)
  have hγHat_lt : ∀ k, γHat k < 1 / (3 * max L (Real.sqrt A)) := fun k ↦ by
    have hle : γHat k ≤ γHat0 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (hk_one k) (by linarith)) (le_trans hγ0.le hγ_le0)
    exact hle.trans_lt hγHat0
  have hγ_γHat_not_sum : ¬ Summable (fun k ↦ γ k * γHat k) := by
    rw [show (fun k ↦ γ k * γHat k) = fun k : ℕ ↦ (γ0 * γHat0) * ((k : ℝ) + 1) ^ (-(a + b)) by
      ext k; dsimp only [γ, γHat]; rw [mul_mul_mul_comm, ← Real.rpow_add (hk_pos k), neg_add]]
    intro hsum
    have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(a + b))) := (hsum.mul_left
      (γ0 * γHat0)⁻¹).congr fun k ↦ by field_simp [hγ0.ne', (lt_of_lt_of_le hγ0 hγ_le0).ne']
    rw [summable_nat_add_one_rpow_iff] at h1; linarith
  have hγ_sq : Summable (fun k ↦ (γ k) ^ 2) := by
    rw [show (fun k ↦ (γ k) ^ 2) = fun k : ℕ ↦ γ0 ^ 2 * ((k : ℝ) + 1) ^ (-(2 * a)) by
      ext k; dsimp only [γ]; rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ (-a)) 2,
        ← Real.rpow_mul (hk_pos k).le]; ring_nf]
    exact (summable_nat_add_one_rpow_iff.mpr (by linarith)).mul_left (γ0 ^ 2)
  have hγ_γHat_sq : Summable (fun k ↦ γ k * (γHat k) ^ 2) := by
    rw [show (fun k ↦ γ k * (γHat k) ^ 2) =
        fun k : ℕ ↦ (γ0 * γHat0 ^ 2) * ((k : ℝ) + 1) ^ (-(a + 2 * b)) by
      ext k; dsimp only [γ, γHat]; rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ (-b)) 2,
        ← Real.rpow_mul (hk_pos k).le, mul_mul_mul_comm, ← Real.rpow_add (hk_pos k)]; ring_nf]
    exact (summable_nat_add_one_rpow_iff.mpr (by linarith)).mul_left (γ0 * γHat0 ^ 2)
  exact iseg_almost_sure_dseg hle1 hle2 hF_meas hmono hlip hγ_pos hγ_le hxStar hγHat_lt
    hγ_γHat_not_sum hγ_sq hγ_γHat_sq hi hiHat x0 hunb hunbHat hvar hvarHat

end AlmostSureDSEG

end Papers.arxiv_2608_06182
