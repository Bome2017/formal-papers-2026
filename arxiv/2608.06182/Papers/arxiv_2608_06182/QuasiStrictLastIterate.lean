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

import Papers.arxiv_2608_06182.SequenceLemma

/-!
# Almost-Sure Last-Iterate Convergence under Quasi-Strict Monotonicity

This module formalizes almost-sure last-iterate convergence of Same-Sample Stochastic Extragradient
(`S-SEG`) on possibly unbounded closed convex domains and of Independent-Sample Stochastic
Extragradient (`I-SEG`) on compact convex domains for monotone variational inequalities satisfying
the quasi-strict monotonicity (acute-angle / strict coherence) condition:

1. **Quasi-strict monotonicity and deterministic trajectory convergence**:
   - Strict monotonicity of a continuous operator on a convex set implies quasi-strict monotonicity
     (`isQuasiStrictlyMonotoneOn_of_isStrictlyMonotoneOperatorOn`).
   - A shared deterministic subsequence-and-dense-anchor convergence criterion turns
     Robbins–Siegmund norm convergence across a countable dense sequence in the Minty solution set
     together with non-summable step sizes into full-sequence convergence to a Minty variational
     inequality solution.
2. **Same-sample SEG on possibly unbounded proper Hilbert domains**:
   - One-step conditional squared-distance Robbins–Siegmund inequality
     (`sseg_condExp_sq_dist_le`) under uniform sample Lipschitzness and conditional unbiasedness.
   - Almost-sure last-iterate convergence on proper real Hilbert spaces
     (`sseg_almost_sure_quasi_strict_monotone`) and its Euclidean specialization
     (`sseg_almost_sure_quasi_strict_monotone_euclidean`).
3. **Independent-sample SEG on compact Hilbert domains**:
   - One-step conditional squared-distance Robbins–Siegmund inequality
     (`iseg_compact_condExp_sq_dist_le`) under mean Lipschitzness, update-step conditional
     unbiasedness, and uniformly bounded conditional variance.
   - Almost-sure last-iterate convergence on second-countable real Hilbert spaces
     (`iseg_almost_sure_quasi_strict_monotone_compact`) and its Euclidean specialization
     (`iseg_almost_sure_quasi_strict_monotone_compact_euclidean`) where solution existence is
     discharged automatically via Hartman–Stampacchia.

## Main declarations

- `Papers.arxiv_2608_06182.isQuasiStrictlyMonotoneOn_of_isStrictlyMonotoneOperatorOn`:
  every continuous strictly monotone operator on a convex set is quasi-strictly monotone.
- `Papers.arxiv_2608_06182.sseg_condExp_sq_dist_le`: one-step conditional
  squared-distance inequality for `S-SEG` relative to any point `z ∈ X`.
- `Papers.arxiv_2608_06182.sseg_almost_sure_quasi_strict_monotone`: almost-sure
  last-iterate convergence of `S-SEG` on closed convex subsets of proper real Hilbert spaces.
- `Papers.arxiv_2608_06182.sseg_almost_sure_quasi_strict_monotone_euclidean`:
  specialization of `sseg_almost_sure_quasi_strict_monotone` to `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2608_06182.iseg_compact_condExp_sq_dist_le`: one-step conditional
  squared-distance inequality for symmetric-step `I-SEG` on compact convex sets.
- `Papers.arxiv_2608_06182.iseg_almost_sure_quasi_strict_monotone_compact`:
  almost-sure last-iterate convergence of symmetric-step `I-SEG` on compact convex subsets of
  second-countable real Hilbert spaces.
- `Papers.arxiv_2608_06182.iseg_almost_sure_quasi_strict_monotone_compact_euclidean`:
  specialization of `iseg_almost_sure_quasi_strict_monotone_compact` to `EuclideanSpace ℝ (Fin d)`
  with automatic solution existence.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2608.06182v1`):

- `\label{proposition:I-SEG-almost-sure-strictly-monotone}` (lines 682–688):
  `Papers.arxiv_2608_06182.iseg_compact_condExp_sq_dist_le`,
  `Papers.arxiv_2608_06182.iseg_almost_sure_quasi_strict_monotone_compact`,
  `Papers.arxiv_2608_06182.iseg_almost_sure_quasi_strict_monotone_compact_euclidean`.
- `\label{theorem:S-SEG-almost-sure-strict-monotone}` (lines 2127–2198):
  `Papers.arxiv_2608_06182.sseg_condExp_sq_dist_le`,
  `Papers.arxiv_2608_06182.sseg_almost_sure_quasi_strict_monotone`,
  `Papers.arxiv_2608_06182.sseg_almost_sure_quasi_strict_monotone_euclidean`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2608_06182

/-! ### Quasi-Strict Monotonicity and Deterministic Trajectory Convergence -/

section DeterministicHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any operator `F : E → E` that is strictly monotone and continuous on a convex set `X` satisfies
`IsQuasiStrictlyMonotoneOn X F`. -/
theorem isQuasiStrictlyMonotoneOn_of_isStrictlyMonotoneOperatorOn {X : Set E}
    (hconv : Convex ℝ X) {F : E → E} (hstrict : GameTheory.IsStrictlyMonotoneOperatorOn X F)
    (hcont : ContinuousOn F X) :
    IsQuasiStrictlyMonotoneOn X F := by
  rw [isQuasiStrictlyMonotoneOn_iff]
  intro xStar hxStar x hx hnotSol
  have hne : x ≠ xStar := fun heq ↦ hnotSol (heq ▸ hxStar)
  have hvi : GameTheory.IsVariationalInequalitySol X F xStar :=
    (isMintyVIPSol_iff_isVariationalInequalitySol hconv hstrict.isMonotoneOperatorOn hcont).mp
      hxStar
  have hpos : 0 < inner ℝ (F x - F xStar) (x - xStar) :=
    GameTheory.isStrictlyMonotoneOperatorOn_iff.mp hstrict x hx xStar hxStar.mem hne
  have hnn : 0 ≤ inner ℝ (F xStar) (x - xStar) := hvi.inner_nonneg hx
  rw [inner_sub_left] at hpos
  linarith

private lemma inner_nonneg_of_isMintyVIPSol {X : Set E} (hconv : Convex ℝ X) {F : E → E}
    (hmono : GameTheory.IsMonotoneOperatorOn X F) (hcont : ContinuousOn F X)
    {z y : E} (hz : IsMintyVIPSol X F z) (hy : y ∈ X) :
    0 ≤ inner ℝ (F y) (y - z) := by
  have hz_vi : GameTheory.IsVariationalInequalitySol X F z :=
    (isMintyVIPSol_iff_isVariationalInequalitySol hconv hmono hcont).mp hz
  have h1 : 0 ≤ inner ℝ (F z) (y - z) := hz_vi.inner_nonneg hy
  have h2 : 0 ≤ inner ℝ (F y - F z) (y - z) :=
    GameTheory.isMonotoneOperatorOn_iff.mp hmono y hy z hz.mem
  rw [inner_sub_left] at h2
  linarith

private lemma exists_pos_upper_bound_of_summable_sq {α : ℕ → ℝ} (hpos : ∀ k, 0 < α k)
    (hsum : Summable (fun k ↦ (α k) ^ 2)) :
    ∃ B : ℝ, 0 < B ∧ ∀ k, α k ≤ B := by
  have htend : Tendsto (fun k ↦ (α k) ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  refine ⟨1 + ∑ j ∈ Finset.range N, α j, ?_, fun k ↦ ?_⟩
  · have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, α j :=
      Finset.sum_nonneg fun j _ ↦ (hpos j).le
    linarith
  · by_cases hk : k < N
    · have hle : α k ≤ ∑ j ∈ Finset.range N, α j :=
        Finset.single_le_sum (fun j _ ↦ (hpos j).le) (Finset.mem_range.mpr hk)
      linarith
    · have hlt : (α k) ^ 2 < 1 := by
        have hd := hN k (not_lt.mp hk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hd
        exact hd
      have hα_lt : α k < 1 := by
        by_contra hge
        have h1 : 1 ≤ α k := not_lt.mp hge
        nlinarith
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, α j :=
        Finset.sum_nonneg fun j _ ↦ (hpos j).le
      linarith

private lemma summable_mul_of_summable_sq {γ γHat : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k)
    (hγHat_pos : ∀ k, 0 < γHat k) (hγ_sq : Summable (fun k ↦ (γ k) ^ 2))
    (hγHat_sq : Summable (fun k ↦ (γHat k) ^ 2)) :
    Summable (fun k ↦ γ k * γHat k) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hγ_pos k).le (hγHat_pos k).le)
    (fun k ↦ ?_) ((hγ_sq.add hγHat_sq).mul_left (1 / 2 : ℝ))
  have hsq : 0 ≤ (γ k - γHat k) ^ 2 := sq_nonneg _
  linarith

private lemma frequently_lt_of_summable_two_mul_of_not_summable {γ φ : ℕ → ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγ_not_sum : ¬ Summable γ)
    (hsum : Summable (fun k ↦ 2 * γ k * φ k)) :
    ∀ ε > 0, ∃ᶠ k in atTop, φ k < ε := by
  intro ε hε
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  simp only [not_lt] at hnot
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hnot
  have hshift : Summable (fun j ↦ (2 * ε)⁻¹ * (2 * γ (j + N) * φ (j + N))) :=
    ((summable_nat_add_iff N).mpr hsum).mul_left (2 * ε)⁻¹
  have hγ_shift : Summable (fun j ↦ γ (j + N)) := by
    refine Summable.of_nonneg_of_le (fun j ↦ (hγ_pos (j + N)).le) (fun j ↦ ?_) hshift
    have hge : ε ≤ φ (j + N) := hN (j + N) (Nat.le_add_left N j)
    have hmul : (2 * ε) * γ (j + N) ≤ 2 * γ (j + N) * φ (j + N) := by
      nlinarith [hγ_pos (j + N)]
    have h2ε : 0 < 2 * ε := by positivity
    calc γ (j + N)
        = (2 * ε)⁻¹ * ((2 * ε) * γ (j + N)) := by field_simp [h2ε.ne']
      _ ≤ (2 * ε)⁻¹ * (2 * γ (j + N) * φ (j + N)) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h2ε.le)
  exact hγ_not_sum ((summable_nat_add_iff N).mp hγ_shift)

private lemma exists_strictMono_tendsto_zero_of_frequently_lt {φ : ℕ → ℝ} (hφ_nn : ∀ k, 0 ≤ φ k)
    (hfreq : ∀ ε > 0, ∃ᶠ k in atTop, φ k < ε) :
    ∃ nSeq : ℕ → ℕ, StrictMono nSeq ∧ Tendsto (fun j ↦ φ (nSeq j)) atTop (𝓝 0) := by
  have hstep : ∀ m : ℕ, ∃ k ≥ m, φ k < 1 / ((m : ℝ) + 1) := fun m ↦
    Filter.frequently_atTop.mp (hfreq (1 / ((m : ℝ) + 1)) (by positivity)) m
  let nSeq : ℕ → ℕ := fun j ↦ Nat.recOn j (hstep 0).choose fun _ prev ↦ (hstep (prev + 1)).choose
  have hn_succ : ∀ j, nSeq (j + 1) = (hstep (nSeq j + 1)).choose := fun _ ↦ rfl
  have hn_lt : ∀ j, nSeq j < nSeq (j + 1) := fun j ↦ by
    rw [hn_succ]
    exact Nat.lt_of_succ_le (hstep (nSeq j + 1)).choose_spec.1
  have hn_mono : StrictMono nSeq := strictMono_nat_of_lt_succ hn_lt
  have hφ_bound : ∀ j, φ (nSeq (j + 1)) ≤ 1 / ((j : ℝ) + 1) := fun j ↦ by
    have h1 : φ (nSeq (j + 1)) < 1 / (((nSeq j + 1 : ℕ) : ℝ) + 1) := by
      rw [hn_succ]
      exact (hstep (nSeq j + 1)).choose_spec.2
    have hj_le : (j : ℝ) + 1 ≤ ((nSeq j + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (Nat.le_succ_of_le (hn_mono.id_le j))
    exact h1.le.trans (one_div_le_one_div_of_le (by positivity) hj_le)
  have htend_succ : Tendsto (fun j ↦ φ (nSeq (j + 1))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun j ↦ hφ_nn (nSeq (j + 1)))
      (Eventually.of_forall hφ_bound)
  exact ⟨nSeq, hn_mono, (tendsto_add_atTop_iff_nat 1).mp htend_succ⟩

private theorem exists_mintySol_tendsto_of_compact_and_dense_norms {X K : Set E}
    (hconv : Convex ℝ X) (hK : IsCompact K) (hKX : K ⊆ X) {F : E → E}
    (hmono : GameTheory.IsMonotoneOperatorOn X F) (hcont : ContinuousOn F X)
    (hqstrict : IsQuasiStrictlyMonotoneOn X F)
    {zSeq : ℕ → {z : E | IsMintyVIPSol X F z}} (hdense : DenseRange zSeq)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_not_sum : ¬ Summable γ)
    {u : ℕ → E} (hu_K : ∀ k, u k ∈ K)
    (hsum_z0 : Summable (fun k ↦ 2 * γ k * inner ℝ (F (u k)) (u k - (zSeq 0).1)))
    (hconv_norm : ∀ m : ℕ, ∃ v ≥ 0, Tendsto (fun k ↦ ‖u k - (zSeq m).1‖ ^ 2) atTop (𝓝 v)) :
    ∃ xInf : E, IsMintyVIPSol X F xInf ∧ Tendsto u atTop (𝓝 xInf) := by
  let z0 : E := (zSeq 0).1
  have hz0 : IsMintyVIPSol X F z0 := (zSeq 0).2
  let φ : E → ℝ := fun y ↦ inner ℝ (F y) (y - z0)
  have hφ_nn : ∀ k, 0 ≤ φ (u k) := fun k ↦
    inner_nonneg_of_isMintyVIPSol hconv hmono hcont hz0 (hKX (hu_K k))
  have hfreq := frequently_lt_of_summable_two_mul_of_not_summable hγ_pos hγ_not_sum hsum_z0
  obtain ⟨nSeq, hn_mono, hφ_zero⟩ := exists_strictMono_tendsto_zero_of_frequently_lt hφ_nn hfreq
  obtain ⟨xInf, hxInfK, ψ, hψ_mono, hu_sub⟩ := hK.tendsto_subseq fun j ↦ hu_K (nSeq j)
  have hxInfX : xInf ∈ X := hKX hxInfK
  have hφ_cont : ContinuousOn φ X := hcont.inner (continuousOn_id.sub continuousOn_const)
  have hu_nhdsWithin : Tendsto (fun j ↦ u (nSeq (ψ j))) atTop (𝓝[X] xInf) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_sub
      (Eventually.of_forall fun j ↦ hKX (hu_K (nSeq (ψ j))))
  have hφ_tend_xInf : Tendsto (fun j ↦ φ (u (nSeq (ψ j)))) atTop (𝓝 (φ xInf)) :=
    (hφ_cont xInf hxInfX).tendsto.comp hu_nhdsWithin
  have hφ_tend_zero : Tendsto (fun j ↦ φ (u (nSeq (ψ j)))) atTop (𝓝 0) :=
    hφ_zero.comp hψ_mono.tendsto_atTop
  have hφ_eq_zero : φ xInf = 0 := tendsto_nhds_unique hφ_tend_xInf hφ_tend_zero
  have hxInfSol : IsMintyVIPSol X F xInf := by
    by_contra hnotSol
    have hpos := isQuasiStrictlyMonotoneOn_iff.mp hqstrict z0 hz0 xInf hxInfX hnotSol
    linarith [hφ_eq_zero]
  refine ⟨xInf, hxInfSol, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hmem_clos : (⟨xInf, hxInfSol⟩ : {z : E | IsMintyVIPSol X F z}) ∈
      closure (Set.range zSeq) := hdense ⟨xInf, hxInfSol⟩
  obtain ⟨m, hm⟩ := Metric.mem_closure_range_iff.mp hmem_clos (ε / 4) (by positivity)
  have hm_norm : ‖xInf - (zSeq m).1‖ < ε / 4 := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hm
  obtain ⟨v, _, hv⟩ := hconv_norm m
  have hnorm_tend : Tendsto (fun k ↦ ‖u k - (zSeq m).1‖) atTop (𝓝 (Real.sqrt v)) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hv)
  let sub : ℕ → ℕ := nSeq ∘ ψ
  have hsub_mono : StrictMono sub := hn_mono.comp hψ_mono
  have hsub_lim1 : Tendsto (fun j ↦ ‖u (sub j) - (zSeq m).1‖) atTop (𝓝 (Real.sqrt v)) :=
    hnorm_tend.comp hsub_mono.tendsto_atTop
  have hsub_lim2 : Tendsto (fun j ↦ ‖u (sub j) - (zSeq m).1‖) atTop (𝓝 ‖xInf - (zSeq m).1‖) :=
    ((continuous_id.sub continuous_const).norm.tendsto xInf).comp hu_sub
  have hv_eq : Real.sqrt v = ‖xInf - (zSeq m).1‖ := tendsto_nhds_unique hsub_lim1 hsub_lim2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_tend (ε / 4) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_close : ‖u k - (zSeq m).1‖ < ε / 2 := by
    have hd := hN k hk
    rw [Real.dist_eq, hv_eq] at hd
    linarith [(abs_lt.mp hd).2]
  rw [dist_eq_norm]
  calc ‖u k - xInf‖
      ≤ ‖u k - (zSeq m).1‖ + ‖(zSeq m).1 - xInf‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖u k - (zSeq m).1‖ + ‖xInf - (zSeq m).1‖ := by rw [norm_sub_rev (zSeq m).1 xInf]
    _ < ε / 2 + ε / 4 := add_lt_add hk_close hm_norm
    _ < ε := by linarith

private lemma norm_hilbertProjection_sub_of_mem {X : Set E} (hne : X.Nonempty)
    (hcomp : IsComplete X) (hconv : Convex ℝ X) (w : E) {z : E} (hz : z ∈ X) :
    ‖GameTheory.hilbertProjection X hne hcomp hconv w - z‖ ≤ ‖w - z‖ := by
  have h := (GameTheory.lipschitzWith_one_hilbertProjection X hne hcomp hconv).dist_le_mul w z
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm,
    GameTheory.hilbertProjection_eq_self hne hcomp hconv hz] using h

omit [InnerProductSpace ℝ E] in
private lemma exists_norm_sub_le_of_tendsto_sq {u : ℕ → E} {z0 : E} {v0 : ℝ} (hv0_nn : 0 ≤ v0)
    (hv0 : Tendsto (fun k ↦ ‖u k - z0‖ ^ 2) atTop (𝓝 v0)) :
    ∃ R : ℝ, ∀ k, ‖u k - z0‖ ≤ R := by
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hv0 1 zero_lt_one
  let M_sq : ℝ := (v0 + 1) + ∑ j ∈ Finset.range N0, ‖u j - z0‖ ^ 2
  refine ⟨Real.sqrt M_sq, fun k ↦ ?_⟩
  have hsq_le : ‖u k - z0‖ ^ 2 ≤ M_sq := by
    by_cases hk : k < N0
    · have hle := Finset.single_le_sum (f := fun j ↦ ‖u j - z0‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_range.mpr hk)
      linarith
    · have hd := hN0 k (not_lt.mp hk)
      rw [Real.dist_eq] at hd
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N0, ‖u j - z0‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [(abs_lt.mp hd).2]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq_le

end DeterministicHelpers

/-! ### Shared Measurability and Integrability Helpers -/

section ProbabilisticHelpers

private lemma stronglyMeasurable_comp_continuousOn
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Ω : Type*} {m : MeasurableSpace Ω}
    {X : Set E} {F : E → E} (hcont : ContinuousOn F X)
    {g : Ω → E} (hg_meas : StronglyMeasurable[m] g) (hg_mem : ∀ ω, g ω ∈ X) :
    StronglyMeasurable[m] (fun ω ↦ F (g ω)) := by
  let g' : Ω → ↥X := fun ω ↦ ⟨g ω, hg_mem ω⟩
  have hg'_meas : Measurable[m] g' := hg_meas.measurable.subtype_mk
  exact ((continuousOn_iff_continuous_domRestrict.mp hcont).measurable.comp
    hg'_meas).stronglyMeasurable

private lemma integrable_inner_of_integrable_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → E} (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) (hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ inner ℝ (f ω) (g ω)) μ := by
  refine ((hf_sq.add hg_sq).const_mul (1 / 2 : ℝ)).mono' (hf_meas.inner hg_meas)
    (ae_of_all _ fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have hin : |inner ℝ (f ω) (g ω)| ≤ ‖f ω‖ * ‖g ω‖ := abs_real_inner_le_norm _ _
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]

private lemma integrable_sq_dist_of_bounded
    {E : Type*} [NormedAddCommGroup E]
    {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {g : Ω → E} (hg : StronglyMeasurable[m] g) {z : E} {D : ℝ}
    (hbdd : ∀ ω, ‖g ω - z‖ ≤ D) :
    Integrable (fun ω ↦ ‖g ω - z‖ ^ 2) μ := by
  have hmeas : StronglyMeasurable (fun ω ↦ ‖g ω - z‖ ^ 2) :=
    (((hg.sub (stronglyMeasurable_const (b := z))).norm).pow 2).mono hm
  refine Integrable.of_bound hmeas.aestronglyMeasurable (D ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [hbdd ω, norm_nonneg (g ω - z)]

private lemma condExp_tower_zero_of_condExp_zero
    {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ mΩ) {U : Ω → ℝ} (hzero : μ[U | m₂] =ᵐ[μ] 0) :
    μ[U | m₁] =ᵐ[μ] 0 := by
  have htower : μ[μ[U | m₂] | m₁] =ᵐ[μ] μ[U | m₁] := condExp_condExp_of_le h12 h2
  have hc : μ[μ[U | m₂] | m₁] =ᵐ[μ] μ[(0 : Ω → ℝ) | m₁] := condExp_congr_ae hzero
  rw [condExp_zero] at hc
  exact htower.symm.trans hc

private lemma condExp_tower_const_le
    {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ mΩ) {V : Ω → ℝ} {B : ℝ} (hle : μ[V | m₂] ≤ᵐ[μ] fun _ ↦ B) :
    μ[V | m₁] ≤ᵐ[μ] fun _ ↦ B := by
  have htower : μ[μ[V | m₂] | m₁] =ᵐ[μ] μ[V | m₁] := condExp_condExp_of_le h12 h2
  have hm : μ[μ[V | m₂] | m₁] ≤ᵐ[μ] μ[(fun _ : Ω ↦ B) | m₁] :=
    condExp_mono integrable_condExp (integrable_const B) hle
  rw [condExp_const (h12.trans h2) B] at hm
  exact htower.symm.trans_le hm

private lemma condExp_const_mul_le_const
    {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {V : Ω → ℝ} {c B : ℝ} (hc : 0 ≤ c) (hle : μ[V | m] ≤ᵐ[μ] fun _ ↦ B) :
    μ[fun ω ↦ c * V ω | m] ≤ᵐ[μ] fun _ ↦ c * B := by
  have heq : (fun ω ↦ c * V ω) = c • V := by ext ω; simp [smul_eq_mul]
  rw [heq]
  filter_upwards [condExp_smul c V m, hle] with ω hsm hv
  simp only [Pi.smul_apply, smul_eq_mul] at hsm
  exact hsm.trans_le (mul_le_mul_of_nonneg_left hv hc)

private lemma ae_robbins_siegmund_sq_dist
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : Set E} (hconv : Convex ℝ X)
    {F : E → E} (hmono : GameTheory.IsMonotoneOperatorOn X F) (hcont : ContinuousOn F X)
    {x : ℕ → Ω → E} (hx_adp : StronglyAdapted ℱ x) (hx_mem : ∀ k ω, x k ω ∈ X)
    {γ c d : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k)
    (hc_nn : ∀ k, 0 ≤ c k) (hc_sum : Summable c)
    (hd_nn : ∀ k, 0 ≤ d k) (hd_sum : Summable d)
    {z : E} (hz : IsMintyVIPSol X F z)
    (ha_int : ∀ k, Integrable (fun ω ↦ ‖x k ω - z‖ ^ 2) μ)
    (hcond : ∀ k, μ[fun ω ↦ ‖x (k + 1) ω - z‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 + d k) * ‖x k ω - z‖ ^ 2 - 2 * γ k * inner ℝ (F (x k ω)) (x k ω - z) + c k) :
    (∀ᵐ ω ∂μ, ∃ v ≥ 0, Tendsto (fun k ↦ ‖x k ω - z‖ ^ 2) atTop (𝓝 v)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k ↦ 2 * γ k * inner ℝ (F (x k ω)) (x k ω - z))) := by
  have hFx_adp : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ F (x k ω)) := fun k ↦
    stronglyMeasurable_comp_continuousOn hcont (hx_adp k) (hx_mem k)
  exact almostSureSequenceLemma_part1 (ℱ := ℱ)
    (a := fun k ω ↦ ‖x k ω - z‖ ^ 2)
    (b := fun k ω ↦ 2 * γ k * inner ℝ (F (x k ω)) (x k ω - z))
    (c := fun k _ ↦ c k) (d := fun k _ ↦ d k)
    (fun k ↦ ((hx_adp k).sub stronglyMeasurable_const).norm.pow 2)
    (fun k ↦ ((hFx_adp k).inner ((hx_adp k).sub stronglyMeasurable_const)).const_mul (2 * γ k))
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
    ha_int (fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _)
    (fun k ↦ ae_of_all _ fun ω ↦ by
      have hγk := hγ_pos k
      exact mul_nonneg (by positivity)
        (inner_nonneg_of_isMintyVIPSol hconv hmono hcont hz (hx_mem k ω)))
    (fun k ↦ ae_of_all _ fun _ ↦ hc_nn k) (fun k ↦ ae_of_all _ fun _ ↦ hd_nn k)
    hcond (ae_of_all _ fun _ ↦ hc_sum) (ae_of_all _ fun _ ↦ hd_sum)

end ProbabilisticHelpers

/-! ### Same-Sample SEG Last-Iterate Convergence on Possibly Unbounded Domains -/

section SameSampleQuasiStrict

private def ssegSuccFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq k := ℱ (k + 1)
  mono' _ _ h := ℱ.mono (Nat.add_le_add_right h 1)
  le' k := ℱ.le (k + 1)

private lemma sseg_extrap_sample_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} {n : ℕ} [NeZero n]
    {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    {F_samp : Fin n → E → E} {L : ℝ} (hlip : IsUniformLipschitzOn X L F_samp)
    {γHat γ : ℕ → ℝ} (hγHat_pos : ∀ k, 0 < γHat k)
    {iSeq : ℕ → Ω → Fin n} {x0 : Ω → E} (hx0 : ∀ ω, x0 ω ∈ X)
    {z : E} (hz : z ∈ X) (k : ℕ) (ω : Ω) :
    let xk := segIter X hne hcomp hconv F_samp γHat γ iSeq iSeq x0 k ω
    let xhat := segExtrap X hne hcomp hconv F_samp γHat γ iSeq iSeq x0 k ω
    let i := iSeq k ω
    let σ_sq := 2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j z‖ ^ 2)
    ‖F_samp i xhat - F_samp i xk‖ ≤ γHat k * L * ‖F_samp i xk‖ ∧
      ‖F_samp i xhat‖ ^ 2 ≤
        (1 + γHat k * L) ^ 2 * (2 * L ^ 2 * ‖xk - z‖ ^ 2 + σ_sq) := by
  intro xk xhat i σ_sq
  have hL_pos : 0 < L := (isUniformLipschitzOn_iff.mp hlip).1
  have hγHatk : 0 < γHat k := hγHat_pos k
  have hxk_mem : xk ∈ X := segIter_mem hne hcomp hconv F_samp γHat γ iSeq iSeq (hx0 ω) k
  have hxhat_mem : xhat ∈ X := segExtrap_mem hne hcomp hconv F_samp γHat γ iSeq iSeq x0 k ω
  have hxhat_dist : ‖xhat - xk‖ ≤ γHat k * ‖F_samp i xk‖ := by
    have hproj := norm_hilbertProjection_sub_of_mem hne hcomp hconv (xk - γHat k • F_samp i xk)
      hxk_mem
    rw [← segExtrap_eq X hne hcomp hconv F_samp γHat γ iSeq iSeq x0 k ω,
      show (xk - γHat k • F_samp i xk) - xk = -(γHat k • F_samp i xk) by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hγHatk.le] at hproj
    exact hproj
  have hdiff : ‖F_samp i xhat - F_samp i xk‖ ≤ γHat k * L * ‖F_samp i xk‖ := by
    calc ‖F_samp i xhat - F_samp i xk‖
        ≤ L * ‖xhat - xk‖ := (hlip.isLipschitzOn i).norm_sub_le hxhat_mem hxk_mem
      _ ≤ L * (γHat k * ‖F_samp i xk‖) := mul_le_mul_of_nonneg_left hxhat_dist hL_pos.le
      _ = γHat k * L * ‖F_samp i xk‖ := by ring
  refine ⟨hdiff, ?_⟩
  have hghat_le : ‖F_samp i xhat‖ ≤ (1 + γHat k * L) * ‖F_samp i xk‖ := by
    linarith [norm_le_norm_sub_add (F_samp i xhat) (F_samp i xk)]
  have hgx_sq : ‖F_samp i xk‖ ^ 2 ≤ 2 * L ^ 2 * ‖xk - z‖ ^ 2 + σ_sq :=
    norm_sample_sq_le_of_uniformLipschitzOn hz hlip hxk_mem i
  have hsq1 : ‖F_samp i xhat‖ ^ 2 ≤ (1 + γHat k * L) ^ 2 * ‖F_samp i xk‖ ^ 2 := by
    have hnn : 0 ≤ (1 + γHat k * L) * ‖F_samp i xk‖ := by positivity
    nlinarith [norm_nonneg (F_samp i xhat)]
  exact hsq1.trans (mul_le_mul_of_nonneg_left hgx_sq (sq_nonneg _))

private lemma sseg_pointwise_sq_dist_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} {n : ℕ} [NeZero n]
    {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    {F_samp : Fin n → E → E} {L γBar : ℝ} (hlip : IsUniformLipschitzOn X L F_samp)
    {γHat γ : ℕ → ℝ} (hγHat_pos : ∀ k, 0 < γHat k) (hγ_pos : ∀ k, 0 < γ k)
    (hγHat_le : ∀ k, γHat k ≤ γBar) {iSeq : ℕ → Ω → Fin n} {x0 : Ω → E}
    (hx0 : ∀ ω, x0 ω ∈ X) {z : E} (hz : z ∈ X) (k : ℕ) (ω : Ω) :
    let x := segIter X hne hcomp hconv F_samp γHat γ iSeq iSeq x0
    let σ_sq := 2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j z‖ ^ 2)
    let d_k := γ k * γHat k * L * (1 + 2 * L ^ 2) + 2 * (γ k) ^ 2 * L ^ 2 * (1 + γBar * L) ^ 2
    let c_k := (γ k * γHat k * L + (γ k) ^ 2 * (1 + γBar * L) ^ 2) * σ_sq
    ‖x (k + 1) ω - z‖ ^ 2 ≤
      (1 + d_k) * ‖x k ω - z‖ ^ 2 -
        2 * γ k * inner ℝ (F_samp (iSeq k ω) (x k ω)) (x k ω - z) + c_k := by
  intro x σ_sq d_k c_k
  let xk := x k ω
  let xhat := segExtrap X hne hcomp hconv F_samp γHat γ iSeq iSeq x0 k ω
  let i := iSeq k ω
  let gx := F_samp i xk
  let ghat := F_samp i xhat
  have hL_pos : 0 < L := (isUniformLipschitzOn_iff.mp hlip).1
  have hγHatk : 0 < γHat k := hγHat_pos k
  have hγk : 0 < γ k := hγ_pos k
  have hxk_mem : xk ∈ X := segIter_mem hne hcomp hconv F_samp γHat γ iSeq iSeq (hx0 ω) k
  obtain ⟨hdiff_norm, hghat_sq0⟩ :=
    sseg_extrap_sample_bounds hne hcomp hconv hlip hγHat_pos hx0 hz k ω
  have hxnext_le : ‖x (k + 1) ω - z‖ ^ 2 ≤ ‖(xk - z) - γ k • ghat‖ ^ 2 := by
    have hproj := norm_hilbertProjection_sub_of_mem hne hcomp hconv (xk - γ k • ghat) hz
    rw [← segIter_succ X hne hcomp hconv F_samp γHat γ iSeq iSeq x0 k ω,
      show (xk - γ k • ghat) - z = (xk - z) - γ k • ghat by abel] at hproj
    nlinarith [norm_nonneg (x (k + 1) ω - z)]
  have hexp :
      ‖(xk - z) - γ k • ghat‖ ^ 2 =
        ‖xk - z‖ ^ 2 - 2 * γ k * inner ℝ gx (xk - z) -
          2 * γ k * inner ℝ (ghat - gx) (xk - z) + (γ k) ^ 2 * ‖ghat‖ ^ 2 := by
    have hgh : ghat = gx + (ghat - gx) := by abel
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hγk.le, real_inner_comm ghat (xk - z)]
    nth_rw 1 [hgh]
    rw [inner_add_left]
    ring
  have hgx_sq : ‖gx‖ ^ 2 ≤ 2 * L ^ 2 * ‖xk - z‖ ^ 2 + σ_sq :=
    norm_sample_sq_le_of_uniformLipschitzOn hz hlip hxk_mem i
  have hcross :
      -2 * γ k * inner ℝ (ghat - gx) (xk - z) ≤
        γ k * γHat k * L * ((1 + 2 * L ^ 2) * ‖xk - z‖ ^ 2 + σ_sq) := by
    have hin : -inner ℝ (ghat - gx) (xk - z) ≤ ‖ghat - gx‖ * ‖xk - z‖ := by
      have h1 : inner ℝ (gx - ghat) (xk - z) ≤ ‖gx - ghat‖ * ‖xk - z‖ := real_inner_le_norm _ _
      rw [show gx - ghat = -(ghat - gx) by abel, inner_neg_left, norm_neg] at h1
      exact h1
    have h1 : -2 * γ k * inner ℝ (ghat - gx) (xk - z) ≤
        2 * γ k * (γHat k * L * ‖gx‖) * ‖xk - z‖ := by
      have hγ2 : 0 ≤ 2 * γ k := by positivity
      calc -2 * γ k * inner ℝ (ghat - gx) (xk - z)
          = (2 * γ k) * (-inner ℝ (ghat - gx) (xk - z)) := by ring
        _ ≤ (2 * γ k) * (‖ghat - gx‖ * ‖xk - z‖) := mul_le_mul_of_nonneg_left hin hγ2
        _ ≤ (2 * γ k) * ((γHat k * L * ‖gx‖) * ‖xk - z‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg _)) hγ2
        _ = 2 * γ k * (γHat k * L * ‖gx‖) * ‖xk - z‖ := by ring
    have hyoung : 2 * ‖gx‖ * ‖xk - z‖ ≤ ‖gx‖ ^ 2 + ‖xk - z‖ ^ 2 := by
      nlinarith [sq_nonneg (‖gx‖ - ‖xk - z‖)]
    have hcoef_nn : 0 ≤ γ k * γHat k * L := by positivity
    have hsum_sq : ‖gx‖ ^ 2 + ‖xk - z‖ ^ 2 ≤ (1 + 2 * L ^ 2) * ‖xk - z‖ ^ 2 + σ_sq := by linarith
    calc -2 * γ k * inner ℝ (ghat - gx) (xk - z)
        ≤ (γ k * γHat k * L) * (2 * ‖gx‖ * ‖xk - z‖) := by linarith
      _ ≤ (γ k * γHat k * L) * (‖gx‖ ^ 2 + ‖xk - z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hyoung hcoef_nn
      _ ≤ γ k * γHat k * L * ((1 + 2 * L ^ 2) * ‖xk - z‖ ^ 2 + σ_sq) :=
          mul_le_mul_of_nonneg_left hsum_sq hcoef_nn
  have hghat_sq : ‖ghat‖ ^ 2 ≤ (1 + γBar * L) ^ 2 * (2 * L ^ 2 * ‖xk - z‖ ^ 2 + σ_sq) := by
    have h1 : (1 + γHat k * L) ^ 2 ≤ (1 + γBar * L) ^ 2 := by
      have hnn : 0 ≤ 1 + γHat k * L := by positivity
      have hle : 1 + γHat k * L ≤ 1 + γBar * L := by nlinarith [hγHat_le k]
      nlinarith
    have hrad_nn : 0 ≤ 2 * L ^ 2 * ‖xk - z‖ ^ 2 + σ_sq :=
      le_trans (sq_nonneg ‖gx‖) hgx_sq
    exact hghat_sq0.trans (mul_le_mul_of_nonneg_right h1 hrad_nn)
  have hghat_term :
      (γ k) ^ 2 * ‖ghat‖ ^ 2 ≤
        (γ k) ^ 2 * (1 + γBar * L) ^ 2 * (2 * L ^ 2 * ‖xk - z‖ ^ 2 + σ_sq) := by
    calc (γ k) ^ 2 * ‖ghat‖ ^ 2
        ≤ (γ k) ^ 2 * ((1 + γBar * L) ^ 2 * (2 * L ^ 2 * ‖xk - z‖ ^ 2 + σ_sq)) :=
          mul_le_mul_of_nonneg_left hghat_sq (sq_nonneg _)
      _ = (γ k) ^ 2 * (1 + γBar * L) ^ 2 * (2 * L ^ 2 * ‖xk - z‖ ^ 2 + σ_sq) := by ring
  calc ‖x (k + 1) ω - z‖ ^ 2
      ≤ ‖(xk - z) - γ k • ghat‖ ^ 2 := hxnext_le
    _ = ‖xk - z‖ ^ 2 - 2 * γ k * inner ℝ gx (xk - z) -
          2 * γ k * inner ℝ (ghat - gx) (xk - z) + (γ k) ^ 2 * ‖ghat‖ ^ 2 := hexp
    _ ≤ (1 + d_k) * ‖xk - z‖ ^ 2 - 2 * γ k * inner ℝ gx (xk - z) + c_k := by
        dsimp only [d_k, c_k]
        linarith

private lemma stronglyAdapted_ssegIter_of_uniformLipschitzOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    {F_samp : Fin n → E → E} {L : ℝ} (hlip : IsUniformLipschitzOn X L F_samp)
    (γHat γ : ℕ → ℝ) {iSeq : ℕ → Ω → Fin n} (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k))
    {x0 : Ω → E} (hx0_meas : StronglyMeasurable[ℱ 0] x0) (hx0_mem : ∀ ω, x0 ω ∈ X) :
    StronglyAdapted ℱ (segIter X hne hcomp hconv F_samp γHat γ iSeq iSeq x0) :=
  stronglyAdapted_segIter_of_continuousOn (ℱHat := ssegSuccFiltration ℱ)
    (fun k ↦ ℱ.mono k.le_succ) (fun _ ↦ le_rfl) hne hcomp hconv
    (fun i ↦ (hlip.isLipschitzOn i).continuousOn) γHat γ hi hi hx0_meas hx0_mem

private lemma memLp_two_ssegIter_sub
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n]
    {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    {F_samp : Fin n → E → E} {L : ℝ} (hlip : IsUniformLipschitzOn X L F_samp)
    {γHat γ : ℕ → ℝ} (hγHat_pos : ∀ k, 0 < γHat k) (hγ_pos : ∀ k, 0 < γ k)
    {iSeq : ℕ → Ω → Fin n} (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k))
    {x0 : E} (hx0 : x0 ∈ X) {z : E} (hz : z ∈ X) (k : ℕ) :
    MemLp (fun ω ↦ segIter X hne hcomp hconv F_samp γHat γ iSeq iSeq (fun _ ↦ x0) k ω - z) 2 μ := by
  let x := segIter X hne hcomp hconv F_samp γHat γ iSeq iSeq (fun _ ↦ x0)
  have hx_adp : StronglyAdapted ℱ x :=
    stronglyAdapted_ssegIter_of_uniformLipschitzOn hne hcomp hconv hlip γHat γ hi
      stronglyMeasurable_const (fun _ ↦ hx0)
  let σ_sq := 2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j z‖ ^ 2)
  induction k with
  | zero =>
    have h0 : (fun ω ↦ x 0 ω - z) = fun _ ↦ x0 - z := by ext ω; simp [x]
    rw [h0]
    exact memLp_const (x0 - z)
  | succ m ih =>
    have hγm : 0 < γ m := hγ_pos m
    have hmeas_succ : AEStronglyMeasurable (fun ω ↦ x (m + 1) ω - z) μ :=
      (((hx_adp (m + 1)).sub stronglyMeasurable_const).mono (ℱ.le (m + 1))).aestronglyMeasurable
    have hsq_int : Integrable (fun ω ↦ ‖x m ω - z‖ ^ 2) μ := ih.integrable_norm_pow (by norm_num)
    let C1 : ℝ := 2 + 4 * (γ m) ^ 2 * (1 + γHat m * L) ^ 2 * L ^ 2
    let C2 : ℝ := 2 * (γ m) ^ 2 * (1 + γHat m * L) ^ 2 * σ_sq
    have hdom : Integrable (fun ω ↦ C1 * ‖x m ω - z‖ ^ 2 + C2) μ :=
      (hsq_int.const_mul C1).add (integrable_const C2)
    refine (memLp_two_iff_integrable_sq_norm hmeas_succ).mpr
      (hdom.mono' (hmeas_succ.norm.pow 2) (ae_of_all _ fun ω ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    let xk := x m ω
    let xhat := segExtrap X hne hcomp hconv F_samp γHat γ iSeq iSeq (fun _ ↦ x0) m ω
    let ghat := F_samp (iSeq m ω) xhat
    have hghat_sq : ‖ghat‖ ^ 2 ≤ (1 + γHat m * L) ^ 2 * (2 * L ^ 2 * ‖xk - z‖ ^ 2 + σ_sq) :=
      (sseg_extrap_sample_bounds hne hcomp hconv hlip hγHat_pos (fun _ ↦ hx0) hz m ω).2
    have hxnext_le : ‖x (m + 1) ω - z‖ ≤ ‖xk - z‖ + γ m * ‖ghat‖ := by
      have hproj := norm_hilbertProjection_sub_of_mem hne hcomp hconv (xk - γ m • ghat) hz
      rw [← segIter_succ X hne hcomp hconv F_samp γHat γ iSeq iSeq (fun _ ↦ x0) m ω,
        show (xk - γ m • ghat) - z = (xk - z) - γ m • ghat by abel] at hproj
      refine hproj.trans ((norm_sub_le _ _).trans ?_)
      rw [norm_smul, Real.norm_of_nonneg hγm.le]
    have hsq_two : ‖x (m + 1) ω - z‖ ^ 2 ≤ 2 * ‖xk - z‖ ^ 2 + 2 * (γ m) ^ 2 * ‖ghat‖ ^ 2 := by
      have hnn : 0 ≤ ‖xk - z‖ + γ m * ‖ghat‖ := by positivity
      nlinarith [norm_nonneg (x (m + 1) ω - z), sq_nonneg (‖xk - z‖ - γ m * ‖ghat‖)]
    have hmul_ghat :
        2 * (γ m) ^ 2 * ‖ghat‖ ^ 2 ≤
          2 * (γ m) ^ 2 * ((1 + γHat m * L) ^ 2 * (2 * L ^ 2 * ‖xk - z‖ ^ 2 + σ_sq)) :=
      mul_le_mul_of_nonneg_left hghat_sq (by positivity)
    dsimp only [C1, C2]
    linarith

/-- One-step conditional squared-distance Robbins–Siegmund inequality for same-sample stochastic
extragradient (`S-SEG`) relative to any point `z ∈ X` under uniform sample `L`-Lipschitzness,
conditional unbiasedness, and upper-bounded extrapolation step sizes `γHat k ≤ γBar`. -/
theorem sseg_condExp_sq_dist_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n]
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : Fin n → E → E} {L γBar : ℝ} (hlip : IsUniformLipschitzOn X L F_samp)
    {γHat γ : ℕ → ℝ} (hγHat_pos : ∀ k, 0 < γHat k) (hγ_pos : ∀ k, 0 < γ k)
    (hγHat_le : ∀ k, γHat k ≤ γBar) {iSeq : ℕ → Ω → Fin n}
    (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k)) {x0 : E} (hx0 : x0 ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γHat γ iSeq iSeq (fun _ ↦ x0)) iSeq)
    {z : E} (hz : z ∈ X) (k : ℕ) :
    let x := segIter X hne hclosed.isComplete hconv F_samp γHat γ iSeq iSeq (fun _ ↦ x0)
    let σ_sq := 2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j z‖ ^ 2)
    let d_k := γ k * γHat k * L * (1 + 2 * L ^ 2) + 2 * (γ k) ^ 2 * L ^ 2 * (1 + γBar * L) ^ 2
    let c_k := (γ k * γHat k * L + (γ k) ^ 2 * (1 + γBar * L) ^ 2) * σ_sq
    μ[fun ω ↦ ‖x (k + 1) ω - z‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 + d_k) * ‖x k ω - z‖ ^ 2 -
        2 * γ k * inner ℝ (F (x k ω)) (x k ω - z) + c_k := by
  intro x σ_sq d_k c_k
  have hcomp : IsComplete X := hclosed.isComplete
  have hx_mem : ∀ m ω, x m ω ∈ X := fun m ω ↦
    segIter_mem hne hcomp hconv F_samp γHat γ iSeq iSeq (x0 := fun _ ↦ x0) (ω := ω) hx0 m
  have hx_adp : StronglyAdapted ℱ x :=
    stronglyAdapted_ssegIter_of_uniformLipschitzOn hne hcomp hconv hlip γHat γ hi
      stronglyMeasurable_const (fun _ ↦ hx0)
  have hL2_k : MemLp (fun ω ↦ x k ω - z) 2 μ :=
    memLp_two_ssegIter_sub hne hcomp hconv hlip hγHat_pos hγ_pos hi hx0 hz k
  have hL2_succ : MemLp (fun ω ↦ x (k + 1) ω - z) 2 μ :=
    memLp_two_ssegIter_sub hne hcomp hconv hlip hγHat_pos hγ_pos hi hx0 hz (k + 1)
  have hx_sq_int : Integrable (fun ω ↦ ‖x k ω - z‖ ^ 2) μ :=
    hL2_k.integrable_norm_pow (by norm_num)
  have hsamp_sq_int : Integrable (fun ω ↦ ‖F_samp (iSeq k ω) (x k ω)‖ ^ 2) μ := by
    have hY_meas := (hunb.integrable_sample k).aestronglyMeasurable
    refine ((hx_sq_int.const_mul (2 * L ^ 2)).add (integrable_const σ_sq)).mono'
      (hY_meas.norm.pow 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sample_sq_le_of_uniformLipschitzOn hz hlip (hx_mem k ω) (iSeq k ω)
  have hint_lhs : Integrable (fun ω ↦ ‖x (k + 1) ω - z‖ ^ 2) μ :=
    hL2_succ.integrable_norm_pow (by norm_num)
  have hint_sq_k : Integrable (fun ω ↦ (1 + d_k) * ‖x k ω - z‖ ^ 2) μ :=
    hx_sq_int.const_mul (1 + d_k)
  have hint_in_rev : Integrable (fun ω ↦ inner ℝ (x k ω - z) (F_samp (iSeq k ω) (x k ω))) μ :=
    integrable_inner_of_integrable_norm_sq hL2_k.aestronglyMeasurable
      (hunb.integrable_sample k).aestronglyMeasurable hx_sq_int hsamp_sq_int
  have hint_in : Integrable (fun ω ↦ inner ℝ (F_samp (iSeq k ω) (x k ω)) (x k ω - z)) μ := by
    simpa only [real_inner_comm (x k _ - z)] using hint_in_rev
  let A : Ω → ℝ := fun ω ↦ (1 + d_k) * ‖x k ω - z‖ ^ 2
  let B : Ω → ℝ := fun ω ↦ 2 * γ k * inner ℝ (F_samp (iSeq k ω) (x k ω)) (x k ω - z)
  have hint_B : Integrable B μ := hint_in.const_mul (2 * γ k)
  have hint_rhs : Integrable (fun ω ↦ A ω - B ω + c_k) μ :=
    (hint_sq_k.sub hint_B).add (integrable_const c_k)
  have hmono_ce :
      μ[fun ω ↦ ‖x (k + 1) ω - z‖ ^ 2 | ℱ k] ≤ᵐ[μ] μ[fun ω ↦ A ω - B ω + c_k | ℱ k] :=
    condExp_mono hint_lhs hint_rhs (ae_of_all _ fun ω ↦
      sseg_pointwise_sq_dist_le hne hcomp hconv hlip hγHat_pos hγ_pos hγHat_le
        (fun _ ↦ hx0) hz k ω)
  have hA_meas : StronglyMeasurable[ℱ k] A :=
    (((hx_adp k).sub stronglyMeasurable_const).norm.pow 2).const_mul (1 + d_k)
  have hce_A : μ[A | ℱ k] = A := condExp_of_stronglyMeasurable (ℱ.le k) hA_meas hint_sq_k
  have hce_const : μ[(fun _ : Ω ↦ c_k) | ℱ k] = fun _ ↦ c_k := condExp_const (ℱ.le k) c_k
  have hpull :
      μ[fun ω ↦ inner ℝ (x k ω - z) (F_samp (iSeq k ω) (x k ω)) | ℱ k] =ᵐ[μ]
        fun ω ↦ inner ℝ (x k ω - z) (μ[fun ω' ↦ F_samp (iSeq k ω') (x k ω') | ℱ k] ω) :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
      ((hx_adp k).sub stronglyMeasurable_const) hint_in_rev (hunb.integrable_sample k)
  have hce_B : μ[B | ℱ k] =ᵐ[μ] fun ω ↦ 2 * γ k * inner ℝ (F (x k ω)) (x k ω - z) := by
    have hB_eq : B = (2 * γ k) • fun ω ↦ inner ℝ (x k ω - z) (F_samp (iSeq k ω) (x k ω)) := by
      ext ω; simp [B, smul_eq_mul, real_inner_comm]
    rw [hB_eq]
    filter_upwards [condExp_smul (2 * γ k)
      (fun ω ↦ inner ℝ (x k ω - z) (F_samp (iSeq k ω) (x k ω))) (ℱ k),
      hpull, hunb.condExp_ae_eq k] with ω hsm hp hun
    simp only [Pi.smul_apply, smul_eq_mul] at hsm
    rw [hsm, hp, hun, real_inner_comm]
  have hsplit1 := condExp_add (hint_sq_k.sub hint_B) (integrable_const c_k) (ℱ k)
  have hsplit2 := condExp_sub hint_sq_k hint_B (ℱ k)
  filter_upwards [hmono_ce, hsplit1, hsplit2, hce_B] with ω hm hs1 hs2 hb
  have hrhs_eq :
      μ[fun ω' ↦ A ω' - B ω' + c_k | ℱ k] ω =
        A ω - 2 * γ k * inner ℝ (F (x k ω)) (x k ω - z) + c_k := by
    change μ[(A - B) + fun _ ↦ c_k | ℱ k] ω = _
    rw [hs1, Pi.add_apply, hs2, Pi.sub_apply, hce_A, hce_const, hb]
  exact hm.trans_eq hrhs_eq

/-- Almost-sure last-iterate convergence of same-sample stochastic extragradient (`S-SEG`) on a
nonempty closed convex subset `X` of a proper real Hilbert space `E` under mean monotonicity,
uniform sample `L`-Lipschitzness, conditional unbiasedness, quasi-strict monotonicity, and
positive deterministic step sizes satisfying `¬ Summable γ`, `Summable (γHat ^ 2)`, and
`Summable (γ ^ 2)`. -/
theorem sseg_almost_sure_quasi_strict_monotone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n]
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : Fin n → E → E} {L : ℝ} (hF_eq : F = meanOperator F_samp)
    (hSol : ∃ xStar, IsMintyVIPSol X F xStar) (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hlip : IsUniformLipschitzOn X L F_samp) (hqstrict : IsQuasiStrictlyMonotoneOn X F)
    {γHat γ : ℕ → ℝ} (hγHat_pos : ∀ k, 0 < γHat k) (hγ_pos : ∀ k, 0 < γ k)
    (hγ_not_sum : ¬ Summable γ) (hγHat_sq : Summable (fun k ↦ (γHat k) ^ 2))
    (hγ_sq : Summable (fun k ↦ (γ k) ^ 2)) {iSeq : ℕ → Ω → Fin n}
    (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k)) {x0 : E} (hx0 : x0 ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γHat γ iSeq iSeq (fun _ ↦ x0)) iSeq) :
    ∀ᵐ ω ∂μ, ∃ xInf : E, IsMintyVIPSol X F xInf ∧
      Tendsto (fun k ↦ segIter X hne hclosed.isComplete hconv F_samp γHat γ iSeq iSeq
        (fun _ ↦ x0) k ω) atTop (𝓝 xInf) := by
  have hcomp : IsComplete X := hclosed.isComplete
  let x := segIter X hne hcomp hconv F_samp γHat γ iSeq iSeq (fun _ ↦ x0)
  have hx_mem : ∀ k ω, x k ω ∈ X := fun k ω ↦
    segIter_mem hne hcomp hconv F_samp γHat γ iSeq iSeq (x0 := fun _ ↦ x0) (ω := ω) hx0 k
  have hF_lip : IsLipschitzOn X L F := hF_eq ▸ hlip.isLipschitzOn_meanOperator
  have hF_cont : ContinuousOn F X := hF_lip.continuousOn
  obtain ⟨γBar, hγBar_pos, hγHat_le⟩ := exists_pos_upper_bound_of_summable_sq hγHat_pos hγHat_sq
  have hsum_prod : Summable (fun k ↦ γ k * γHat k) :=
    summable_mul_of_summable_sq hγ_pos hγHat_pos hγ_sq hγHat_sq
  have hx_adp : StronglyAdapted ℱ x :=
    stronglyAdapted_ssegIter_of_uniformLipschitzOn hne hcomp hconv hlip γHat γ hi
      stronglyMeasurable_const (fun _ ↦ hx0)
  have hRS_for_sol : ∀ z : E, IsMintyVIPSol X F z →
      (∀ᵐ ω ∂μ, ∃ v ≥ 0, Tendsto (fun k ↦ ‖x k ω - z‖ ^ 2) atTop (𝓝 v)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k ↦ 2 * γ k * inner ℝ (F (x k ω)) (x k ω - z))) := by
    intro z hz
    let σ_sq := 2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖F_samp j z‖ ^ 2)
    have hσ_nn : 0 ≤ σ_sq := by
      have h0 := Finset.le_sup' (fun j : Fin n ↦ ‖F_samp j z‖ ^ 2) (Finset.mem_univ 0)
      linarith [sq_nonneg ‖F_samp 0 z‖]
    have hL_pos : 0 < L := (isUniformLipschitzOn_iff.mp hlip).1
    let d : ℕ → ℝ := fun k ↦
      γ k * γHat k * L * (1 + 2 * L ^ 2) + 2 * (γ k) ^ 2 * L ^ 2 * (1 + γBar * L) ^ 2
    let c : ℕ → ℝ := fun k ↦
      (γ k * γHat k * L + (γ k) ^ 2 * (1 + γBar * L) ^ 2) * σ_sq
    have hd_sum : Summable d :=
      ((hsum_prod.mul_left (L * (1 + 2 * L ^ 2))).add
        (hγ_sq.mul_left (2 * L ^ 2 * (1 + γBar * L) ^ 2))).congr fun k ↦ by dsimp [d]; ring
    have hc_sum : Summable c :=
      ((hsum_prod.mul_left (L * σ_sq)).add
        (hγ_sq.mul_left ((1 + γBar * L) ^ 2 * σ_sq))).congr fun k ↦ by dsimp [c]; ring
    exact ae_robbins_siegmund_sq_dist hconv hmono hF_cont hx_adp hx_mem hγ_pos
      (fun k ↦ by dsimp [c]; have := hγ_pos k; have := hγHat_pos k; positivity) hc_sum
      (fun k ↦ by dsimp [d]; have := hγ_pos k; have := hγHat_pos k; positivity) hd_sum hz
      (fun k ↦ (memLp_two_ssegIter_sub hne hcomp hconv hlip hγHat_pos hγ_pos hi hx0 hz.mem
        k).integrable_norm_pow (by norm_num))
      (fun k ↦ sseg_condExp_sq_dist_le hne hclosed hconv hlip hγHat_pos hγ_pos hγHat_le hi hx0
        hunb hz.mem k)
  let S : Set E := {z : E | IsMintyVIPSol X F z}
  obtain ⟨xStar, hxStar⟩ := hSol
  have : Nonempty ↥S := ⟨⟨xStar, hxStar⟩⟩
  let zSeq : ℕ → ↥S := TopologicalSpace.denseSeq ↥S
  have hdense : DenseRange zSeq := TopologicalSpace.denseRange_denseSeq ↥S
  filter_upwards [ae_all_iff.mpr fun m ↦ (hRS_for_sol (zSeq m).1 (zSeq m).2).1,
    (hRS_for_sol (zSeq 0).1 (zSeq 0).2).2] with ω hω_norms hω_sum0
  obtain ⟨_, hv0_nn, hv0⟩ := hω_norms 0
  obtain ⟨R, hbound_R⟩ := exists_norm_sub_le_of_tendsto_sq hv0_nn hv0
  have hK_comp : IsCompact (X ∩ Metric.closedBall (zSeq 0).1 R) :=
    (isCompact_closedBall (zSeq 0).1 R).inter_left hclosed
  have hx_K : ∀ k, x k ω ∈ X ∩ Metric.closedBall (zSeq 0).1 R := fun k ↦
    ⟨hx_mem k ω, Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hbound_R k)⟩
  exact exists_mintySol_tendsto_of_compact_and_dense_norms hconv hK_comp Set.inter_subset_left
    hmono hF_cont hqstrict hdense hγ_pos hγ_not_sum hx_K hω_sum0 hω_norms

/-- Almost-sure last-iterate convergence of same-sample stochastic extragradient (`S-SEG`) on a
nonempty closed convex subset `X` of `EuclideanSpace ℝ (Fin d)` under mean monotonicity, uniform
sample `L`-Lipschitzness, conditional unbiasedness, quasi-strict monotonicity, and positive
deterministic step sizes satisfying `¬ Summable γ`, `Summable (γHat ^ 2)`, and
`Summable (γ ^ 2)`. -/
theorem sseg_almost_sure_quasi_strict_monotone_euclidean
    {d n : ℕ} [NeZero n] {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F_samp : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hF_eq : F = meanOperator F_samp) (hSol : ∃ xStar, IsMintyVIPSol X F xStar)
    (hmono : GameTheory.IsMonotoneOperatorOn X F) (hlip : IsUniformLipschitzOn X L F_samp)
    (hqstrict : IsQuasiStrictlyMonotoneOn X F) {γHat γ : ℕ → ℝ}
    (hγHat_pos : ∀ k, 0 < γHat k) (hγ_pos : ∀ k, 0 < γ k) (hγ_not_sum : ¬ Summable γ)
    (hγHat_sq : Summable (fun k ↦ (γHat k) ^ 2)) (hγ_sq : Summable (fun k ↦ (γ k) ^ 2))
    {iSeq : ℕ → Ω → Fin n} (hi : ∀ k, Measurable[ℱ (k + 1)] (iSeq k))
    {x0 : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γHat γ iSeq iSeq (fun _ ↦ x0)) iSeq) :
    ∀ᵐ ω ∂μ, ∃ xInf : EuclideanSpace ℝ (Fin d), IsMintyVIPSol X F xInf ∧
      Tendsto (fun k ↦ segIter X hne hclosed.isComplete hconv F_samp γHat γ iSeq iSeq
        (fun _ ↦ x0) k ω) atTop (𝓝 xInf) :=
  sseg_almost_sure_quasi_strict_monotone hne hclosed hconv hF_eq hSol hmono hlip hqstrict
    hγHat_pos hγ_pos hγ_not_sum hγHat_sq hγ_sq hi hx0 hunb

end SameSampleQuasiStrict

/-! ### Independent-Sample SEG Last-Iterate Convergence on Compact Domains -/

section IndependentSampleCompactQuasiStrict

private lemma iseg_compact_pointwise_sq_dist_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω ι : Type*}
    {X : Set E} (hne : X.Nonempty) (hX_compact : IsCompact X) (hconv : Convex ℝ X)
    {F : E → E} {L : ℝ} (hlip : IsLipschitzOn X L F)
    (F_samp : ι → E → E) {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k)
    (iSeq iHatSeq : ℕ → Ω → ι) {x0 : E} (hx0 : x0 ∈ X)
    {z : E} (hz : z ∈ X) (k : ℕ) (ω : Ω) :
    let x := segIter X hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    let D := Metric.diam X
    let M_F := L * D + ‖F z‖
    ‖x (k + 1) ω - z‖ ^ 2 ≤
      ‖x k ω - z‖ ^ 2 - 2 * γ k * inner ℝ (F (x k ω)) (x k ω - z) -
        2 * γ k * inner ℝ (F_samp (iHatSeq k ω) (xHat k ω) - F (xHat k ω)) (xHat k ω - z) +
        (γ k) ^ 2 * (3 * L ^ 2 * D ^ 2 + (L * D + M_F) ^ 2) +
        3 * (γ k) ^ 2 * ‖F (x k ω) - F_samp (iSeq k ω) (x k ω)‖ ^ 2 +
        3 * (γ k) ^ 2 * ‖F (xHat k ω) - F_samp (iHatSeq k ω) (xHat k ω)‖ ^ 2 := by
  intro x xHat D M_F
  have hcomp : IsComplete X := hX_compact.isComplete
  let xk := x k ω
  let xhat := xHat k ω
  let xnext := x (k + 1) ω
  let G := F_samp (iSeq k ω) xk
  let Ghat := F_samp (iHatSeq k ω) xhat
  have hL_pos : 0 < L := hlip.pos
  have hγk : 0 < γ k := hγ_pos k
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hbdd : Bornology.IsBounded X := hX_compact.isBounded
  have hxk_mem : xk ∈ X :=
    segIter_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq (x0 := fun _ ↦ x0) (ω := ω) hx0 k
  have hxhat_mem : xhat ∈ X :=
    segExtrap_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) k ω
  have hdiam_le : ∀ a ∈ X, ∀ b ∈ X, ‖a - b‖ ≤ D := fun a ha b hb ↦ by
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hbdd ha hb
  have hFxhat_le : ‖F xhat‖ ≤ M_F := by
    have htri : ‖F xhat‖ ≤ ‖F xhat - F z‖ + ‖F z‖ := norm_le_norm_sub_add (F xhat) (F z)
    have h1 : ‖F xhat - F z‖ ≤ L * ‖xhat - z‖ := hlip.norm_sub_le hxhat_mem hz
    have h2 : L * ‖xhat - z‖ ≤ L * D :=
      mul_le_mul_of_nonneg_left (hdiam_le xhat hxhat_mem z hz) hL_pos.le
    dsimp only [M_F]
    linarith
  have hkey := segIter_first_key_bound hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) k ω hz
  have hkey2 :
      ‖xnext - z‖ ^ 2 ≤
        ‖xk - z‖ ^ 2 - ‖xnext - xhat‖ ^ 2 - ‖xhat - xk‖ ^ 2 +
          2 * γ k * inner ℝ (G - Ghat) (xnext - xhat) -
          2 * γ k * inner ℝ Ghat (xhat - z) := by
    have hsmul : γ k • G - γ k • Ghat = γ k • (G - Ghat) := (smul_sub (γ k) G Ghat).symm
    change 0 ≤ (1 / 2 : ℝ) * (‖z - xk‖ ^ 2 - ‖z - xnext‖ ^ 2) -
      (1 / 2 : ℝ) * ‖xnext - xhat‖ ^ 2 - (1 / 2 : ℝ) * ‖xhat - xk‖ ^ 2 +
      inner ℝ (γ k • G - γ k • Ghat) (xnext - xhat) - γ k * inner ℝ Ghat (xhat - z) at hkey
    rw [norm_sub_rev z xk, norm_sub_rev z xnext, hsmul, real_inner_smul_left] at hkey
    linarith
  have hterm1 :
      2 * γ k * inner ℝ (G - Ghat) (xnext - xhat) ≤
        (γ k) ^ 2 * ‖G - Ghat‖ ^ 2 + ‖xnext - xhat‖ ^ 2 := by
    have hin : inner ℝ (G - Ghat) (xnext - xhat) ≤ ‖G - Ghat‖ * ‖xnext - xhat‖ :=
      real_inner_le_norm _ _
    have h1 : 2 * γ k * inner ℝ (G - Ghat) (xnext - xhat) ≤
        2 * (γ k * ‖G - Ghat‖) * ‖xnext - xhat‖ := by
      have h2γ : 0 ≤ 2 * γ k := by positivity
      have := mul_le_mul_of_nonneg_left hin h2γ
      linarith
    nlinarith [sq_nonneg (γ k * ‖G - Ghat‖ - ‖xnext - xhat‖)]
  have hGGhat_sq :
      ‖G - Ghat‖ ^ 2 ≤
        3 * L ^ 2 * D ^ 2 + 3 * ‖F xk - G‖ ^ 2 + 3 * ‖F xhat - Ghat‖ ^ 2 := by
    have htri : ‖G - Ghat‖ ≤ ‖F xk - G‖ + ‖F xk - F xhat‖ + ‖F xhat - Ghat‖ := by
      have hsplit : G - Ghat = (G - F xk) + (F xk - F xhat) + (F xhat - Ghat) := by abel
      have h1 := norm_add_le ((G - F xk) + (F xk - F xhat)) (F xhat - Ghat)
      have h2 := norm_add_le (G - F xk) (F xk - F xhat)
      rw [← hsplit] at h1
      rw [norm_sub_rev G (F xk)] at h2
      linarith
    have hFdiff : ‖F xk - F xhat‖ ≤ L * D :=
      (hlip.norm_sub_le hxk_mem hxhat_mem).trans
        (mul_le_mul_of_nonneg_left (hdiam_le xk hxk_mem xhat hxhat_mem) hL_pos.le)
    have htri' : ‖G - Ghat‖ ≤ ‖F xk - G‖ + L * D + ‖F xhat - Ghat‖ := by linarith
    have h3 : (‖F xk - G‖ + L * D + ‖F xhat - Ghat‖) ^ 2 ≤
        3 * ‖F xk - G‖ ^ 2 + 3 * (L * D) ^ 2 + 3 * ‖F xhat - Ghat‖ ^ 2 := by
      nlinarith [sq_nonneg (‖F xk - G‖ - L * D),
        sq_nonneg (L * D - ‖F xhat - Ghat‖),
        sq_nonneg (‖F xhat - Ghat‖ - ‖F xk - G‖)]
    have hnn : 0 ≤ ‖F xk - G‖ + L * D + ‖F xhat - Ghat‖ := by positivity
    nlinarith [norm_nonneg (G - Ghat)]
  have hshift_inner :
      -2 * γ k * inner ℝ Ghat (xhat - z) ≤
        -2 * γ k * inner ℝ (F xk) (xk - z) -
          2 * γ k * inner ℝ (Ghat - F xhat) (xhat - z) +
          (γ k) ^ 2 * (L * D + M_F) ^ 2 + ‖xhat - xk‖ ^ 2 := by
    have hsplit_ghat :
        inner ℝ Ghat (xhat - z) =
          inner ℝ (Ghat - F xhat) (xhat - z) + inner ℝ (F xhat) (xhat - z) := by
      rw [← inner_add_left, sub_add_cancel]
    have hdiff_F :
        inner ℝ (F xk) (xk - z) - inner ℝ (F xhat) (xhat - z) =
          inner ℝ (F xk - F xhat) (xk - z) + inner ℝ (F xhat) (xk - xhat) := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    have hdiff_le :
        inner ℝ (F xk) (xk - z) - inner ℝ (F xhat) (xhat - z) ≤ (L * D + M_F) * ‖xhat - xk‖ := by
      rw [hdiff_F]
      have h1 : inner ℝ (F xk - F xhat) (xk - z) ≤ (L * D) * ‖xhat - xk‖ := by
        calc inner ℝ (F xk - F xhat) (xk - z)
            ≤ ‖F xk - F xhat‖ * ‖xk - z‖ := real_inner_le_norm _ _
          _ ≤ (L * ‖xk - xhat‖) * D :=
              mul_le_mul (hlip.norm_sub_le hxk_mem hxhat_mem) (hdiam_le xk hxk_mem z hz)
                (norm_nonneg _) (by positivity)
          _ = (L * D) * ‖xhat - xk‖ := by rw [norm_sub_rev xk xhat]; ring
      have h2 : inner ℝ (F xhat) (xk - xhat) ≤ M_F * ‖xhat - xk‖ := by
        calc inner ℝ (F xhat) (xk - xhat)
            ≤ ‖F xhat‖ * ‖xk - xhat‖ := real_inner_le_norm _ _
          _ ≤ M_F * ‖xhat - xk‖ := by
              rw [norm_sub_rev xk xhat]
              exact mul_le_mul_of_nonneg_right hFxhat_le (norm_nonneg _)
      linarith
    have h2γ_diff :
        2 * γ k * (inner ℝ (F xk) (xk - z) - inner ℝ (F xhat) (xhat - z)) ≤
          (γ k) ^ 2 * (L * D + M_F) ^ 2 + ‖xhat - xk‖ ^ 2 := by
      have h2γ : 0 ≤ 2 * γ k := by positivity
      have hm := mul_le_mul_of_nonneg_left hdiff_le h2γ
      nlinarith [sq_nonneg (γ k * (L * D + M_F) - ‖xhat - xk‖)]
    rw [hsplit_ghat]
    linarith
  have hmul_GGhat :
      (γ k) ^ 2 * ‖G - Ghat‖ ^ 2 ≤
        (γ k) ^ 2 * (3 * L ^ 2 * D ^ 2 + 3 * ‖F xk - G‖ ^ 2 + 3 * ‖F xhat - Ghat‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hGGhat_sq (sq_nonneg _)
  linarith

/-- One-step conditional squared-distance Robbins–Siegmund inequality for symmetric-step
independent-sample stochastic extragradient (`I-SEG`) on a nonempty compact convex set `X` under
mean `L`-Lipschitzness, update-step conditional unbiasedness, and uniformly bounded conditional
variance. -/
theorem iseg_compact_condExp_sq_dist_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hX_compact : IsCompact X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L σ : ℝ}
    (hF_meas : ∀ i, Measurable (F_samp i)) (hlip : IsLipschitzOn X L F)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) {x0 : E} (hx0 : x0 ∈ X)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap X hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasBoundedVariance μ ℱ F F_samp
      (segIter X hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq σ)
    (hvarHat : HasBoundedVariance μ ℱHat F F_samp
      (segExtrap X hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iHatSeq σ)
    {z : E} (hz : z ∈ X) (k : ℕ) :
    let x := segIter X hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    let D := Metric.diam X
    let M_F := L * D + ‖F z‖
    let C_noise := 3 * L ^ 2 * D ^ 2 + (L * D + M_F) ^ 2 + 6 * σ ^ 2
    μ[fun ω ↦ ‖x (k + 1) ω - z‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ ‖x k ω - z‖ ^ 2 - 2 * γ k * inner ℝ (F (x k ω)) (x k ω - z) +
        C_noise * (γ k) ^ 2 := by
  intro x D M_F C_noise
  let xHat := segExtrap X hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
  have hL_pos : 0 < L := hlip.pos
  have hγk : 0 < γ k := hγ_pos k
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hdiam_le : ∀ a ∈ X, ∀ b ∈ X, ‖a - b‖ ≤ D := fun a ha b hb ↦ by
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hX_compact.isBounded ha hb
  have hx_mem : ∀ m ω, x m ω ∈ X := fun m ω ↦
    segIter_mem hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq (x0 := fun _ ↦ x0) (ω := ω)
      hx0 m
  have hxHat_mem : ∀ m ω, xHat m ω ∈ X := fun m ω ↦
    segExtrap_mem hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0) m ω
  have hx_adp : StronglyAdapted ℱ x :=
    stronglyAdapted_segIter hle1 hle2 hne hX_compact.isComplete hconv hF_meas γ γ hi hiHat
      stronglyMeasurable_const
  have hxHat_adp : StronglyAdapted ℱHat xHat :=
    stronglyAdapted_segExtrap hle1 hle2 hne hX_compact.isComplete hconv hF_meas γ γ hi hiHat
      stronglyMeasurable_const
  have hFx_meas : StronglyMeasurable[ℱ k] (fun ω ↦ F (x k ω)) :=
    stronglyMeasurable_comp_continuousOn hlip.continuousOn (hx_adp k) (hx_mem k)
  have hFxHat_meas : StronglyMeasurable[ℱHat k] (fun ω ↦ F (xHat k ω)) :=
    stronglyMeasurable_comp_continuousOn hlip.continuousOn (hxHat_adp k) (hxHat_mem k)
  have hFx_le : ∀ ω, ‖F (x k ω)‖ ≤ M_F := fun ω ↦ by
    have h2 := mul_le_mul_of_nonneg_left (hdiam_le _ (hx_mem k ω) z hz) hL_pos.le
    dsimp only [M_F]
    linarith [norm_le_norm_sub_add (F (x k ω)) (F z), hlip.norm_sub_le (hx_mem k ω) hz]
  have hint_lhs : Integrable (fun ω ↦ ‖x (k + 1) ω - z‖ ^ 2) μ :=
    integrable_sq_dist_of_bounded (ℱ.le (k + 1)) (hx_adp (k + 1))
      fun ω ↦ hdiam_le _ (hx_mem (k + 1) ω) z hz
  let C_det : ℝ := (γ k) ^ 2 * (3 * L ^ 2 * D ^ 2 + (L * D + M_F) ^ 2)
  let T_det : Ω → ℝ := fun ω ↦
    ‖x k ω - z‖ ^ 2 - 2 * γ k * inner ℝ (F (x k ω)) (x k ω - z) + C_det
  have hT_det_meas : StronglyMeasurable[ℱ k] T_det :=
    ((((hx_adp k).sub stronglyMeasurable_const).norm.pow 2).sub
      ((hFx_meas.inner ((hx_adp k).sub stronglyMeasurable_const)).const_mul (2 * γ k))).add
      stronglyMeasurable_const
  have hint_T_det : Integrable T_det μ := by
    refine Integrable.of_bound (hT_det_meas.mono (ℱ.le k)).aestronglyMeasurable
      (D ^ 2 + 2 * γ k * (M_F * D) + C_det) (ae_of_all _ fun ω ↦ ?_)
    have hd := hdiam_le _ (hx_mem k ω) z hz
    have hsq : ‖x k ω - z‖ ^ 2 ≤ D ^ 2 := by nlinarith [norm_nonneg (x k ω - z)]
    have hin : |inner ℝ (F (x k ω)) (x k ω - z)| ≤ M_F * D :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hFx_le ω) hd (norm_nonneg _) (by positivity))
    have hC_nn : 0 ≤ C_det := by positivity
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [(abs_le.mp hin).2, sq_nonneg ‖x k ω - z‖],
      by nlinarith [(abs_le.mp hin).1]⟩
  let ΔHat : Ω → E := fun ω ↦ F_samp (iHatSeq k ω) (xHat k ω) - F (xHat k ω)
  have hint_ΔHat : Integrable ΔHat μ :=
    (hunbHat.integrable_sample k).sub (hunbHat.integrable_mean k)
  let U : Ω → ℝ := fun ω ↦ inner ℝ (xHat k ω - z) (ΔHat ω)
  have hint_U : Integrable U μ := by
    have hU_meas : AEStronglyMeasurable U μ :=
      (((hxHat_adp k).sub stronglyMeasurable_const).mono (ℱHat.le k)).aestronglyMeasurable.inner
        hint_ΔHat.aestronglyMeasurable
    refine ((hint_ΔHat.norm).const_mul D).mono' hU_meas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hdiam_le _ (hxHat_mem k ω) z hz) (norm_nonneg _))
  let T_mart : Ω → ℝ := fun ω ↦ -2 * γ k * U ω
  have hint_T_mart : Integrable T_mart μ := hint_U.const_mul (-2 * γ k)
  let V1 : Ω → ℝ := fun ω ↦ 3 * (γ k) ^ 2 * ‖F (x k ω) - F_samp (iSeq k ω) (x k ω)‖ ^ 2
  let V2 : Ω → ℝ := fun ω ↦ 3 * (γ k) ^ 2 * ‖F (xHat k ω) - F_samp (iHatSeq k ω) (xHat k ω)‖ ^ 2
  have hint_V1 : Integrable V1 μ := (hvar.integrable_sq k).const_mul _
  have hint_V2 : Integrable V2 μ := (hvarHat.integrable_sq k).const_mul _
  have hint_rhs : Integrable (fun ω ↦ T_det ω + T_mart ω + V1 ω + V2 ω) μ :=
    ((hint_T_det.add hint_T_mart).add hint_V1).add hint_V2
  have hmono_ce := condExp_mono (m := ℱ k) hint_lhs hint_rhs (ae_of_all _ fun ω ↦ by
    have hp := iseg_compact_pointwise_sq_dist_le hne hX_compact hconv hlip F_samp hγ_pos
      iSeq iHatSeq hx0 hz k ω
    have hcomm := real_inner_comm (xHat k ω - z) (F_samp (iHatSeq k ω) (xHat k ω) - F (xHat k ω))
    dsimp only [T_det, C_det, T_mart, U, ΔHat, x, xHat, D, M_F, V1, V2] at hp hcomm ⊢
    rw [hcomm] at hp
    linarith)
  have hce_T_det : μ[T_det | ℱ k] = T_det :=
    condExp_of_stronglyMeasurable (ℱ.le k) hT_det_meas hint_T_det
  have hce_U_Hat : μ[U | ℱHat k] =ᵐ[μ] 0 := by
    have hpull :
        μ[U | ℱHat k] =ᵐ[μ] fun ω ↦ inner ℝ (xHat k ω - z) (μ[ΔHat | ℱHat k] ω) :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
        ((hxHat_adp k).sub stronglyMeasurable_const) hint_U hint_ΔHat
    have hFxHat_ce : μ[fun ω ↦ F (xHat k ω) | ℱHat k] = fun ω ↦ F (xHat k ω) :=
      condExp_of_stronglyMeasurable (ℱHat.le k) hFxHat_meas (hunbHat.integrable_mean k)
    filter_upwards [hpull, condExp_sub (hunbHat.integrable_sample k)
      (hunbHat.integrable_mean k) (ℱHat k), hunbHat.condExp_ae_eq k] with ω hp hsub hun
    have hΔ0 : μ[ΔHat | ℱHat k] ω = 0 := by
      change μ[(fun ω' ↦ F_samp (iHatSeq k ω') (xHat k ω')) -
        (fun ω' ↦ F (xHat k ω')) | ℱHat k] ω = 0
      rw [hsub, Pi.sub_apply, hun, hFxHat_ce, sub_self]
    simp only [Pi.zero_apply]
    rw [hp, hΔ0, inner_zero_right]
  have hce_T_mart : μ[T_mart | ℱ k] =ᵐ[μ] 0 := by
    have hce_U := condExp_tower_zero_of_condExp_zero (hle1 k) (ℱHat.le k) hce_U_Hat
    have heq : T_mart = (-2 * γ k) • U := by ext ω; simp [T_mart, smul_eq_mul]
    rw [heq]
    filter_upwards [condExp_smul (-2 * γ k) U (ℱ k), hce_U] with ω hsm hu
    simp only [Pi.smul_apply, smul_eq_mul] at hsm
    simp only [Pi.zero_apply] at hu ⊢
    rw [hsm, hu, mul_zero]
  have hce_V1 : μ[V1 | ℱ k] ≤ᵐ[μ] fun _ ↦ 3 * (γ k) ^ 2 * σ ^ 2 :=
    condExp_const_mul_le_const (by positivity) (hvar.condExp_le k)
  have hce_V2 : μ[V2 | ℱ k] ≤ᵐ[μ] fun _ ↦ 3 * (γ k) ^ 2 * σ ^ 2 :=
    condExp_const_mul_le_const (by positivity)
      (condExp_tower_const_le (hle1 k) (ℱHat.le k) (hvarHat.condExp_le k))
  have hs1 := condExp_add ((hint_T_det.add hint_T_mart).add hint_V1) hint_V2 (ℱ k)
  have hs2 := condExp_add (hint_T_det.add hint_T_mart) hint_V1 (ℱ k)
  have hs3 := condExp_add hint_T_det hint_T_mart (ℱ k)
  filter_upwards [hmono_ce, hs1, hs2, hs3, hce_T_mart, hce_V1, hce_V2] with
    ω hm h1 h2 h3 hmart hv1 hv2
  have hsum_eq :
      μ[fun ω' ↦ T_det ω' + T_mart ω' + V1 ω' + V2 ω' | ℱ k] ω =
        T_det ω + μ[T_mart | ℱ k] ω + μ[V1 | ℱ k] ω + μ[V2 | ℱ k] ω := by
    change μ[((T_det + T_mart) + V1) + V2 | ℱ k] ω = _
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.add_apply, hce_T_det]
  have hm' := hm.trans_eq hsum_eq
  have hmart0 : μ[T_mart | ℱ k] ω = 0 := hmart
  dsimp only [T_det, C_det, C_noise] at hm' ⊢
  linarith

/-- Almost-sure last-iterate convergence of symmetric-step independent-sample stochastic
extragradient (`I-SEG`) on a nonempty compact convex subset `X` of a second-countable real Hilbert
space `E` under mean monotonicity, mean `L`-Lipschitzness, update-step conditional unbiasedness,
uniformly bounded conditional variance, quasi-strict monotonicity, and positive deterministic step
sizes satisfying `¬ Summable γ` and `Summable (γ ^ 2)`. -/
theorem iseg_almost_sure_quasi_strict_monotone_compact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hX_compact : IsCompact X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L σ : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hSol : ∃ xStar, IsMintyVIPSol X F xStar) (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hlip : IsLipschitzOn X L F) (hqstrict : IsQuasiStrictlyMonotoneOn X F)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_not_sum : ¬ Summable γ)
    (hγ_sq : Summable (fun k ↦ (γ k) ^ 2)) {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) {x0 : E} (hx0 : x0 ∈ X)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap X hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasBoundedVariance μ ℱ F F_samp
      (segIter X hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq σ)
    (hvarHat : HasBoundedVariance μ ℱHat F F_samp
      (segExtrap X hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iHatSeq σ) :
    ∀ᵐ ω ∂μ, ∃ xInf : E, IsMintyVIPSol X F xInf ∧
      Tendsto (fun k ↦ segIter X hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq
        (fun _ ↦ x0) k ω) atTop (𝓝 xInf) := by
  have hcomp : IsComplete X := hX_compact.isComplete
  let x := segIter X hne hcomp hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
  have hx_mem : ∀ k ω, x k ω ∈ X := fun k ω ↦
    segIter_mem hne hcomp hconv F_samp γ γ iSeq iHatSeq (x0 := fun _ ↦ x0) (ω := ω) hx0 k
  have hF_cont : ContinuousOn F X := hlip.continuousOn
  have hbdd : Bornology.IsBounded X := hX_compact.isBounded
  let D := Metric.diam X
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hL_pos : 0 < L := hlip.pos
  have hx_adp : StronglyAdapted ℱ x :=
    stronglyAdapted_segIter hle1 hle2 hne hcomp hconv hF_meas γ γ hi hiHat stronglyMeasurable_const
  have hRS_for_sol : ∀ z : E, IsMintyVIPSol X F z →
      (∀ᵐ ω ∂μ, ∃ v ≥ 0, Tendsto (fun k ↦ ‖x k ω - z‖ ^ 2) atTop (𝓝 v)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k ↦ 2 * γ k * inner ℝ (F (x k ω)) (x k ω - z))) := by
    intro z hz
    let M_F := L * D + ‖F z‖
    let C_noise := 3 * L ^ 2 * D ^ 2 + (L * D + M_F) ^ 2 + 6 * σ ^ 2
    have hC_nn : 0 ≤ C_noise := by positivity
    exact ae_robbins_siegmund_sq_dist hconv hmono hF_cont hx_adp hx_mem hγ_pos
      (fun _ ↦ by positivity) (hγ_sq.mul_left C_noise)
      (fun _ ↦ le_rfl) summable_zero hz
      (fun k ↦ integrable_sq_dist_of_bounded (ℱ.le k) (hx_adp k) fun ω ↦ by
        simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hbdd (hx_mem k ω) hz.mem)
      (fun k ↦ by
        filter_upwards [iseg_compact_condExp_sq_dist_le hle1 hle2 hne hX_compact hconv hF_meas
          hlip hγ_pos hi hiHat hx0 hunbHat hvar hvarHat hz.mem k] with ω hω
        simpa only [add_zero, one_mul] using hω)
  let S : Set E := {z : E | IsMintyVIPSol X F z}
  obtain ⟨xStar, hxStar⟩ := hSol
  have : Nonempty ↥S := ⟨⟨xStar, hxStar⟩⟩
  let zSeq : ℕ → ↥S := TopologicalSpace.denseSeq ↥S
  have hdense : DenseRange zSeq := TopologicalSpace.denseRange_denseSeq ↥S
  filter_upwards [ae_all_iff.mpr fun m ↦ (hRS_for_sol (zSeq m).1 (zSeq m).2).1,
    (hRS_for_sol (zSeq 0).1 (zSeq 0).2).2] with ω hω_norms hω_sum0
  exact exists_mintySol_tendsto_of_compact_and_dense_norms hconv hX_compact Subset.rfl
    hmono hF_cont hqstrict hdense hγ_pos hγ_not_sum (fun k ↦ hx_mem k ω) hω_sum0 hω_norms

/-- Specialization of `iseg_almost_sure_quasi_strict_monotone_compact` to
`EuclideanSpace ℝ (Fin d)`, where existence of a Minty variational inequality solution on the
nonempty compact convex domain `X` is established automatically via Hartman–Stampacchia. -/
theorem iseg_almost_sure_quasi_strict_monotone_compact_euclidean
    {d : ℕ} {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set (EuclideanSpace ℝ (Fin d))} (hne : X.Nonempty) (hX_compact : IsCompact X)
    (hconv : Convex ℝ X) {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F_samp : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L σ : ℝ}
    (hF_meas : ∀ i, Measurable (F_samp i)) (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hlip : IsLipschitzOn X L F) (hqstrict : IsQuasiStrictlyMonotoneOn X F)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_not_sum : ¬ Summable γ)
    (hγ_sq : Summable (fun k ↦ (γ k) ^ 2)) {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    {x0 : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ X)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap X hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasBoundedVariance μ ℱ F F_samp
      (segIter X hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq σ)
    (hvarHat : HasBoundedVariance μ ℱHat F F_samp
      (segExtrap X hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iHatSeq σ) :
    ∀ᵐ ω ∂μ, ∃ xInf : EuclideanSpace ℝ (Fin d), IsMintyVIPSol X F xInf ∧
      Tendsto (fun k ↦ segIter X hne hX_compact.isComplete hconv F_samp γ γ iSeq iHatSeq
        (fun _ ↦ x0) k ω) atTop (𝓝 xInf) := by
  obtain ⟨xStar, hxStar_vi⟩ :=
    GameTheory.exists_isVariationalInequalitySol_of_compact_convex hne hX_compact hconv
      hlip.continuousOn
  have hSol : ∃ xStar, IsMintyVIPSol X F xStar :=
    ⟨xStar, (isMintyVIPSol_iff_isVariationalInequalitySol hconv hmono hlip.continuousOn).mpr
      hxStar_vi⟩
  exact iseg_almost_sure_quasi_strict_monotone_compact hle1 hle2 hne hX_compact hconv hF_meas hSol
    hmono hlip hqstrict hγ_pos hγ_not_sum hγ_sq hi hiHat hx0 hunbHat hvar hvarHat

end IndependentSampleCompactQuasiStrict

end Papers.arxiv_2608_06182
