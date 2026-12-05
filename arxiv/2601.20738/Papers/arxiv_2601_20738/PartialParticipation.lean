module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawit Kiros Redie, Reza Arablouei, Stefan
   Werner, "SA-PEF: Step-Ahead Partial Error Feedback for Efficient Federated Learning",
   arXiv:2601.20738 (v1), https://arxiv.org/abs/2601.20738. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20738.MomentsAndResiduals
public import Mathlib.Data.Finset.Powerset

import Mathlib.Logic.Equiv.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Partial Client Participation Dynamics, Virtual Iterates, and Residual Recursion for SA-PEF

Uniform without-replacement client subsampling, partial-participation (PP) SA-PEF dynamics, active
unbiasedness, virtual-iterate identities, active compression second moments, PP residual recursion,
and stalling vs. step-ahead contraction from `arXiv:2601.20738v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_20738.IsUniformClientSample`,
  `Papers.arxiv_2601_20738.exists_isUniformClientSample`.
* `Papers.arxiv_2601_20738.virtualIterate_ppNextGlobalModel_sub_eq`,
  `Papers.arxiv_2601_20738.ppScaledVirtualIterate_ppNextGlobalModel_sub_eq`,
  `Papers.arxiv_2601_20738.virtualIterate_ppNormNextGlobalModel_sub_eq`.
* `Papers.arxiv_2601_20738.integral_norm_subset_avg_comp_sq_le`,
  `Papers.arxiv_2601_20738.subset_avg_comp_second_moment_le`,
  `Papers.arxiv_2601_20738.pp_residual_energy_recursion_le`,
  `Papers.arxiv_2601_20738.ppRhoFactor_lt_zero_alpha`.

## Source correspondence

From `iclr2026_conference.tex` (`arXiv:2601.20738v1`):
* Appendix A.3, lines 1451–1488: PP dynamics,
  `virtualIterate_ppNextGlobalModel_sub_eq`, `ppScaledVirtualIterate_ppNextGlobalModel_sub_eq`,
  `virtualIterate_ppNormNextGlobalModel_sub_eq`.
* Appendix A.3, lines 1490–1496: `compSecondMomentFactor`,
  `integral_norm_subset_avg_comp_sq_le`, `subset_avg_comp_second_moment_le`.
* Appendix A.3, lines 1521–1533, 1590–1594:
  `ppRhoFactor`, `pp_residual_energy_recursion_le`, `one_le_ppRhoFactor_zero_alpha`,
  `ppRhoFactor_lt_zero_alpha`, `ppRhoFactor_optAlpha_le`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for paper-wide notes).
-/

public section
noncomputable section
open Filter Finset MeasureTheory Metric Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2601_20738

private lemma integrable_finset_sum_pp {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    convert (hg a (mem_cons_self a s)).add (ih fun i hi ↦ hg i (mem_cons_of_mem hi)) using 1
    ext ω; exact sum_cons ha
private lemma integral_finset_sum_pp {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂μ = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have h2 : ∀ i ∈ s, Integrable (g i) μ := fun i hi ↦ hg i (mem_cons_of_mem hi)
    simp_rw [sum_cons ha]
    rw [integral_add (hg a (mem_cons_self a s)) (integrable_finset_sum_pp s h2), ih h2]

/-! ### Section 1: Combinatorial Identities for Uniform Subsets of `Fin K` -/
section Combinatorics
private lemma card_powersetCard_fin (K m : ℕ) :
    ((Finset.univ : Finset (Fin K)).powersetCard m).card = Nat.choose K m := by
  rw [card_powersetCard, card_univ, Fintype.card_fin]
private lemma card_filter_mem_powersetCard_eq {K m : ℕ} (k₁ k₂ : Fin K) :
    (((Finset.univ : Finset (Fin K)).powersetCard m).filter (k₁ ∈ ·)).card =
      (((Finset.univ : Finset (Fin K)).powersetCard m).filter (k₂ ∈ ·)).card := by
  let σ : Fin K ≃ Fin K := Equiv.swap k₁ k₂
  refine Finset.card_bij (fun S _ ↦ S.map σ.toEmbedding) (fun S hS ↦ by
    rw [mem_filter, mem_powersetCard] at hS ⊢; exact ⟨⟨subset_univ _, by rw [card_map, hS.1.2]⟩,
      Finset.mem_map.mpr ⟨k₁, hS.2, Equiv.swap_apply_left k₁ k₂⟩⟩)
    (fun _ _ _ _ hEq ↦ map_injective σ.toEmbedding hEq) fun T hT ↦ ?_
  rw [mem_filter, mem_powersetCard] at hT
  refine ⟨T.map σ.toEmbedding, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
    by rw [card_map, hT.1.2]⟩, Finset.mem_map.mpr ⟨k₂, hT.2, Equiv.swap_apply_right k₁ k₂⟩⟩, ?_⟩
  ext x; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, σ]
  exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa [Equiv.swap_apply_self] using hz,
    fun hx ↦ ⟨Equiv.swap k₁ k₂ x, ⟨x, hx, rfl⟩, Equiv.swap_apply_self k₁ k₂ x⟩⟩
/-- Double-counting identity for $m$-subsets of `Fin K` containing a fixed client $k$. -/
theorem card_filter_mem_powersetCard_mul_eq {K m : ℕ} (k : Fin K) :
    (((Finset.univ : Finset (Fin K)).powersetCard m).filter (k ∈ ·)).card * K =
      Nat.choose K m * m := by
  let P := (Finset.univ : Finset (Fin K)).powersetCard m
  have h1 : ∑ j : Fin K, (P.filter (j ∈ ·)).card = (P.filter (k ∈ ·)).card * K := by
    rw [sum_congr rfl fun j _ ↦ card_filter_mem_powersetCard_eq (m := m) j k, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  have h2 : ∑ j : Fin K, (P.filter (j ∈ ·)).card = Nat.choose K m * m := by
    simp_rw [card_filter]; rw [sum_comm, sum_congr rfl fun S (hS : S ∈ P) ↦ by
      rw [sum_ite_mem, Finset.univ_inter, ← card_eq_sum_ones, (mem_powersetCard.mp hS).2]]
    simp [sum_const, smul_eq_mul, P]
  exact h1.symm.trans h2
/-- Uniform $m$-subset inclusion probability equals $m / K$ for $1 \le m \le K$. -/
theorem inv_choose_mul_sum_ite_mem_eq {K m : ℕ} (hm : 1 ≤ m) (hmK : m ≤ K) (k : Fin K) :
    ((Nat.choose K m : ℝ)⁻¹) *
      (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard m, if k ∈ S then (1 : ℝ) else 0) =
      (m : ℝ) / (K : ℝ) := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le Nat.zero_lt_one (hm.trans hmK)).ne'
  have hC : (Nat.choose K m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmK).ne'
  have hnat : ((((Finset.univ : Finset (Fin K)).powersetCard m).filter (k ∈ ·)).card : ℝ) * K =
      (Nat.choose K m : ℝ) * m := by exact_mod_cast card_filter_mem_powersetCard_mul_eq (m := m) k
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; field_simp [hK, hC]; linarith
/-- Uniform subset averaging of $\frac{1}{m}\sum_{k \in S} v_k$ recovers $\frac{1}{K}\sum_k v_k$. -/
theorem inv_choose_smul_sum_avg_subset_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {K m : ℕ}
    (hm : 1 ≤ m) (hmK : m ≤ K) (v : Fin K → E) :
    ((Nat.choose K m : ℝ)⁻¹) •
      ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard m, (m : ℝ)⁻¹ • ∑ k ∈ S, v k =
      (K : ℝ)⁻¹ • ∑ k : Fin K, v k := by
  let P := (Finset.univ : Finset (Fin K)).powersetCard m
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  rw [sum_congr rfl fun S (_ : S ∈ P) ↦ by
    rw [show (∑ k ∈ S, v k) = ∑ k : Fin K, (if k ∈ S then (1 : ℝ) else 0) • v k by
      simp_rw [show ∀ k : Fin K, (if k ∈ S then (1 : ℝ) else 0) • v k = if k ∈ S then v k else 0
        from fun _ ↦ by split_ifs <;> simp, sum_ite_mem, Finset.univ_inter]]]
  simp_rw [smul_sum, smul_smul]; rw [sum_comm]; refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_smul]; congr 1
  rw [show (∑ x ∈ P, (Nat.choose K m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * if k ∈ x then 1 else 0)) =
      (m : ℝ)⁻¹ * (((Nat.choose K m : ℝ)⁻¹) * ∑ x ∈ P, if k ∈ x then (1 : ℝ) else 0) by
    simp_rw [← mul_sum]; ring, inv_choose_mul_sum_ite_mem_eq hm hmK k]; field_simp [hm0]
end Combinatorics

/-! ### Section 2: Filtration-Adapted Uniform Client Sampling & Canonical Existence -/
section UniformSampling
/-- Filtration-adapted uniform without-replacement client sampling of $m$ out of $K$ clients. -/
def IsUniformClientSample {Ω : Type*} {mΩ : MeasurableSpace Ω} {K : ℕ} (m : ℕ)
    (m_alg m_next : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (M : Ω → Finset (Fin K)) : Prop :=
  1 ≤ m ∧ m ≤ K ∧ (∀ ω : Ω, (M ω).card = m) ∧
  (∀ S : Finset (Fin K), MeasurableSet[m_next] {ω | M ω = S}) ∧
  (∀ S ∈ (Finset.univ : Finset (Fin K)).powersetCard m, ∀ Z : Ω → ℝ, StronglyMeasurable[m_alg] Z →
    Integrable Z μ → ∫ ω, (if M ω = S then Z ω else 0) ∂μ = ((Nat.choose K m : ℝ)⁻¹) * ∫ ω, Z ω ∂μ)
theorem isUniformClientSample_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {K m : ℕ}
    (m_alg m_next : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (M : Ω → Finset (Fin K)) :
    IsUniformClientSample m m_alg m_next μ M = (1 ≤ m ∧ m ≤ K ∧ (∀ ω : Ω, (M ω).card = m) ∧
      (∀ S : Finset (Fin K), MeasurableSet[m_next] {ω | M ω = S}) ∧
      (∀ S ∈ (Finset.univ : Finset (Fin K)).powersetCard m, ∀ Z : Ω → ℝ,
        StronglyMeasurable[m_alg] Z → Integrable Z μ →
        ∫ ω, (if M ω = S then Z ω else 0) ∂μ = ((Nat.choose K m : ℝ)⁻¹) * ∫ ω, Z ω ∂μ)) := by rfl
@[simp, grind =] theorem isUniformClientSample_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {K m : ℕ}
    {m_alg m_next : MeasurableSpace Ω} {μ : @Measure Ω mΩ} {M : Ω → Finset (Fin K)} :
    IsUniformClientSample m m_alg m_next μ M ↔ 1 ≤ m ∧ m ≤ K ∧ (∀ ω : Ω, (M ω).card = m) ∧
      (∀ S : Finset (Fin K), MeasurableSet[m_next] {ω | M ω = S}) ∧
      (∀ S ∈ (Finset.univ : Finset (Fin K)).powersetCard m, ∀ Z : Ω → ℝ,
        StronglyMeasurable[m_alg] Z → Integrable Z μ →
        ∫ ω, (if M ω = S then Z ω else 0) ∂μ = ((Nat.choose K m : ℝ)⁻¹) * ∫ ω, Z ω ∂μ) := by rfl

namespace IsUniformClientSample
/-- Antitone monotonicity in `m_alg` and covariant monotonicity in `m_next`. -/
theorem mono {Ω : Type*} {m_alg m_next m_alg' m_next' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {K m : ℕ} {μ : Measure Ω} {M : Ω → Finset (Fin K)}
    (h : IsUniformClientSample m m_alg m_next μ M) (halg : m_alg' ≤ m_alg)
    (hnext : m_next ≤ m_next') : IsUniformClientSample m m_alg' m_next' μ M :=
  ⟨h.1, h.2.1, h.2.2.1, fun S ↦ hnext _ (h.2.2.2.1 S),
    fun S hS Z hZm hZi ↦ h.2.2.2.2 S hS Z (hZm.mono halg) hZi⟩
variable {Ω : Type*} {m_alg m_next : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {K m : ℕ}
  {μ : Measure Ω} {M : Ω → Finset (Fin K)}
/-- Positivity of total client count $K > 0$ under `IsUniformClientSample`. -/
theorem total_pos (h : IsUniformClientSample m m_alg m_next μ M) : 0 < K :=
  lt_of_lt_of_le Nat.zero_lt_one (h.1.trans h.2.1)
private lemma mem_powersetCard_univ (h : IsUniformClientSample m m_alg m_next μ M) (ω : Ω) :
    M ω ∈ (Finset.univ : Finset (Fin K)).powersetCard m :=
  Finset.mem_powersetCard.mpr ⟨subset_univ _, h.2.2.1 ω⟩
private lemma eval_eq_sum_indicator {α : Type*} [AddCommMonoid α]
    (h : IsUniformClientSample m m_alg m_next μ M) (V : Finset (Fin K) → Ω → α) (ω : Ω) :
    V (M ω) ω = ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard m,
      {ω' | M ω' = S}.indicator (V S) ω := by
  rw [sum_eq_single (M ω) (fun S _ hne ↦ Set.indicator_of_notMem hne.symm _)
    (fun hno ↦ absurd (h.mem_powersetCard_univ ω) hno), Set.indicator_of_mem rfl]
/-- Strong `m_next`-measurability of $\omega \mapsto V(M(\omega), \omega)$. -/
theorem stronglyMeasurable_eval {E : Type*} [NormedAddCommGroup E]
    (h : IsUniformClientSample m m_alg m_next μ M) {V : Finset (Fin K) → Ω → E}
    (hV : ∀ S ∈ (Finset.univ : Finset (Fin K)).powersetCard m, StronglyMeasurable[m_next] (V S)) :
    StronglyMeasurable[m_next] (fun ω ↦ V (M ω) ω) := by
  rw [show (fun ω ↦ V (M ω) ω) = ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard m,
    {ω' | M ω' = S}.indicator (V S) by ext ω; rw [h.eval_eq_sum_indicator V ω, Finset.sum_apply]]
  exact stronglyMeasurable_sum _ fun S hS ↦ (hV S hS).indicator (h.2.2.2.1 S)
/-- $L^2(\mu; E)$ membership of $\omega \mapsto V(M(\omega), \omega)$ whenever `m_next ≤ mΩ`. -/
theorem memLp_eval {E : Type*} [NormedAddCommGroup E] (h : IsUniformClientSample m m_alg m_next μ M)
    (hm_next : m_next ≤ mΩ) {V : Finset (Fin K) → Ω → E}
    (hV : ∀ S ∈ (Finset.univ : Finset (Fin K)).powersetCard m, MemLp (V S) 2 μ) :
    MemLp (fun ω ↦ V (M ω) ω) 2 μ := by
  convert memLp_finsetSum ((Finset.univ : Finset (Fin K)).powersetCard m) (fun S hS ↦
    MemLp.indicator (hm_next _ (h.2.2.2.1 S)).nullMeasurableSet (hV S hS)) using 1
  ext ω; exact h.eval_eq_sum_indicator V ω
/-- Integrability of $\omega \mapsto Z(M(\omega), \omega)$ whenever `m_next ≤ mΩ`. -/
theorem integrable_eval (h : IsUniformClientSample m m_alg m_next μ M) (hm_next : m_next ≤ mΩ)
    {Z : Finset (Fin K) → Ω → ℝ}
    (hZ : ∀ S ∈ (Finset.univ : Finset (Fin K)).powersetCard m, Integrable (Z S) μ) :
    Integrable (fun ω ↦ Z (M ω) ω) μ := by
  convert integrable_finset_sum_pp ((Finset.univ : Finset (Fin K)).powersetCard m) (fun S hS ↦
    (hZ S hS).indicator (hm_next _ (h.2.2.2.1 S))) using 1
  ext ω; exact h.eval_eq_sum_indicator Z ω
/-- Expectation-decoupling identity for $\int Z(M(\omega), \omega)\,d\mu$. -/
theorem integral_eval_eq (h : IsUniformClientSample m m_alg m_next μ M) (hm_next : m_next ≤ mΩ)
    {Z : Finset (Fin K) → Ω → ℝ}
    (hZ_m : ∀ S ∈ (Finset.univ : Finset (Fin K)).powersetCard m, StronglyMeasurable[m_alg] (Z S))
    (hZ_i : ∀ S ∈ (Finset.univ : Finset (Fin K)).powersetCard m, Integrable (Z S) μ) :
    ∫ ω, Z (M ω) ω ∂μ = ((Nat.choose K m : ℝ)⁻¹) *
      ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard m, ∫ ω, Z S ω ∂μ := by
  let P := (Finset.univ : Finset (Fin K)).powersetCard m; simp_rw [h.eval_eq_sum_indicator Z]
  rw [integral_finset_sum_pp P (fun S hS ↦ (hZ_i S hS).indicator (hm_next _ (h.2.2.2.1 S))),
    mul_sum]; refine sum_congr rfl fun S hS ↦ ?_
  rw [show {ω' | M ω' = S}.indicator (Z S) = fun ω ↦ if M ω = S then Z S ω else 0 by
    ext ω; exact Set.indicator_apply _ _ _, h.2.2.2.2 S hS (Z S) (hZ_m S hS) (hZ_i S hS)]
end IsUniformClientSample

/-- Subtype of $m$-element client subsets of `Fin K`. -/
abbrev UniformClientSubset (K m : ℕ) : Type :=
  {S : Finset (Fin K) // S ∈ (Finset.univ : Finset (Fin K)).powersetCard m}
private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [sum_cons ha, ih]
/-- Product measure coupling $\mu$ on $\Omega$ with the uniform distribution on $m$-subsets. -/
def uniformSampleProductMeasure {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (m : ℕ) (μ : Measure Ω) :
    Measure (Ω × UniformClientSubset K m) :=
  ((Nat.choose K m : ℝ≥0∞)⁻¹) • ∑ s : UniformClientSubset K m, μ.map (fun ω ↦ (ω, s))
theorem uniformSampleProductMeasure_def {Ω : Type*} [MeasurableSpace Ω] {K m : ℕ} (μ : Measure Ω) :
    uniformSampleProductMeasure (K := K) m μ =
      ((Nat.choose K m : ℝ≥0∞)⁻¹) • ∑ s : UniformClientSubset K m, μ.map (fun ω ↦ (ω, s)) := by rfl
@[simp, grind =] theorem uniformSampleProductMeasure_apply {Ω : Type*} [MeasurableSpace Ω] {K m : ℕ}
    (μ : Measure Ω) {A : Set (Ω × UniformClientSubset K m)} (hA : MeasurableSet A) :
    uniformSampleProductMeasure (K := K) m μ A = ((Nat.choose K m : ℝ≥0∞)⁻¹) *
      ∑ s : UniformClientSubset K m, μ ((fun ω ↦ (ω, s)) ⁻¹' A) := by
  rw [uniformSampleProductMeasure_def, smul_apply, finset_sum_measure_apply, smul_eq_mul]
  exact congrArg _ (sum_congr rfl fun _ _ ↦
    Measure.map_apply (measurable_id.prodMk measurable_const) hA)
/-- Probability-measure preservation for `uniformSampleProductMeasure` when $m \le K$. -/
theorem isProbabilityMeasure_uniformSampleProductMeasure {Ω : Type*} [MeasurableSpace Ω] {K m : ℕ}
    (hmK : m ≤ K) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (uniformSampleProductMeasure (K := K) m μ) := by
  refine ⟨?_⟩; rw [uniformSampleProductMeasure_apply μ MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, sum_const, card_univ, Fintype.card_coe,
    card_powersetCard_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos hmK).ne')
    (ENNReal.natCast_ne_top _)
private lemma eq_of_stronglyMeasurable_comap_fst {Ω α : Type*} {m₀ : MeasurableSpace Ω}
    {Z : Ω × α → ℝ} (hZ : StronglyMeasurable[MeasurableSpace.comap Prod.fst m₀] Z)
    (ω : Ω) (s₁ s₂ : α) : Z (ω, s₁) = Z (ω, s₂) := by
  obtain ⟨B, _, hB⟩ := MeasurableSpace.measurableSet_comap.mp
    (hZ.measurable (measurableSet_singleton (Z (ω, s₁))))
  have hmem₁ : (ω, s₁) ∈ Z ⁻¹' {Z (ω, s₁)} := rfl
  rw [← hB] at hmem₁; exact (hB ▸ hmem₁ : (ω, s₂) ∈ Z ⁻¹' {Z (ω, s₁)}).symm
/-- Expectation under `uniformSampleProductMeasure` as the uniform $m$-subset average of $\mu$. -/
theorem integral_uniformSampleProductMeasure {Ω : Type*} [MeasurableSpace Ω] {K m : ℕ}
    (hmK : m ≤ K) (μ : Measure Ω) {f : Ω × UniformClientSubset K m → ℝ}
    (hf : Integrable f (uniformSampleProductMeasure (K := K) m μ)) :
    ∫ p, f p ∂(uniformSampleProductMeasure (K := K) m μ) =
      ((Nat.choose K m : ℝ)⁻¹) * ∑ s : UniformClientSubset K m, ∫ ω, f (ω, s) ∂μ := by
  have hC0 : (Nat.choose K m : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hCtop : (Nat.choose K m : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.choose_pos hmK).ne')
  rw [uniformSampleProductMeasure_def] at hf ⊢
  have hf_s := integrable_finsetSum_measure.mp ((integrable_smul_measure hC0 hCtop).mp hf)
  rw [integral_smul_measure, integral_finsetSum_measure hf_s]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]; congr 1
  exact sum_congr rfl fun s hs ↦ integral_map
    (measurable_id.prodMk measurable_const).aemeasurable (hf_s s hs).aestronglyMeasurable
/-- Canonical product-space uniform sampling theorem under `uniformSampleProductMeasure m μ`. -/
theorem isUniformClientSample_uniformSampleProductMeasure {Ω : Type*} {m₀ : MeasurableSpace Ω}
    [MeasurableSpace Ω] {K m : ℕ} (hm : 1 ≤ m) (hmK : m ≤ K) (μ : Measure Ω) :
    IsUniformClientSample m (MeasurableSpace.comap Prod.fst m₀) Prod.instMeasurableSpace
      (uniformSampleProductMeasure (K := K) m μ) (fun p ↦ p.2.1) := by
  refine ⟨hm, hmK, fun p ↦ (mem_powersetCard.mp p.2.2).2, fun S ↦ measurable_snd
    (DiscreteMeasurableSpace.forall_measurableSet {s : UniformClientSubset K m | s.1 = S}), ?_⟩
  intro S hS Z hZm hZi; let s₀ : UniformClientSubset K m := ⟨S, hS⟩
  have hg_int : Integrable (fun p : Ω × UniformClientSubset K m ↦ if p.2.1 = S then Z p else 0)
      (uniformSampleProductMeasure (K := K) m μ) := by
    convert hZi.indicator (measurable_snd
      (DiscreteMeasurableSpace.forall_measurableSet {s : UniformClientSubset K m | s.1 = S}))
      using 1
    ext p; simp [Set.indicator_apply]
  rw [integral_uniformSampleProductMeasure hmK μ hg_int,
    integral_uniformSampleProductMeasure hmK μ hZi, sum_eq_single s₀
      (fun s _ hs ↦ by simp [show s.1 ≠ S from fun hEq ↦ hs (Subtype.ext hEq)])
      (fun hs₀ ↦ absurd (Finset.mem_univ s₀) hs₀),
    sum_congr rfl fun s _ ↦ integral_congr_ae (Eventually.of_forall fun ω ↦
      eq_of_stronglyMeasurable_comap_fst hZm ω s s₀)]
  simp only [s₀, ↓reduceIte, sum_const, card_univ, Fintype.card_coe, card_powersetCard_fin,
    nsmul_eq_mul]
  have hC : (Nat.choose K m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmK).ne'
  field_simp [hC]
/-- Canonical inhabitation of `IsUniformClientSample` on a probability space for $1 \le m \le K$. -/
theorem exists_isUniformClientSample {K m : ℕ} (hm : 1 ≤ m) (hmK : m ≤ K) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (m_alg m_next : MeasurableSpace Ω)
      (μ : @Measure Ω mΩ) (M : Ω → Finset (Fin K)),
      @IsProbabilityMeasure Ω mΩ μ ∧ m_alg ≤ m_next ∧ m_next ≤ mΩ ∧
      @IsUniformClientSample Ω mΩ K m m_alg m_next μ M :=
  ⟨Unit × UniformClientSubset K m, Prod.instMeasurableSpace,
    MeasurableSpace.comap Prod.fst inferInstance, Prod.instMeasurableSpace,
    uniformSampleProductMeasure (K := K) m (Measure.dirac ()), fun p ↦ p.2.1,
    isProbabilityMeasure_uniformSampleProductMeasure hmK (Measure.dirac ()),
    measurable_fst.comap_le, le_rfl,
    isUniformClientSample_uniformSampleProductMeasure hm hmK (Measure.dirac ())⟩
end UniformSampling

/-! ### Section 3: Partial-Participation SA-PEF Dynamics and Virtual Iterates -/
section PPDynamics
/-- Client participation rate $p := m / K$. -/
def participationRate (K m : ℕ) : ℝ := (m : ℝ) / (K : ℝ)
theorem participationRate_def : participationRate = fun K m : ℕ ↦ (m : ℝ) / (K : ℝ) := by rfl
@[simp, grind =] theorem participationRate_apply (K m : ℕ) :
    participationRate K m = (m : ℝ) / (K : ℝ) := by rfl
/-- Nonnegativity of `participationRate K m`. -/
theorem participationRate_nonneg (K m : ℕ) : 0 ≤ participationRate K m := by
  rw [participationRate_apply]; positivity
/-- Strict positivity $p = m / K > 0$ when $1 \le m \le K$. -/
theorem participationRate_pos {K m : ℕ} (hm : 1 ≤ m) (hmK : m ≤ K) : 0 < participationRate K m :=
  div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm))
    (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hm.trans hmK)))
/-- Upper bound $p = m / K \le 1$ when $1 \le K$ and $m \le K$. -/
theorem participationRate_le_one {K m : ℕ} (hK : 1 ≤ K) (hmK : m ≤ K) :
    participationRate K m ≤ 1 := by
  rw [participationRate_apply]
  exact (div_le_one (Nat.cast_pos.mpr hK)).mpr (Nat.cast_le.mpr hmK)

section Iterates
variable {Ω E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
section SingleRoundDefs
variable (M : Ω → Finset (Fin K)) (g : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
  (w : Ω → E) (e : Fin K → Ω → E) (α η₀ : ℝ) (T : ℕ) (C : Fin K → Ω → E → E)
/-- Partial-participation accumulated local update $g_{r,\mathrm{PP}}^{(k)}(\omega)$. -/
def ppLocalAccUpdate (k : Fin K) (ω : Ω) : E :=
  if k ∈ M ω then localAccUpdate g ξ w e α η₀ T k ω else 0
theorem ppLocalAccUpdate_def : ppLocalAccUpdate M g ξ w e α η₀ T =
    fun k ω ↦ if k ∈ M ω then localAccUpdate g ξ w e α η₀ T k ω else 0 := by rfl
@[simp, grind =] theorem ppLocalAccUpdate_apply (k : Fin K) (ω : Ω) :
    ppLocalAccUpdate M g ξ w e α η₀ T k ω =
      if k ∈ M ω then localAccUpdate g ξ w e α η₀ T k ω else 0 := by rfl
/-- Partial-participation residual update $e_{r+1}^{(k)}(\omega)$. -/
def ppNextResidual (k : Fin K) (ω : Ω) : E :=
  if k ∈ M ω then nextResidual g ξ w e α η₀ T C k ω else e k ω
theorem ppNextResidual_def : ppNextResidual M g ξ w e α η₀ T C =
    fun k ω ↦ if k ∈ M ω then nextResidual g ξ w e α η₀ T C k ω else e k ω := by rfl
@[simp, grind =] theorem ppNextResidual_apply (k : Fin K) (ω : Ω) :
    ppNextResidual M g ξ w e α η₀ T C k ω =
      if k ∈ M ω then nextResidual g ξ w e α η₀ T C k ω else e k ω := by rfl
/-- Server-aggregated compressed update $\bar{C}_{r+1}(\omega)$ over active clients. -/
def ppServerAggUpdate (ω : Ω) : E :=
  ((M ω).card : ℝ)⁻¹ • ∑ k ∈ M ω, C k ω (preCompUpdate g ξ w e α η₀ T k ω)
theorem ppServerAggUpdate_def : ppServerAggUpdate M g ξ w e α η₀ T C = fun ω ↦
    ((M ω).card : ℝ)⁻¹ • ∑ k ∈ M ω, C k ω (preCompUpdate g ξ w e α η₀ T k ω) := by rfl
@[simp, grind =] theorem ppServerAggUpdate_apply (ω : Ω) : ppServerAggUpdate M g ξ w e α η₀ T C ω =
    ((M ω).card : ℝ)⁻¹ • ∑ k ∈ M ω, C k ω (preCompUpdate g ξ w e α η₀ T k ω) := by rfl
/-- Partial-participation next global model $w_{r+1} := w_r - \eta \bar{C}_{r+1}$. -/
def ppNextGlobalModel (η : ℝ) (ω : Ω) : E := w ω - η • ppServerAggUpdate M g ξ w e α η₀ T C ω
theorem ppNextGlobalModel_def (η : ℝ) : ppNextGlobalModel M g ξ w e α η₀ T C η =
    fun ω ↦ w ω - η • ppServerAggUpdate M g ξ w e α η₀ T C ω := by rfl
@[simp, grind =] theorem ppNextGlobalModel_apply (η : ℝ) (ω : Ω) :
    ppNextGlobalModel M g ξ w e α η₀ T C η ω = w ω - η • ppServerAggUpdate M g ξ w e α η₀ T C ω :=
  by rfl
/-- Normalized PP server update $w_{r+1}^{\mathrm{norm}} := w_r - (\eta p)\bar{C}_{r+1}$. -/
def ppNormNextGlobalModel (η : ℝ) (m : ℕ) (ω : Ω) : E :=
  w ω - (η * participationRate K m) • ppServerAggUpdate M g ξ w e α η₀ T C ω
theorem ppNormNextGlobalModel_def (η : ℝ) (m : ℕ) : ppNormNextGlobalModel M g ξ w e α η₀ T C η m =
    fun ω ↦ w ω - (η * participationRate K m) • ppServerAggUpdate M g ξ w e α η₀ T C ω := by rfl
@[simp, grind =] theorem ppNormNextGlobalModel_apply (η : ℝ) (m : ℕ) (ω : Ω) :
    ppNormNextGlobalModel M g ξ w e α η₀ T C η m ω =
      w ω - (η * participationRate K m) • ppServerAggUpdate M g ξ w e α η₀ T C ω := by rfl
/-- `ppNormNextGlobalModel` coincides with `ppNextGlobalModel` at outer stepsize $\eta p$. -/
theorem ppNormNextGlobalModel_eq_ppNextGlobalModel (η : ℝ) (m : ℕ) :
    ppNormNextGlobalModel M g ξ w e α η₀ T C η m =
      ppNextGlobalModel M g ξ w e α η₀ T C (η * participationRate K m) := by rfl
/-- Active-client average residual $\bar{e}_r(\omega)$. -/
def ppActiveAvgResidual (ω : Ω) : E := ((M ω).card : ℝ)⁻¹ • ∑ k ∈ M ω, e k ω
theorem ppActiveAvgResidual_def :
    ppActiveAvgResidual M e = fun ω ↦ ((M ω).card : ℝ)⁻¹ • ∑ k ∈ M ω, e k ω := by rfl
@[simp, grind =] theorem ppActiveAvgResidual_apply (ω : Ω) :
    ppActiveAvgResidual M e ω = ((M ω).card : ℝ)⁻¹ • ∑ k ∈ M ω, e k ω := by rfl
/-- Active-client average accumulated local update $\bar{g}_r(\omega)$. -/
def ppActiveAvgUpdate (ω : Ω) : E :=
  ((M ω).card : ℝ)⁻¹ • ∑ k ∈ M ω, localAccUpdate g ξ w e α η₀ T k ω
theorem ppActiveAvgUpdate_def : ppActiveAvgUpdate M g ξ w e α η₀ T =
    fun ω ↦ ((M ω).card : ℝ)⁻¹ • ∑ k ∈ M ω, localAccUpdate g ξ w e α η₀ T k ω := by rfl
@[simp, grind =] theorem ppActiveAvgUpdate_apply (ω : Ω) : ppActiveAvgUpdate M g ξ w e α η₀ T ω =
    ((M ω).card : ℝ)⁻¹ • ∑ k ∈ M ω, localAccUpdate g ξ w e α η₀ T k ω := by rfl
/-- Rescaled virtual iterate $x_r^{\mathrm{PP}}(\omega) := w_r(\omega) - (\eta / p)\tilde{e}_r$. -/
def ppScaledVirtualIterate (η p : ℝ) (ω : Ω) : E := w ω - (η / p) • avgResidual e ω
theorem ppScaledVirtualIterate_def (η p : ℝ) :
    ppScaledVirtualIterate w e η p = fun ω ↦ w ω - (η / p) • avgResidual e ω := by rfl
@[simp, grind =] theorem ppScaledVirtualIterate_apply (η p : ℝ) (ω : Ω) :
    ppScaledVirtualIterate w e η p ω = w ω - (η / p) • avgResidual e ω := by rfl
end SingleRoundDefs

section VirtualIterateIdentities
variable {m : ℕ} {M : Ω → Finset (Fin K)} (g : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
  (w : Ω → E) (e : Fin K → Ω → E) (α η₀ : ℝ) (T : ℕ) (C : Fin K → Ω → E → E)
private lemma avgResidual_ppNextResidual_sub_eq (hm : 1 ≤ m) (hmK : m ≤ K) {ω : Ω}
    (hcard : (M ω).card = m) : avgResidual (ppNextResidual M g ξ w e α η₀ T C) ω - avgResidual e ω =
      participationRate K m • (ppActiveAvgUpdate M g ξ w e α η₀ T ω -
        α • ppActiveAvgResidual M e ω - ppServerAggUpdate M g ξ w e α η₀ T C ω) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le Nat.zero_lt_one (hm.trans hmK)).ne'
  rw [avgResidual_def, avgResidual_def, ← smul_sub, ← sum_sub_distrib]
  simp_rw [show ∀ k : Fin K, ppNextResidual M g ξ w e α η₀ T C k ω - e k ω =
      if k ∈ M ω then localAccUpdate g ξ w e α η₀ T k ω - α • e k ω -
        C k ω (preCompUpdate g ξ w e α η₀ T k ω) else 0 from fun k ↦ by
    rw [ppNextResidual_apply]; split_ifs
    · rw [nextResidual_def, preCompUpdate_def, sub_smul, one_smul]; abel
    · exact sub_self _, sum_ite_mem, Finset.univ_inter]
  rw [show (K : ℝ)⁻¹ = participationRate K m * (m : ℝ)⁻¹ by
      rw [participationRate_apply]; field_simp [hm0, hK0],
    mul_smul, sum_sub_distrib, sum_sub_distrib, ← smul_sum (r := α)]
  simp only [smul_sub, smul_comm (m : ℝ)⁻¹ α, ppActiveAvgUpdate_apply, ppActiveAvgResidual_apply,
    ppServerAggUpdate_apply, hcard]
/-- **Partial-participation virtual-iterate update identity**. -/
theorem virtualIterate_ppNextGlobalModel_sub_eq (hm : 1 ≤ m) (hmK : m ≤ K) (η : ℝ) {ω : Ω}
    (hcard : (M ω).card = m) :
    virtualIterate (ppNextGlobalModel M g ξ w e α η₀ T C η)
      (ppNextResidual M g ξ w e α η₀ T C) η ω - virtualIterate w e η ω =
      η • (participationRate K m •
          (α • ppActiveAvgResidual M e ω - ppActiveAvgUpdate M g ξ w e α η₀ T ω) -
        (1 - participationRate K m) • ppServerAggUpdate M g ξ w e α η₀ T C ω) := by
  rw [show virtualIterate (ppNextGlobalModel M g ξ w e α η₀ T C η)
      (ppNextResidual M g ξ w e α η₀ T C) η ω - virtualIterate w e η ω =
      -(η • ppServerAggUpdate M g ξ w e α η₀ T C ω) -
        η • (avgResidual (ppNextResidual M g ξ w e α η₀ T C) ω - avgResidual e ω) by
    rw [virtualIterate_def, virtualIterate_def, ppNextGlobalModel_apply, smul_sub]; abel,
    avgResidual_ppNextResidual_sub_eq g ξ w e α η₀ T C hm hmK hcard, sub_smul, one_smul]
  simp only [smul_sub]; abel
/-- **Bias-canceling rescaled virtual-iterate identity** for `ppNextGlobalModel`. -/
theorem ppScaledVirtualIterate_ppNextGlobalModel_sub_eq (hm : 1 ≤ m) (hmK : m ≤ K) (η : ℝ) {ω : Ω}
    (hcard : (M ω).card = m) :
    ppScaledVirtualIterate (ppNextGlobalModel M g ξ w e α η₀ T C η)
      (ppNextResidual M g ξ w e α η₀ T C) η (participationRate K m) ω -
      ppScaledVirtualIterate w e η (participationRate K m) ω =
      η • (α • ppActiveAvgResidual M e ω - ppActiveAvgUpdate M g ξ w e α η₀ T ω) := by
  rw [show ppScaledVirtualIterate (ppNextGlobalModel M g ξ w e α η₀ T C η)
      (ppNextResidual M g ξ w e α η₀ T C) η (participationRate K m) ω -
      ppScaledVirtualIterate w e η (participationRate K m) ω =
      -(η • ppServerAggUpdate M g ξ w e α η₀ T C ω) - (η / participationRate K m) •
        (avgResidual (ppNextResidual M g ξ w e α η₀ T C) ω - avgResidual e ω) by
    rw [ppScaledVirtualIterate_apply, ppScaledVirtualIterate_apply, ppNextGlobalModel_apply,
      smul_sub]; abel, avgResidual_ppNextResidual_sub_eq g ξ w e α η₀ T C hm hmK hcard, smul_smul,
    div_mul_cancel₀ η (participationRate_pos hm hmK).ne']; simp only [smul_sub]; abel
/-- **Normalized server-step virtual-iterate identity** for `ppNormNextGlobalModel`. -/
theorem virtualIterate_ppNormNextGlobalModel_sub_eq (hm : 1 ≤ m) (hmK : m ≤ K) (η : ℝ) {ω : Ω}
    (hcard : (M ω).card = m) :
    virtualIterate (ppNormNextGlobalModel M g ξ w e α η₀ T C η m)
      (ppNextResidual M g ξ w e α η₀ T C) η ω - virtualIterate w e η ω =
      (η * participationRate K m) •
        (α • ppActiveAvgResidual M e ω - ppActiveAvgUpdate M g ξ w e α η₀ T ω) := by
  have hp_ne : participationRate K m ≠ 0 := (participationRate_pos hm hmK).ne'
  have hvirt : ∀ (w' : Ω → E) (e' : Fin K → Ω → E), virtualIterate w' e' η ω =
      ppScaledVirtualIterate w' e' (η * participationRate K m) (participationRate K m) ω :=
    fun _ _ ↦ by
      rw [virtualIterate_def, ppScaledVirtualIterate_apply, mul_div_cancel_right₀ η hp_ne]
  rw [hvirt, hvirt, ppNormNextGlobalModel_eq_ppNextGlobalModel]
  exact ppScaledVirtualIterate_ppNextGlobalModel_sub_eq g ξ w e α η₀ T C hm hmK
    (η * participationRate K m) hcard
end VirtualIterateIdentities

section Rollout
variable (M : ℕ → Ω → Finset (Fin K)) (g : Fin K → E → E) (ξ : ℕ → Fin K → ℕ → Ω → E)
  (C : ℕ → Fin K → Ω → E → E) (α ηL : ℕ → ℝ) (η : ℝ) (T : ℕ)
/-- Multi-round PP SA-PEF rollout state $(w_r, e_r)$ under `ppNextGlobalModel`. -/
def ppSapefState (w₀ : E) : ℕ → (Ω → E) × (Fin K → Ω → E)
  | 0 => (fun _ ↦ w₀, fun _ _ ↦ 0)
  | r + 1 => (ppNextGlobalModel (M r) g (ξ r) (ppSapefState w₀ r).1 (ppSapefState w₀ r).2
      (α r) (ηL r) T (C r) η, ppNextResidual (M r) g (ξ r) (ppSapefState w₀ r).1
      (ppSapefState w₀ r).2 (α r) (ηL r) T (C r))
theorem ppSapefState_def (w₀ : E) (r : ℕ) : ppSapefState M g ξ C α ηL η T w₀ r = match r with
    | 0 => (fun _ ↦ w₀, fun _ _ ↦ 0)
    | r + 1 => (ppNextGlobalModel (M r) g (ξ r) (ppSapefState M g ξ C α ηL η T w₀ r).1
        (ppSapefState M g ξ C α ηL η T w₀ r).2 (α r) (ηL r) T (C r) η,
        ppNextResidual (M r) g (ξ r) (ppSapefState M g ξ C α ηL η T w₀ r).1
          (ppSapefState M g ξ C α ηL η T w₀ r).2 (α r) (ηL r) T (C r)) := by cases r <;> rfl
@[simp, grind =] theorem ppSapefState_zero (w₀ : E) :
    ppSapefState M g ξ C α ηL η T w₀ 0 = (fun _ ↦ w₀, fun _ _ ↦ 0) := by rfl
/-- Global model $w_r(\omega)$ at round $r$ of the unmodified PP rollout. -/
def ppSapefModel (w₀ : E) (r : ℕ) : Ω → E := (ppSapefState M g ξ C α ηL η T w₀ r).1
theorem ppSapefModel_def (w₀ : E) (r : ℕ) :
    ppSapefModel M g ξ C α ηL η T w₀ r = (ppSapefState M g ξ C α ηL η T w₀ r).1 := by rfl
@[simp, grind =] theorem ppSapefModel_zero (w₀ : E) (ω : Ω) :
    ppSapefModel M g ξ C α ηL η T w₀ 0 ω = w₀ := by rfl
/-- Client residual family $e_r^{(k)}(\omega)$ at round $r$ of the unmodified PP rollout. -/
def ppSapefResidual (w₀ : E) (r : ℕ) : Fin K → Ω → E := (ppSapefState M g ξ C α ηL η T w₀ r).2
theorem ppSapefResidual_def (w₀ : E) (r : ℕ) :
    ppSapefResidual M g ξ C α ηL η T w₀ r = (ppSapefState M g ξ C α ηL η T w₀ r).2 := by rfl
@[simp, grind =] theorem ppSapefResidual_zero (w₀ : E) (k : Fin K) (ω : Ω) :
    ppSapefResidual M g ξ C α ηL η T w₀ 0 k ω = 0 := by rfl
@[simp, grind =] theorem ppSapefModel_succ (w₀ : E) (r : ℕ) :
    ppSapefModel M g ξ C α ηL η T w₀ (r + 1) = ppNextGlobalModel (M r) g (ξ r)
      (ppSapefModel M g ξ C α ηL η T w₀ r) (ppSapefResidual M g ξ C α ηL η T w₀ r)
      (α r) (ηL r) T (C r) η := by rfl
@[simp, grind =] theorem ppSapefResidual_succ (w₀ : E) (r : ℕ) :
    ppSapefResidual M g ξ C α ηL η T w₀ (r + 1) = ppNextResidual (M r) g (ξ r)
      (ppSapefModel M g ξ C α ηL η T w₀ r) (ppSapefResidual M g ξ C α ηL η T w₀ r)
      (α r) (ηL r) T (C r) := by rfl
/-- Rescaled virtual iterate $x_r^{\mathrm{PP}}$ along the unmodified PP SA-PEF rollout. -/
def ppSapefScaledVirtualIterate (m : ℕ) (w₀ : E) (r : ℕ) (ω : Ω) : E :=
  ppScaledVirtualIterate (ppSapefModel M g ξ C α ηL η T w₀ r)
    (ppSapefResidual M g ξ C α ηL η T w₀ r) η (participationRate K m) ω
theorem ppSapefScaledVirtualIterate_def (m : ℕ) (w₀ : E) (r : ℕ) :
    ppSapefScaledVirtualIterate M g ξ C α ηL η T m w₀ r = ppScaledVirtualIterate
      (ppSapefModel M g ξ C α ηL η T w₀ r) (ppSapefResidual M g ξ C α ηL η T w₀ r)
      η (participationRate K m) := by rfl
@[simp, grind =] theorem ppSapefScaledVirtualIterate_apply (m : ℕ) (w₀ : E) (r : ℕ) (ω : Ω) :
    ppSapefScaledVirtualIterate M g ξ C α ηL η T m w₀ r ω = ppScaledVirtualIterate
      (ppSapefModel M g ξ C α ηL η T w₀ r) (ppSapefResidual M g ξ C α ηL η T w₀ r)
      η (participationRate K m) ω := by rfl
/-- Initial rescaled virtual iterate identity $x_0^{\mathrm{PP}}(\omega) = w_0$. -/
theorem ppSapefScaledVirtualIterate_zero (m : ℕ) (w₀ : E) (ω : Ω) :
    ppSapefScaledVirtualIterate M g ξ C α ηL η T m w₀ 0 ω = w₀ := by
  simp only [ppSapefScaledVirtualIterate_apply, ppScaledVirtualIterate_apply, ppSapefModel_zero,
    avgResidual_def, ppSapefResidual_zero, sum_const_zero, smul_zero, sub_zero]
/-- Multi-round PP SA-PEF rollout state $(w_r, e_r)$ under `ppNormNextGlobalModel`. -/
def ppNormSapefState (m : ℕ) (w₀ : E) (r : ℕ) : (Ω → E) × (Fin K → Ω → E) :=
  ppSapefState M g ξ C α ηL (η * participationRate K m) T w₀ r
theorem ppNormSapefState_def (m : ℕ) (w₀ : E) : ppNormSapefState M g ξ C α ηL η T m w₀ =
    ppSapefState M g ξ C α ηL (η * participationRate K m) T w₀ := by rfl
@[simp, grind =] theorem ppNormSapefState_eq_ppSapefState (m : ℕ) (w₀ : E) (r : ℕ) :
    ppNormSapefState M g ξ C α ηL η T m w₀ r =
      ppSapefState M g ξ C α ηL (η * participationRate K m) T w₀ r := by rfl
/-- Global model $w_r(\omega)$ at round $r$ of the $1/K$-normalized PP SA-PEF rollout. -/
def ppNormSapefModel (m : ℕ) (w₀ : E) (r : ℕ) : Ω → E :=
  ppSapefModel M g ξ C α ηL (η * participationRate K m) T w₀ r
theorem ppNormSapefModel_def (m : ℕ) (w₀ : E) (r : ℕ) : ppNormSapefModel M g ξ C α ηL η T m w₀ r =
    ppSapefModel M g ξ C α ηL (η * participationRate K m) T w₀ r := by rfl
@[simp, grind =] theorem ppNormSapefModel_apply (m : ℕ) (w₀ : E) (r : ℕ) (ω : Ω) :
    ppNormSapefModel M g ξ C α ηL η T m w₀ r ω =
      ppSapefModel M g ξ C α ηL (η * participationRate K m) T w₀ r ω := by rfl
/-- Client residual family $e_r^{(k)}(\omega)$ at round $r$ of the $1/K$-normalized PP rollout. -/
def ppNormSapefResidual (m : ℕ) (w₀ : E) (r : ℕ) : Fin K → Ω → E :=
  ppSapefResidual M g ξ C α ηL (η * participationRate K m) T w₀ r
theorem ppNormSapefResidual_def (m : ℕ) (w₀ : E) (r : ℕ) :
    ppNormSapefResidual M g ξ C α ηL η T m w₀ r =
      ppSapefResidual M g ξ C α ηL (η * participationRate K m) T w₀ r := by rfl
@[simp, grind =] theorem ppNormSapefResidual_apply (m : ℕ) (w₀ : E) (r : ℕ) (k : Fin K) (ω : Ω) :
    ppNormSapefResidual M g ξ C α ηL η T m w₀ r k ω =
      ppSapefResidual M g ξ C α ηL (η * participationRate K m) T w₀ r k ω := by rfl
/-- Virtual iterate $x_r = w_r - \eta \tilde{e}_r$ along the $1/K$-normalized PP rollout. -/
def ppNormSapefVirtualIterate (m : ℕ) (w₀ : E) (r : ℕ) (ω : Ω) : E :=
  virtualIterate (ppNormSapefModel M g ξ C α ηL η T m w₀ r)
    (ppNormSapefResidual M g ξ C α ηL η T m w₀ r) η ω
theorem ppNormSapefVirtualIterate_def (m : ℕ) (w₀ : E) (r : ℕ) :
    ppNormSapefVirtualIterate M g ξ C α ηL η T m w₀ r = virtualIterate
      (ppNormSapefModel M g ξ C α ηL η T m w₀ r) (ppNormSapefResidual M g ξ C α ηL η T m w₀ r)
      η := by rfl
@[simp, grind =] theorem ppNormSapefVirtualIterate_apply (m : ℕ) (w₀ : E) (r : ℕ) (ω : Ω) :
    ppNormSapefVirtualIterate M g ξ C α ηL η T m w₀ r ω = virtualIterate
      (ppNormSapefModel M g ξ C α ηL η T m w₀ r) (ppNormSapefResidual M g ξ C α ηL η T m w₀ r)
      η ω := by rfl
/-- Initial virtual iterate identity $x_0(\omega) = w_0$ along the $1/K$-normalized PP rollout. -/
theorem ppNormSapefVirtualIterate_zero (m : ℕ) (w₀ : E) (ω : Ω) :
    ppNormSapefVirtualIterate M g ξ C α ηL η T m w₀ 0 ω = w₀ := by
  simp only [ppNormSapefVirtualIterate_apply, virtualIterate_def, ppNormSapefModel_apply,
    ppSapefModel_zero, avgResidual_def, ppNormSapefResidual_apply, ppSapefResidual_zero,
    sum_const_zero, smul_zero, sub_zero]
end Rollout
end Iterates

/-! ### Unbiasedness and Measurability/$L^2$ Closure of Partial-Participation Iterates -/
section UnbiasednessAndMeasurability
variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
private lemma integrable_inner_of_memLp [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Integrable (fun ω ↦ ⟪u ω, v ω⟫) μ :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hu hv)
section InnerUnbiased
variable {m_alg m_next : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {m : ℕ} {μ : Measure Ω}
  {M : Ω → Finset (Fin K)}
private lemma integral_inner_activeAvg_eq (hM : IsUniformClientSample m m_alg m_next μ M)
    (hm_next : m_next ≤ mΩ) {u : Ω → E} (hu_m : StronglyMeasurable[m_alg] u) (hu_L2 : MemLp u 2 μ)
    {V : Fin K → Ω → E} (hV_m : ∀ k : Fin K, StronglyMeasurable[m_alg] (V k))
    (hV_L2 : ∀ k : Fin K, MemLp (V k) 2 μ) :
    ∫ ω, ⟪u ω, ((M ω).card : ℝ)⁻¹ • ∑ k ∈ M ω, V k ω⟫ ∂μ =
      ∫ ω, ⟪u ω, (K : ℝ)⁻¹ • ∑ k : Fin K, V k ω⟫ ∂μ := by
  let Z : Finset (Fin K) → Ω → ℝ := fun S ω ↦ ⟪u ω, (m : ℝ)⁻¹ • ∑ k ∈ S, V k ω⟫
  simp_rw [show ∀ ω : Ω, ⟪u ω, ((M ω).card : ℝ)⁻¹ • ∑ k ∈ M ω, V k ω⟫ = Z (M ω) ω from
    fun ω ↦ by simp [Z, hM.2.2.1 ω]]
  rw [hM.integral_eval_eq (Z := Z) hm_next
      (fun S _ ↦ Continuous.comp_stronglyMeasurable continuous_inner (hu_m.prodMk (by
        rw [show (fun ω ↦ (m : ℝ)⁻¹ • ∑ k ∈ S, V k ω) = (m : ℝ)⁻¹ • ∑ k ∈ S, V k by ext; simp]
        exact (stronglyMeasurable_sum S fun k _ ↦ hV_m k).const_smul (m : ℝ)⁻¹)))
      (fun S _ ↦ integrable_inner_of_memLp hu_L2
        ((memLp_finsetSum S fun k _ ↦ hV_L2 k).const_smul (m : ℝ)⁻¹))]
  have hint_k : ∀ k : Fin K, Integrable (fun ω ↦ ⟪u ω, V k ω⟫) μ :=
    fun k ↦ integrable_inner_of_memLp hu_L2 (hV_L2 k)
  rw [sum_congr rfl fun S _ ↦ by
    simp_rw [show ∀ ω : Ω, Z S ω = (m : ℝ)⁻¹ * ∑ k ∈ S, ⟪u ω, V k ω⟫ from
      fun _ ↦ by simp only [Z, real_inner_smul_right, inner_sum]]
    rw [integral_const_mul, integral_finset_sum_pp S fun k _ ↦ hint_k k]]
  have hcomb := inv_choose_smul_sum_avg_subset_eq (E := ℝ) hM.1 hM.2.1
    (fun k : Fin K ↦ ∫ ω, ⟪u ω, V k ω⟫ ∂μ)
  simp only [smul_eq_mul] at hcomb; rw [hcomb]
  simp_rw [show ∀ ω : Ω, ⟪u ω, (K : ℝ)⁻¹ • ∑ k : Fin K, V k ω⟫ =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ⟪u ω, V k ω⟫ from
    fun _ ↦ by simp only [real_inner_smul_right, inner_sum]]
  rw [integral_const_mul, integral_finset_sum_pp univ fun k _ ↦ hint_k k]
/-- Unbiasedness of the active residual average $\bar{e}_r$ against adapted $u \in L^2(\mu; E)$. -/
theorem integral_inner_ppActiveAvgResidual_eq (hM : IsUniformClientSample m m_alg m_next μ M)
    (hm_next : m_next ≤ mΩ) {u : Ω → E} (hu_m : StronglyMeasurable[m_alg] u) (hu_L2 : MemLp u 2 μ)
    {e : Fin K → Ω → E} (he_m : ∀ k : Fin K, StronglyMeasurable[m_alg] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ) :
    ∫ ω, ⟪u ω, ppActiveAvgResidual M e ω⟫ ∂μ = ∫ ω, ⟪u ω, avgResidual e ω⟫ ∂μ := by
  simp_rw [ppActiveAvgResidual_apply, avgResidual_def]
  exact integral_inner_activeAvg_eq hM hm_next hu_m hu_L2 he_m he_L2
/-- Unbiasedness of the active residual average $\bar{e}_r$ against deterministic $v \in E$. -/
theorem integral_inner_const_ppActiveAvgResidual_eq [IsProbabilityMeasure μ]
    (hM : IsUniformClientSample m m_alg m_next μ M) (hm_next : m_next ≤ mΩ) (v : E)
    {e : Fin K → Ω → E} (he_m : ∀ k : Fin K, StronglyMeasurable[m_alg] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ) :
    ∫ ω, ⟪v, ppActiveAvgResidual M e ω⟫ ∂μ = ∫ ω, ⟪v, avgResidual e ω⟫ ∂μ :=
  integral_inner_ppActiveAvgResidual_eq hM hm_next stronglyMeasurable_const (memLp_const v)
    he_m he_L2
/-- Unbiasedness of $\bar{g}_r$ against $\mathcal{F}_0$-measurable $u \in L^2(\mu; E)$. -/
theorem integral_inner_ppActiveAvgUpdate_eq {ℱ : Filtration ℕ mΩ} {T : ℕ} [IsProbabilityMeasure μ]
    {L σ : ℝ} {f : Fin K → E → ℝ} {g : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ) (hM : IsUniformClientSample m (ℱ T) m_next μ M)
    (hm_next : m_next ≤ mΩ) {u w : Ω → E} {e : Fin K → Ω → E}
    (hu_m : StronglyMeasurable[ℱ 0] u) (hu_L2 : MemLp u 2 μ)
    (hw_m : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_m : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k)) (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α η₀ : ℝ) : ∫ ω, ⟪u ω, ppActiveAvgUpdate M g ξ w e α η₀ T ω⟫ ∂μ =
      ∫ ω, ⟪u ω, avgLocalUpdate g ξ w e α η₀ T ω⟫ ∂μ := by
  simp_rw [ppActiveAvgUpdate_apply, avgLocalUpdate_def]
  exact integral_inner_activeAvg_eq hM hm_next (hu_m.mono (ℱ.mono (Nat.zero_le T))) hu_L2
    (stronglyMeasurable_localAccUpdate hf hξ hw_m he_m α η₀ T)
    (memLp_localAccUpdate hf hξ hw_m hw_L2 he_m he_L2 α η₀ T)
end InnerUnbiased

/-- $L^2(\mu; E)$ membership of `ppScaledVirtualIterate`. -/
theorem memLp_ppScaledVirtualIterate [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → E}
    {e : Fin K → Ω → E} (hw : MemLp w 2 μ) (he : ∀ k : Fin K, MemLp (e k) 2 μ) (η p : ℝ) :
    MemLp (ppScaledVirtualIterate w e η p) 2 μ :=
  hw.sub ((memLp_avgResidual he).const_smul (η / p))
/-- Measurability and $L^2(\mu; E)$ closure of `ppNextGlobalModel` and `ppNextResidual`. -/
theorem stronglyMeasurable_and_memLp_ppNext {m_comp m_next : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {m T : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L σ δ : ℝ} {f : Fin K → E → ℝ} {g : Fin K → E → E}
    {ξ : Fin K → ℕ → Ω → E} {C : Fin K → Ω → E → E} {M : Ω → Finset (Fin K)}
    {w : Ω → E} {e : Fin K → Ω → E} (hℱ_comp : ℱ T ≤ m_comp) (hcomp_next : m_comp ≤ m_next)
    (hm_next : m_next ≤ mΩ) (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hC : ∀ k : Fin K, IsRandomContractiveCompressor δ (ℱ T) m_comp μ (C k))
    (hM : IsUniformClientSample m m_comp m_next μ M)
    (hw_m : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_m : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k)) (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α η₀ η : ℝ) : StronglyMeasurable[m_next] (ppNextGlobalModel M g ξ w e α η₀ T C η) ∧
      MemLp (ppNextGlobalModel M g ξ w e α η₀ T C η) 2 μ ∧
      (∀ k : Fin K, StronglyMeasurable[m_next] (ppNextResidual M g ξ w e α η₀ T C k)) ∧
      (∀ k : Fin K, MemLp (ppNextResidual M g ξ w e α η₀ T C k) 2 μ) := by
  have h0_next : ℱ 0 ≤ m_next := ((ℱ.mono (Nat.zero_le T)).trans hℱ_comp).trans hcomp_next
  have hu_m := stronglyMeasurable_preCompUpdate hf hξ hw_m he_m α η₀ T
  have hu_L2 := memLp_preCompUpdate hf hξ hw_m hw_L2 he_m he_L2 α η₀ T
  have heN_m := stronglyMeasurable_nextResidual hℱ_comp hf hξ hC hw_m hw_L2 he_m he_L2 α η₀
  have heN_L2 := memLp_nextResidual hf hξ hC hw_m hw_L2 he_m he_L2 α η₀
  have hagg_m : StronglyMeasurable[m_next] (ppServerAggUpdate M g ξ w e α η₀ T C) := by
    refine hM.stronglyMeasurable_eval (V := fun S ω ↦
      (S.card : ℝ)⁻¹ • ∑ k ∈ S, C k ω (preCompUpdate g ξ w e α η₀ T k ω)) fun S _ ↦ ?_
    rw [show (fun ω ↦ (S.card : ℝ)⁻¹ • ∑ k ∈ S, C k ω (preCompUpdate g ξ w e α η₀ T k ω)) =
      (S.card : ℝ)⁻¹ • ∑ k ∈ S, (fun ω ↦ C k ω (preCompUpdate g ξ w e α η₀ T k ω)) by ext; simp]
    exact (stronglyMeasurable_sum S fun k _ ↦
      ((hC k).stronglyMeasurable_comp (hu_m k) (hu_L2 k)).mono hcomp_next).const_smul _
  have hagg_L2 : MemLp (ppServerAggUpdate M g ξ w e α η₀ T C) 2 μ :=
    hM.memLp_eval hm_next (V := fun S ω ↦
      (S.card : ℝ)⁻¹ • ∑ k ∈ S, C k ω (preCompUpdate g ξ w e α η₀ T k ω))
      fun S _ ↦ (memLp_finsetSum S fun k _ ↦ (hC k).memLp_comp (hu_m k) (hu_L2 k)).const_smul _
  exact ⟨(hw_m.mono h0_next).sub (hagg_m.const_smul η), hw_L2.sub (hagg_L2.const_smul η),
    fun k ↦ hM.stronglyMeasurable_eval
      (V := fun S ω ↦ if k ∈ S then nextResidual g ξ w e α η₀ T C k ω else e k ω)
      fun _ _ ↦ by split_ifs; exacts [(heN_m k).mono hcomp_next, (he_m k).mono h0_next],
    fun k ↦ hM.memLp_eval hm_next
      (V := fun S ω ↦ if k ∈ S then nextResidual g ξ w e α η₀ T C k ω else e k ω)
      fun _ _ ↦ by split_ifs; exacts [heN_L2 k, he_L2 k]⟩
section MultiRoundMeas
variable {m_comp : ℕ → MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {ℱ : ℕ → Filtration ℕ mΩ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {L σ δ : ℝ} {f : Fin K → E → ℝ} {g : Fin K → E → E}
  {M : ℕ → Ω → Finset (Fin K)} {ξ : ℕ → Fin K → ℕ → Ω → E} {C : ℕ → Fin K → Ω → E → E}
  {α ηL : ℕ → ℝ} {η : ℝ} {T m r : ℕ} {w₀ : E}
  (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
  (hℱ_comp : ∀ j < r, (ℱ j) T ≤ m_comp j) (hcomp_next : ∀ j < r, m_comp j ≤ (ℱ (j + 1)) 0)
  (hξ : ∀ j < r, IsLocalStochasticNoise (ℱ j) μ σ (ξ j))
  (hC : ∀ j < r, ∀ k : Fin K, IsRandomContractiveCompressor δ ((ℱ j) T) (m_comp j) μ (C j k))
  (hM : ∀ j < r, IsUniformClientSample m (m_comp j) ((ℱ (j + 1)) 0) μ (M j))
include hf hℱ_comp hcomp_next hξ hC hM in
/-- Multi-round measurability and $L^2(\mu; E)$ closure of `ppSapefState`. -/
theorem stronglyMeasurable_and_memLp_ppSapefState :
    StronglyMeasurable[(ℱ r) 0] (ppSapefModel M g ξ C α ηL η T w₀ r) ∧
    MemLp (ppSapefModel M g ξ C α ηL η T w₀ r) 2 μ ∧
    (∀ k : Fin K, StronglyMeasurable[(ℱ r) 0] (ppSapefResidual M g ξ C α ηL η T w₀ r k)) ∧
    (∀ k : Fin K, MemLp (ppSapefResidual M g ξ C α ηL η T w₀ r k) 2 μ) ∧
    MemLp (ppSapefScaledVirtualIterate M g ξ C α ηL η T m w₀ r) 2 μ := by
  induction r with
  | zero =>
    rw [ppSapefScaledVirtualIterate_def]; exact ⟨stronglyMeasurable_const, memLp_const w₀,
      fun _ ↦ stronglyMeasurable_const, fun _ ↦ memLp_const 0,
      memLp_ppScaledVirtualIterate (memLp_const w₀) (fun _ ↦ memLp_const 0) η _⟩
  | succ r ih =>
    have hlt : ∀ j < r, j < r + 1 := fun _ hj ↦ Nat.lt_succ_of_lt hj
    rcases ih (fun j hj ↦ hℱ_comp j (hlt j hj)) (fun j hj ↦ hcomp_next j (hlt j hj))
      (fun j hj ↦ hξ j (hlt j hj)) (fun j hj ↦ hC j (hlt j hj))
      (fun j hj ↦ hM j (hlt j hj)) with ⟨hw_m, hw_L2, he_m, he_L2, _⟩
    have hr : r < r + 1 := Nat.lt_succ_self r
    obtain ⟨hw_m', hw_L2', he_m', he_L2'⟩ := stronglyMeasurable_and_memLp_ppNext (hℱ_comp r hr)
      (hcomp_next r hr) ((ℱ (r + 1)).le 0) hf (hξ r hr) (hC r hr) (hM r hr) hw_m hw_L2 he_m he_L2
      (α r) (ηL r) η
    rw [ppSapefScaledVirtualIterate_def, ppSapefModel_succ, ppSapefResidual_succ]
    exact ⟨hw_m', hw_L2', he_m', he_L2', memLp_ppScaledVirtualIterate hw_L2' he_L2' η _⟩
include hf hℱ_comp hcomp_next hξ hC hM in
/-- Multi-round measurability and $L^2(\mu; E)$ closure of `ppNormSapefState`. -/
theorem stronglyMeasurable_and_memLp_ppNormSapefState :
    StronglyMeasurable[(ℱ r) 0] (ppNormSapefModel M g ξ C α ηL η T m w₀ r) ∧
    MemLp (ppNormSapefModel M g ξ C α ηL η T m w₀ r) 2 μ ∧
    (∀ k : Fin K, StronglyMeasurable[(ℱ r) 0] (ppNormSapefResidual M g ξ C α ηL η T m w₀ r k)) ∧
    (∀ k : Fin K, MemLp (ppNormSapefResidual M g ξ C α ηL η T m w₀ r k) 2 μ) ∧
    MemLp (ppNormSapefVirtualIterate M g ξ C α ηL η T m w₀ r) 2 μ := by
  obtain ⟨h1, h2, h3, h4, _⟩ := stronglyMeasurable_and_memLp_ppSapefState hf hℱ_comp hcomp_next
    hξ hC hM (α := α) (ηL := ηL) (η := η * participationRate K m) (m := m) (w₀ := w₀)
  rw [ppNormSapefVirtualIterate_def, ppNormSapefModel_def, ppNormSapefResidual_def]
  exact ⟨h1, h2, h3, h4, memLp_virtualIterate h2 h4 η⟩
end MultiRoundMeas
end UnbiasednessAndMeasurability
end PPDynamics

/-! ### Section 4: Active Compression Second Moment, PP Residual Recursion, and Stalling -/
section CompressionAndResidualPP
/-- Second-moment inflation factor $c_\delta := 2(2 - 1 / \delta)$ of a $\delta$-compressor. -/
def compSecondMomentFactor (δ : ℝ) : ℝ := 2 * (2 - 1 / δ)
theorem compSecondMomentFactor_def : compSecondMomentFactor = fun δ : ℝ ↦ 2 * (2 - 1 / δ) := by rfl
@[simp, grind =] theorem compSecondMomentFactor_apply (δ : ℝ) :
    compSecondMomentFactor δ = 2 * (2 - 1 / δ) := by rfl
private lemma norm_subset_avg_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K m : ℕ} (hm : 1 ≤ m) {S : Finset (Fin K)} (hcard : S.card = m) (v : Fin K → E) :
    ‖(m : ℝ)⁻¹ • ∑ k ∈ S, v k‖ ^ 2 ≤ (m : ℝ)⁻¹ * ∑ k ∈ S, ‖v k‖ ^ 2 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmpos.le), mul_pow]
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖v k‖)
  simp only [one_mul, one_pow, sum_const, hcard, nsmul_eq_mul, mul_one] at hcs
  have htri_sq : ‖∑ k ∈ S, v k‖ ^ 2 ≤ (∑ k ∈ S, ‖v k‖) ^ 2 := by
    have htri := norm_sum_le S v
    nlinarith [norm_nonneg (∑ k ∈ S, v k), sum_nonneg fun k (_ : k ∈ S) ↦ norm_nonneg (v k)]
  calc ((m : ℝ)⁻¹) ^ 2 * ‖∑ k ∈ S, v k‖ ^ 2
      ≤ ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * ∑ k ∈ S, ‖v k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (htri_sq.trans hcs) (sq_nonneg _)
    _ = (m : ℝ)⁻¹ * ∑ k ∈ S, ‖v k‖ ^ 2 := by rw [sq, mul_assoc, inv_mul_cancel_left₀ hmpos.ne']
section SubsetCompMoment
variable {Ω E : Type*} [NormedAddCommGroup E] {m₀ m_comp : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {K m : ℕ} {δ : ℝ} {C : Fin K → Ω → E → E} {u : Fin K → Ω → E}
/-- First inequality of the active-subset compression second-moment bound (`|S| = m ≥ 1`). -/
theorem integral_norm_subset_avg_comp_sq_le [NormedSpace ℝ E] (hm : 1 ≤ m) {S : Finset (Fin K)}
    (hcard : S.card = m) (hC : ∀ k : Fin K, IsRandomContractiveCompressor δ m₀ m_comp μ (C k))
    (hu_m : ∀ k ∈ S, StronglyMeasurable[m₀] (u k)) (hu_L2 : ∀ k ∈ S, MemLp (u k) 2 μ) :
    ∫ ω, ‖(m : ℝ)⁻¹ • ∑ k ∈ S, C k ω (u k ω)‖ ^ 2 ∂μ ≤
      (m : ℝ)⁻¹ * ∑ k ∈ S, ∫ ω, ‖C k ω (u k ω)‖ ^ 2 ∂μ := by
  have hC_L2 : ∀ k ∈ S, MemLp (fun ω ↦ C k ω (u k ω)) 2 μ :=
    fun k hk ↦ (hC k).memLp_comp (hu_m k hk) (hu_L2 k hk)
  have hint_k : ∀ k ∈ S, Integrable (fun ω ↦ ‖C k ω (u k ω)‖ ^ 2) μ :=
    fun k hk ↦ (hC_L2 k hk).integrable_norm_pow (by norm_num)
  calc ∫ ω, ‖(m : ℝ)⁻¹ • ∑ k ∈ S, C k ω (u k ω)‖ ^ 2 ∂μ
      ≤ ∫ ω, (m : ℝ)⁻¹ * (∑ k ∈ S, ‖C k ω (u k ω)‖ ^ 2) ∂μ := integral_mono
        (((memLp_finsetSum S hC_L2).const_smul (m : ℝ)⁻¹).integrable_norm_pow (by norm_num))
        ((integrable_finset_sum_pp S hint_k).const_mul (m : ℝ)⁻¹)
        fun ω ↦ norm_subset_avg_sq_le hm hcard fun k ↦ C k ω (u k ω)
    _ = (m : ℝ)⁻¹ * ∑ k ∈ S, ∫ ω, ‖C k ω (u k ω)‖ ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finset_sum_pp S hint_k]
/-- Second inequality of the active-subset compression second-moment bound (`c_δ = 2(2 - 1/δ)`). -/
theorem subset_avg_comp_second_moment_le [IsFiniteMeasure μ] (hm₀ : m₀ ≤ mΩ)
    (hm : 1 ≤ m) (hK : 0 < K) (S : Finset (Fin K))
    (hC : ∀ k : Fin K, IsRandomContractiveCompressor δ m₀ m_comp μ (C k))
    (hu_m : ∀ k ∈ S, StronglyMeasurable[m₀] (u k)) (hu_L2 : ∀ k ∈ S, MemLp (u k) 2 μ) :
    (m : ℝ)⁻¹ * ∑ k ∈ S, ∫ ω, ‖C k ω (u k ω)‖ ^ 2 ∂μ ≤
      (compSecondMomentFactor δ / (m : ℝ)) * ∑ k ∈ S, ∫ ω, ‖u k ω‖ ^ 2 ∂μ := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hδpos : 0 < δ := (isRandomContractiveCompressor_iff.mp (hC ⟨0, hK⟩)).1
  have hterm : ∀ k ∈ S,
      ∫ ω, ‖C k ω (u k ω)‖ ^ 2 ∂μ ≤ compSecondMomentFactor δ * ∫ ω, ‖u k ω‖ ^ 2 ∂μ := fun k hk ↦ by
    have hC_L2 := (hC k).memLp_comp (hu_m k hk) (hu_L2 k hk)
    have hC_sub := (hC k).integral_norm_sub_sq_le hm₀ (hu_m k hk) (hu_L2 k hk)
    have hint_d : Integrable (fun ω ↦ ‖C k ω (u k ω) - u k ω‖ ^ 2) μ := by
      simpa only [Pi.sub_apply] using (hC_L2.sub (hu_L2 k hk)).integrable_norm_pow (by norm_num)
    have hint_u := (hu_L2 k hk).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have hsplit : ∫ ω, ‖C k ω (u k ω)‖ ^ 2 ∂μ ≤
        2 * (∫ ω, ‖C k ω (u k ω) - u k ω‖ ^ 2 ∂μ) + 2 * (∫ ω, ‖u k ω‖ ^ 2 ∂μ) := by
      calc ∫ ω, ‖C k ω (u k ω)‖ ^ 2 ∂μ
          ≤ ∫ ω, (2 * ‖C k ω (u k ω) - u k ω‖ ^ 2 + 2 * ‖u k ω‖ ^ 2) ∂μ := integral_mono
            (hC_L2.integrable_norm_pow (by norm_num))
            ((hint_d.const_mul 2).add (hint_u.const_mul 2)) fun ω ↦ by
              have htri : ‖C k ω (u k ω)‖ ≤ ‖C k ω (u k ω) - u k ω‖ + ‖u k ω‖ := by
                simpa [sub_add_cancel] using norm_add_le (C k ω (u k ω) - u k ω) (u k ω)
              nlinarith [norm_nonneg (C k ω (u k ω)), sq_nonneg (‖C k ω (u k ω) - u k ω‖ - ‖u k ω‖)]
        _ = 2 * (∫ ω, ‖C k ω (u k ω) - u k ω‖ ^ 2 ∂μ) + 2 * (∫ ω, ‖u k ω‖ ^ 2 ∂μ) := by
            rw [integral_add (f := fun ω ↦ 2 * ‖C k ω (u k ω) - u k ω‖ ^ 2)
              (g := fun ω ↦ 2 * ‖u k ω‖ ^ 2) (hint_d.const_mul 2) (hint_u.const_mul 2),
              integral_const_mul, integral_const_mul]
    rw [compSecondMomentFactor_apply]; linarith [hC_sub, hδpos]
  calc (m : ℝ)⁻¹ * ∑ k ∈ S, ∫ ω, ‖C k ω (u k ω)‖ ^ 2 ∂μ
      ≤ (m : ℝ)⁻¹ * ∑ k ∈ S, compSecondMomentFactor δ * ∫ ω, ‖u k ω‖ ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) (inv_nonneg.mpr hmpos.le)
    _ = (compSecondMomentFactor δ / (m : ℝ)) * ∑ k ∈ S, ∫ ω, ‖u k ω‖ ^ 2 ∂μ := by
        rw [← mul_sum]; field_simp [hmpos.ne']
end SubsetCompMoment

/-- Partial-participation residual contraction factor $\rho_r^{\mathrm{PP}} = (1 - p) + p\rho_r$. -/
def ppRhoFactor (p δ α_r s_r : ℝ) : ℝ := (1 - p) + p * rhoFactor δ α_r s_r
theorem ppRhoFactor_def : ppRhoFactor = fun p δ α_r s_r : ℝ ↦ (1 - p) + p * rhoFactor δ α_r s_r :=
  by rfl
@[simp, grind =] theorem ppRhoFactor_apply (p δ α_r s_r : ℝ) :
    ppRhoFactor p δ α_r s_r = (1 - p) + p * rhoFactor δ α_r s_r := by rfl
/-- Expanded formula for `ppRhoFactor`. -/
theorem ppRhoFactor_eq_expanded (p δ α_r s_r : ℝ) : ppRhoFactor p δ α_r s_r =
    (1 - p) + p * (1 - 1 / δ) * (2 * (1 - α_r) ^ 2 + 24 * α_r ^ 2 * s_r ^ 2) := by
  rw [ppRhoFactor_apply, rhoFactor_def]; ring
/-- Nonnegativity of `ppRhoFactor` whenever $0 \le p \le 1$ and $\delta \ge 1$. -/
theorem ppRhoFactor_nonneg {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 1 ≤ δ) (α_r s_r : ℝ) :
    0 ≤ ppRhoFactor p δ α_r s_r := by
  have h1δ : 0 ≤ 1 - 1 / δ := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hδ)).mpr hδ)
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rw [ppRhoFactor_eq_expanded]; positivity
/-- **One-round residual energy recursion under partial participation**. -/
theorem pp_residual_energy_recursion_le {Ω E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m_comp m_next : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K m T : ℕ} {L σ β ν δ : ℝ} {f : Fin K → E → ℝ} {g : Fin K → E → E}
    {ξ : Fin K → ℕ → Ω → E} {C : Fin K → Ω → E → E} {M : Ω → Finset (Fin K)}
    (hℱ_comp : ℱ T ≤ m_comp) (hm_next : m_next ≤ mΩ) (hT : 1 ≤ T) (hδ : 1 ≤ δ)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ) (hHet : IsGradientDissimilar g β ν)
    (hC : ∀ k : Fin K, IsRandomContractiveCompressor δ (ℱ T) m_comp μ (C k))
    (hM : IsUniformClientSample m m_comp m_next μ M) {w : Ω → E} {e : Fin K → Ω → E}
    (hw_m : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_m : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k)) (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α : ℝ) {η₀ : ℝ} (hη : 0 ≤ η₀) (hηLT : η₀ * L * (T : ℝ) ≤ 1 / 8) :
    ∫ ω, avgResidualEnergy (ppNextResidual M g ξ w e α η₀ T C) ω ∂μ ≤
      ppRhoFactor (participationRate K m) δ α (η₀ * L * (T : ℝ)) *
        (∫ ω, avgResidualEnergy e ω ∂μ) +
      participationRate K m * (1 - 1 / δ) *
        (residGradForcing L β η₀ T (∫ ω, ‖globalGrad g (w ω)‖ ^ 2 ∂μ) +
          residNoiseForcing L σ ν η₀ T) := by
  let eFull := nextResidual g ξ w e α η₀ T C
  have heFull_m := stronglyMeasurable_nextResidual hℱ_comp hf hξ hC hw_m hw_L2 he_m he_L2 α η₀
  have heFull_L2 := memLp_nextResidual hf hξ hC hw_m hw_L2 he_m he_L2 α η₀
  have heNext_L2 : ∀ k : Fin K, MemLp (ppNextResidual M g ξ w e α η₀ T C k) 2 μ := fun k ↦
    hM.memLp_eval hm_next (V := fun S ω ↦ if k ∈ S then eFull k ω else e k ω)
      fun _ _ ↦ by split_ifs; exacts [heFull_L2 k, he_L2 k]
  have hk_eq : ∀ k : Fin K, ∫ ω, ‖ppNextResidual M g ξ w e α η₀ T C k ω‖ ^ 2 ∂μ =
      participationRate K m * (∫ ω, ‖eFull k ω‖ ^ 2 ∂μ) +
        (1 - participationRate K m) * (∫ ω, ‖e k ω‖ ^ 2 ∂μ) := fun k ↦ by
    let Δ : Ω → ℝ := fun ω ↦ ‖eFull k ω‖ ^ 2 - ‖e k ω‖ ^ 2
    have hΔ_m : StronglyMeasurable[m_comp] Δ := ((heFull_m k).norm.pow 2).sub
      (((he_m k).mono ((ℱ.mono (Nat.zero_le T)).trans hℱ_comp)).norm.pow 2)
    have hint_f := (heFull_L2 k).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have hint_e := (he_L2 k).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have hΔ_i : Integrable Δ μ := hint_f.sub hint_e
    let Zk : Finset (Fin K) → Ω → ℝ := fun S ω ↦ if k ∈ S then Δ ω else 0
    have hZ_i : Integrable (fun ω ↦ Zk (M ω) ω) μ := hM.integrable_eval hm_next fun S _ ↦ by
      dsimp only [Zk]; split_ifs; exacts [hΔ_i, integrable_zero _ _ _]
    have hpt : (fun ω ↦ ‖ppNextResidual M g ξ w e α η₀ T C k ω‖ ^ 2) =
        fun ω ↦ ‖e k ω‖ ^ 2 + Zk (M ω) ω := by
      ext ω; dsimp only [Zk, Δ, eFull]; rw [ppNextResidual_apply]; split_ifs <;> ring
    rw [hpt, integral_add hint_e hZ_i, hM.integral_eval_eq (Z := Zk) hm_next
      (fun S _ ↦ by dsimp only [Zk]; split_ifs; exacts [hΔ_m, stronglyMeasurable_const])
      (fun S _ ↦ by dsimp only [Zk]; split_ifs; exacts [hΔ_i, integrable_zero _ _ _]),
      sum_congr rfl fun S _ ↦ show ∫ ω, Zk S ω ∂μ = (if k ∈ S then (1 : ℝ) else 0) * ∫ ω, Δ ω ∂μ by
        dsimp only [Zk]; split_ifs <;> simp,
      ← sum_mul, ← mul_assoc, inv_choose_mul_sum_ite_mem_eq hM.1 hM.2.1 k,
      show ∫ ω, Δ ω ∂μ = (∫ ω, ‖eFull k ω‖ ^ 2 ∂μ) - ∫ ω, ‖e k ω‖ ^ 2 ∂μ from
        integral_sub hint_f hint_e, participationRate_apply]; ring
  have hexact : ∫ ω, avgResidualEnergy (ppNextResidual M g ξ w e α η₀ T C) ω ∂μ =
      participationRate K m * (∫ ω, avgResidualEnergy eFull ω ∂μ) +
        (1 - participationRate K m) * (∫ ω, avgResidualEnergy e ω ∂μ) := by
    rw [integral_avgResidualEnergy_eq heNext_L2, sum_congr rfl fun k _ ↦ hk_eq k, sum_add_distrib,
      ← mul_sum, ← mul_sum, integral_avgResidualEnergy_eq heFull_L2,
      integral_avgResidualEnergy_eq he_L2]; ring
  rw [hexact, ppRhoFactor_apply]
  linarith [mul_le_mul_of_nonneg_left (residual_energy_recursion_le hM.total_pos hT hδ hf hξ hHet hC
    hw_m hw_L2 he_m he_L2 α hη hηLT) (participationRate_nonneg K m)]
/-- Without step-ahead ($\alpha_r = 0$), $\rho_r^{\mathrm{PP}} = 1 + p(1 - 2 / \delta)$. -/
theorem ppRhoFactor_zero_alpha (p δ s_r : ℝ) : ppRhoFactor p δ 0 s_r = 1 + p * (1 - 2 / δ) := by
  rw [ppRhoFactor_apply, rhoFactor_def]; ring
/-- Stalling of classical Error Feedback ($\alpha_r = 0$) for $p \ge 0$ and $\delta \ge 2$. -/
theorem one_le_ppRhoFactor_zero_alpha {p δ : ℝ} (hp : 0 ≤ p) (hδ : 2 ≤ δ) (s_r : ℝ) :
    1 ≤ ppRhoFactor p δ 0 s_r := by
  rw [ppRhoFactor_zero_alpha]; nlinarith [(div_le_one (by linarith)).mpr hδ]
/-- Strict divergence of the EF residual factor ($\alpha_r = 0$) for $p > 0$ and $\delta > 2$. -/
theorem one_lt_ppRhoFactor_zero_alpha {p δ : ℝ} (hp : 0 < p) (hδ : 2 < δ) (s_r : ℝ) :
    1 < ppRhoFactor p δ 0 s_r := by
  rw [ppRhoFactor_zero_alpha]; nlinarith [(div_lt_one (by linarith)).mpr hδ]
/-- Strict improvement of step-ahead over $\alpha_r = 0$ under partial participation. -/
theorem ppRhoFactor_lt_zero_alpha {p δ α_r s_r : ℝ}
    (hp : 0 < p) (hδ : 1 < δ) (hα0 : 0 < α_r) (hα2 : α_r < 2 / (1 + 12 * s_r ^ 2)) :
    ppRhoFactor p δ α_r s_r < ppRhoFactor p δ 0 s_r := by
  have hsub := rhoFactor_sub_rhoEF_lt_zero_of_lt_two_mul_optAlpha hδ hα0 hα2
  rw [ppRhoFactor_apply, ppRhoFactor_apply, rhoFactor_zero]; nlinarith
/-- Global optimality of $\alpha_r^\star(s_r) = \mathrm{optAlpha}(s_r)$ for `ppRhoFactor`. -/
theorem ppRhoFactor_optAlpha_le {p δ : ℝ} (hp : 0 ≤ p) (hδ : 1 ≤ δ) (α_r s_r : ℝ) :
    ppRhoFactor p δ (optAlpha s_r) s_r ≤ ppRhoFactor p δ α_r s_r := by
  have hmin := rhoMin_le_rhoFactor hδ α_r s_r
  rw [← rhoFactor_optAlpha_eq_rhoMin] at hmin
  rw [ppRhoFactor_apply, ppRhoFactor_apply]; nlinarith
end CompressionAndResidualPP
end Papers.arxiv_2601_20738
end
