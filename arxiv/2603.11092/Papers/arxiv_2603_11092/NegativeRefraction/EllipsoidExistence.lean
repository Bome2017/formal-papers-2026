module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2603_11092.NegativeRefraction.EllipsoidDiscrete

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UrysohnsLemma
import Papers.arxiv_2603_11092.NegativeRefraction.DiscreteApprox

/-!
# Existence of Weak Solutions for Ellipsoid Refractors (`-1 < κ < 0`)

Formalization of Theorems 4.2 and 4.3 in Sections 4.4 and 4.5 of Haokun Sui and Feida Jiang,
*Far field refraction problem with loss of energy in negative refractive index material*
(`arXiv:2603.11092v1`), establishing existence of weak solutions to the far-field refraction
problem with Fresnel energy loss for `-1 < κ < 0`, first for finite discrete target measures and
then for general finite Borel (Radon) measures.

## Main declarations

* **Discrete existence**: `exists_discrete_ellipsoid_weakSolution`,
  `ellipsoidSingleDir_strict_energy`.
* **General Radon measure existence**: `exists_ellipsoid_weakSolution`.

## Source correspondence

`manuscript.tex` (`arXiv:2603.11092v1`):
`\label{thm4.2}`, `\label{thm4.3}` (`(4.14)`).

## Source notes

In the proof of `\label{thm4.2}` in `arXiv:2603.11092v1` (line 1293), the perturbation of the
minimizer `b*` of `d(b) = ∑ b_i` writes `ξ > 1` (copied from `\label{thm3.3}`, which maximizes
`d(b)` for hyperboloid refractors); for ellipsoid refractors where
`ρ(x) = min_i b_i / (1 - κ m_i · x)` and `d(b)` is minimized, decreasing `b_j*` via `0 < ξ < 1`
decreases `d(b)` while shrinking the other trace sets `T(b_ξ, {m_i}) \ E(b_ξ) ⊆ T(b*, {m_i})`. The
proof here uses `0 < ξ < 1`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

noncomputable section

namespace Papers.arxiv_2603_11092

/-! ### Theorem 4.2: Existence of Weak Solutions for Discrete Target Measures -/

private lemma discreteEllipsoidMeasureVal_le_of_update_le {n l : ℕ} [NeZero l] {κ σ α β : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar) (hm_inj : Function.Injective m)
    {b₀ : Fin l → ℝ} (hb₀ : ∀ i, 0 < b₀ i) {j : Fin l} {c : ℝ} (hc_pos : 0 < c)
    (hc_le : c ≤ b₀ j) {f : UnitSphere n → ℝ} (hf_nonneg : ∀ x ∈ S, 0 ≤ f x)
    (hf_int : IntegrableOn f S (sphereMeasure n)) {i : Fin l} (hij : i ≠ j) :
    ellipsoidRefractorMeasureVal κ σ α β S Sstar
        (discreteEllipsoid κ m (Function.update b₀ j c)) f {m i} ≤
      ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b₀) f {m i} := by
  let b₁ := Function.update b₀ j c
  have hb₁_pos : ∀ k, 0 < b₁ k := fun k ↦ by
    dsimp only [b₁]; by_cases hk : k = j
    · subst hk; simpa using hc_pos
    · simpa [hk] using hb₀ k
  have hb₁_le : ∀ k, b₁ k ≤ b₀ k := fun k ↦ by
    dsimp only [b₁]; by_cases hk : k = j
    · subst hk; simpa using hc_le
    · simp [hk]
  have hρ₀ := isEllipsoidRefractor_discreteEllipsoid hκ₁ hκ₂ (S := S) hm hb₀
  have hρ₁ := isEllipsoidRefractor_discreteEllipsoid hκ₁ hκ₂ (S := S) hm hb₁_pos
  have hle_pt : ∀ x, discreteEllipsoid κ m b₁ x ≤ discreteEllipsoid κ m b₀ x := fun x ↦ by
    obtain ⟨k, hk⟩ := exists_eq_discreteEllipsoid κ m b₀ x
    rw [hk]
    exact (discreteEllipsoid_le κ m b₁ k x).trans (by
      rw [ellipsoidRadius_def, ellipsoidRadius_def]
      exact div_le_div_of_nonneg_right (hb₁_le k)
        (one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂ (m k) x).le)
  let T₁ := ellipsoidTraceMap κ S Sstar (discreteEllipsoid κ m b₁) {m i}
  let T₀ := ellipsoidTraceMap κ S Sstar (discreteEllipsoid κ m b₀) {m i}
  let E₁ := ellipsoidSingularSet κ S Sstar (discreteEllipsoid κ m b₁)
  let E₀ := ellipsoidSingularSet κ S Sstar (discreteEllipsoid κ m b₀)
  have hsub : T₁ \ (E₁ ∪ E₀) ⊆ T₀ := by
    intro x ⟨hxT₁, hxnotE⟩
    obtain ⟨k, hk⟩ := exists_eq_discreteEllipsoid κ m b₁ x
    have hmkN : m k ∈ ellipsoidRefractorMap κ S Sstar (discreteEllipsoid κ m b₁) x :=
      ⟨hm k, b₁ k, hb₁_pos k, hk, fun y _ ↦ discreteEllipsoid_le κ m b₁ k y⟩
    have hmiN : m i ∈ ellipsoidRefractorMap κ S Sstar (discreteEllipsoid κ m b₁) x := by
      obtain ⟨_, m', hm'eq, hm'N⟩ := hxT₁; rw [Set.mem_singleton_iff] at hm'eq; exact hm'eq ▸ hm'N
    have hki : k = i := by
      by_contra hne; exact hxnotE (Or.inl ⟨hxT₁.1, m k, hmkN, m i, hmiN, fun h ↦ hne (hm_inj h)⟩)
    have hρ₁x : discreteEllipsoid κ m b₁ x = ellipsoidRadius κ (m i) (b₀ i) x := by
      rw [hk, hki]; simp only [b₁, Function.update_of_ne hij]
    exact discreteEllipsoid_mem_traceMap_of_eq hm hb₀ hxT₁.1
      (le_antisymm (discreteEllipsoid_le κ m b₀ i x) (hρ₁x ▸ hle_pt x))
  have hnull_E : sphereMeasure n (E₁ ∪ E₀) = 0 :=
    measure_union_null
      (sphereMeasure_ellipsoidSingularSet_eq_zero hκ₁ hκ₂ hS.isCompact hbd hadm hρ₁)
      (sphereMeasure_ellipsoidSingularSet_eq_zero hκ₁ hκ₂ hS.isCompact hbd hadm hρ₀)
  have hae_T₁ : T₁ \ (E₁ ∪ E₀) =ᵐ[sphereMeasure n] T₁ := by
    rw [ae_eq_set]
    refine ⟨by simp, ?_⟩
    rw [Set.sdiff_sdiff_right_self]
    exact measure_mono_null Set.inter_subset_right hnull_E
  have hcongr_val : ellipsoidRefractorMeasureVal κ σ α β S Sstar
        (discreteEllipsoid κ m b₁) f {m i} =
      ∫ x in T₁ \ (E₁ ∪ E₀),
        f x * ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b₀) x
        ∂(sphereMeasure n) := by
    rw [ellipsoidRefractorMeasureVal_def, ← Measure.restrict_congr_set hae_T₁]
    refine setIntegral_congr_ae₀
      ((measurableSet_ellipsoidTraceMap_of_borel hκ₁ hκ₂ hS.isCompact hSstar hbd hadm hρ₁
        (measurableSet_singleton _)).diff (NullMeasurableSet.of_null hnull_E)) ?_
    filter_upwards with x ⟨hxT₁, hxnotE⟩
    have hxT₀ := hsub ⟨hxT₁, hxnotE⟩
    have hd₁ : ellipsoidDirAt κ S Sstar (discreteEllipsoid κ m b₁) x = m i := by
      obtain ⟨hxS, m', hm'eq, hm'N⟩ := hxT₁; rw [Set.mem_singleton_iff] at hm'eq
      exact ellipsoidDirAt_eq_of_mem ⟨hxS, fun h ↦ hxnotE (Or.inl h)⟩ (hm'eq ▸ hm'N)
    have hd₀ : ellipsoidDirAt κ S Sstar (discreteEllipsoid κ m b₀) x = m i := by
      obtain ⟨hxS, m', hm'eq, hm'N⟩ := hxT₀; rw [Set.mem_singleton_iff] at hm'eq
      exact ellipsoidDirAt_eq_of_mem ⟨hxS, fun h ↦ hxnotE (Or.inr h)⟩ (hm'eq ▸ hm'N)
    simp only [ellipsoidFresnelTransmit_def, hd₁, hd₀]
  rw [hcongr_val, ellipsoidRefractorMeasureVal_def]
  exact setIntegral_mono_set
    ((integrableOn_mul_ellipsoidFresnelTransmit hκ₁ hκ₂ hσ hα hβ hαβ hS.isCompact hSstar hbd
      hadm hρ₀ hf_int).mono_set
      (ellipsoidTraceMap_subset κ S Sstar (discreteEllipsoid κ m b₀) {m i}))
    (ellipsoidFresnelTransmit_ae_mul_nonneg hκ₁ hκ₂ hσ hα hβ hαβ hS.isCompact hadm hρ₀
      hf_nonneg {m i})
    (Eventually.of_forall hsub)

private lemma discreteEllipsoid_strict_zero {n l : ℕ} [NeZero l] (hn : 2 ≤ n) {κ σ ε α β : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hε : 0 < ε) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar) (hm_inj : Function.Injective m)
    {g : Fin l → ℝ} (hg : ∀ i, 0 < g i) {f : UnitSphere n → ℝ}
    (hf_int : IntegrableOn f S (sphereMeasure n)) {c_f : ℝ} (hc_f_pos : 0 < c_f)
    (hf_ge : ∀ x ∈ S, c_f ≤ f x)
    (henergy' : ∑ i : Fin l, g i ≤
      (1 - fresnelBoundNegOneLt κ σ ε) * ∫ x in S, f x ∂(sphereMeasure n))
    {b₀ : Fin l → ℝ} (hb₀_pos : ∀ i, 0 < b₀ i)
    (hge0 : g 0 ≤ ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b₀) f {m 0})
    (heq_other : ∀ j : Fin l, j ≠ 0 →
      ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b₀) f {m j} = g j) :
    g 0 < ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b₀) f {m 0} := by
  refine lt_of_le_of_ne hge0 fun hEq0 ↦ ?_
  have hf_nonneg : ∀ x ∈ S, 0 ≤ f x := fun x hx ↦ hc_f_pos.le.trans (hf_ge x hx)
  have hadm₀ := hadm_of_add_eps hε hadm
  have hρ₀ := isEllipsoidRefractor_discreteEllipsoid hκ₁ hκ₂ (S := S) hm hb₀_pos
  have hsum_eq := sum_discreteEllipsoidMeasureVal_eq hκ₁ hκ₂ hσ hα hβ hαβ hS hSstar hbd hadm₀
    hm hm_inj hb₀_pos hf_nonneg hf_int
  have hsum_G : ∑ i : Fin l, ellipsoidRefractorMeasureVal κ σ α β S Sstar
      (discreteEllipsoid κ m b₀) f {m i} = ∑ i : Fin l, g i :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : i = 0
      · subst hi; exact hEq0.symm
      · exact heq_other i hi
  have hbounds := ellipsoidFresnel_bounds hκ₁ hκ₂ hε hσ hα hβ hαβ hadm hρ₀
  let c₀ : ℝ := 1 - fresnelBoundNegOneLt κ σ ε
  have hint_le : ∫ x in S, f x *
      ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b₀) x ∂(sphereMeasure n) ≤
      ∫ x in S, f x * c₀ ∂(sphereMeasure n) := by
    rw [integral_mul_const, mul_comm, ← hsum_eq, hsum_G]; exact henergy'
  have hdiff_eq : (fun x ↦ f x *
      (ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b₀) x - c₀)) =
      (fun x ↦ f x * ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b₀) x -
        f x * c₀) := funext fun x ↦ mul_sub _ _ _
  have hdiff_int : IntegrableOn (fun x ↦ f x *
      (ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b₀) x - c₀))
      S (sphereMeasure n) := by
    rw [hdiff_eq]
    exact (integrableOn_mul_ellipsoidFresnelTransmit hκ₁ hκ₂ hσ hα hβ hαβ hS.isCompact hSstar hbd
      hadm₀ hρ₀ hf_int).sub (hf_int.mul_const c₀)
  have hdiff_nn : 0 ≤ᵐ[(sphereMeasure n).restrict S] fun x ↦ f x *
      (ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b₀) x - c₀) := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact mul_nonneg (hf_nonneg x hx) (sub_nonneg.mpr (hbounds.2.2 x hx).2.1)
  have hdiff_zero : (fun x ↦ f x *
      (ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b₀) x - c₀)) =ᵐ[
        (sphereMeasure n).restrict S] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp
      (le_antisymm ?_ (integral_nonneg_of_ae hdiff_nn))
    have hsub_eq : ∫ x in S, f x *
        (ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b₀) x - c₀)
        ∂(sphereMeasure n) =
        (∫ x in S, f x * ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b₀) x
          ∂(sphereMeasure n)) - ∫ x in S, f x * c₀ ∂(sphereMeasure n) := by
      rw [hdiff_eq]
      exact integral_sub
        (integrableOn_mul_ellipsoidFresnelTransmit hκ₁ hκ₂ hσ hα hβ hαβ hS.isCompact hSstar hbd
          hadm₀ hρ₀ hf_int)
        (hf_int.mul_const c₀)
    linarith
  let T₀ := ellipsoidTraceMap κ S Sstar (discreteEllipsoid κ m b₀) {m 0}
  let E₀ := ellipsoidSingularSet κ S Sstar (discreteEllipsoid κ m b₀)
  let A : Set (UnitSphere n) := {x ∈ T₀ \ E₀ |
    fresnelReflect κ σ α β ⟪(x : EuclideanSpace ℝ (Fin n)), (m 0 : EuclideanSpace ℝ (Fin n))⟫_ℝ =
      fresnelBoundNegOneLt κ σ ε}
  have hT₀_pos : 0 < sphereMeasure n T₀ := by
    by_contra h0
    have hval0 : ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b₀) f
        {m 0} = 0 := by
      rw [ellipsoidRefractorMeasureVal_def,
        Measure.restrict_eq_zero.mpr (nonpos_iff_eq_zero.mp (not_lt.mp h0)), integral_zero_measure]
    linarith [hg 0]
  have hE₀_null := sphereMeasure_ellipsoidSingularSet_eq_zero hκ₁ hκ₂ hS.isCompact hbd hadm₀ hρ₀
  have hbad_null : sphereMeasure n ((T₀ \ E₀) \ A) = 0 := by
    have hsubT : T₀ \ E₀ ⊆ S :=
      Set.sdiff_subset.trans (ellipsoidTraceMap_subset κ S Sstar (discreteEllipsoid κ m b₀) {m 0})
    have hmeas_zero : (sphereMeasure n).restrict (T₀ \ E₀)
        {x | f x * (ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b₀) x -
          c₀) ≠ 0} = 0 := by
      simpa [ae_iff] using ae_restrict_of_ae_restrict_of_subset hsubT hdiff_zero
    have hset_meas : NullMeasurableSet (T₀ \ E₀) (sphereMeasure n) :=
      (measurableSet_ellipsoidTraceMap_of_borel hκ₁ hκ₂ hS.isCompact hSstar hbd hadm₀ hρ₀
        (measurableSet_singleton _)).diff (NullMeasurableSet.of_null hE₀_null)
    rw [Measure.restrict_apply₀' hset_meas] at hmeas_zero
    have hsub_null : (T₀ \ E₀) \ A ⊆
        {x | f x * (ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b₀) x -
          c₀) ≠ 0} ∩ (T₀ \ E₀) := by
      rintro x ⟨⟨hxT, hxnotE⟩, hxnotA⟩
      refine ⟨fun hmul0 ↦ hxnotA ⟨⟨hxT, hxnotE⟩, ?_⟩, ⟨hxT, hxnotE⟩⟩
      have ht_eq : ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b₀) x = c₀ :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (hc_f_pos.trans_le (hf_ge x hxT.1)).ne')
      have hd0 : ellipsoidDirAt κ S Sstar (discreteEllipsoid κ m b₀) x = m 0 := by
        obtain ⟨hxS, m', hm'eq, hm'N⟩ := hxT; rw [Set.mem_singleton_iff] at hm'eq
        exact ellipsoidDirAt_eq_of_mem ⟨hxS, hxnotE⟩ (hm'eq ▸ hm'N)
      rw [ellipsoidFresnelTransmit_def, hd0, fresnelTransmit_def] at ht_eq
      dsimp only [c₀] at ht_eq; linarith
    exact measure_mono_null hsub_null hmeas_zero
  have hA_pos : 0 < sphereMeasure n A := by
    have h1 : sphereMeasure n T₀ ≤ sphereMeasure n (T₀ \ E₀) + sphereMeasure n E₀ :=
      (measure_mono fun x hx ↦ by by_cases h : x ∈ E₀ <;> simp [hx, h]).trans (measure_union_le _ _)
    have h2 : sphereMeasure n (T₀ \ E₀) ≤ sphereMeasure n A + sphereMeasure n ((T₀ \ E₀) \ A) :=
      (measure_mono fun x hx ↦ by by_cases h : x ∈ A <;> simp [hx, h]).trans (measure_union_le _ _)
    rw [hE₀_null, add_zero] at h1; rw [hbad_null, add_zero] at h2
    exact hT₀_pos.trans_le (h1.trans h2)
  exact infinite_inner_image_of_sphereMeasure_pos hn hA_pos (m 0)
    ((finite_fresnelReflect_preimage_neg_one_lt hκ₁ hκ₂ hσ hα hβ hαβ
      (fresnelBoundNegOneLt κ σ ε)).subset (by
      rintro _ ⟨x, hxA, rfl⟩
      exact ⟨⟨hadm₀ x hxA.1.1.1 (m 0) (hm 0),
        real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere x)
          (norm_eq_of_mem_sphere (m 0))⟩, hxA.2⟩))

/-- Existence of a discrete ellipsoid weak solution for `-1 < κ < 0` with `[NeZero l]` target
directions, attaining exact equality `G(b₀, {m i}) = g i` for `i ≠ 0` and strict inequality
`g 0 < G(b₀, {m 0})` at index `0`. -/
theorem exists_discrete_ellipsoid_weakSolution {n l : ℕ} [NeZero l] (hn : 2 ≤ n)
    {κ σ ε α β : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hε : 0 < ε)
    (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) {S Sstar : Set (UnitSphere n)}
    (hS : IsClosed S) (hSstar : IsClosed Sstar) (hSne : S.Nonempty)
    (hbd : sphereMeasure n (S \ interior S) = 0)
    (hadm : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar) (hm_inj : Function.Injective m)
    {g : Fin l → ℝ} (hg : ∀ i, 0 < g i) {f : UnitSphere n → ℝ}
    (hf_int : IntegrableOn f S (sphereMeasure n)) (hf_pos : ∃ c_f > 0, ∀ x ∈ S, c_f ≤ f x)
    (henergy : (1 / (1 - fresnelBoundNegOneLt κ σ ε)) * (∑ i : Fin l, g i) ≤
      ∫ x in S, f x ∂(sphereMeasure n)) :
    ∃ b₀ : Fin l → ℝ, b₀ 0 = 1 ∧ (∀ i, 0 < b₀ i) ∧
      (∀ i, i ≠ 0 →
        ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b₀) f {m i} = g i) ∧
      g 0 < ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b₀) f {m 0} ∧
      IsEllipsoidWeakSolution κ σ α β S Sstar f
        (∑ i : Fin l, ENNReal.ofReal (g i) • Measure.dirac (m i))
        (discreteEllipsoid κ m b₀) := by
  obtain ⟨c_f, hc_f_pos, hf_ge⟩ := hf_pos
  have hf_nonneg : ∀ x ∈ S, 0 ≤ f x := fun x hx ↦ hc_f_pos.le.trans (hf_ge x hx)
  have hadm₀ := hadm_of_add_eps hε hadm
  obtain ⟨x₀, hx₀⟩ := hSne
  have hε_le : κ + ε ≤ 1 :=
    (hadm x₀ hx₀ (m ⟨0, Nat.pos_of_ne_zero (NeZero.ne l)⟩)
      (hm ⟨0, Nat.pos_of_ne_zero (NeZero.ne l)⟩)).trans
      (real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere x₀)
        (norm_eq_of_mem_sphere (m ⟨0, Nat.pos_of_ne_zero (NeZero.ne l)⟩)))
  have h1mC_pos : 0 < 1 - fresnelBoundNegOneLt κ σ ε :=
    sub_pos.mpr (fresnelBoundNegOneLt_lt_one hκ₁ hκ₂ hσ hε hε_le)
  have henergy' : ∑ i : Fin l, g i ≤
      (1 - fresnelBoundNegOneLt κ σ ε) * ∫ x in S, f x ∂(sphereMeasure n) := by
    have hmul := mul_le_mul_of_nonneg_left henergy h1mC_pos.le
    rwa [one_div, ← mul_assoc, mul_inv_cancel₀ h1mC_pos.ne', one_mul] at hmul
  let b_bar : Fin l → ℝ := fun i ↦ if i = 0 then 1 else 2 / (1 + κ)
  let τ : ℝ := (1 + κ) / 2
  have hτ_pos : 0 < τ := half_pos (by linarith)
  let Rτ : Set (Fin l → ℝ) := {b : Fin l → ℝ | b 0 = 1 ∧ ∀ j, j ≠ 0 → τ < b j}
  let Box : Set (Fin l → ℝ) :=
    Set.univ.pi fun i ↦ if i = 0 then Set.Icc (1 : ℝ) 1 else Set.Icc (1 + κ) (2 / (1 + κ))
  have hBox_compact : IsCompact Box :=
    isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc
  let KW : Set (Fin l → ℝ) :=
    {b ∈ ellipsoidDiscreteSet κ σ α β S Sstar f m g | ∀ i, b i ≤ b_bar i}
  have hKW_sub_Box : KW ⊆ Box := fun b ⟨hbW, hble⟩ i _ ↦ by
    have hcoord := ellipsoidDiscreteSet_coord_gt hκ₁ hκ₂ hε hσ hα hβ hαβ hS hSstar hbd hadm
      hm hm_inj hg hf_nonneg hf_int henergy' hbW
    change b i ∈ if i = 0 then Set.Icc (1 : ℝ) 1 else Set.Icc (1 + κ) (2 / (1 + κ))
    split_ifs with hi0
    · subst hi0; exact ⟨hbW.1.ge, hbW.1.le⟩
    · exact ⟨(hcoord.2 i hi0).le, by simpa [b_bar, hi0] using hble i⟩
  have hBox_sub_Rτ : Box ⊆ Rτ := fun b hb ↦ by
    have h0 : b 0 ∈ Set.Icc (1 : ℝ) 1 := by simpa using hb 0 (Set.mem_univ _)
    refine ⟨le_antisymm h0.2 h0.1, fun j hj0 ↦ ?_⟩
    have hj : b j ∈ Set.Icc (1 + κ) (2 / (1 + κ)) := by simpa [hj0] using hb j (Set.mem_univ _)
    dsimp only [τ]; linarith [hj.1]
  have hKW_closed : IsClosed KW := IsSeqClosed.isClosed fun u b hu hlim ↦ by
    have hb_Rτ : b ∈ Rτ := hBox_sub_Rτ (hBox_compact.isClosed.isSeqClosed
      (fun k ↦ hKW_sub_Box (hu k)) hlim)
    refine ⟨⟨hb_Rτ.1, fun i ↦ by
      by_cases hi : i = 0
      · subst hi; linarith [hb_Rτ.1]
      · exact hτ_pos.trans (hb_Rτ.2 i hi), fun i hi0 ↦ ?_⟩, fun i ↦
      le_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hlim)
        (Eventually.of_forall fun k ↦ (hu k).2 i)⟩
    have hcont := (continuousOn_discreteEllipsoidMeasureVal hκ₁ hκ₂ hσ hα hβ hαβ hτ_pos hS hSstar
      hbd hadm₀ hm hf_nonneg hf_int i) b hb_Rτ
    exact le_of_tendsto (hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hlim (Eventually.of_forall fun k ↦ hBox_sub_Rτ (hKW_sub_Box (hu k)))))
      (Eventually.of_forall fun k ↦ (hu k).1.2.2 i hi0)
  let d : (Fin l → ℝ) → ℝ := fun b ↦ ∑ i : Fin l, b i
  have hd_cont : Continuous d := by fun_prop
  obtain ⟨b₀, hb₀_KW, hb₀_min⟩ := (hBox_compact.of_isClosed_subset hKW_closed
    hKW_sub_Box).exists_isMinOn
    ⟨b_bar, ellipsoidDiscreteSet_nonempty hκ₁ hκ₂ hS hbd hadm₀ hm hm_inj hg f, fun _ ↦ le_rfl⟩
    hd_cont.continuousOn
  have hb₀_Rτ : b₀ ∈ Rτ := hBox_sub_Rτ (hKW_sub_Box hb₀_KW)
  have hb₀_coord := ellipsoidDiscreteSet_coord_gt hκ₁ hκ₂ hε hσ hα hβ hαβ hS hSstar hbd hadm
    hm hm_inj hg hf_nonneg hf_int henergy' hb₀_KW.1
  have heq_other : ∀ j : Fin l, j ≠ 0 →
      ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b₀) f {m j} = g j := by
    intro j hj0
    refine le_antisymm (hb₀_KW.1.2.2 j hj0) ?_
    by_contra hlt; push Not at hlt
    have hcont_j := (continuousOn_discreteEllipsoidMeasureVal hκ₁ hκ₂ hσ hα hβ hαβ hτ_pos
      hS hSstar hbd hadm₀ hm hf_nonneg hf_int j) b₀ hb₀_Rτ
    let path : ℝ → Fin l → ℝ := fun ξ ↦ Function.update b₀ j (ξ * b₀ j)
    have hpath_cont : Continuous path := continuous_pi fun i ↦ by
      dsimp only [path]; by_cases hi : i = j
      · subst hi; simp only [Function.update_self]; exact continuous_id.mul continuous_const
      · simp only [Function.update_of_ne hi]; exact continuous_const
    have hpath_one : path 1 = b₀ := funext fun i ↦ by
      dsimp only [path]; by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    have hbj_pos : 0 < b₀ j := hb₀_KW.1.2.1 j
    have hpath_Rτ : ∀ᶠ ξ in 𝓝[<] (1 : ℝ), path ξ ∈ Rτ := by
      filter_upwards [Ioo_mem_nhdsLT ((div_lt_one hbj_pos).mpr (hb₀_Rτ.2 j hj0))] with ξ hξ
      refine ⟨by simp [path, hj0.symm, hb₀_Rτ.1], fun i hi0 ↦ ?_⟩
      dsimp only [path]; by_cases hij : i = j
      · subst hij; simpa using (div_lt_iff₀ hbj_pos).mp hξ.1
      · simpa [hij] using hb₀_Rτ.2 i hi0
    have hG_ev : ∀ᶠ ξ in 𝓝[<] (1 : ℝ), ellipsoidRefractorMeasureVal κ σ α β S Sstar
        (discreteEllipsoid κ m (path ξ)) f {m j} < g j :=
      (hcont_j.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hpath_one ▸ hpath_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        hpath_Rτ)).eventually (Iio_mem_nhds hlt)
    obtain ⟨ξ, hξRτ, hξG, hξ_pos, hξ_lt⟩ :=
      (hpath_Rτ.and (hG_ev.and (Ioo_mem_nhdsLT zero_lt_one))).exists
    have hξ_KW : path ξ ∈ KW := by
      refine ⟨⟨hξRτ.1, fun i ↦ by
        by_cases hi : i = 0
        · subst hi; linarith [hξRτ.1]
        · exact hτ_pos.trans (hξRτ.2 i hi), fun i hi0 ↦ ?_⟩, fun i ↦ ?_⟩
      · by_cases hij : i = j
        · subst hij; exact hξG.le
        · exact (discreteEllipsoidMeasureVal_le_of_update_le hκ₁ hκ₂ hσ hα hβ hαβ hS hSstar hbd
            hadm₀ hm hm_inj hb₀_KW.1.2.1 (mul_pos hξ_pos hbj_pos)
            (mul_le_of_le_one_left hbj_pos.le hξ_lt.le) hf_nonneg hf_int hij).trans
            (hb₀_KW.1.2.2 i hi0)
      · dsimp only [path]; by_cases hij : i = j
        · subst hij; simp only [Function.update_self]
          exact (mul_le_of_le_one_left hbj_pos.le hξ_lt.le).trans (hb₀_KW.2 i)
        · simp only [Function.update_of_ne hij]; exact hb₀_KW.2 i
    have hd_lt : d (path ξ) < d b₀ := by
      dsimp only [d, path]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _,
        Function.update_self]
      nlinarith
    exact not_lt_of_ge (hb₀_min hξ_KW) hd_lt
  have hgt_zero := discreteEllipsoid_strict_zero hn hκ₁ hκ₂ hε hσ hα hβ hαβ hS hSstar hbd hadm
    hm hm_inj hg hf_int hc_f_pos hf_ge henergy' hb₀_KW.1.2.1 hb₀_coord.1 heq_other
  refine ⟨b₀, hb₀_KW.1.1, hb₀_KW.1.2.1, heq_other, hgt_zero, ?_⟩
  have hρ₀ := isEllipsoidRefractor_discreteEllipsoid hκ₁ hκ₂ (S := S) hm hb₀_KW.1.2.1
  rw [isEllipsoidWeakSolution_iff_measure hκ₁ hκ₂ hσ hα hβ hαβ hS.isCompact hSstar hbd hadm₀
    hf_nonneg hf_int]
  refine ⟨hρ₀, fun ω hω _ ↦ ?_⟩
  let G := ellipsoidRefractorMeasure κ σ α β S Sstar (discreteEllipsoid κ m b₀) f
    hκ₁ hκ₂ hS.isCompact hSstar hbd hadm₀ hρ₀
  have hG_sing : ∀ i : Fin l, ENNReal.ofReal (g i) ≤ G {m i} := fun i ↦ by
    rw [ellipsoidRefractorMeasure_eq_ofReal hκ₁ hκ₂ hσ hα hβ hαβ hS.isCompact hSstar hbd hadm₀
      hρ₀ hf_nonneg hf_int (measurableSet_singleton _)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hi : i = 0
    · subst hi; exact hgt_zero.le
    · exact (heq_other i hi).ge
  rw [finset_sum_smul_dirac_apply m (fun i ↦ ENNReal.ofReal (g i)) hω]
  classical
  let S_ω : Finset (Fin l) := Finset.univ.filter (fun i ↦ m i ∈ ω)
  have hlhs : ∑ i : Fin l, ENNReal.ofReal (g i) * ω.indicator 1 (m i) =
      ∑ i ∈ S_ω, ENNReal.ofReal (g i) := by
    have hite : ∀ i : Fin l, ENNReal.ofReal (g i) * ω.indicator 1 (m i) =
        if m i ∈ ω then ENNReal.ofReal (g i) else 0 := fun i ↦ by
      by_cases hi : m i ∈ ω <;> simp [hi]
    simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero]; rfl
  rw [hlhs]
  calc ∑ i ∈ S_ω, ENNReal.ofReal (g i)
      ≤ ∑ i ∈ S_ω, G {m i} := Finset.sum_le_sum fun i _ ↦ hG_sing i
    _ = G (⋃ i ∈ S_ω, {m i}) := (measure_biUnion_finset
        (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr fun h ↦ hij (hm_inj h))
        (fun _ _ ↦ measurableSet_singleton _)).symm
    _ ≤ G ω := measure_mono (Set.iUnion₂_subset fun i hi ↦
        Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hi).2)

/-- Single-direction (`l = 1`) overdetermination and strict energy inequality:
for a single target direction `m₁ ∈ Sstar` and an arbitrary focal parameter `b₁ > 0`, the discrete
ellipsoid `discreteEllipsoid κ (fun _ : Fin 1 ↦ m₁) (fun _ : Fin 1 ↦ b₁)` equals the single
semi-ellipsoid `ellipsoidRadius κ m₁ b₁`, predetermining the Fresnel transmission coefficient and
total transmitted energy independently of `b₁`, and necessarily yields the strict inequality
`g₁ < G_{Γ}(m₁)` as well as a weak solution for `ENNReal.ofReal g₁ • Measure.dirac m₁`. -/
theorem ellipsoidSingleDir_strict_energy {n : ℕ} (hn : 2 ≤ n) {κ σ ε α β : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hε : 0 < ε) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hSne : S.Nonempty) (hbd : sphereMeasure n (S \ interior S) = 0)
    (hadm : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m₁ : UnitSphere n} (hm₁ : m₁ ∈ Sstar) {g₁ : ℝ} (hg₁ : 0 < g₁)
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n))
    (hf_pos : ∃ c_f > 0, ∀ x ∈ S, c_f ≤ f x)
    (henergy : (1 / (1 - fresnelBoundNegOneLt κ σ ε)) * g₁ ≤
      ∫ x in S, f x ∂(sphereMeasure n))
    {b₁ : ℝ} (hb₁ : 0 < b₁) :
    discreteEllipsoid κ (fun _ : Fin 1 ↦ m₁) (fun _ : Fin 1 ↦ b₁) =
        ellipsoidRadius κ m₁ b₁ ∧
      (∀ x, ellipsoidFresnelTransmit κ σ α β S Sstar (ellipsoidRadius κ m₁ b₁) x =
        ellipsoidFresnelTransmit κ σ α β S Sstar (ellipsoidRadius κ m₁ 1) x) ∧
      ellipsoidRefractorMeasureVal κ σ α β S Sstar (ellipsoidRadius κ m₁ b₁) f {m₁} =
        ∫ x in S, f x * ellipsoidFresnelTransmit κ σ α β S Sstar (ellipsoidRadius κ m₁ b₁) x
          ∂(sphereMeasure n) ∧
      g₁ < ellipsoidRefractorMeasureVal κ σ α β S Sstar
        (discreteEllipsoid κ (fun _ : Fin 1 ↦ m₁) (fun _ : Fin 1 ↦ b₁)) f {m₁} ∧
      IsEllipsoidWeakSolution κ σ α β S Sstar f (ENNReal.ofReal g₁ • Measure.dirac m₁)
        (discreteEllipsoid κ (fun _ : Fin 1 ↦ m₁) (fun _ : Fin 1 ↦ b₁)) := by
  classical
  let m : Fin 1 → UnitSphere n := fun _ ↦ m₁
  let g : Fin 1 → ℝ := fun _ ↦ g₁
  let b : Fin 1 → ℝ := fun _ ↦ b₁
  have hdisc : discreteEllipsoid κ m b = ellipsoidRadius κ m₁ b₁ := by
    ext x
    obtain ⟨i, hi⟩ := exists_eq_discreteEllipsoid κ m b x
    rw [hi, Subsingleton.elim i 0]
  have hsmul_rad : ellipsoidRadius κ m₁ b₁ = b₁ • ellipsoidRadius κ m₁ 1 := by
    ext y
    simp only [Pi.smul_apply, smul_eq_mul, ← ellipsoidRadius_smul, mul_one]
  have htrans : ∀ x, ellipsoidFresnelTransmit κ σ α β S Sstar (ellipsoidRadius κ m₁ b₁) x =
      ellipsoidFresnelTransmit κ σ α β S Sstar (ellipsoidRadius κ m₁ 1) x := fun x ↦ by
    rw [hsmul_rad, ellipsoidFresnelTransmit_smul κ σ α β S Sstar (ellipsoidRadius κ m₁ 1) hb₁ x]
  have htrace : ellipsoidTraceMap κ S Sstar (ellipsoidRadius κ m₁ b₁) {m₁} = S :=
    Subset.antisymm (ellipsoidTraceMap_subset κ S Sstar _ _) fun x hx ↦
      ⟨hx, m₁, rfl, hm₁, b₁, hb₁, rfl, fun _ _ ↦ le_rfl⟩
  have hval_eq : ellipsoidRefractorMeasureVal κ σ α β S Sstar (ellipsoidRadius κ m₁ b₁) f {m₁} =
      ∫ x in S, f x * ellipsoidFresnelTransmit κ σ α β S Sstar (ellipsoidRadius κ m₁ b₁) x
        ∂(sphereMeasure n) := by
    rw [ellipsoidRefractorMeasureVal_def, htrace]
  obtain ⟨c_f, hcf_pos, hcf⟩ := hf_pos
  have hf_nn : ∀ x ∈ S, 0 ≤ f x := fun x hx ↦ hcf_pos.le.trans (hcf x hx)
  have hadm₀ := hadm_of_add_eps hε hadm
  obtain ⟨x₀, hx₀⟩ := hSne
  have hε_le : κ + ε ≤ 1 := (hadm x₀ hx₀ m₁ hm₁).trans
    (real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere x₀) (norm_eq_of_mem_sphere m₁))
  have h1mC_pos : 0 < 1 - fresnelBoundNegOneLt κ σ ε :=
    sub_pos.mpr (fresnelBoundNegOneLt_lt_one hκ₁ hκ₂ hσ hε hε_le)
  have henergy' : ∑ i : Fin 1, g i ≤
      (1 - fresnelBoundNegOneLt κ σ ε) * ∫ x in S, f x ∂(sphereMeasure n) := by
    have hmul := mul_le_mul_of_nonneg_left henergy h1mC_pos.le
    rw [one_div, ← mul_assoc, mul_inv_cancel₀ h1mC_pos.ne', one_mul] at hmul
    simpa [g] using hmul
  have hρ := isEllipsoidRefractor_discreteEllipsoid (l := 1) hκ₁ hκ₂ (S := S) (m := m) (b := b)
    (fun _ ↦ hm₁) (fun _ ↦ hb₁)
  have hge0 : g 0 ≤ ellipsoidRefractorMeasureVal κ σ α β S Sstar
      (discreteEllipsoid κ m b) f {m 0} := by
    change g₁ ≤ ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b) f {m₁}
    rw [hdisc, hval_eq, ← hdisc]
    have henergy₁ : g₁ ≤
        (1 - fresnelBoundNegOneLt κ σ ε) * ∫ x in S, f x ∂(sphereMeasure n) := by
      simpa [g] using henergy'
    refine henergy₁.trans ?_
    rw [← integral_const_mul]
    have hbounds := ellipsoidFresnel_bounds hκ₁ hκ₂ hε hσ hα hβ hαβ hadm hρ
    refine integral_mono_ae (hf_int.const_mul _)
      (integrableOn_mul_ellipsoidFresnelTransmit hκ₁ hκ₂ hσ hα hβ hαβ hS.isCompact hSstar hbd
        hadm₀ hρ hf_int) ?_
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (hbounds.2.2 x hx).2.1 (hf_nn x hx))
  have hstrict : g₁ < ellipsoidRefractorMeasureVal κ σ α β S Sstar
      (discreteEllipsoid κ m b) f {m₁} :=
    discreteEllipsoid_strict_zero hn hκ₁ hκ₂ hε hσ hα hβ hαβ hS hSstar hbd hadm
      (fun _ ↦ hm₁) (fun i j _ ↦ Subsingleton.elim i j) (fun _ ↦ hg₁) hf_int
      hcf_pos hcf henergy' (fun _ ↦ hb₁) hge0
      (fun j hj ↦ absurd (Subsingleton.elim j 0) hj)
  refine ⟨hdisc, htrans, hval_eq, hstrict, hρ, fun ω hω _ ↦ ?_⟩
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hω]
  by_cases hm₁ω : m₁ ∈ ω
  · rw [indicator_of_mem hm₁ω, Pi.one_apply, mul_one]
    have hsub_val : ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b) f {m₁} =
        ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b) f ω := by
      have htr : ellipsoidTraceMap κ S Sstar (discreteEllipsoid κ m b) ω = S := by
        rw [hdisc]
        exact Subset.antisymm (ellipsoidTraceMap_subset κ S Sstar _ _) fun x hx ↦
          ⟨hx, m₁, hm₁ω, hm₁, b₁, hb₁, rfl, fun _ _ ↦ le_rfl⟩
      rw [ellipsoidRefractorMeasureVal_def, ellipsoidRefractorMeasureVal_def, htr, hdisc, htrace]
    exact ENNReal.ofReal_le_ofReal (hstrict.le.trans_eq hsub_val)
  · rw [indicator_of_notMem hm₁ω, mul_zero]; exact zero_le

/-! ### Section 4.5: Existence of Weak Solutions for General Finite Radon Measures -/

private lemma isEllipsoidWeakSolution_single_atom {n : ℕ} {κ σ ε α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hε : 0 < ε) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {f : UnitSphere n → ℝ} (hf_nonneg : ∀ x ∈ S, 0 ≤ f x)
    (hf_int : IntegrableOn f S (sphereMeasure n)) {m₀ : UnitSphere n} (hm₀ : m₀ ∈ Sstar)
    {c : ℝ} (henergy : c ≤ (1 - fresnelBoundNegOneLt κ σ ε) * ∫ x in S, f x ∂(sphereMeasure n)) :
    IsEllipsoidWeakSolution κ σ α β S Sstar f (ENNReal.ofReal c • Measure.dirac m₀)
      (ellipsoidRadius κ m₀ 1) := by
  have hadm₀ := hadm_of_add_eps hε hadm
  have hρ : IsEllipsoidRefractor κ S Sstar (ellipsoidRadius κ m₀ 1) :=
    ⟨(continuous_ellipsoidRadius hκ₁ hκ₂ m₀ 1).continuousOn,
      fun _ _ ↦ ⟨m₀, hm₀, 1, zero_lt_one, rfl, fun _ _ ↦ le_rfl⟩⟩
  refine ⟨hρ, fun ω hω _ ↦ ?_⟩
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hω]
  by_cases hm₀ω : m₀ ∈ ω
  · rw [Set.indicator_of_mem hm₀ω, Pi.one_apply, mul_one]
    have htrace : ellipsoidTraceMap κ S Sstar (ellipsoidRadius κ m₀ 1) ω = S :=
      Set.Subset.antisymm (ellipsoidTraceMap_subset ..) fun x hx ↦
        ⟨hx, m₀, hm₀ω, hm₀, 1, zero_lt_one, rfl, fun _ _ ↦ le_rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ellipsoidRefractorMeasureVal_def, htrace]
    have hbounds := ellipsoidFresnel_bounds hκ₁ hκ₂ hε hσ hα hβ hαβ hadm hρ
    refine henergy.trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae (hf_int.const_mul _)
      (integrableOn_mul_ellipsoidFresnelTransmit hκ₁ hκ₂ hσ hα hβ hαβ hS.isCompact hSstar hbd
        hadm₀ hρ hf_int) ?_
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_left (hbounds.2.2 x hx).2.1 (hf_nonneg x hx))
  · rw [Set.indicator_of_notMem hm₀ω, mul_zero]; exact zero_le

private lemma measure_le_of_tendstoUniformlyOn_discrete {n : ℕ} {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm₀ : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {f : UnitSphere n → ℝ} (hf_nonneg : ∀ x ∈ S, 0 ≤ f x)
    (hf_int : IntegrableOn f S (sphereMeasure n)) {μ : Measure (UnitSphere n)} [IsFiniteMeasure μ]
    {l : ℕ → ℕ} {m : ∀ k, Fin (l k) → UnitSphere n} {g : ∀ k, Fin (l k) → ℝ}
    (hm : ∀ k i, m k i ∈ Sstar) (hg : ∀ k i, 0 < g k i)
    (hweak : ∀ h : C(UnitSphere n, ℝ),
      Tendsto (fun k ↦ ∑ i : Fin (l k), g k i * h (m k i)) atTop (𝓝 (∫ x, h x ∂μ)))
    {ρ_seq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hws_seq : ∀ k, IsEllipsoidWeakSolution κ σ α β S Sstar f
      (∑ i : Fin (l k), ENNReal.ofReal (g k i) • Measure.dirac (m k i)) (ρ_seq k))
    (hge1 : ∀ k, ∀ x ∈ S, 1 ≤ ρ_seq k x) {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (htend_unif : TendstoUniformlyOn (fun j ↦ ρ_seq (φ j)) ρ atTop S) :
    IsEllipsoidWeakSolution κ σ α β S Sstar f μ ρ := by
  have hρ : IsEllipsoidRefractor κ S Sstar ρ :=
    isEllipsoidRefractor_of_tendstoUniformlyOn hκ₁ hκ₂ hSstar zero_lt_one
      (fun j x hx ↦ hge1 (φ j) x hx) (fun j ↦ (hws_seq (φ j)).1) htend_unif
  let G := ellipsoidRefractorMeasure κ σ α β S Sstar ρ f hκ₁ hκ₂ hS.isCompact hSstar hbd hadm₀ hρ
  have : IsFiniteMeasure G :=
    isFiniteMeasure_ellipsoidRefractorMeasure hκ₁ hκ₂ hσ hα hβ hαβ hS.isCompact hSstar hbd hadm₀
      hρ hf_int
  have hcompact_le : ∀ K : Set (UnitSphere n), IsCompact K → K ⊆ Sstar → μ K ≤ G K := by
    intro K hK _
    rw [hK.measure_eq_iInf_isOpen (μ := G)]
    refine le_iInf₂ fun U hKU ↦ le_iInf fun hU ↦ ?_
    obtain ⟨V, hV_open, hKV, hclV_sub⟩ := normal_exists_closure_subset hK.isClosed hU hKU
    have hclV_Sstar : IsCompact (closure V ∩ Sstar) := (isClosed_closure.inter hSstar).isCompact
    obtain ⟨hV, hhV0, hhV1, hhV01⟩ := exists_continuous_zero_one_of_isCompact' hK
      hV_open.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hKV)
    have hμK_leV : μ.real K ≤ ∫ x, hV x ∂μ := by
      have hμ_int : Integrable hV μ :=
        hV.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace hV)
      have h1 : μ.real K = ∫ x in K, hV x ∂μ := by
        have hconst : ∫ _ in K, (1 : ℝ) ∂μ = ∫ x in K, hV x ∂μ :=
          setIntegral_congr_fun hK.isClosed.measurableSet fun x hx ↦ (hhV1 hx).symm
        rw [← hconst, setIntegral_const, smul_eq_mul, mul_one]
      exact h1 ▸ setIntegral_le_integral hμ_int (Eventually.of_forall fun x ↦ (hhV01 x).1)
    have hstep_j : ∀ j : ℕ, ENNReal.ofReal (∑ i : Fin (l (φ j)), g (φ j) i * hV (m (φ j) i)) ≤
        ENNReal.ofReal (ellipsoidRefractorMeasureVal κ σ α β S Sstar (ρ_seq (φ j)) f
          (closure V ∩ Sstar)) := fun j ↦ by
      classical
      let F_j : Finset (Fin (l (φ j))) :=
        Finset.univ.filter (fun i : Fin (l (φ j)) ↦ m (φ j) i ∈ closure V ∩ Sstar)
      have hle_sum : ∑ i : Fin (l (φ j)), g (φ j) i * hV (m (φ j) i) ≤ ∑ i ∈ F_j, g (φ j) i := by
        have hsub_eq : ∑ i ∈ F_j, g (φ j) i * hV (m (φ j) i) =
            ∑ i : Fin (l (φ j)), g (φ j) i * hV (m (φ j) i) := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
          have hnotV : m (φ j) i ∉ V := fun hmem ↦
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_closure hmem, hm (φ j) i⟩)
          rw [hhV0 hnotV, Pi.zero_apply, mul_zero]
        rw [← hsub_eq]
        exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hg (φ j) i).le (hhV01 _).2
      have hmeas_clV : MeasurableSet (closure V ∩ Sstar) :=
        (isClosed_closure.inter hSstar).measurableSet
      have hμ_val : (∑ i : Fin (l (φ j)), ENNReal.ofReal (g (φ j) i) • Measure.dirac (m (φ j) i))
          (closure V ∩ Sstar) = ENNReal.ofReal (∑ i ∈ F_j, g (φ j) i) := by
        rw [finset_sum_smul_dirac_apply (m (φ j)) (fun i ↦ ENNReal.ofReal (g (φ j) i)) hmeas_clV,
          ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hg (φ j) i).le)]
        have hite : ∀ i : Fin (l (φ j)), ENNReal.ofReal (g (φ j) i) *
            (closure V ∩ Sstar).indicator 1 (m (φ j) i) =
            if m (φ j) i ∈ closure V ∩ Sstar then ENNReal.ofReal (g (φ j) i) else 0 := fun i ↦ by
          by_cases hi : m (φ j) i ∈ closure V ∩ Sstar <;> simp [hi]
        simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero]; rfl
      exact (ENNReal.ofReal_le_ofReal hle_sum).trans
        (hμ_val ▸ (hws_seq (φ j)).2 (closure V ∩ Sstar) hmeas_clV Set.inter_subset_right)
    have hweak_sub := ENNReal.tendsto_ofReal ((hweak hV).comp hφ_mono.tendsto_atTop)
    have hls_G := limsup_ellipsoidRefractorMeasureVal_le_of_isCompact hκ₁ hκ₂ hσ hα hβ hαβ hS
      hSstar hbd hadm₀ hclV_Sstar Set.inter_subset_right zero_lt_one
      (fun j x hx ↦ hge1 (φ j) x hx) (fun j ↦ (hws_seq (φ j)).1) htend_unif hf_nonneg hf_int
    calc μ K = ENNReal.ofReal (μ.real K) := (ENNReal.ofReal_toReal (measure_ne_top μ K)).symm
      _ ≤ ENNReal.ofReal (∫ x, hV x ∂μ) := ENNReal.ofReal_le_ofReal hμK_leV
      _ ≤ Filter.limsup (fun j ↦ ENNReal.ofReal (ellipsoidRefractorMeasureVal κ σ α β S Sstar
            (ρ_seq (φ j)) f (closure V ∩ Sstar))) atTop :=
          hweak_sub.limsup_eq ▸ limsup_le_limsup (Eventually.of_forall hstep_j)
      _ ≤ ENNReal.ofReal (ellipsoidRefractorMeasureVal κ σ α β S Sstar ρ f
            (closure V ∩ Sstar)) := hls_G
      _ = G (closure V ∩ Sstar) := (ellipsoidRefractorMeasure_eq_ofReal hκ₁ hκ₂ hσ hα hβ hαβ
            hS.isCompact hSstar hbd hadm₀ hρ hf_nonneg hf_int
            (isClosed_closure.inter hSstar).measurableSet).symm
      _ ≤ G U := measure_mono (Set.inter_subset_left.trans hclV_sub)
  rw [isEllipsoidWeakSolution_iff_measure hκ₁ hκ₂ hσ hα hβ hαβ hS.isCompact hSstar hbd hadm₀
    hf_nonneg hf_int]
  refine ⟨hρ, fun ω hω hω_sub ↦ ?_⟩
  rw [hω.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ ω)]
  exact iSup₂_le fun K hKω ↦ iSup_le fun hK ↦
    (hcompact_le K hK (hKω.trans hω_sub)).trans (measure_mono hKω)

/-- Existence of a weak solution to the far-field refraction problem for `-1 < κ < 0` with Fresnel
energy loss and a general finite Borel (Radon) target measure `μ` supported on `Sstar`. -/
theorem exists_ellipsoid_weakSolution {n : ℕ} (hn : 2 ≤ n) {κ σ ε α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hε : 0 < ε) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hSne : S.Nonempty) (hSstar_ne : Sstar.Nonempty) (hbd : sphereMeasure n (S \ interior S) = 0)
    (hadm : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n))
    (hf_pos : ∃ c_f > 0, ∀ x ∈ S, c_f ≤ f x) {μ : Measure (UnitSphere n)} [IsFiniteMeasure μ]
    (hμ_supp : μ Sstarᶜ = 0)
    (henergy : (1 / (1 - fresnelBoundNegOneLt κ σ ε)) * μ.real Sstar ≤
      ∫ x in S, f x ∂(sphereMeasure n)) :
    ∃ ρ : UnitSphere n → ℝ, IsEllipsoidWeakSolution κ σ α β S Sstar f μ ρ := by
  obtain ⟨c_f, hc_f_pos, hf_ge⟩ := hf_pos
  have hf_nonneg : ∀ x ∈ S, 0 ≤ f x := fun x hx ↦ hc_f_pos.le.trans (hf_ge x hx)
  have hadm₀ := hadm_of_add_eps hε hadm
  obtain ⟨x₀, hx₀⟩ := id hSne
  obtain ⟨m₀, hm₀⟩ := id hSstar_ne
  have hε_le : κ + ε ≤ 1 := (hadm x₀ hx₀ m₀ hm₀).trans
    (real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere x₀) (norm_eq_of_mem_sphere m₀))
  have h1mC_pos : 0 < 1 - fresnelBoundNegOneLt κ σ ε :=
    sub_pos.mpr (fresnelBoundNegOneLt_lt_one hκ₁ hκ₂ hσ hε hε_le)
  have henergy' : μ.real Sstar ≤
      (1 - fresnelBoundNegOneLt κ σ ε) * ∫ x in S, f x ∂(sphereMeasure n) := by
    have hmul := mul_le_mul_of_nonneg_left henergy h1mC_pos.le
    rwa [one_div, ← mul_assoc, mul_inv_cancel₀ h1mC_pos.ne', one_mul] at hmul
  obtain ⟨l, m, g, hm, hm_inj, hg, hsum, hweak⟩ := exists_discrete_approx_seq hSstar hμ_supp
  let μ_seq : ℕ → Measure (UnitSphere n) :=
    fun k ↦ ∑ i : Fin (l k), ENNReal.ofReal (g k i) • Measure.dirac (m k i)
  have hex_k : ∀ k : ℕ, ∃ ρk : UnitSphere n → ℝ,
      IsEllipsoidWeakSolution κ σ α β S Sstar f (μ_seq k) ρk ∧
      (∀ x ∈ S, 1 ≤ ρk x) ∧ (∀ x ∈ S, ρk x ≤ 1 / (1 + κ)) := fun k ↦ by
    have hex_raw : ∃ ρ_raw : UnitSphere n → ℝ,
        IsEllipsoidWeakSolution κ σ α β S Sstar f (μ_seq k) ρ_raw := by
      by_cases hl0 : l k = 0
      · have hμ0 : μ_seq k = 0 := Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
        refine ⟨ellipsoidRadius κ m₀ 1, ?_⟩
        simpa [hμ0] using isEllipsoidWeakSolution_single_atom hκ₁ hκ₂ hε hσ hα hβ hαβ hS hSstar
          hbd hadm hf_nonneg hf_int hm₀
          (mul_nonneg h1mC_pos.le (setIntegral_nonneg hS.measurableSet hf_nonneg))
      · have : NeZero (l k) := ⟨hl0⟩
        by_cases hl1 : l k = 1
        · have huniv : (Finset.univ : Finset (Fin (l k))) = {0} := by
            ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
          have hμ1 : μ_seq k = ENNReal.ofReal (g k 0) • Measure.dirac (m k 0) := by
            dsimp only [μ_seq]; rw [huniv, Finset.sum_singleton]
          have hg0_eq : g k 0 = μ.real Sstar := by
            rw [← hsum k, huniv, Finset.sum_singleton]
          exact ⟨ellipsoidRadius κ (m k 0) 1, hμ1 ▸ isEllipsoidWeakSolution_single_atom hκ₁ hκ₂
            hε hσ hα hβ hαβ hS hSstar hbd hadm hf_nonneg hf_int (hm k 0) (hg0_eq ▸ henergy')⟩
        · obtain ⟨b₀, -, -, -, -, hws⟩ := exists_discrete_ellipsoid_weakSolution hn
            hκ₁ hκ₂ hε hσ hα hβ hαβ hS hSstar hSne hbd hadm (hm k) (hm_inj k) (hg k) hf_int
            ⟨c_f, hc_f_pos, hf_ge⟩ (hsum k ▸ henergy)
          exact ⟨discreteEllipsoid κ (m k) b₀, hws⟩
    obtain ⟨ρ_raw, hws_raw⟩ := hex_raw
    obtain ⟨x_min, hx_min, hmin⟩ := hS.isCompact.exists_isMinOn hSne hws_raw.1.1
    set c : ℝ := ρ_raw x_min
    have hc_pos : 0 < c := isEllipsoidRefractor_pos hκ₁ hκ₂ hws_raw.1 hx_min
    let ρk : UnitSphere n → ℝ := c⁻¹ • ρ_raw
    have hws_k := (isEllipsoidWeakSolution_smul κ σ α β S Sstar f (μ_seq k) ρ_raw
      (inv_pos.mpr hc_pos)).mpr hws_raw
    have hge1 : ∀ x ∈ S, 1 ≤ ρk x := fun x hx ↦ by
      simp only [ρk, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
      exact (one_le_div hc_pos).mpr (hmin hx)
    have hinf1 : sInf (ρk '' S) = 1 :=
      IsGLB.csInf_eq ⟨mem_lowerBounds.mpr (by rintro _ ⟨x, hx, rfl⟩; exact hge1 x hx),
        fun y hy ↦ (show ρk x_min = 1 by
          simp only [ρk, Pi.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hc_pos.ne') ▸
          hy (mem_image_of_mem ρk hx_min)⟩ (hSne.image ρk)
    exact ⟨ρk, hws_k, hge1,
      sup_le_of_isEllipsoidRefractor hκ₁ hκ₂ hS.isCompact hSne hadm₀ hws_k.1 hinf1⟩
  choose ρ_seq hws_seq hge1_seq hleC_seq using hex_k
  let M : ℝ := 1 / (1 + κ)
  have hM_nn : 0 ≤ M := (div_pos zero_lt_one (by linarith)).le
  let L : ℝ≥0 := ⟨M * (1 - κ) * (-κ) / (1 + κ) ^ 2,
    div_nonneg (mul_nonneg (mul_nonneg hM_nn (by linarith)) (by linarith)) (sq_nonneg _)⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  let F_seq : ℕ → BoundedContinuousFunction S ℝ := fun k ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun x : S ↦ ρ_seq k x.1,
      continuousOn_iff_continuous_domRestrict.mp (hws_seq k).1.1⟩
  have hF_lip : ∀ f₀ : Set.range F_seq, LipschitzWith L (f₀.1 : S → ℝ) := fun f₀ ↦ by
    obtain ⟨k, hk⟩ := f₀.2
    rw [← hk]
    exact lipschitzWith_iff_dist_le_mul.mpr fun x y ↦
      (lipschitzOnWith_ellipsoidRefractor_of_le hκ₁ hκ₂ (hws_seq k).1 hM_nn
        (hleC_seq k)).dist_le_mul x.1 x.2 y.1 y.2
  have hK_bar : IsCompact (closure (Set.range F_seq)) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (1 : ℝ) M) isCompact_Icc (Set.range F_seq)
      (by rintro _ x ⟨k, rfl⟩; exact ⟨hge1_seq k x.1 x.2, hleC_seq k x.1 x.2⟩)
      (LipschitzWith.uniformEquicontinuous (fun f₀ : Set.range F_seq ↦ (f₀.1 : S → ℝ)) L
        hF_lip).equicontinuous
  obtain ⟨F₀, -, φ, hφ_mono, hF_tend⟩ := hK_bar.isSeqCompact (fun k ↦ subset_closure ⟨k, rfl⟩)
  classical
  let ρ : UnitSphere n → ℝ := fun x ↦ if hx : x ∈ S then F₀ ⟨x, hx⟩ else 1
  have htend_unif : TendstoUniformlyOn (fun j ↦ ρ_seq (φ j)) ρ atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hF_tend) δ hδ)]
      with j hj x hx
    have hlt : dist (F_seq (φ j) ⟨x, hx⟩) (F₀ ⟨x, hx⟩) < δ :=
      (BoundedContinuousFunction.dist_coe_le_dist (f := F_seq (φ j)) (g := F₀)
        ⟨x, hx⟩).trans_lt hj
    rw [dist_comm] at hlt
    have hρx : ρ x = F₀ ⟨x, hx⟩ := dite_eq_left hx
    have hFx : F_seq (φ j) ⟨x, hx⟩ = ρ_seq (φ j) x := rfl
    rwa [hρx, ← hFx]
  exact ⟨ρ, measure_le_of_tendstoUniformlyOn_discrete hκ₁ hκ₂ hσ hα hβ hαβ hS hSstar hbd hadm₀
    hf_nonneg hf_int hm hg hweak hws_seq hge1_seq hφ_mono htend_unif⟩

end Papers.arxiv_2603_11092
