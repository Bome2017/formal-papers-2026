module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2603_11092.NegativeRefraction.HyperboloidDiscrete

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UrysohnsLemma
import Papers.arxiv_2603_11092.NegativeRefraction.DiscreteApprox

/-!
# Existence of Weak Solutions for Hyperboloid Refractors (`κ < -1`)

Formalizes the existence of weak solutions to the far-field negative refraction problem with
Fresnel energy loss in the regime `κ < -1`, first for finite positive discrete target measures and
then for arbitrary finite Borel measures supported on `Sstar`, following Sections 3.4 and 3.5 of
Haokun Sui and Feida Jiang (`arXiv:2603.11092v1`).

## Main declarations

* `Papers.arxiv_2603_11092.exists_discrete_hyperboloid_weakSolution`: existence of a discrete
  hyperboloid weak solution for a finite positive combination of Dirac masses satisfying the
  Fresnel energy condition.
* `Papers.arxiv_2603_11092.hyperboloidSingleDir_strict_energy`: single-direction (`l = 1`)
  overdetermination and strict energy inequality for arbitrary `b₁ > 0`.
* `Papers.arxiv_2603_11092.exists_hyperboloid_weakSolution`: existence of a hyperboloid weak
  solution for any finite Borel target measure supported on `Sstar`.

## Source correspondence

Formalizes `manuscript.tex` (`arXiv:2603.11092v1`), Sections 3.4
and 3.5: Theorems `\label{thm3.3}` and `\label{thm3.4}` (`(3.16)`), and Remark `\label{rem3.6}`.

## Source notes

In the proof of `\label{thm3.3}` (`manuscript.tex` lines 843–844), the compact subset
$\overline{W}$ is written with $b_i \leq \overline{b_i}$ in place of the lower cutoff
$\overline{b_i} \leq b_i$ together with the upper bound from `\label{lem3.8}`(b); the theorem
holds as stated and is proved here using the compact box $\overline{b}_i \leq b_i \leq \tau$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal InnerProductSpace NNReal Topology

noncomputable section

namespace Papers.arxiv_2603_11092

/-! ### Existence of Discrete Weak Solutions -/

private lemma discreteHyperboloidMeasureVal_update_le {n l : ℕ} [NeZero l] {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hS_null : sphereMeasure n (S \ interior S) = 0)
    (hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n))
    (hf_nn : ∀ x ∈ S, 0 ≤ f x) {m : Fin l → UnitSphere n} (hm : ∀ k, m k ∈ Sstar)
    (hm_inj : Function.Injective m) {b : Fin l → ℝ} (hb_pos : ∀ k, 0 < b k)
    {j i : Fin l} (hij : i ≠ j) {t : ℝ} (ht : b j ≤ t) :
    hyperboloidRefractorMeasureVal κ σ α β S Sstar
        (discreteHyperboloid κ m (Function.update b j t)) f {m i} ≤
      hyperboloidRefractorMeasureVal κ σ α β S Sstar (discreteHyperboloid κ m b) f {m i} := by
  classical
  let b' : Fin l → ℝ := Function.update b j t
  have hb'_pos : ∀ k, 0 < b' k := fun k ↦ by
    by_cases hk : k = j
    · subst hk; simpa [b'] using lt_of_lt_of_le (hb_pos k) ht
    · simpa [b', hk] using hb_pos k
  have hb_le_b' : ∀ k, b k ≤ b' k := fun k ↦ by
    by_cases hk : k = j
    · subst hk; simpa [b'] using ht
    · simp [b', hk]
  have hκ0 : κ < 0 := by linarith
  let ρ := discreteHyperboloid κ m b
  let ρ' := discreteHyperboloid κ m b'
  have hρ := isHyperboloidRefractor_discreteHyperboloid hκ0 hε hsep hm hb_pos
  have hρ' := isHyperboloidRefractor_discreteHyperboloid hκ0 hε hsep hm hb'_pos
  have hρ_le : ∀ x ∈ S, ρ x ≤ ρ' x := fun x hx ↦ by
    obtain ⟨k, hk⟩ := exists_eq_discreteHyperboloid κ m b x
    have hinner := hsep x hx (m k) (hm k); rw [real_inner_comm] at hinner
    have hden_pos := one_sub_mul_inner_pos_of_inv_add_le hκ0 hε hinner
    calc ρ x = hyperboloidRadius κ (m k) (b k) x := hk
      _ ≤ hyperboloidRadius κ (m k) (b' k) x := by
          rw [hyperboloidRadius_def, hyperboloidRadius_def]
          exact div_le_div_of_nonneg_right (hb_le_b' k) hden_pos.le
      _ ≤ ρ' x := le_discreteHyperboloid κ m b' k x
  let E := hyperboloidSingularSet κ S Sstar ρ ∪ hyperboloidSingularSet κ S Sstar ρ'
  have hE_null : sphereMeasure n E = 0 := measure_union_null
    (sphereMeasure_hyperboloidSingularSet_eq_zero hκ hε hS.isCompact hS_null hsep hρ)
    (sphereMeasure_hyperboloidSingularSet_eq_zero hκ hε hS.isCompact hS_null hsep hρ')
  have hsub : hyperboloidTraceMap κ S Sstar ρ' {m i} \ E ⊆
      hyperboloidTraceMap κ S Sstar ρ {m i} := by
    rintro x ⟨hxT', hxnotE⟩
    have hxS : x ∈ S := hxT'.1
    have hxnotE' : x ∉ hyperboloidSingularSet κ S Sstar ρ' := fun h ↦ hxnotE (Or.inr h)
    have hmi' : m i ∈ hyperboloidRefractorMap κ S Sstar ρ' x :=
      ((hyperboloidTraceMap_singleton_iff _ _ _ _ _ _).mp hxT').2
    obtain ⟨k, hk⟩ := exists_eq_discreteHyperboloid κ m b' x
    have hmk' : m k ∈ hyperboloidRefractorMap κ S Sstar ρ' x :=
      ⟨hm k, b' k, hb'_pos k, hk, fun y _ ↦ le_discreteHyperboloid κ m b' k y⟩
    have hki : k = i := by
      by_contra hne; exact hxnotE' ⟨hxS, m k, hmk', m i, hmi', fun hEq ↦ hne (hm_inj hEq)⟩
    subst hki
    have hbi' : b' k = b k := Function.update_of_ne hij t b
    have hrad_eq : ρ x = hyperboloidRadius κ (m k) (b k) x :=
      le_antisymm ((hρ_le x hxS).trans (le_of_eq (hk.trans (by rw [hbi']))))
        (le_discreteHyperboloid κ m b k x)
    exact discreteHyperboloid_mem_traceMap_of_eq (hm k) (hb_pos k) hxS hrad_eq
  have hT'_meas : MeasurableSet (hyperboloidTraceMap κ S Sstar ρ' {m i}) :=
    (isClosed_hyperboloidTraceMap_singleton hκ0 hε hS hsep hρ' (hm i)).measurableSet
  have hE_ae : ∀ᵐ x ∂((sphereMeasure n).restrict (hyperboloidTraceMap κ S Sstar ρ' {m i})),
      x ∉ E :=
    ae_mono Measure.restrict_le_self
      (ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_not.mp hx) hE_null))
  have hfun_ae : (fun x ↦ f x * hyperboloidFresnelTransmit κ σ α β S Sstar ρ' x) =ᵐ[
      (sphereMeasure n).restrict (hyperboloidTraceMap κ S Sstar ρ' {m i})]
      (fun x ↦ f x * hyperboloidFresnelTransmit κ σ α β S Sstar ρ x) := by
    filter_upwards [ae_restrict_mem hT'_meas, hE_ae] with x hxT' hxnotE
    have hxS : x ∈ S := hxT'.1
    have hmi' : m i ∈ hyperboloidRefractorMap κ S Sstar ρ' x :=
      ((hyperboloidTraceMap_singleton_iff _ _ _ _ _ _).mp hxT').2
    have hmi : m i ∈ hyperboloidRefractorMap κ S Sstar ρ x :=
      ((hyperboloidTraceMap_singleton_iff _ _ _ _ _ _).mp (hsub ⟨hxT', hxnotE⟩)).2
    have ht' := hyperboloidFresnelTransmit_eq_of_mem (κ := κ) (σ := σ) (α := α) (β := β)
      (S := S) (Sstar := Sstar) (ρ := ρ') ⟨hxS, fun h ↦ hxnotE (Or.inr h)⟩ hmi'
    have ht := hyperboloidFresnelTransmit_eq_of_mem (κ := κ) (σ := σ) (α := α) (β := β)
      (S := S) (Sstar := Sstar) (ρ := ρ) ⟨hxS, fun h ↦ hxnotE (Or.inl h)⟩ hmi
    rw [ht', ht]
  rw [hyperboloidRefractorMeasureVal_def, hyperboloidRefractorMeasureVal_def,
    integral_congr_ae hfun_ae]
  refine setIntegral_mono_set
    ((integrableOn_mul_hyperboloidFresnelTransmit hκ hσ hε hα hβ hαβ hS.isCompact hSstar
      hS_null hsep hρ hf_int).mono_set (hyperboloidTraceMap_subset κ S Sstar ρ {m i})) ?_ ?_
  · refine ae_mono (Measure.restrict_mono (hyperboloidTraceMap_subset κ S Sstar ρ {m i}) le_rfl) ?_
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact mul_nonneg (hf_nn x hx)
      (hyperboloidFresnelTransmit_nonneg hκ hσ hε hα hβ hαβ hsep hρ hx)
  · rw [ae_subset]
    refine measure_mono_null (fun x hx ↦ ?_) hE_null
    by_contra hxnotE
    exact hx.2 (hsub ⟨hx.1, hxnotE⟩)

private lemma discreteHyperboloid_gt_zero_of_eq_ne0 {n l : ℕ} [NeZero l] {κ σ ε α β : ℝ}
    (hn : 2 ≤ n) (hκ : κ < -1) (hε : 0 < ε) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hS_null : sphereMeasure n (S \ interior S) = 0)
    (hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar) (hm_inj : Function.Injective m)
    {g : Fin l → ℝ} (hg : ∀ i, 0 < g i) {f : UnitSphere n → ℝ}
    (hf_int : IntegrableOn f S (sphereMeasure n)) (hf_pos : ∃ c_f > 0, ∀ x ∈ S, c_f ≤ f x)
    (henergy' : ∑ i : Fin l, g i ≤
      (1 - fresnelBoundLtNegOne κ σ ε) * (∫ x in S, f x ∂(sphereMeasure n)))
    {b₀ : Fin l → ℝ} (hb₀_pos : ∀ i, 0 < b₀ i)
    (hge0 : g 0 ≤ hyperboloidRefractorMeasureVal κ σ α β S Sstar
      (discreteHyperboloid κ m b₀) f {m 0})
    (hEq_ne0 : ∀ j : Fin l, j ≠ 0 → hyperboloidRefractorMeasureVal κ σ α β S Sstar
      (discreteHyperboloid κ m b₀) f {m j} = g j) :
    g 0 < hyperboloidRefractorMeasureVal κ σ α β S Sstar (discreteHyperboloid κ m b₀) f {m 0} := by
  obtain ⟨c_f, hcf_pos, hcf⟩ := hf_pos
  have hf_nn : ∀ x ∈ S, 0 ≤ f x := fun x hx ↦ hcf_pos.le.trans (hcf x hx)
  refine lt_of_le_of_ne hge0 fun hEq0 ↦ ?_
  let ρ₀ := discreteHyperboloid κ m b₀
  have hρ₀ := isHyperboloidRefractor_discreteHyperboloid (by linarith) hε hsep hm hb₀_pos
  have hsum_val := sum_hyperboloidRefractorMeasureVal_discreteHyperboloid hκ hσ hε hα hβ hαβ
    hS hSstar hS_null hsep hf_int hf_nn hm hm_inj hb₀_pos
  have hsum_g : ∑ i : Fin l, hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ₀ f {m i} =
      ∑ i : Fin l, g i := Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : i = 0 <;> [subst hi; exact hEq_ne0 i hi]; exact hEq0.symm
  have hint_le : ∫ x in S, f x * hyperboloidFresnelTransmit κ σ α β S Sstar ρ₀ x
      ∂(sphereMeasure n) ≤
      ∫ x in S, f x * (1 - fresnelBoundLtNegOne κ σ ε) ∂(sphereMeasure n) := by
    rw [integral_mul_const, mul_comm, ← hsum_val, hsum_g]; exact henergy'
  have h1_int := integrableOn_mul_hyperboloidFresnelTransmit hκ hσ hε hα hβ hαβ
    hS.isCompact hSstar hS_null hsep hρ₀ hf_int
  have h2_int : IntegrableOn (fun x ↦ f x * (1 - fresnelBoundLtNegOne κ σ ε))
      S (sphereMeasure n) := hf_int.mul_const (1 - fresnelBoundLtNegOne κ σ ε)
  have hdiff_nn : 0 ≤ᵐ[(sphereMeasure n).restrict S] fun x ↦
      f x * hyperboloidFresnelTransmit κ σ α β S Sstar ρ₀ x -
        f x * (1 - fresnelBoundLtNegOne κ σ ε) := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    rw [← mul_sub]
    exact mul_nonneg (hf_nn x hx) (sub_nonneg.mpr
      (hyperboloidFresnelTransmit_mem_Icc hκ hσ hε hα hβ hαβ hsep hρ₀ hx).1)
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (h1_int.sub h2_int)).mp
    (le_antisymm (by rw [integral_sub h1_int h2_int]; linarith) (integral_nonneg_of_ae hdiff_nn))
  let A : Set (UnitSphere n) :=
    hyperboloidTraceMap κ S Sstar ρ₀ {m 0} \ hyperboloidSingularSet κ S Sstar ρ₀
  have hA_pos : 0 < sphereMeasure n A := by
    by_contra hA0
    have hT0_null : sphereMeasure n (hyperboloidTraceMap κ S Sstar ρ₀ {m 0}) = 0 :=
      measure_mono_null (fun x hx ↦ by
        by_cases hxE : x ∈ hyperboloidSingularSet κ S Sstar ρ₀ <;>
          [exact Or.inr hxE; exact Or.inl ⟨hx, hxE⟩])
        (measure_union_null (le_antisymm (not_lt.mp hA0) (by positivity))
          (sphereMeasure_hyperboloidSingularSet_eq_zero hκ hε hS.isCompact hS_null hsep hρ₀))
    have hval0 : hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ₀ f {m 0} = 0 := by
      rw [hyperboloidRefractorMeasureVal_def, Measure.restrict_eq_zero.mpr hT0_null,
        integral_zero_measure]
    linarith [hg 0]
  let B₀ : Set (UnitSphere n) :=
    {x ∈ A | hyperboloidFresnelTransmit κ σ α β S Sstar ρ₀ x = 1 - fresnelBoundLtNegOne κ σ ε}
  have hAB_null : sphereMeasure n (A \ B₀) = 0 := by
    have hae_eq : ∀ᵐ x ∂((sphereMeasure n).restrict S),
        hyperboloidFresnelTransmit κ σ α β S Sstar ρ₀ x = 1 - fresnelBoundLtNegOne κ σ ε := by
      filter_upwards [hae_zero, ae_restrict_mem hS.measurableSet] with x hx0 hxS
      have hx0' : f x * hyperboloidFresnelTransmit κ σ α β S Sstar ρ₀ x -
          f x * (1 - fresnelBoundLtNegOne κ σ ε) = 0 := hx0
      have hmul0 : f x * (hyperboloidFresnelTransmit κ σ α β S Sstar ρ₀ x -
          (1 - fresnelBoundLtNegOne κ σ ε)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left
        (lt_of_lt_of_le hcf_pos (hcf x hxS)).ne')
    rw [ae_iff, Measure.restrict_apply' hS.measurableSet] at hae_eq
    exact measure_mono_null (fun x hx ↦ by exact ⟨fun h ↦ hx.2 ⟨hx.1, h⟩, hx.1.1.1⟩) hae_eq
  have hB₀_pos : 0 < sphereMeasure n B₀ := by
    by_contra hB0
    exact hA_pos.ne' (measure_mono_null (fun x hx ↦ by
      by_cases hxB : x ∈ B₀ <;> [exact Or.inl hxB; exact Or.inr ⟨hx, hxB⟩])
      (measure_union_null (le_antisymm (not_lt.mp hB0) (by positivity)) hAB_null))
  have hinf := infinite_inner_image_of_sphereMeasure_pos hn hB₀_pos (m 0)
  refine hinf ((finite_fresnelReflect_preimage_lt_neg_one hκ hσ hα hβ hαβ
    (fresnelBoundLtNegOne κ σ ε)).subset ?_)
  rintro _ ⟨x, ⟨hxA, hxt⟩, rfl⟩
  have hxS : x ∈ S := hxA.1.1
  have hm0_map : m 0 ∈ hyperboloidRefractorMap κ S Sstar ρ₀ x :=
    ((hyperboloidTraceMap_singleton_iff _ _ _ _ _ _).mp hxA.1).2
  have ht_eq := hyperboloidFresnelTransmit_eq_of_mem (κ := κ) (σ := σ) (α := α) (β := β)
    (S := S) (Sstar := Sstar) (ρ := ρ₀) ⟨hxS, hxA.2⟩ hm0_map
  refine ⟨⟨by linarith [hsep x hxS (m 0) (hm 0)],
    real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere x)
      (norm_eq_of_mem_sphere (m 0))⟩, ?_⟩
  rw [ht_eq, fresnelTransmit_def] at hxt; linarith

/-- Existence of a discrete hyperboloid weak solution when the target measure is a finite positive
combination of Dirac masses satisfying the Fresnel energy condition. -/
theorem exists_discrete_hyperboloid_weakSolution {n l : ℕ} [NeZero l] {κ σ ε α β : ℝ}
    (hn : 2 ≤ n) (hκ : κ < -1) (hε : 0 < ε) (hσ : 0 < σ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hSne : S.Nonempty) (hS_null : sphereMeasure n (S \ interior S) = 0)
    (hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar) (hm_inj : Function.Injective m)
    {g : Fin l → ℝ} (hg : ∀ i, 0 < g i)
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n))
    (hf_pos : ∃ c_f > 0, ∀ x ∈ S, c_f ≤ f x)
    (henergy : (1 / (1 - fresnelBoundLtNegOne κ σ ε)) * (∑ i : Fin l, g i) ≤
      ∫ x in S, f x ∂(sphereMeasure n)) :
    ∃ b₀ : Fin l → ℝ, b₀ 0 = 1 ∧ (∀ i, 0 < b₀ i) ∧
      (∀ i, i ≠ 0 → hyperboloidRefractorMeasureVal κ σ α β S Sstar
        (discreteHyperboloid κ m b₀) f {m i} = g i) ∧
      g 0 < hyperboloidRefractorMeasureVal κ σ α β S Sstar
        (discreteHyperboloid κ m b₀) f {m 0} ∧
      IsHyperboloidWeakSolution κ σ α β S Sstar f
        (∑ i : Fin l, ENNReal.ofReal (g i) • Measure.dirac (m i))
        (discreteHyperboloid κ m b₀) := by
  classical
  obtain ⟨c_f, hcf_pos, hcf⟩ := hf_pos
  have hf_nn : ∀ x ∈ S, 0 ≤ f x := fun x hx ↦ hcf_pos.le.trans (hcf x hx)
  have hκ0 : κ < 0 := by linarith
  have hεk_pos : 0 < -ε * κ := by
    rw [show -ε * κ = ε * (-κ) by ring]; exact mul_pos hε (neg_pos.mpr hκ0)
  obtain ⟨x₀, hx₀⟩ := hSne
  have hε_le : 1 / κ + ε ≤ 1 :=
    (hsep x₀ hx₀ (m ⟨0, Nat.pos_of_ne_zero (NeZero.ne l)⟩)
      (hm ⟨0, Nat.pos_of_ne_zero (NeZero.ne l)⟩)).trans
      (real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere x₀)
        (norm_eq_of_mem_sphere (m ⟨0, Nat.pos_of_ne_zero (NeZero.ne l)⟩)))
  have h1C_pos : 0 < 1 - fresnelBoundLtNegOne κ σ ε :=
    sub_pos.mpr (fresnelBoundLtNegOne_lt_one hκ hσ hε hε_le)
  have henergy' : ∑ i : Fin l, g i ≤
      (1 - fresnelBoundLtNegOne κ σ ε) * (∫ x in S, f x ∂(sphereMeasure n)) := by
    have hmul := mul_le_mul_of_nonneg_left henergy h1C_pos.le
    rwa [← mul_assoc, mul_one_div_cancel h1C_pos.ne', one_mul] at hmul
  let b_bar : Fin l → ℝ := fun i ↦ if i = 0 then 1 else (-κ * ε) / (2 * (1 - κ))
  let τ : ℝ := (1 - κ) / (-ε * κ)
  have hεk_le : -ε * κ ≤ 1 - κ := by
    have hmul := mul_le_mul_of_nonneg_left hε_le (neg_nonneg.mpr hκ0.le)
    have hid : (-κ) * (1 / κ + ε) = -1 - ε * κ := by field_simp [hκ0.ne]; ring
    linarith
  have hb_bar_mem := mem_hyperboloidDiscreteSet_default (σ := σ) (α := α) (β := β)
    (f := f) hκ hε hS hS_null hsep hm hm_inj hg
  have hb_bar_le_τ : ∀ i, b_bar i ≤ τ := fun i ↦ by
    dsimp [b_bar]; split_ifs
    · exact (one_le_div hεk_pos).mpr hεk_le
    · have hhalf : (-κ * ε) / (2 * (1 - κ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith
      linarith [(one_le_div hεk_pos).mpr hεk_le]
  let B : Set (Fin l → ℝ) := Set.univ.pi fun i ↦ if i = 0 then {1} else Set.Icc (b_bar i) τ
  have hB_comp : IsCompact B := isCompact_univ_pi fun i ↦ by
    split_ifs <;> [exact isCompact_singleton; exact isCompact_Icc]
  let R : Set (Fin l → ℝ) := {b | b 0 = 1 ∧ ∀ j, j ≠ 0 → 0 < b j ∧ b j ≤ τ}
  have hB_sub_R : B ⊆ R := fun b hb ↦ ⟨by simpa using hb 0 (mem_univ 0), fun j hj ↦ by
    have hjm := hb j (mem_univ j); simp only [hj, ↓reduceIte, mem_Icc] at hjm
    exact ⟨lt_of_lt_of_le (hb_bar_mem.2.1 j) hjm.1, hjm.2⟩⟩
  let K_W : Set (Fin l → ℝ) :=
    {b ∈ B | ∀ i, i ≠ 0 → hyperboloidRefractorMeasureVal κ σ α β S Sstar
      (discreteHyperboloid κ m b) f {m i} ≤ g i}
  have hK_W_comp : IsCompact K_W := by
    have : CompactSpace B := isCompact_iff_compactSpace.mp hB_comp
    let K_sub : Set B := ⋂ i : {i : Fin l // i ≠ 0},
      {b : B | hyperboloidRefractorMeasureVal κ σ α β S Sstar
        (discreteHyperboloid κ m b.1) f {m i.1} ≤ g i.1}
    have hK_sub_closed : IsClosed K_sub := isClosed_iInter fun i ↦ isClosed_Iic.preimage
      (continuousOn_iff_continuous_domRestrict.mp ((continuousOn_discreteHyperboloidMeasureVal
        hκ hσ hε hα hβ hαβ hS hSstar hS_null hsep hf_int hf_nn hm τ i.1).mono hB_sub_R))
    have himg : Subtype.val '' K_sub = K_W := by
      ext b; constructor
      · rintro ⟨⟨b', hb'⟩, hbK, rfl⟩; exact ⟨hb', fun i hi ↦ mem_iInter.mp hbK ⟨i, hi⟩⟩
      · rintro ⟨hbB, hbG⟩; exact ⟨⟨b, hbB⟩, mem_iInter.mpr fun i ↦ hbG i.1 i.2, rfl⟩
    rw [← himg]; exact hK_sub_closed.isCompact.image continuous_subtype_val
  have hb_bar_K : b_bar ∈ K_W := ⟨fun i _ ↦ by
    dsimp only; split_ifs with hi <;> [simp [b_bar, hi]; exact ⟨le_rfl, hb_bar_le_τ i⟩],
    hb_bar_mem.2.2⟩
  let d : (Fin l → ℝ) → ℝ := fun b ↦ ∑ i : Fin l, b i
  obtain ⟨b₀, hb₀K, hb₀_max⟩ :=
    hK_W_comp.exists_isMaxOn ⟨b_bar, hb_bar_K⟩ (by fun_prop : Continuous d).continuousOn
  have hb₀R : b₀ ∈ R := hB_sub_R hb₀K.1
  have hb₀_pos : ∀ i, 0 < b₀ i := fun i ↦ by
    by_cases hi : i = 0 <;> [rw [hi, hb₀R.1]; exact (hb₀R.2 i hi).1]; exact zero_lt_one
  have hcoord := hyperboloidDiscreteSet_coord_lt hκ hσ hε hα hβ hαβ hS hSstar hS_null hsep
    hf_int hf_nn hm hm_inj hg henergy' ⟨hb₀R.1, hb₀_pos, hb₀K.2⟩
  have hEq_ne0 : ∀ j : Fin l, j ≠ 0 →
      hyperboloidRefractorMeasureVal κ σ α β S Sstar
        (discreteHyperboloid κ m b₀) f {m j} = g j := by
    intro j hj
    refine le_antisymm (hb₀K.2 j hj) ?_
    by_contra hlt; push Not at hlt
    have hbj_pos : 0 < b₀ j := hb₀_pos j
    let δ : ℝ := (τ / b₀ j - 1) / 2
    have hδ_pos : 0 < δ := by
      have h1 : 1 < τ / b₀ j := (one_lt_div hbj_pos).mpr (hcoord.2 j hj); dsimp [δ]; linarith
    let ξ : ℕ → ℝ := fun k ↦ 1 + δ / (k + 1 : ℝ)
    let bSeq : ℕ → Fin l → ℝ := fun k ↦ Function.update b₀ j (ξ k * b₀ j)
    have hξ_gt : ∀ k, 1 < ξ k := fun k ↦ by
      have : 0 < δ / (k + 1 : ℝ) := div_pos hδ_pos (by positivity); dsimp [ξ]; linarith
    have hξ_le : ∀ k, ξ k * b₀ j ≤ τ := fun k ↦ by
      have hξ_bound : ξ k ≤ 1 + δ := by
        dsimp [ξ]; linarith [div_le_self hδ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k] :
          (1 : ℝ) ≤ k + 1)]
      have hmul := mul_le_mul_of_nonneg_right hξ_bound hbj_pos.le
      have hid : (1 + δ) * b₀ j = (b₀ j + τ) / 2 := by
        dsimp [δ]; field_simp [hbj_pos.ne']; ring
      linarith [hcoord.2 j hj]
    have hbSeq_B : ∀ k, bSeq k ∈ B := fun k i _ ↦ by
      dsimp only
      by_cases hi0 : i = 0
      · subst hi0; simp [bSeq, hj.symm, hb₀R.1]
      · simp only [hi0, ↓reduceIte, mem_Icc]
        by_cases hij : i = j
        · subst hij
          have hlo := hb₀K.1 i (mem_univ i); simp only [hi0, ↓reduceIte, mem_Icc] at hlo
          simp only [bSeq, Function.update_self]
          exact ⟨hlo.1.trans (le_mul_of_one_le_left hbj_pos.le (hξ_gt k).le), hξ_le k⟩
        · have := hb₀K.1 i (mem_univ i); simp only [hi0, ↓reduceIte, mem_Icc] at this
          simpa [bSeq, Function.update_of_ne hij] using this
    have hbSeq_lim : Tendsto bSeq atTop (𝓝 b₀) := by
      rw [tendsto_pi_nhds]; intro i
      by_cases hij : i = j
      · subst hij; simp only [bSeq, Function.update_self]
        have hξ_lim : Tendsto ξ atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
        simpa using hξ_lim.mul_const (b₀ i)
      · simp only [bSeq, Function.update_of_ne hij]; exact tendsto_const_nhds
    have hlim_j := ((continuousOn_discreteHyperboloidMeasureVal hκ hσ hε hα hβ hαβ hS hSstar
      hS_null hsep hf_int hf_nn hm τ j b₀ hb₀R).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hbSeq_lim
        (Eventually.of_forall fun k ↦ hB_sub_R (hbSeq_B k)))
    obtain ⟨k, hk_lt⟩ := (hlim_j.eventually (gt_mem_nhds hlt)).exists
    have hbSeq_K : bSeq k ∈ K_W := ⟨hbSeq_B k, fun i hi ↦ by
      by_cases hij : i = j
      · subst hij; exact hk_lt.le
      · exact (discreteHyperboloidMeasureVal_update_le hκ hσ hε hα hβ hαβ hS hSstar hS_null hsep
          hf_int hf_nn hm hm_inj hb₀_pos hij
          (le_mul_of_one_le_left hbj_pos.le (hξ_gt k).le)).trans (hb₀K.2 i hi)⟩
    have hd_gt : d b₀ < d (bSeq k) := by
      dsimp [d, bSeq]
      rw [← Finset.add_sum_erase Finset.univ b₀ (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ (Function.update b₀ j (ξ k * b₀ j))
          (Finset.mem_univ j), Function.update_self,
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
      linarith [lt_mul_of_one_lt_left hbj_pos (hξ_gt k)]
    exact not_lt_of_ge (hb₀_max hbSeq_K) hd_gt
  have hGt_0 := discreteHyperboloid_gt_zero_of_eq_ne0 hn hκ hε hσ hα hβ hαβ hS hSstar hS_null
    hsep hm hm_inj hg hf_int ⟨c_f, hcf_pos, hcf⟩ henergy' hb₀_pos hcoord.1 hEq_ne0
  refine ⟨b₀, hb₀R.1, hb₀_pos, hEq_ne0, hGt_0, ?_⟩
  have hρ₀ := isHyperboloidRefractor_discreteHyperboloid hκ0 hε hsep hm hb₀_pos
  let G := hyperboloidRefractorMeasure hκ hε hS.isCompact hSstar hS_null hsep hρ₀ σ α β f
  refine ⟨hρ₀, fun ω hω _ ↦ ?_⟩
  rw [← hyperboloidRefractorMeasure_eq_ofReal_val hκ hε hS.isCompact hSstar hS_null hsep hρ₀
    hσ hα hβ hαβ hf_int hf_nn hω]
  let I : Finset (Fin l) := Finset.univ.filter fun i ↦ m i ∈ ω
  calc (∑ i : Fin l, ENNReal.ofReal (g i) • Measure.dirac (m i)) ω
      = ∑ i : Fin l, ENNReal.ofReal (g i) * Measure.dirac (m i) ω := by simp [smul_eq_mul]
    _ = ∑ i ∈ I, ENNReal.ofReal (g i) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hmi : m i ∈ ω <;> simp [Measure.dirac_apply' _ hω, hmi]
    _ ≤ ∑ i ∈ I, G {m i} := Finset.sum_le_sum fun i _ ↦ by
        rw [hyperboloidRefractorMeasure_eq_ofReal_val hκ hε hS.isCompact hSstar hS_null hsep hρ₀
          hσ hα hβ hαβ hf_int hf_nn (measurableSet_singleton (m i))]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hi : i = 0 <;> [subst hi; exact (hEq_ne0 i hi).ge]; exact hGt_0.le
    _ = G (⋃ i ∈ I, ({m i} : Set (UnitSphere n))) :=
        (measure_biUnion_finset (fun i _ j _ hij ↦ disjoint_singleton.mpr fun h ↦
          hij (hm_inj h)) fun i _ ↦ measurableSet_singleton (m i)).symm
    _ ≤ G ω := measure_mono (iUnion₂_subset fun i hi ↦
        singleton_subset_iff.mpr (Finset.mem_filter.mp hi).2)

/-- Single-direction (`l = 1`) overdetermination and strict energy inequality:
for a single target direction `m₁ ∈ Sstar` and an arbitrary focal parameter `b₁ > 0`, the discrete
hyperboloid `discreteHyperboloid κ (fun _ : Fin 1 ↦ m₁) (fun _ : Fin 1 ↦ b₁)` equals the single
semi-hyperboloid `hyperboloidRadius κ m₁ b₁`, predetermining the Fresnel transmission coefficient
and total transmitted energy independently of `b₁`, and necessarily yields the strict inequality
`g₁ < G_{Γ}(m₁)` as well as a weak solution for `ENNReal.ofReal g₁ • Measure.dirac m₁`. -/
theorem hyperboloidSingleDir_strict_energy {n : ℕ} {κ σ ε α β : ℝ}
    (hn : 2 ≤ n) (hκ : κ < -1) (hε : 0 < ε) (hσ : 0 < σ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hSne : S.Nonempty) (hS_null : sphereMeasure n (S \ interior S) = 0)
    (hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m₁ : UnitSphere n} (hm₁ : m₁ ∈ Sstar) {g₁ : ℝ} (hg₁ : 0 < g₁)
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n))
    (hf_pos : ∃ c_f > 0, ∀ x ∈ S, c_f ≤ f x)
    (henergy : (1 / (1 - fresnelBoundLtNegOne κ σ ε)) * g₁ ≤
      ∫ x in S, f x ∂(sphereMeasure n))
    {b₁ : ℝ} (hb₁ : 0 < b₁) :
    discreteHyperboloid κ (fun _ : Fin 1 ↦ m₁) (fun _ : Fin 1 ↦ b₁) =
        hyperboloidRadius κ m₁ b₁ ∧
      (∀ x, hyperboloidFresnelTransmit κ σ α β S Sstar (hyperboloidRadius κ m₁ b₁) x =
        hyperboloidFresnelTransmit κ σ α β S Sstar (hyperboloidRadius κ m₁ 1) x) ∧
      hyperboloidRefractorMeasureVal κ σ α β S Sstar (hyperboloidRadius κ m₁ b₁) f {m₁} =
        ∫ x in S, f x * hyperboloidFresnelTransmit κ σ α β S Sstar (hyperboloidRadius κ m₁ b₁) x
          ∂(sphereMeasure n) ∧
      g₁ < hyperboloidRefractorMeasureVal κ σ α β S Sstar
        (discreteHyperboloid κ (fun _ : Fin 1 ↦ m₁) (fun _ : Fin 1 ↦ b₁)) f {m₁} ∧
      IsHyperboloidWeakSolution κ σ α β S Sstar f (ENNReal.ofReal g₁ • Measure.dirac m₁)
        (discreteHyperboloid κ (fun _ : Fin 1 ↦ m₁) (fun _ : Fin 1 ↦ b₁)) := by
  classical
  let m : Fin 1 → UnitSphere n := fun _ ↦ m₁
  let g : Fin 1 → ℝ := fun _ ↦ g₁
  let b : Fin 1 → ℝ := fun _ ↦ b₁
  have hdisc : discreteHyperboloid κ m b = hyperboloidRadius κ m₁ b₁ := by
    ext x
    refine le_antisymm ?_ (le_discreteHyperboloid κ m b 0 x)
    rw [discreteHyperboloid_def]
    exact Finset.sup'_le _ _ fun _ _ ↦ le_rfl
  have hsmul_rad : hyperboloidRadius κ m₁ b₁ = fun y ↦ b₁ * hyperboloidRadius κ m₁ 1 y := by
    ext y; rw [← hyperboloidRadius_smul, mul_one]
  have htrans : ∀ x, hyperboloidFresnelTransmit κ σ α β S Sstar (hyperboloidRadius κ m₁ b₁) x =
      hyperboloidFresnelTransmit κ σ α β S Sstar (hyperboloidRadius κ m₁ 1) x := fun x ↦ by
    rw [hsmul_rad, hyperboloidFresnelTransmit_smul κ σ α β S Sstar (hyperboloidRadius κ m₁ 1) hb₁ x]
  have htrace : hyperboloidTraceMap κ S Sstar (hyperboloidRadius κ m₁ b₁) {m₁} = S :=
    Subset.antisymm (hyperboloidTraceMap_subset κ S Sstar _ _) fun x hx ↦
      ⟨hx, m₁, rfl, hm₁, b₁, hb₁, rfl, fun _ _ ↦ le_rfl⟩
  have hval_eq : hyperboloidRefractorMeasureVal κ σ α β S Sstar (hyperboloidRadius κ m₁ b₁) f
      {m₁} = ∫ x in S, f x * hyperboloidFresnelTransmit κ σ α β S Sstar
        (hyperboloidRadius κ m₁ b₁) x ∂(sphereMeasure n) := by
    rw [hyperboloidRefractorMeasureVal_def, htrace]
  obtain ⟨c_f, hcf_pos, hcf⟩ := hf_pos
  have hf_nn : ∀ x ∈ S, 0 ≤ f x := fun x hx ↦ hcf_pos.le.trans (hcf x hx)
  have hκ0 : κ < 0 := by linarith
  obtain ⟨x₀, hx₀⟩ := hSne
  have hε_le : 1 / κ + ε ≤ 1 := (hsep x₀ hx₀ m₁ hm₁).trans
    (real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere x₀) (norm_eq_of_mem_sphere m₁))
  have h1C_pos : 0 < 1 - fresnelBoundLtNegOne κ σ ε :=
    sub_pos.mpr (fresnelBoundLtNegOne_lt_one hκ hσ hε hε_le)
  have henergy' : ∑ i : Fin 1, g i ≤
      (1 - fresnelBoundLtNegOne κ σ ε) * (∫ x in S, f x ∂(sphereMeasure n)) := by
    have hmul := mul_le_mul_of_nonneg_left henergy h1C_pos.le
    rw [← mul_assoc, mul_one_div_cancel h1C_pos.ne', one_mul] at hmul
    simpa [g] using hmul
  have hρ := isHyperboloidRefractor_discreteHyperboloid hκ0 hε hsep (m := m) (b := b)
    (fun _ ↦ hm₁) (fun _ ↦ hb₁)
  have hge0 : g 0 ≤ hyperboloidRefractorMeasureVal κ σ α β S Sstar
      (discreteHyperboloid κ m b) f {m 0} := by
    change g₁ ≤ hyperboloidRefractorMeasureVal κ σ α β S Sstar (discreteHyperboloid κ m b) f {m₁}
    rw [hdisc, hval_eq, ← hdisc]
    have hge0_aux : g₁ ≤
        (1 - fresnelBoundLtNegOne κ σ ε) * (∫ x in S, f x ∂(sphereMeasure n)) := by
      simpa [g] using henergy'
    refine hge0_aux.trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hf_int.const_mul _)
      (integrableOn_mul_hyperboloidFresnelTransmit hκ hσ hε hα hβ hαβ hS.isCompact hSstar
        hS_null hsep hρ hf_int) hS.measurableSet fun x hx ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (hyperboloidFresnelTransmit_mem_Icc hκ hσ hε hα hβ hαβ hsep hρ hx).1 (hf_nn x hx)
  have hstrict : g₁ < hyperboloidRefractorMeasureVal κ σ α β S Sstar
      (discreteHyperboloid κ m b) f {m₁} :=
    discreteHyperboloid_gt_zero_of_eq_ne0 hn hκ hε hσ hα hβ hαβ hS hSstar hS_null hsep
      (fun _ ↦ hm₁) (fun i j _ ↦ Subsingleton.elim i j) (fun _ ↦ hg₁) hf_int
      ⟨c_f, hcf_pos, hcf⟩ henergy' (fun _ ↦ hb₁) hge0
      (fun j hj ↦ absurd (Subsingleton.elim j 0) hj)
  refine ⟨hdisc, htrans, hval_eq, hstrict, hρ, fun ω hω _ ↦ ?_⟩
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hω]
  by_cases hm₁ω : m₁ ∈ ω
  · rw [indicator_of_mem hm₁ω, Pi.one_apply, mul_one]
    exact ENNReal.ofReal_le_ofReal (hstrict.le.trans (hyperboloidRefractorMeasureVal_mono
      hκ hσ hε hα hβ hαβ hS.isCompact hSstar hS_null hsep hρ hf_int hf_nn
      (singleton_subset_iff.mpr hm₁ω)))
  · rw [indicator_of_notMem hm₁ω, mul_zero]; exact zero_le

/-! ### Existence of Weak Solutions for General Finite Borel Measures -/

private lemma exists_subseq_tendstoUniformlyOn_of_normalized {n : ℕ} {κ ε : ℝ}
    (hκ : κ < 0) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSne : S.Nonempty)
    (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρSeq : ℕ → UnitSphere n → ℝ}
    (hρSeq : ∀ k, IsHyperboloidRefractor κ S Sstar (ρSeq k))
    (hinf : ∀ k, sInf (ρSeq k '' S) = 1) :
    ∃ (ρ : UnitSphere n → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoUniformlyOn (fun j ↦ ρSeq (φ j)) ρ atTop S := by
  classical
  let C : ℝ := (1 - κ) / (-ε * κ)
  have h1_le : ∀ k, ∀ x ∈ S, 1 ≤ ρSeq k x := fun k x hx ↦ by
    obtain ⟨x_min, _, hmin⟩ := hS.isCompact.exists_isMinOn hSne (hρSeq k).1
    rw [← hinf k]
    exact csInf_le ⟨ρSeq k x_min, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩ (mem_image_of_mem _ hx)
  have hle_C : ∀ k, ∀ x ∈ S, ρSeq k x ≤ C := fun k x hx ↦
    sup_le_of_isHyperboloidRefractor hκ hε hS.isCompact hSne hsep (hρSeq k) (hinf k) x hx
  have hC_nn : 0 ≤ C := by
    obtain ⟨x₀, hx₀⟩ := hSne
    exact zero_le_one.trans ((h1_le 0 x₀ hx₀).trans (hle_C 0 x₀ hx₀))
  let L : ℝ≥0 := Real.toNNReal (C * (1 - κ) / (-ε ^ 2 * κ))
  have hLip : ∀ k, LipschitzOnWith L (ρSeq k) S := fun k ↦
    lipschitzOnWith_of_isHyperboloidRefractor_bound hκ hε hsep (hρSeq k) hC_nn (hle_C k)
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  let fSeq : ℕ → (S →ᵇ ℝ) := fun k ↦
    { toFun := fun x ↦ ρSeq k x.1
      continuous_toFun := continuousOn_iff_continuous_domRestrict.mp (hρSeq k).1
      map_bounded' := ⟨C, fun x y ↦ by
        rw [Real.dist_eq, abs_le]
        have hx1 := h1_le k x.1 x.2; have hx2 := hle_C k x.1 x.2
        have hy1 := h1_le k y.1 y.2; have hy2 := hle_C k y.1 y.2
        exact ⟨by linarith, by linarith⟩⟩ }
  have hA_comp : IsCompact (closure (Set.range fSeq)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (1 : ℝ) C) isCompact_Icc
      (Set.range fSeq) (fun _ x ⟨k, hk⟩ ↦ hk ▸ ⟨h1_le k x.1 x.2, hle_C k x.1 x.2⟩) ?_
    have hmod_lim : Tendsto (fun t : ℝ ↦ (L : ℝ) * t) (𝓝 0) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (L : ℝ))).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
      simpa using h
    refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ ↦ (L : ℝ) * t) hmod_lim _ ?_
    rintro x y ⟨_, ⟨k, rfl⟩⟩
    exact (hLip k).dist_le_mul x.1 x.2 y.1 y.2
  obtain ⟨f₀, _, φ, hφ_mono, hf_lim⟩ :=
    hA_comp.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
  let ρ : UnitSphere n → ℝ := fun x ↦ if hx : x ∈ S then f₀ ⟨x, hx⟩ else 0
  refine ⟨ρ, φ, hφ_mono, ?_⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have hunif : TendstoUniformly (fun j (x : S) ↦ ρSeq (φ j) x.1) (fun x : S ↦ f₀ x) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hf_lim
  have hcomp : (ρ ∘ (Subtype.val : S → UnitSphere n)) = fun x : S ↦ f₀ x := by
    ext x; simp [ρ, x.2]
  rwa [hcomp]

/-- Existence of a weak solution to the far-field negative refraction problem (`κ < -1`) with
Fresnel energy loss for any finite Borel target measure supported on `Sstar`. -/
theorem exists_hyperboloid_weakSolution {n : ℕ} {κ σ ε α β : ℝ}
    (hn : 2 ≤ n) (hκ : κ < -1) (hε : 0 < ε) (hσ : 0 < σ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hSne : S.Nonempty) (hSstar_ne : Sstar.Nonempty)
    (hS_null : sphereMeasure n (S \ interior S) = 0)
    (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n))
    (hf_pos : ∃ c_f > 0, ∀ x ∈ S, c_f ≤ f x)
    {μ : Measure (UnitSphere n)} [IsFiniteMeasure μ] (hμ_compl : μ Sstarᶜ = 0)
    (henergy : (1 / (1 - fresnelBoundLtNegOne κ σ ε)) * μ.real Sstar ≤
      ∫ x in S, f x ∂(sphereMeasure n)) :
    ∃ ρ : UnitSphere n → ℝ, IsHyperboloidWeakSolution κ σ α β S Sstar f μ ρ := by
  classical
  have hκ0 : κ < 0 := by linarith
  by_cases hμ0 : μ Sstar = 0
  · obtain ⟨m₀, hm₀⟩ := hSstar_ne
    refine ⟨hyperboloidRadius κ m₀ 1,
      ⟨continuousOn_hyperboloidRadius hκ0 hε hsep hm₀ 1,
        fun _ _ ↦ ⟨m₀, hm₀, 1, zero_lt_one, rfl, fun _ _ ↦ le_rfl⟩⟩,
      fun ω _ hsub ↦ ?_⟩
    rw [le_antisymm ((measure_mono hsub).trans (le_of_eq hμ0)) (by positivity)]; exact by positivity
  · obtain ⟨c_f, hcf_pos, hcf⟩ := hf_pos
    have hf_nn : ∀ x ∈ S, 0 ≤ f x := fun x hx ↦ hcf_pos.le.trans (hcf x hx)
    obtain ⟨l, hl, m, g, hm_sub, hm_inj, hg_pos, hsum_g, hweak⟩ :=
      exists_discrete_approx_measure hSstar hμ_compl (pos_iff_ne_zero.mpr hμ0)
    let μSeq : ℕ → Measure (UnitSphere n) := fun k ↦
      ∑ i : Fin (l k), ENNReal.ofReal (g k i) • Measure.dirac (m k i)
    have hsol_k : ∀ k, ∃ ρ : UnitSphere n → ℝ,
        IsHyperboloidWeakSolution κ σ α β S Sstar f (μSeq k) ρ ∧ sInf (ρ '' S) = 1 := fun k ↦ by
      have : NeZero (l k) := hl k
      have henergy_k : (1 / (1 - fresnelBoundLtNegOne κ σ ε)) * (∑ i : Fin (l k), g k i) ≤
          ∫ x in S, f x ∂(sphereMeasure n) := by rw [hsum_g k]; exact henergy
      obtain ⟨b₀, -, -, -, -, hsol⟩ := exists_discrete_hyperboloid_weakSolution hn hκ hε
        hσ hα hβ hαβ hS hSstar hSne hS_null hsep (hm_sub k) (hm_inj k) (hg_pos k) hf_int
        ⟨c_f, hcf_pos, hcf⟩ henergy_k
      let ρ₀ := discreteHyperboloid κ (m k) b₀
      obtain ⟨x_min, hx_min, hmin⟩ := hS.isCompact.exists_isMinOn hSne hsol.1.1
      have hc_pos : 0 < ρ₀ x_min := hsol.1.pos hκ0 hε hsep hx_min
      let ρ₁ : UnitSphere n → ℝ := fun x ↦ (ρ₀ x_min)⁻¹ * ρ₀ x
      have hge1 : ∀ y ∈ ρ₁ '' S, (1 : ℝ) ≤ y := by
        rintro _ ⟨x, hx, rfl⟩
        calc (1 : ℝ) = (ρ₀ x_min)⁻¹ * ρ₀ x_min := (inv_mul_cancel₀ hc_pos.ne').symm
          _ ≤ (ρ₀ x_min)⁻¹ * ρ₀ x := mul_le_mul_of_nonneg_left (hmin hx) (inv_pos.mpr hc_pos).le
      refine ⟨ρ₁, isHyperboloidWeakSolution_smul hsol (inv_pos.mpr hc_pos),
        le_antisymm (csInf_le ⟨1, hge1⟩ ⟨x_min, hx_min, inv_mul_cancel₀ hc_pos.ne'⟩)
          (le_csInf (hSne.image ρ₁) hge1)⟩
    choose ρSeq hρSeq_sol hρSeq_inf using hsol_k
    obtain ⟨ρ, φ, hφ_mono, hunif⟩ := exists_subseq_tendstoUniformlyOn_of_normalized hκ0 hε hS hSne
      hsep (fun k ↦ (hρSeq_sol k).1) hρSeq_inf
    have h1_le : ∀ j, ∀ x ∈ S, (1 : ℝ) ≤ ρSeq (φ j) x := fun j x hx ↦ by
      obtain ⟨x_min, _, hmin⟩ := hS.isCompact.exists_isMinOn hSne (hρSeq_sol (φ j)).1.1
      rw [← hρSeq_inf (φ j)]
      exact csInf_le ⟨ρSeq (φ j) x_min, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
        (mem_image_of_mem _ hx)
    have hρ : IsHyperboloidRefractor κ S Sstar ρ :=
      isHyperboloidRefractor_of_tendstoUniformlyOn hκ0 hε zero_lt_one hSstar hsep
        (fun j ↦ (hρSeq_sol (φ j)).1) h1_le hunif
    let G := hyperboloidRefractorMeasure hκ hε hS.isCompact hSstar hS_null hsep hρ σ α β f
    have : IsFiniteMeasure G :=
      isFiniteMeasure_hyperboloidRefractorMeasure hκ hε hS.isCompact hSstar hS_null hsep hρ
        hσ hα hβ hαβ hf_int
    have : BorelSpace (EuclideanSpace ℝ (Fin n)) := inferInstance
    have : BorelSpace (UnitSphere n) := Subtype.borelSpace _
    have hμSeq_fin : ∀ k, IsFiniteMeasure (μSeq k) := fun k ↦ ⟨by
      have heq : μSeq k Set.univ = ∑ i : Fin (l k), ENNReal.ofReal (g k i) := by simp [μSeq]
      rw [heq]; exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩
    have hμSeq_compl : ∀ k, μSeq k Sstarᶜ = 0 := fun k ↦ by
      have heq : μSeq k Sstarᶜ =
          ∑ i : Fin (l k), ENNReal.ofReal (g k i) * Measure.dirac (m k i) Sstarᶜ := by
        simp [μSeq, smul_eq_mul]
      rw [heq]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp [Measure.dirac_apply' _ hSstar.measurableSet.compl, not_not.mpr (hm_sub k i)]
    have hK_le : ∀ K : Set (UnitSphere n), IsCompact K → K ⊆ Sstar → μ K ≤ G K := by
      intro K hK _
      rw [Set.measure_eq_iInf_isOpen K G]
      refine le_iInf fun U ↦ le_iInf fun hKU ↦ le_iInf fun hU ↦ ?_
      obtain ⟨U', hU'_open, hKU', hcl_sub⟩ :=
        hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
      obtain ⟨h, hh0, hh1, hh01⟩ := exists_continuous_zero_one_of_isClosed hU'_open.isClosed_compl
        hK.isClosed (disjoint_compl_left_iff_subset.mpr hKU')
      have hh_int : Integrable (fun x ↦ h x) μ :=
        h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hμK_le : μ.real K ≤ ∫ x, h x ∂μ := by
        rw [← integral_indicator_one hK.isClosed.measurableSet]
        refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.isClosed.measurableSet)
          hh_int fun x ↦ by
            by_cases hx : x ∈ K
            · rw [indicator_of_mem hx, hh1 hx]
            · rw [indicator_of_notMem hx]; exact (hh01 x).1
      let K' : Set (UnitSphere n) := closure U' ∩ Sstar
      have hK'_closed : IsClosed K' := isClosed_closure.inter hSstar
      have hInt_le_G : ∀ j, ENNReal.ofReal (∫ x, h x ∂(μSeq (φ j))) ≤
          hyperboloidRefractorMeasure hκ hε hS.isCompact hSstar hS_null hsep
            (hρSeq_sol (φ j)).1 σ α β f K' := fun j ↦ by
        have : IsFiniteMeasure (μSeq (φ j)) := hμSeq_fin (φ j)
        have hint_le : ∫ x, h x ∂(μSeq (φ j)) ≤ (μSeq (φ j)).real K' := by
          rw [← integral_indicator_one hK'_closed.measurableSet]
          refine integral_mono_ae
            (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((integrable_const (1 : ℝ)).indicator hK'_closed.measurableSet) ?_
          filter_upwards [ae_iff.mpr (hμSeq_compl (φ j))] with x hxSstar
          by_cases hxcl : x ∈ closure U'
          · simp [K', hxcl, hxSstar, (hh01 x).2]
          · simp [K', hxcl, hh0 (fun hxU' ↦ hxcl (subset_closure hxU'))]
        calc ENNReal.ofReal (∫ x, h x ∂(μSeq (φ j)))
            ≤ ENNReal.ofReal ((μSeq (φ j)).real K') := ENNReal.ofReal_le_ofReal hint_le
          _ = μSeq (φ j) K' := by rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          _ ≤ ENNReal.ofReal (hyperboloidRefractorMeasureVal κ σ α β S Sstar
              (ρSeq (φ j)) f K') :=
            (hρSeq_sol (φ j)).2 K' hK'_closed.measurableSet inter_subset_right
          _ = hyperboloidRefractorMeasure hκ hε hS.isCompact hSstar hS_null hsep
              (hρSeq_sol (φ j)).1 σ α β f K' :=
            (hyperboloidRefractorMeasure_eq_ofReal_val hκ hε hS.isCompact hSstar hS_null hsep
              (hρSeq_sol (φ j)).1 hσ hα hβ hαβ hf_int hf_nn hK'_closed.measurableSet).symm
      have hweak_sub : Tendsto (fun j ↦ ENNReal.ofReal (∫ x, h x ∂(μSeq (φ j)))) atTop
          (𝓝 (ENNReal.ofReal (∫ x, h x ∂μ))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((hweak (fun x ↦ h x) h.continuous).comp hφ_mono.tendsto_atTop)
      calc μ K = ENNReal.ofReal (μ.real K) := by
            rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ K)]
        _ ≤ ENNReal.ofReal (∫ x, h x ∂μ) := ENNReal.ofReal_le_ofReal hμK_le
        _ = Filter.limsup (fun j ↦ ENNReal.ofReal (∫ x, h x ∂(μSeq (φ j)))) atTop :=
            hweak_sub.limsup_eq.symm
        _ ≤ Filter.limsup (fun j ↦ hyperboloidRefractorMeasure hκ hε hS.isCompact hSstar hS_null
            hsep (hρSeq_sol (φ j)).1 σ α β f K') atTop :=
            Filter.limsup_le_limsup (Eventually.of_forall hInt_le_G)
        _ ≤ G K' := limsup_hyperboloidRefractorMeasure_le hκ hσ hε hα hβ hαβ hS.isCompact hSstar
            hS_null hsep (fun j ↦ (hρSeq_sol (φ j)).1) hρ (fun x hx ↦ hunif.tendsto_at hx)
            hf_int hf_nn hK'_closed.isCompact
        _ ≤ G U := measure_mono (inter_subset_left.trans hcl_sub)
    refine ⟨ρ, hρ, fun ω hω hsub ↦ ?_⟩
    rw [← hyperboloidRefractorMeasure_eq_ofReal_val hκ hε hS.isCompact hSstar hS_null hsep hρ
      hσ hα hβ hαβ hf_int hf_nn hω, hω.measure_eq_iSup_isCompact μ]
    exact iSup₂_le fun K hKω ↦ iSup_le fun hK ↦
      (hK_le K hK (hKω.trans hsub)).trans (measure_mono hKω)

end Papers.arxiv_2603_11092
