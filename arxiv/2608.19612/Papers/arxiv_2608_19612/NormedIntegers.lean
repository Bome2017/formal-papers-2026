module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marshall Donn, Lance Edward Miller, William
   D. Taylor, "Arithmetic partial differential operators on ramified extensions of $\ZZ_p$",
   arXiv:2608.19612, https://arxiv.org/abs/2608.19612v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.RingTheory.MvPowerSeries.Restricted
public import TauCeti.NumberTheory.LocalField.NormedField
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
import Mathlib.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Coefficients

/-!
# Normalized norm on local field integers and finite-index Tate algebras

This module builds the ultrametric normed-ring and Tate-algebra infrastructure over the ring of
integers `𝒪[L]` of any nonarchimedean local field `L`, together with a finite-index evaluation and
analytic substitution API for unit-radius restricted power series.

Because concrete local fields such as `ℚ_[p]` already carry a global `NormedField` instance (and
hence a `SubringClass.toNormedCommRing` instance on `𝒪[ℚ_[p]]`), and `𝒪[L]` already carries the
subspace topology from `L`, registering `integerNormedCommRing L` as a global or scoped instance
would create typeclass diamonds. Instead, `integerNormedCommRing L` is kept as an explicit
`@[implicit_reducible]` definition, `integerNorm` exposes the normalized absolute value directly,
and `RestrictedIntSeries σ L` packages the unit-radius Tate subring over `𝒪[L]` with diamond-free
`CommRing`, `Algebra 𝒪[L]`, `NormedCommRing`, `IsUltrametricDist`, `NormOneClass`, `NormMulClass`,
and `CompleteSpace` instances.

## Main definitions

* `integerNormedCommRing`: the complete ultrametric `NormedCommRing` structure on `𝒪[L]` induced by
  the normalized absolute value `TauCeti.normalizedAbsoluteValue L`.
* `integerNorm`: the normalized norm on `𝒪[L]` as a real-valued function.
* `restrictedEval₂Finite`, `restrictedEvalFinite`: evaluation homomorphisms for unit-radius
  restricted power series indexed by an arbitrary `[Finite σ]`.
* `restrictedAnalyticSubstFinite`, `restrictedTranslateFinite`: analytic substitution and ball
  translation for unit-radius restricted power series indexed by an arbitrary `[Finite σ]`.
* `RestrictedIntSeries`: the unit-radius Tate subring of `MvPowerSeries σ 𝒪[L]`.
* `evalRestrictedIntSeries`, `substRestrictedIntSeries`, `translateRestrictedIntSeries`,
  `restrictedIntSeriesRename`, `restrictedIntSeriesMap`: evaluation, substitution, translation,
  variable renaming, and coefficient-automorphism maps on `RestrictedIntSeries`.

## Main results

* `integerNorm_le_inv_natCard_pow_iff_pow_dvd`: `integerNorm x ≤ q⁻¹ ^ k ↔ π ^ k ∣ x`.
* `integerNorm_eq_one_iff_isUnit`: `integerNorm x = 1 ↔ IsUnit x`.
* `integerNorm_ringEquiv_eq`: every ring automorphism `φ : 𝒪[L] ≃+* 𝒪[L]` is an isometry.
* `mem_restrictedIntSeries_iff_cofinite_not_dvd`: unit-radius restrictedness over `𝒪[L]` holds
  iff for every `k : ℕ`, only finitely many coefficients fail to be divisible by `π ^ k`.
* `integerNormedCommRing_padic_norm_eq`, `restrictedIntSeries_padic_eq`: exact compatibility with
  Mathlib's `p`-adic norm on `𝒪[ℚ_[p]]`.
-/

public section

namespace Papers.arxiv_2608_19612

open Filter ValuativeRel IsNonarchimedeanLocalField IsLocalRing
open scoped Topology

section IntegerNorm

variable (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- The complete ultrametric `NormedCommRing` structure on `𝒪[L]` induced by the normalized
absolute value `TauCeti.normalizedAbsoluteValue L`, preserving the existing `CommRing 𝒪[L]`. -/
@[expose, implicit_reducible]
noncomputable def integerNormedCommRing : NormedCommRing 𝒪[L] :=
  let _ := TauCeti.normalizedNormedField L
  { (inferInstance : CommRing 𝒪[L]) with
    norm x := ‖(x : L)‖
    dist x y := ‖(-(x : L) + (y : L))‖
    dist_self x := by simp
    dist_comm x y := by rw [← norm_neg]; congr 1; abel
    dist_triangle x y z := by
      calc ‖-(x : L) + (z : L)‖
          = ‖(-(x : L) + (y : L)) + (-(y : L) + (z : L))‖ := by congr 1; abel
        _ ≤ ‖-(x : L) + (y : L)‖ + ‖-(y : L) + (z : L)‖ := norm_add_le _ _
    edist_dist _ _ := rfl
    eq_of_dist_eq_zero {x y} h := by
      rw [norm_eq_zero, neg_add_eq_zero] at h
      exact Subtype.ext h
    dist_eq _ _ := rfl
    norm_mul_le x y := norm_mul_le (x : L) (y : L) }

/-- The normalized norm on `𝒪[L]` is ultrametric. -/
theorem integerIsUltrametricDist : @IsUltrametricDist 𝒪[L] (integerNormedCommRing L).toDist := by
  let _ := integerNormedCommRing L
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y ↦ ?_
  let _ := TauCeti.normalizedNormedField L
  have := TauCeti.normalizedNormedField_isUltrametricDist L
  exact IsUltrametricDist.isNonarchimedean_norm (x : L) (y : L)

/-- The unit `1 : 𝒪[L]` has normalized norm `1`. -/
theorem integerNormOneClass :
    @NormOneClass 𝒪[L] (integerNormedCommRing L).toNorm (inferInstance : One 𝒪[L]) := by
  let _ := TauCeti.normalizedNormedField L
  exact ⟨by change ‖((1 : 𝒪[L]) : L)‖ = 1; simp⟩

/-- The normalized norm on `𝒪[L]` is multiplicative. -/
theorem integerNormMulClass :
    @NormMulClass 𝒪[L] (integerNormedCommRing L).toNorm (inferInstance : Mul 𝒪[L]) := by
  let _ := TauCeti.normalizedNormedField L
  exact ⟨fun x y ↦ by change ‖((x * y : 𝒪[L]) : L)‖ = ‖(x : L)‖ * ‖(y : L)‖; simp⟩

/-- The ring of integers `𝒪[L]` is complete for `integerNormedCommRing L`. -/
theorem integerCompleteSpace :
    @CompleteSpace 𝒪[L] (integerNormedCommRing L).toUniformSpace := by
  let _ := TauCeti.normalizedNormedField L
  have := TauCeti.normalizedNormedField_completeSpace L
  refine @Metric.complete_of_cauchySeq_tendsto 𝒪[L] (integerNormedCommRing L).toPseudoMetricSpace
    fun s hs ↦ ?_
  have hsL : CauchySeq (fun n ↦ (s n : L)) := by
    rw [(@Metric.cauchySeq_iff 𝒪[L] ℕ (integerNormedCommRing L).toPseudoMetricSpace)] at hs
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn
    change ‖-(s m : L) + (s n : L)‖ < ε at hmn
    rwa [dist_eq_norm, ← norm_neg, neg_sub, sub_eq_neg_add]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hsL
  have hx1 : ‖x‖ ≤ 1 := le_of_tendsto hx.norm <| Filter.Eventually.of_forall fun n ↦ by
    rw [TauCeti.normalizedNormedField_norm_def]
    exact_mod_cast (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one (s n : L)).1 (s n).2
  rw [TauCeti.normalizedNormedField_norm_def] at hx1
  have hxO : x ∈ 𝒪[L] :=
    (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one x).2 (by exact_mod_cast hx1)
  refine ⟨⟨x, hxO⟩, ?_⟩
  rw [@Metric.tendsto_atTop 𝒪[L] ℕ (integerNormedCommRing L).toPseudoMetricSpace]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn' := hN n hn
  rw [dist_eq_norm] at hn'
  change ‖-(s n : L) + x‖ < ε
  rwa [← norm_neg, neg_add, neg_neg, ← sub_eq_add_neg]

/-- The topology induced by `integerNormedCommRing L` agrees with the given subspace topology on
`𝒪[L]`. -/
theorem integerNormedCommRing_topology_eq :
    (integerNormedCommRing L).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace 𝒪[L]) := by
  have htop : TauCeti.normalizedNormedFieldTopology L = ‹TopologicalSpace L› :=
    TauCeti.normalizedNormedField_topology_eq L
  refine @TopologicalSpace.ext_nhds 𝒪[L]
    (integerNormedCommRing L).toUniformSpace.toTopologicalSpace
    (inferInstance : TopologicalSpace 𝒪[L]) fun x ↦ ?_
  have hL : @nhds L (TauCeti.normalizedNormedFieldTopology L) (x : L) =
      @nhds L ‹TopologicalSpace L› (x : L) := by rw [htop]
  rw [nhds_induced, ← hL]
  apply Filter.ext
  intro s
  rw [@Metric.mem_nhds_iff 𝒪[L] (integerNormedCommRing L).toPseudoMetricSpace, Filter.mem_comap]
  have hLball (t : Set L) :
      t ∈ @nhds L
          (TauCeti.normalizedNormedField L).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          (x : L) ↔
        ∃ ε > 0,
          @Metric.ball L (TauCeti.normalizedNormedField L).toPseudoMetricSpace (x : L) ε ⊆ t :=
    @Metric.mem_nhds_iff L (TauCeti.normalizedNormedField L).toPseudoMetricSpace (x : L) t
  constructor
  · rintro ⟨ε, hε, hs⟩
    refine ⟨@Metric.ball L (TauCeti.normalizedNormedField L).toPseudoMetricSpace (x : L) ε,
      (hLball _).2 ⟨ε, hε, fun _ hy ↦ hy⟩, fun z hz ↦ hs hz⟩
  · rintro ⟨t, ht, hts⟩
    obtain ⟨ε, hε, hball⟩ := (hLball t).1 ht
    exact ⟨ε, hε, fun z hz ↦ hts (hball hz)⟩

variable {L}

/-- The normalized norm of an element of `𝒪[L]`, avoiding typeclass diamonds on `𝒪[ℚ_[p]]`. -/
@[expose]
noncomputable def integerNorm (x : 𝒪[L]) : ℝ := @norm 𝒪[L] (integerNormedCommRing L).toNorm x

/-- The norm of `integerNormedCommRing L` is `integerNorm`. -/
theorem integerNorm_def (x : 𝒪[L]) :
    @norm 𝒪[L] (integerNormedCommRing L).toNorm x = integerNorm x := rfl

/-- `integerNorm` equals the normalized absolute value `TauCeti.normalizedAbsoluteValue L`. -/
theorem integerNorm_eq_normalizedAbsoluteValue (x : 𝒪[L]) :
    integerNorm x = (TauCeti.normalizedAbsoluteValue L (x : L) : ℝ) := by
  let _ := TauCeti.normalizedNormedField L
  exact TauCeti.normalizedNormedField_norm_def (x : L)

@[simp]
theorem integerNorm_zero : integerNorm (0 : 𝒪[L]) = 0 := by
  simp [integerNorm_eq_normalizedAbsoluteValue]

@[simp]
theorem integerNorm_one : integerNorm (1 : 𝒪[L]) = 1 := by
  simp [integerNorm_eq_normalizedAbsoluteValue]

@[simp]
theorem integerNorm_neg (x : 𝒪[L]) : integerNorm (-x) = integerNorm x := by
  let _ := TauCeti.normalizedNormedField L
  change ‖((-x : 𝒪[L]) : L)‖ = ‖(x : L)‖
  exact norm_neg (x : L)

@[simp]
theorem integerNorm_mul (x y : 𝒪[L]) : integerNorm (x * y) = integerNorm x * integerNorm y := by
  simp [integerNorm_eq_normalizedAbsoluteValue]

@[simp]
theorem integerNorm_pow (x : 𝒪[L]) (k : ℕ) : integerNorm (x ^ k) = integerNorm x ^ k := by
  simp [integerNorm_eq_normalizedAbsoluteValue]

theorem integerNorm_nonneg (x : 𝒪[L]) : 0 ≤ integerNorm x := by
  rw [integerNorm_eq_normalizedAbsoluteValue]; positivity

@[simp]
theorem integerNorm_eq_zero_iff {x : 𝒪[L]} : integerNorm x = 0 ↔ x = 0 := by
  rw [integerNorm_eq_normalizedAbsoluteValue, NNRat.cast_eq_zero,
    (TauCeti.normalizedAbsoluteValue L).eq_zero, ZeroMemClass.coe_eq_zero]

@[simp]
theorem integerNorm_pos_iff {x : 𝒪[L]} : 0 < integerNorm x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (integerNorm_nonneg x), ne_comm, Ne, integerNorm_eq_zero_iff]

theorem integerNorm_le_one (x : 𝒪[L]) : integerNorm x ≤ 1 := by
  rw [integerNorm_eq_normalizedAbsoluteValue]
  exact_mod_cast (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one (x : L)).1 x.2

theorem integerNorm_add_le_max (x y : 𝒪[L]) :
    integerNorm (x + y) ≤ max (integerNorm x) (integerNorm y) := by
  let _ := integerNormedCommRing L; have := integerIsUltrametricDist L
  exact IsUltrametricDist.norm_add_le_max x y

@[simp]
theorem integerNorm_irreducible {π : 𝒪[L]} (hπ : Irreducible π) :
    integerNorm π = (Nat.card 𝓀[L] : ℝ)⁻¹ := by
  rw [integerNorm_eq_normalizedAbsoluteValue, TauCeti.normalizedAbsoluteValue_irreducible hπ]
  push_cast; rfl

theorem one_lt_natCard_residueField_real : (1 : ℝ) < Nat.card 𝓀[L] := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[L])

theorem inv_natCard_residueField_pos : (0 : ℝ) < (Nat.card 𝓀[L] : ℝ)⁻¹ :=
  inv_pos.mpr (zero_lt_one.trans (one_lt_natCard_residueField_real (L := L)))

theorem inv_natCard_residueField_lt_one : (Nat.card 𝓀[L] : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_natCard_residueField_real (L := L))

theorem integerNorm_eq_inv_natCard_pow_of_addVal {x : 𝒪[L]} {k : ℕ}
    (hx : IsDiscreteValuationRing.addVal 𝒪[L] x = k) :
    integerNorm x = (Nat.card 𝓀[L] : ℝ)⁻¹ ^ k := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
  rw [IsDiscreteValuationRing.addVal_def' u hπ n, Nat.cast_inj] at hx
  subst hx
  have hu : integerNorm (u : 𝒪[L]) = 1 := by
    rw [integerNorm_eq_normalizedAbsoluteValue, TauCeti.normalizedAbsoluteValue_coe_unit]
    simp
  rw [integerNorm_mul, hu, one_mul, integerNorm_pow, integerNorm_irreducible hπ]

theorem integerNorm_le_inv_natCard_pow_iff_mem_maximalIdeal_pow {x : 𝒪[L]} {k : ℕ} :
    integerNorm x ≤ (Nat.card 𝓀[L] : ℝ)⁻¹ ^ k ↔ x ∈ 𝓂[L] ^ k := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
  have hval : IsDiscreteValuationRing.addVal 𝒪[L] ((u : 𝒪[L]) * π ^ n) = n :=
    IsDiscreteValuationRing.addVal_def' u hπ n
  rw [integerNorm_eq_inv_natCard_pow_of_addVal hval, hval, Nat.cast_le]
  exact pow_le_pow_iff_right_of_lt_one₀
    (inv_natCard_residueField_pos (L := L)) (inv_natCard_residueField_lt_one (L := L))

theorem integerNorm_le_inv_natCard_pow_iff_pow_dvd {π : 𝒪[L]} (hπ : Irreducible π)
    {x : 𝒪[L]} {k : ℕ} : integerNorm x ≤ (Nat.card 𝓀[L] : ℝ)⁻¹ ^ k ↔ π ^ k ∣ x := by
  rw [integerNorm_le_inv_natCard_pow_iff_mem_maximalIdeal_pow, hπ.maximalIdeal_eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem integerNorm_le_norm_pow_iff_pow_dvd {π : 𝒪[L]} (hπ : Irreducible π) {x : 𝒪[L]} {k : ℕ} :
    integerNorm x ≤ integerNorm π ^ k ↔ π ^ k ∣ x := by
  rw [integerNorm_irreducible hπ, integerNorm_le_inv_natCard_pow_iff_pow_dvd hπ]

theorem integerNorm_le_iff_le_addVal {x : 𝒪[L]} {k : ℕ} :
    integerNorm x ≤ (Nat.card 𝓀[L] : ℝ)⁻¹ ^ k ↔ (k : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[L] x :=
  integerNorm_le_inv_natCard_pow_iff_mem_maximalIdeal_pow.trans
    TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal

theorem integerNorm_lt_one_iff_mem_maximalIdeal {x : 𝒪[L]} : integerNorm x < 1 ↔ x ∈ 𝓂[L] := by
  rw [integerNorm_eq_normalizedAbsoluteValue]
  have h1 : ((TauCeti.normalizedAbsoluteValue L (x : L) : ℚ≥0) : ℝ) < 1 ↔
      TauCeti.normalizedAbsoluteValue L (x : L) < 1 := by exact_mod_cast Iff.rfl
  rw [h1, TauCeti.normalizedAbsoluteValue_lt_one_iff]
  exact (valuation L).mem_maximalIdeal_iff.symm

theorem integerNorm_lt_one_iff_irreducible_dvd {π : 𝒪[L]} (hπ : Irreducible π) {x : 𝒪[L]} :
    integerNorm x < 1 ↔ π ∣ x := by
  rw [integerNorm_lt_one_iff_mem_maximalIdeal, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]

theorem integerNorm_eq_one_iff_isUnit {x : 𝒪[L]} : integerNorm x = 1 ↔ IsUnit x := by
  rw [le_antisymm_iff, and_iff_right (integerNorm_le_one x), ← not_lt,
    integerNorm_lt_one_iff_mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem integerNorm_le_integerNorm_iff_dvd {x y : 𝒪[L]} :
    integerNorm y ≤ integerNorm x ↔ x ∣ y := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [integerNorm_zero, zero_dvd_iff, ← integerNorm_eq_zero_iff]
    exact ⟨fun h ↦ le_antisymm h (integerNorm_nonneg y), fun h ↦ h.le⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
  have hu : integerNorm (u : 𝒪[L]) = 1 := integerNorm_eq_one_iff_isUnit.2 u.isUnit
  rw [integerNorm_mul, hu, one_mul, integerNorm_pow, integerNorm_le_norm_pow_iff_pow_dvd hπ]
  exact (Units.isUnit u).mul_left_dvd.symm

theorem integerNorm_eq_integerNorm_iff_associated {x y : 𝒪[L]} :
    integerNorm x = integerNorm y ↔ Associated x y := by
  rw [le_antisymm_iff, integerNorm_le_integerNorm_iff_dvd, integerNorm_le_integerNorm_iff_dvd,
    and_comm, dvd_dvd_iff_associated]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
theorem irreducible_ringEquiv_iff (φ : 𝒪[L] ≃+* 𝒪[L]) {π : 𝒪[L]} :
    Irreducible (φ π) ↔ Irreducible π :=
  ⟨fun h ↦ by simpa using h.map φ.symm.toMulEquiv, fun h ↦ h.map φ.toMulEquiv⟩

theorem map_maximalIdeal_ringEquiv (φ : 𝒪[L] ≃+* 𝒪[L]) :
    Ideal.map (φ : 𝒪[L] →+* 𝒪[L]) 𝓂[L] = 𝓂[L] :=
  eq_maximalIdeal (Ideal.map_isMaximal_of_equiv φ)

theorem mem_maximalIdeal_pow_ringEquiv_iff (φ : 𝒪[L] ≃+* 𝒪[L]) {x : 𝒪[L]} {k : ℕ} :
    φ x ∈ 𝓂[L] ^ k ↔ x ∈ 𝓂[L] ^ k := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hφπ : Irreducible (φ π) := (irreducible_ringEquiv_iff φ).2 hπ
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible 𝒪[L] hφπ hπ
  simp only [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hmap : φ (π ^ k) ∣ φ x ↔ π ^ k ∣ x :=
    ⟨fun ⟨q, hq⟩ ↦ ⟨φ.symm q, by apply φ.injective; simpa [map_mul, map_pow] using hq⟩,
     fun ⟨q, hq⟩ ↦ ⟨φ q, by simpa [map_mul, map_pow] using congrArg φ hq⟩⟩
  rw [← hmap, map_pow]
  nth_rw 1 [← hu]
  rw [mul_pow]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨(u : 𝒪[L]) ^ k * q, by rw [hq]; ring⟩,
    fun ⟨q, hq⟩ ↦ ⟨((u⁻¹ : (𝒪[L])ˣ) : 𝒪[L]) ^ k * q, ?_⟩⟩
  have hinv : (u : 𝒪[L]) ^ k * ((u⁻¹ : (𝒪[L])ˣ) : 𝒪[L]) ^ k = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  calc φ x = φ π ^ k * 1 * q := by rw [mul_one, hq]
    _ = φ π ^ k * ((u : 𝒪[L]) ^ k * ((u⁻¹ : (𝒪[L])ˣ) : 𝒪[L]) ^ k) * q := by rw [hinv]
    _ = φ π ^ k * (u : 𝒪[L]) ^ k * (((u⁻¹ : (𝒪[L])ˣ) : 𝒪[L]) ^ k * q) := by ring

theorem pow_dvd_ringEquiv_iff (φ : 𝒪[L] ≃+* 𝒪[L]) {π : 𝒪[L]} (hπ : Irreducible π)
    {x : 𝒪[L]} {k : ℕ} : π ^ k ∣ φ x ↔ π ^ k ∣ x := by
  have h1 : π ^ k ∣ φ x ↔ φ x ∈ 𝓂[L] ^ k := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have h2 : π ^ k ∣ x ↔ x ∈ 𝓂[L] ^ k := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h1.trans ((mem_maximalIdeal_pow_ringEquiv_iff φ).trans h2.symm)

theorem addVal_ringEquiv (φ : 𝒪[L] ≃+* 𝒪[L]) (x : 𝒪[L]) :
    IsDiscreteValuationRing.addVal 𝒪[L] (φ x) = IsDiscreteValuationRing.addVal 𝒪[L] x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
  have hφπ : Irreducible (φ π) := (irreducible_ringEquiv_iff φ).2 hπ
  rw [map_mul, map_pow, IsDiscreteValuationRing.addVal_def' u hπ n]
  simpa using IsDiscreteValuationRing.addVal_def' (Units.map φ.toMonoidHom u) hφπ n

@[simp]
theorem integerNorm_ringEquiv_eq (φ : 𝒪[L] ≃+* 𝒪[L]) (x : 𝒪[L]) :
    integerNorm (φ x) = integerNorm x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
  have hx : IsDiscreteValuationRing.addVal 𝒪[L] ((u : 𝒪[L]) * π ^ n) = n :=
    IsDiscreteValuationRing.addVal_def' u hπ n
  have hφx : IsDiscreteValuationRing.addVal 𝒪[L] (φ ((u : 𝒪[L]) * π ^ n)) = n := by
    rwa [addVal_ringEquiv]
  rw [integerNorm_eq_inv_natCard_pow_of_addVal hφx, integerNorm_eq_inv_natCard_pow_of_addVal hx]

@[simp]
theorem integerNormedCommRing_padic_norm_eq {p : ℕ} [Fact p.Prime] (x : 𝒪[ℚ_[p]]) :
    integerNorm x = ‖x‖ := by
  rw [integerNorm_eq_normalizedAbsoluteValue]
  have h := congrArg ((↑) : NNReal → ℝ) (Padic.normalizedAbsoluteValue_eq_nnnorm p (x : ℚ_[p]))
  rw [show ((TauCeti.normalizedAbsoluteValue ℚ_[p] (x : ℚ_[p]) : ℚ≥0) : ℝ) =
    (((TauCeti.normalizedAbsoluteValue ℚ_[p] (x : ℚ_[p]) : ℚ≥0) : NNReal) : ℝ) from rfl, h]
  rfl

theorem isRestricted_integerNorm_iff_cofinite_not_dvd {π : 𝒪[L]} (hπ : Irreducible π)
    {σ : Type*} (f : MvPowerSeries σ 𝒪[L]) :
    @MvPowerSeries.IsRestricted 𝒪[L] (integerNormedCommRing L).toNormedRing σ (fun _ ↦ (1 : ℝ)) f ↔
      ∀ k : ℕ, {t : σ →₀ ℕ | ¬ π ^ k ∣ MvPowerSeries.coeff t f}.Finite := by
  let _ := integerNormedCommRing L
  rw [MvPowerSeries.isRestricted_one_iff]
  constructor
  · intro hf k
    have hpos : (0 : ℝ) < (Nat.card 𝓀[L] : ℝ)⁻¹ ^ k :=
      pow_pos (inv_natCard_residueField_pos (L := L)) k
    refine (eventually_cofinite.mp (hf.eventually (gt_mem_nhds hpos))).subset fun t ht ↦ ?_
    change ¬ (‖MvPowerSeries.coeff t f‖ < (Nat.card 𝓀[L] : ℝ)⁻¹ ^ k)
    exact fun hlt ↦ ht ((integerNorm_le_inv_natCard_pow_iff_pow_dvd hπ).1 hlt.le)
  · intro h
    refine tendsto_order.mpr ⟨fun b hb ↦ .of_forall fun t ↦ hb.trans_le (norm_nonneg _),
      fun ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_natCard_residueField_lt_one (L := L))
    filter_upwards [(h k).compl_mem_cofinite] with t ht
    exact ((integerNorm_le_inv_natCard_pow_iff_pow_dvd hπ).2 (not_not.mp ht)).trans_lt hk

theorem isRestricted_integerNorm_padic_iff {p : ℕ} [Fact p.Prime] {σ : Type*}
    (c : σ → ℝ) (f : MvPowerSeries σ 𝒪[ℚ_[p]]) :
    @MvPowerSeries.IsRestricted 𝒪[ℚ_[p]] (integerNormedCommRing ℚ_[p]).toNormedRing σ c f ↔
      MvPowerSeries.IsRestricted c f := by
  simp only [MvPowerSeries.IsRestricted]
  refine tendsto_congr fun t ↦ ?_
  change integerNorm (MvPowerSeries.coeff t f) * _ = ‖MvPowerSeries.coeff t f‖ * _
  rw [integerNormedCommRing_padic_norm_eq]

end IntegerNorm

section FiniteTate

open _root_.MvPowerSeries TauCeti.MvPowerSeries

variable {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]

/-- If every scalar in `R` has norm at most `1`, then every unit-radius restricted power series over
`R` has Gauss norm at most `1`. -/
theorem norm_restricted_le_one_of_forall_le_one (hR : ∀ r : R, ‖r‖ ≤ 1) {σ : Type*}
    (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) : ‖f‖ ≤ 1 := by
  refine norm_le_iff.2 fun t ↦ ?_
  simpa using hR (coeff t (f : MvPowerSeries σ R))

variable [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]

/-- Evaluation of unit-radius restricted power series in finitely many arbitrary variables. -/
@[expose]
noncomputable def restrictedEval₂Finite {σ : Type*} [Finite σ] (φ : R →+* S) (a : σ → S)
    (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) (ha : ∀ i, ‖a i‖ ≤ 1) :
    IsRestricted.subring (R := R) (fun _ : σ ↦ 1) →+* S :=
  let _ := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  (restrictedEval₂ φ (a ∘ e.symm) hφ (fun i ↦ ha (e.symm i))).comp
    (IsRestricted.renameAlgEquiv e (fun _ ↦ 1)).toRingHom

section Eval₂Props

variable {σ : Type*} [Finite σ] (φ : R →+* S) (a : σ → S)
  (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) (ha : ∀ i, ‖a i‖ ≤ 1)

@[simp]
theorem restrictedEval₂Finite_algebraMap (r : R) :
    restrictedEval₂Finite φ a hφ ha (algebraMap R _ r) = φ r := by
  let _ := Fintype.ofFinite σ
  simp [restrictedEval₂Finite]

@[simp]
theorem restrictedEval₂Finite_X (i : σ) :
    restrictedEval₂Finite φ a hφ ha ⟨X i, isRestricted_X (fun _ : σ ↦ 1) i⟩ = a i := by
  let _ := Fintype.ofFinite σ
  let e := Fintype.equivFin σ
  change restrictedEval₂ φ (a ∘ e.symm) hφ (fun j ↦ ha (e.symm j))
    (IsRestricted.renameAlgEquiv e (fun _ ↦ 1) ⟨X i, isRestricted_X _ i⟩) = a i
  rw [IsRestricted.renameAlgEquiv_X, restrictedEval₂_X, Function.comp_apply, e.symm_apply_apply]

@[simp]
theorem restrictedEval₂Finite_monomial (t : σ →₀ ℕ) (r : R) :
    restrictedEval₂Finite φ a hφ ha ⟨monomial t r, isRestricted_monomial _ t r⟩ =
      φ r * t.prod fun i k ↦ a i ^ k := by
  rw [mk_monomial_eq_algebraMap_mul_prod, map_mul, map_finsuppProd,
    restrictedEval₂Finite_algebraMap]
  congr 1
  exact Finsupp.prod_congr fun i _ ↦ by rw [map_pow, restrictedEval₂Finite_X]

theorem norm_restrictedEval₂Finite_le (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) :
    ‖restrictedEval₂Finite φ a hφ ha f‖ ≤ ‖f‖ := by
  let _ := Fintype.ofFinite σ
  simpa [restrictedEval₂Finite] using
    (norm_restrictedEval₂_le φ (a ∘ (Fintype.equivFin σ).symm) hφ _ _).trans_eq
      (IsRestricted.norm_renameAlgEquiv (Fintype.equivFin σ) (fun _ ↦ 1) f)

@[continuity]
theorem continuous_restrictedEval₂Finite : Continuous (restrictedEval₂Finite φ a hφ ha) :=
  AddMonoidHomClass.continuous_of_bound (restrictedEval₂Finite φ a hφ ha) 1 fun f ↦ by
    simpa using norm_restrictedEval₂Finite_le φ a hφ ha f

theorem hasSum_restrictedEval₂Finite (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) :
    HasSum (fun t : σ →₀ ℕ ↦ φ (coeff t (f : MvPowerSeries σ R)) * t.prod fun i k ↦ a i ^ k)
      (restrictedEval₂Finite φ a hφ ha f) := by
  let _ := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  have hs := hasSum_restrictedEval₂ φ (a ∘ e.symm) hφ (fun i ↦ ha (e.symm i))
    (IsRestricted.renameAlgEquiv e (fun _ ↦ 1) f)
  rw [← (Finsupp.equivCongrLeft e).hasSum_iff] at hs
  refine hs.congr_fun fun t ↦ ?_
  rw [Function.comp_apply, TauCeti.Huber.weightedEvalTerm_def]
  congr 1
  · rw [Finsupp.equivCongrLeft_apply, IsRestricted.coeff_renameAlgEquiv,
      ← Finsupp.equivMapDomain_trans, Equiv.self_trans_symm, Finsupp.equivMapDomain_refl]
  · rw [← Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Finsupp.equivCongrLeft_apply,
      Finsupp.prod_equivMapDomain]
    exact Finsupp.prod_congr fun i _ ↦ by simp

theorem tsum_restrictedEval₂Finite (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) :
    restrictedEval₂Finite φ a hφ ha f =
      ∑' t : σ →₀ ℕ, φ (coeff t (f : MvPowerSeries σ R)) * t.prod fun i k ↦ a i ^ k :=
  (hasSum_restrictedEval₂Finite φ a hφ ha f).tsum_eq.symm

@[simp]
theorem restrictedEval₂Finite_polynomial (p : MvPolynomial σ R) :
    restrictedEval₂Finite φ a hφ ha (polynomialToRestricted (fun _ : σ ↦ 1) p) =
      MvPolynomial.eval₂ φ a p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hC : polynomialToRestricted (fun _ : σ ↦ 1) (MvPolynomial.C r) = algebraMap R _ r :=
      Subtype.ext (by simp)
    rw [hC, restrictedEval₂Finite_algebraMap, MvPolynomial.eval₂_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : polynomialToRestricted (fun _ : σ ↦ 1) (MvPolynomial.X (R := R) i) =
        ⟨X i, isRestricted_X (fun _ : σ ↦ 1) i⟩ := by
      ext t; simp
    rw [map_mul, map_mul, hX, restrictedEval₂Finite_X, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X, hp]

theorem eq_restrictedEval₂Finite
    (ψ : IsRestricted.subring (R := R) (fun _ : σ ↦ 1) →+* S) (hψ : Continuous ψ)
    (hC : ∀ r, ψ (algebraMap R _ r) = φ r)
    (hX : ∀ i, ψ ⟨X i, isRestricted_X (fun _ : σ ↦ 1) i⟩ = a i) :
    ψ = restrictedEval₂Finite φ a hφ ha := by
  refine DFunLike.coe_injective (hψ.ext_on (dense_closure_monomial dense_univ)
    (continuous_restrictedEval₂Finite φ a hφ ha) fun f hf ↦ ?_)
  induction hf using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨⟨t, r⟩, -, rfl⟩ := h
    dsimp only
    rw [restrictedEval₂Finite_monomial, mk_monomial_eq_algebraMap_mul_prod, map_mul,
      map_finsuppProd]
    simp [hC, hX]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
  | neg _ _ h => simp [h]

end Eval₂Props

section EvalProps

variable [CompleteSpace R] {σ : Type*} [Finite σ] (a : σ → R) (ha : ∀ i, ‖a i‖ ≤ 1)

/-- Evaluation of unit-radius restricted power series over `R` at `a : σ → R` (`‖a i‖ ≤ 1`). -/
@[expose]
noncomputable def restrictedEvalFinite : IsRestricted.subring (R := R) (fun _ : σ ↦ 1) →ₐ[R] R :=
  { restrictedEval₂Finite (RingHom.id R) a (fun _ ↦ le_rfl) ha with
    commutes' := restrictedEval₂Finite_algebraMap (RingHom.id R) a _ ha }

theorem restrictedEvalFinite_apply (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) :
    restrictedEvalFinite a ha f =
      restrictedEval₂Finite (RingHom.id R) a (fun _ ↦ le_rfl) ha f := rfl

theorem restrictedEvalFinite_algebraMap (r : R) :
    restrictedEvalFinite a ha (algebraMap R _ r) = r :=
  restrictedEval₂Finite_algebraMap (RingHom.id R) a _ ha r

@[simp] theorem restrictedEvalFinite_X (i : σ) :
    restrictedEvalFinite a ha ⟨X i, isRestricted_X (fun _ : σ ↦ 1) i⟩ = a i :=
  restrictedEval₂Finite_X (RingHom.id R) a _ ha i

@[simp] theorem restrictedEvalFinite_monomial (t : σ →₀ ℕ) (r : R) :
    restrictedEvalFinite a ha ⟨monomial t r, isRestricted_monomial _ t r⟩ =
      r * t.prod fun i k ↦ a i ^ k :=
  restrictedEval₂Finite_monomial (RingHom.id R) a _ ha t r

@[simp] theorem restrictedEvalFinite_polynomial (p : MvPolynomial σ R) :
    restrictedEvalFinite a ha (polynomialToRestricted (fun _ : σ ↦ 1) p) =
      MvPolynomial.eval a p :=
  restrictedEval₂Finite_polynomial (RingHom.id R) a _ ha p

theorem norm_restrictedEvalFinite_le (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) :
    ‖restrictedEvalFinite a ha f‖ ≤ ‖f‖ :=
  norm_restrictedEval₂Finite_le (RingHom.id R) a _ ha f

@[continuity] theorem continuous_restrictedEvalFinite : Continuous (restrictedEvalFinite a ha) :=
  continuous_restrictedEval₂Finite (RingHom.id R) a _ ha

theorem hasSum_restrictedEvalFinite (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) :
    HasSum (fun t : σ →₀ ℕ ↦ coeff t (f : MvPowerSeries σ R) * t.prod fun i k ↦ a i ^ k)
      (restrictedEvalFinite a ha f) :=
  hasSum_restrictedEval₂Finite (RingHom.id R) a _ ha f

theorem tsum_restrictedEvalFinite (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) :
    restrictedEvalFinite a ha f =
      ∑' t : σ →₀ ℕ, coeff t (f : MvPowerSeries σ R) * t.prod fun i k ↦ a i ^ k :=
  (hasSum_restrictedEvalFinite a ha f).tsum_eq.symm

theorem eq_restrictedEvalFinite
    (ψ : IsRestricted.subring (R := R) (fun _ : σ ↦ 1) →ₐ[R] R) (hψ : Continuous ψ)
    (hX : ∀ i, ψ ⟨X i, isRestricted_X (fun _ : σ ↦ 1) i⟩ = a i) :
    ψ = restrictedEvalFinite a ha :=
  AlgHom.toRingHom_injective <| eq_restrictedEval₂Finite (RingHom.id R) a _ ha ψ.toRingHom hψ
    ψ.commutes hX

end EvalProps

section SubstProps

variable [CompleteSpace R]

/-- Analytic substitution in finitely many arbitrary variables `[Finite σ]`. -/
@[expose] noncomputable def restrictedAnalyticSubstFinite {σ τ : Type*} [Finite σ]
    (g : σ → IsRestricted.subring (R := R) (fun _ : τ ↦ 1)) (hg : ∀ i, ‖g i‖ ≤ 1) :
    IsRestricted.subring (R := R) (fun _ : σ ↦ 1) →ₐ[R]
      IsRestricted.subring (R := R) (fun _ : τ ↦ 1) :=
  { restrictedEval₂Finite (algebraMap R _) g
      (fun a ↦ (norm_algebraMap_isRestrictedSubring a).le) hg with
    commutes' := restrictedEval₂Finite_algebraMap _ g _ hg }

variable {σ τ : Type*} [Finite σ]
  (g : σ → IsRestricted.subring (R := R) (fun _ : τ ↦ 1)) (hg : ∀ i, ‖g i‖ ≤ 1)

@[simp] theorem restrictedAnalyticSubstFinite_X (i : σ) :
    restrictedAnalyticSubstFinite g hg ⟨X i, isRestricted_X (fun _ : σ ↦ 1) i⟩ = g i :=
  restrictedEval₂Finite_X _ g _ hg i

theorem restrictedAnalyticSubstFinite_algebraMap (r : R) :
    restrictedAnalyticSubstFinite g hg (algebraMap R _ r) = algebraMap R _ r :=
  AlgHom.commutes _ r

@[simp] theorem restrictedAnalyticSubstFinite_monomial (t : σ →₀ ℕ) (r : R) :
    restrictedAnalyticSubstFinite g hg ⟨monomial t r, isRestricted_monomial _ t r⟩ =
      algebraMap R _ r * t.prod fun i k ↦ g i ^ k :=
  restrictedEval₂Finite_monomial _ g _ hg t r

@[simp] theorem restrictedAnalyticSubstFinite_polynomial (p : MvPolynomial σ R) :
    restrictedAnalyticSubstFinite g hg (polynomialToRestricted (fun _ : σ ↦ 1) p) =
      MvPolynomial.aeval g p := by
  change restrictedEval₂Finite (algebraMap R _) g _ hg (polynomialToRestricted _ p) = _
  rw [restrictedEval₂Finite_polynomial, MvPolynomial.aeval_def]

theorem norm_restrictedAnalyticSubstFinite_le
    (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) :
    ‖restrictedAnalyticSubstFinite g hg f‖ ≤ ‖f‖ :=
  norm_restrictedEval₂Finite_le _ g _ hg f

@[continuity]
theorem continuous_restrictedAnalyticSubstFinite :
    Continuous (restrictedAnalyticSubstFinite g hg) :=
  continuous_restrictedEval₂Finite _ g _ hg

theorem eq_restrictedAnalyticSubstFinite
    (ψ : IsRestricted.subring (R := R) (fun _ : σ ↦ 1) →ₐ[R]
      IsRestricted.subring (R := R) (fun _ : τ ↦ 1))
    (hψ : Continuous ψ) (hX : ∀ i, ψ ⟨X i, isRestricted_X (fun _ : σ ↦ 1) i⟩ = g i) :
    ψ = restrictedAnalyticSubstFinite g hg :=
  AlgHom.toRingHom_injective <| eq_restrictedEval₂Finite _ g _ hg ψ.toRingHom hψ ψ.commutes hX

theorem hasSum_restrictedAnalyticSubstFinite
    (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) :
    HasSum (fun t : σ →₀ ℕ ↦
        algebraMap R _ (coeff t (f : MvPowerSeries σ R)) * t.prod fun i k ↦ g i ^ k)
      (restrictedAnalyticSubstFinite g hg f) :=
  hasSum_restrictedEval₂Finite _ g _ hg f

theorem hasSum_coeff_restrictedAnalyticSubstFinite
    (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) (e : τ →₀ ℕ) :
    HasSum (fun t : σ →₀ ℕ ↦ coeff t (f : MvPowerSeries σ R) *
        coeff e (t.prod fun i k ↦ (g i : MvPowerSeries τ R) ^ k))
      (coeff e (restrictedAnalyticSubstFinite g hg f : MvPowerSeries τ R)) := by
  have hm := (hasSum_restrictedAnalyticSubstFinite g hg f).map
    ((coeff e).toAddMonoidHom.comp
      (IsRestricted.subring (R := R) (fun _ : τ ↦ 1)).subtype.toAddMonoidHom)
    (continuous_coeff_isRestrictedSubring (R := R) (c := fun _ : τ ↦ 1) e)
  refine hm.congr_fun fun t ↦ ?_
  change _ = coeff e ((↑(algebraMap R (IsRestricted.subring (R := R) (fun _ : τ ↦ 1))
      (coeff t (f : MvPowerSeries σ R))) : MvPowerSeries τ R) *
      (↑(t.prod fun i k ↦ g i ^ k) : MvPowerSeries τ R))
  rw [coe_algebraMap_isRestrictedSubring, coeff_C_mul]
  congr 2
  rw [show (↑(t.prod fun i k ↦ g i ^ k) : MvPowerSeries τ R) =
      (IsRestricted.subring (R := R) (fun _ : τ ↦ 1)).subtype (t.prod fun i k ↦ g i ^ k) from rfl,
    map_finsuppProd]
  rfl

theorem coeff_restrictedAnalyticSubstFinite
    (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) (e : τ →₀ ℕ) :
    coeff e (restrictedAnalyticSubstFinite g hg f : MvPowerSeries τ R) =
      ∑' t : σ →₀ ℕ, coeff t (f : MvPowerSeries σ R) *
        coeff e (t.prod fun i k ↦ (g i : MvPowerSeries τ R) ^ k) :=
  (hasSum_coeff_restrictedAnalyticSubstFinite g hg f e).tsum_eq.symm

@[simp]
theorem restrictedAnalyticSubstFinite_zero_apply
    (hh : ∀ i, ‖(0 : σ → IsRestricted.subring (R := R) (fun _ : τ ↦ 1)) i‖ ≤ 1)
    (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) :
    restrictedAnalyticSubstFinite 0 hh f =
      algebraMap R _ (constantCoeff (f : MvPowerSeries σ R)) := by
  classical
  refine Subtype.ext ?_
  ext e
  rw [coeff_restrictedAnalyticSubstFinite]
  simp only [Pi.zero_apply, ZeroMemClass.coe_zero]
  have hterm (t : σ →₀ ℕ) :
      coeff t (f : MvPowerSeries σ R) * coeff e (t.prod fun i k ↦ (0 : MvPowerSeries τ R) ^ k) =
        if t = 0 ∧ e = 0 then constantCoeff (f : MvPowerSeries σ R) else 0 := by
    by_cases ht : t = 0
    · subst ht
      simp only [Finsupp.prod_zero_index, coeff_zero_eq_constantCoeff_apply, true_and]
      by_cases he : e = 0
      · subst he; simp [coeff_zero_eq_constantCoeff_apply]
      · rw [MvPowerSeries.coeff_one, ite_eq_right he, mul_zero, ite_eq_right he]
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 ht
      have hprod : (t.prod fun j k ↦ (0 : MvPowerSeries τ R) ^ k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) (zero_pow hi)
      rw [hprod, map_zero, mul_zero, ite_eq_right fun h ↦ ht h.1]
  simp_rw [hterm]
  by_cases he : e = 0
  · subst he; simp [tsum_ite_eq]
  · simp_rw [ite_eq_right fun h : _ ∧ e = 0 ↦ he h.2]
    rw [coe_algebraMap_isRestrictedSubring, coeff_C, ite_eq_right he, tsum_zero]

@[simp]
theorem restrictedAnalyticSubstFinite_self [NormOneClass R] :
    restrictedAnalyticSubstFinite
        (fun i : σ ↦ ⟨X i, isRestricted_X (fun _ : σ ↦ 1) i⟩)
        (fun i ↦ (norm_X i).le) = AlgHom.id R _ :=
  (eq_restrictedAnalyticSubstFinite _ _ (AlgHom.id R _) continuous_id fun _ ↦ rfl).symm

theorem restrictedAnalyticSubstFinite_comp {υ : Type*} [Finite τ]
    (h : τ → IsRestricted.subring (R := R) (fun _ : υ ↦ 1)) (hh : ∀ j, ‖h j‖ ≤ 1) :
    (restrictedAnalyticSubstFinite h hh).comp (restrictedAnalyticSubstFinite g hg) =
      restrictedAnalyticSubstFinite (fun i ↦ restrictedAnalyticSubstFinite h hh (g i))
        (fun i ↦ (norm_restrictedAnalyticSubstFinite_le h hh (g i)).trans (hg i)) :=
  eq_restrictedAnalyticSubstFinite _ _ _
    ((continuous_restrictedAnalyticSubstFinite h hh).comp
      (continuous_restrictedAnalyticSubstFinite g hg))
    fun i ↦ by simp

@[simp]
theorem restrictedAnalyticSubstFinite_restrictedAnalyticSubstFinite {υ : Type*} [Finite τ]
    (h : τ → IsRestricted.subring (R := R) (fun _ : υ ↦ 1)) (hh : ∀ j, ‖h j‖ ≤ 1)
    (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) :
    restrictedAnalyticSubstFinite h hh (restrictedAnalyticSubstFinite g hg f) =
      restrictedAnalyticSubstFinite (fun i ↦ restrictedAnalyticSubstFinite h hh (g i))
        (fun i ↦ (norm_restrictedAnalyticSubstFinite_le h hh (g i)).trans (hg i)) f :=
  DFunLike.congr_fun (restrictedAnalyticSubstFinite_comp g hg h hh) f

@[simp]
theorem restrictedEval₂Finite_restrictedAnalyticSubstFinite [Finite τ]
    (φ : R →+* S) (b : τ → S) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) (hb : ∀ j, ‖b j‖ ≤ 1)
    (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) :
    restrictedEval₂Finite φ b hφ hb (restrictedAnalyticSubstFinite g hg f) =
      restrictedEval₂Finite φ (fun i ↦ restrictedEval₂Finite φ b hφ hb (g i)) hφ
        (fun i ↦ (norm_restrictedEval₂Finite_le φ b hφ hb (g i)).trans (hg i)) f := by
  have h := eq_restrictedEval₂Finite φ (fun i ↦ restrictedEval₂Finite φ b hφ hb (g i)) hφ
    (fun i ↦ (norm_restrictedEval₂Finite_le φ b hφ hb (g i)).trans (hg i))
    ((restrictedEval₂Finite φ b hφ hb).comp (restrictedAnalyticSubstFinite g hg).toRingHom)
    ((continuous_restrictedEval₂Finite φ b hφ hb).comp
      (continuous_restrictedAnalyticSubstFinite g hg))
    (fun a ↦ by simp) fun i ↦ by simp
  exact DFunLike.congr_fun h f

@[simp]
theorem restrictedEvalFinite_restrictedAnalyticSubstFinite [Finite τ]
    (b : τ → R) (hb : ∀ j, ‖b j‖ ≤ 1)
    (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) :
    restrictedEvalFinite b hb (restrictedAnalyticSubstFinite g hg f) =
      restrictedEvalFinite (fun i ↦ restrictedEvalFinite b hb (g i))
        (fun i ↦ (norm_restrictedEvalFinite_le b hb (g i)).trans (hg i)) f :=
  restrictedEval₂Finite_restrictedAnalyticSubstFinite g hg (RingHom.id R) b (fun _ ↦ le_rfl) hb f

end SubstProps

section TranslateProps

variable [CompleteSpace R] [NormOneClass R] {σ : Type*} [Finite σ]

/-- Finite-index translation `X i ↦ X i + c i` on unit-radius restricted series. -/
@[expose]
noncomputable def restrictedTranslateFinite (c : σ → R) (hc : ∀ i, ‖c i‖ ≤ 1) :
    IsRestricted.subring (R := R) (fun _ : σ ↦ 1) →ₐ[R]
      IsRestricted.subring (R := R) (fun _ : σ ↦ 1) :=
  restrictedAnalyticSubstFinite
    (fun i ↦ (⟨X i, isRestricted_X (fun _ : σ ↦ 1) i⟩ :
      IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) + algebraMap R _ (c i))
    fun i ↦ (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (norm_X i).le ((norm_algebraMap_isRestrictedSubring (c i)).le.trans (hc i)))

@[simp]
theorem restrictedTranslateFinite_X (c : σ → R) (hc : ∀ i, ‖c i‖ ≤ 1) (i : σ) :
    restrictedTranslateFinite c hc ⟨X i, isRestricted_X (fun _ : σ ↦ 1) i⟩ =
      ⟨X i, isRestricted_X (fun _ : σ ↦ 1) i⟩ + algebraMap R _ (c i) :=
  restrictedAnalyticSubstFinite_X _ _ i

theorem norm_restrictedTranslateFinite_le (c : σ → R) (hc : ∀ i, ‖c i‖ ≤ 1)
    (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) :
    ‖restrictedTranslateFinite c hc f‖ ≤ ‖f‖ :=
  norm_restrictedAnalyticSubstFinite_le _ _ f

@[continuity]
theorem continuous_restrictedTranslateFinite (c : σ → R) (hc : ∀ i, ‖c i‖ ≤ 1) :
    Continuous (restrictedTranslateFinite c hc) :=
  continuous_restrictedAnalyticSubstFinite _ _

@[simp]
theorem restrictedTranslateFinite_zero :
    restrictedTranslateFinite (R := R) (0 : σ → R) (fun _ ↦ by simp) = AlgHom.id R _ :=
  (eq_restrictedAnalyticSubstFinite _ _ (AlgHom.id R _) continuous_id fun _ ↦ by simp).symm

theorem restrictedTranslateFinite_comp (a b : σ → R) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    (restrictedTranslateFinite b hb).comp (restrictedTranslateFinite a ha) =
      restrictedTranslateFinite (a + b)
        (fun i ↦ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i) (hb i))) :=
  eq_restrictedAnalyticSubstFinite _ _ _
    ((continuous_restrictedTranslateFinite b hb).comp (continuous_restrictedTranslateFinite a ha))
    fun i ↦ by
      simp only [AlgHom.comp_apply, restrictedTranslateFinite_X, map_add, AlgHom.commutes,
        Pi.add_apply]
      abel

/-- Translation as an `R`-algebra automorphism of unit-radius restricted power series. -/
@[expose]
noncomputable def restrictedTranslateFiniteEquiv (c : σ → R) (hc : ∀ i, ‖c i‖ ≤ 1) :
    IsRestricted.subring (R := R) (fun _ : σ ↦ 1) ≃ₐ[R]
      IsRestricted.subring (R := R) (fun _ : σ ↦ 1) :=
  AlgEquiv.ofAlgHom (restrictedTranslateFinite c hc)
    (restrictedTranslateFinite (-c) fun i ↦ by simpa using hc i)
    (by rw [restrictedTranslateFinite_comp]; simp)
    (by rw [restrictedTranslateFinite_comp]; simp)

@[simp]
theorem coe_restrictedTranslateFiniteEquiv (c : σ → R) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ⇑(restrictedTranslateFiniteEquiv c hc) = restrictedTranslateFinite c hc := rfl

@[simp]
theorem restrictedTranslateFiniteEquiv_symm (c : σ → R) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ⇑(restrictedTranslateFiniteEquiv c hc).symm =
      restrictedTranslateFinite (-c) fun i ↦ by simpa using hc i := rfl

@[simp]
theorem norm_restrictedTranslateFinite (c : σ → R) (hc : ∀ i, ‖c i‖ ≤ 1)
    (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) :
    ‖restrictedTranslateFinite c hc f‖ = ‖f‖ := by
  refine le_antisymm (norm_restrictedTranslateFinite_le c hc f) ?_
  calc ‖f‖ = ‖(restrictedTranslateFiniteEquiv c hc).symm
        (restrictedTranslateFiniteEquiv c hc f)‖ := by rw [AlgEquiv.symm_apply_apply]
    _ ≤ ‖restrictedTranslateFinite c hc f‖ := by
        rw [restrictedTranslateFiniteEquiv_symm, coe_restrictedTranslateFiniteEquiv]
        exact norm_restrictedTranslateFinite_le _ _ _

@[simp]
theorem restrictedEvalFinite_restrictedTranslateFinite (b c : σ → R)
    (hb : ∀ i, ‖b i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1)
    (f : IsRestricted.subring (R := R) (fun _ : σ ↦ 1)) :
    restrictedEvalFinite b hb (restrictedTranslateFinite c hc f) =
      restrictedEvalFinite (b + c)
        (fun i ↦ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hb i) (hc i))) f := by
  rw [restrictedTranslateFinite, restrictedEvalFinite_restrictedAnalyticSubstFinite,
    tsum_restrictedEvalFinite, tsum_restrictedEvalFinite]
  refine tsum_congr fun t ↦ ?_
  congr 1
  exact Finsupp.prod_congr fun i _ ↦ by simp

end TranslateProps

end FiniteTate

section RestrictedIntSeriesSection

open _root_.MvPowerSeries TauCeti.MvPowerSeries

variable {σ τ L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

variable (σ L) in
/-- The unit-radius Tate algebra `𝒪[L]⟨X_i : i ∈ σ⟩` as a subring of `MvPowerSeries σ 𝒪[L]`,
carrying diamond-free `CommRing`, `Algebra 𝒪[L]`, `NormedCommRing`, `IsUltrametricDist`,
`NormOneClass`, `NormMulClass`, and `CompleteSpace` instances even when `L = ℚ_[p]`. -/
@[expose]
noncomputable def RestrictedIntSeries : Subring (MvPowerSeries σ 𝒪[L]) :=
  @MvPowerSeries.IsRestricted.subring 𝒪[L] (integerNormedCommRing L).toNormedRing σ
    (integerIsUltrametricDist L) (fun _ ↦ (1 : ℝ))

noncomputable instance : Algebra 𝒪[L] (RestrictedIntSeries σ L) :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  @MvPowerSeries.instAlgebraIsRestrictedSubring σ 𝒪[L] _ _ (fun _ ↦ (1 : ℝ)) 𝒪[L] _ _

noncomputable instance : NormedCommRing (RestrictedIntSeries σ L) :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let ncr : NormedCommRing (IsRestricted.subring (R := 𝒪[L]) (fun _ : σ ↦ (1 : ℝ))) :=
    inferInstance
  { (inferInstance : CommRing (RestrictedIntSeries σ L)) with
    toMetricSpace := ncr.toMetricSpace, norm := ncr.norm,
    dist_eq := ncr.dist_eq, norm_mul_le := ncr.norm_mul_le }

instance : IsUltrametricDist (RestrictedIntSeries σ L) :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  (inferInstance : IsUltrametricDist (IsRestricted.subring (R := 𝒪[L]) (fun _ : σ ↦ (1 : ℝ))))

instance : NormOneClass (RestrictedIntSeries σ L) :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerNormOneClass L
  (inferInstance : NormOneClass (IsRestricted.subring (R := 𝒪[L]) (fun _ : σ ↦ (1 : ℝ))))

instance : NormMulClass (RestrictedIntSeries σ L) :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerNormMulClass L
  (inferInstance : NormMulClass (IsRestricted.subring (R := 𝒪[L]) (fun _ : σ ↦ (1 : ℝ))))

instance : CompleteSpace (RestrictedIntSeries σ L) :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  (inferInstance : CompleteSpace (IsRestricted.subring (R := 𝒪[L]) (fun _ : σ ↦ (1 : ℝ))))

namespace RestrictedIntSeries

@[ext] theorem ext {f g : RestrictedIntSeries σ L} (h : (f : MvPowerSeries σ 𝒪[L]) = g) : f = g :=
  Subtype.ext h

@[simp] theorem val_algebraMap (r : 𝒪[L]) :
    (algebraMap 𝒪[L] (RestrictedIntSeries σ L) r : MvPowerSeries σ 𝒪[L]) = C r := rfl

@[simp] theorem val_smul (r : 𝒪[L]) (f : RestrictedIntSeries σ L) :
    ((r • f : RestrictedIntSeries σ L) : MvPowerSeries σ 𝒪[L]) = r • (f : MvPowerSeries σ 𝒪[L]) :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  coe_smul_isRestrictedSubring r f

/-- The variable `X i` in `RestrictedIntSeries σ L`. -/
@[expose] noncomputable def X (i : σ) : RestrictedIntSeries σ L :=
  ⟨MvPowerSeries.X i, @isRestricted_X 𝒪[L] (integerNormedCommRing L).toNormedRing σ _ i⟩

@[simp] theorem val_X (i : σ) :
    (X (σ := σ) (L := L) i : MvPowerSeries σ 𝒪[L]) = MvPowerSeries.X i := rfl

/-- The monomial `monomial t a` in `RestrictedIntSeries σ L`. -/
@[expose] noncomputable def monomial (t : σ →₀ ℕ) (a : 𝒪[L]) : RestrictedIntSeries σ L :=
  ⟨MvPowerSeries.monomial t a,
    @isRestricted_monomial 𝒪[L] (integerNormedCommRing L).toNormedRing σ _ t a⟩

@[simp] theorem val_monomial (t : σ →₀ ℕ) (a : 𝒪[L]) :
    (monomial (σ := σ) (L := L) t a : MvPowerSeries σ 𝒪[L]) = MvPowerSeries.monomial t a := rfl

/-- The constant-series embedding `𝒪[L] →+* RestrictedIntSeries σ L`. -/
@[expose] noncomputable def C : 𝒪[L] →+* RestrictedIntSeries σ L :=
  algebraMap 𝒪[L] (RestrictedIntSeries σ L)

@[simp] theorem val_C (a : 𝒪[L]) :
    (C (σ := σ) (L := L) a : MvPowerSeries σ 𝒪[L]) = MvPowerSeries.C a := rfl

/-- The inclusion of polynomials `MvPolynomial σ 𝒪[L] →ₐ[𝒪[L]] RestrictedIntSeries σ L`. -/
@[expose] noncomputable def polynomial : MvPolynomial σ 𝒪[L] →ₐ[𝒪[L]] RestrictedIntSeries σ L :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  polynomialToRestricted (σ := σ) (R := 𝒪[L]) (fun _ ↦ 1)

@[simp] theorem val_polynomial (p : MvPolynomial σ 𝒪[L]) :
    (polynomial (σ := σ) (L := L) p : MvPowerSeries σ 𝒪[L]) = p :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  coe_polynomialToRestricted p

@[simp] theorem polynomial_X (i : σ) : polynomial (MvPolynomial.X i) = X (σ := σ) (L := L) i :=
  ext ((val_polynomial _).trans (MvPolynomial.coe_X i))

@[simp] theorem polynomial_monomial (t : σ →₀ ℕ) (a : 𝒪[L]) :
    polynomial (MvPolynomial.monomial t a) = monomial (σ := σ) (L := L) t a :=
  ext ((val_polynomial _).trans (MvPolynomial.coe_monomial t a))

@[simp] theorem norm_X (i : σ) : ‖(X i : RestrictedIntSeries σ L)‖ = 1 :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerNormOneClass L; MvPowerSeries.norm_X (R := 𝒪[L]) (c := fun _ : σ ↦ (1 : ℝ)) i

@[simp] theorem norm_C (a : 𝒪[L]) : ‖(C (σ := σ) a : RestrictedIntSeries σ L)‖ = integerNorm a :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  MvPowerSeries.norm_C (R := 𝒪[L]) (c := fun _ : σ ↦ (1 : ℝ)) a

@[simp] theorem norm_algebraMap (a : 𝒪[L]) :
    ‖algebraMap 𝒪[L] (RestrictedIntSeries σ L) a‖ = integerNorm a := norm_C a

@[simp] theorem norm_monomial (t : σ →₀ ℕ) (a : 𝒪[L]) :
    ‖(monomial t a : RestrictedIntSeries σ L)‖ = integerNorm a := by
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  change ‖(⟨MvPowerSeries.monomial t a, _⟩ :
      IsRestricted.subring (R := 𝒪[L]) (fun _ : σ ↦ (1 : ℝ)))‖ = integerNorm a
  simp [integerNorm_def]

theorem norm_smul_le (a : 𝒪[L]) (f : RestrictedIntSeries σ L) :
    ‖a • f‖ ≤ integerNorm a * ‖f‖ := by
  rw [Algebra.smul_def]
  exact (norm_mul_le _ _).trans_eq (by rw [norm_algebraMap])

end RestrictedIntSeries

theorem mem_restrictedIntSeries_iff (f : MvPowerSeries σ 𝒪[L]) :
    f ∈ RestrictedIntSeries σ L ↔
      Tendsto (fun t : σ →₀ ℕ ↦ integerNorm (coeff t f)) cofinite (𝓝 0) :=
  let _ := integerNormedCommRing L; isRestricted_one_iff

theorem mem_restrictedIntSeries_iff_cofinite_not_dvd {π : 𝒪[L]} (hπ : Irreducible π)
    (f : MvPowerSeries σ 𝒪[L]) :
    f ∈ RestrictedIntSeries σ L ↔ ∀ k : ℕ, {t : σ →₀ ℕ | ¬ π ^ k ∣ coeff t f}.Finite :=
  isRestricted_integerNorm_iff_cofinite_not_dvd hπ f

theorem restrictedIntSeries_padic_eq (p : ℕ) [Fact p.Prime] :
    RestrictedIntSeries σ ℚ_[p] = IsRestricted.subring (R := 𝒪[ℚ_[p]]) (fun _ : σ ↦ (1 : ℝ)) := by
  ext f; exact isRestricted_integerNorm_padic_iff (fun _ : σ ↦ (1 : ℝ)) f

theorem norm_restrictedIntSeries_le_one (f : RestrictedIntSeries σ L) : ‖f‖ ≤ 1 :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  norm_restricted_le_one_of_forall_le_one integerNorm_le_one f

theorem integerNorm_coeff_le_norm_restrictedIntSeries (f : RestrictedIntSeries σ L)
    (t : σ →₀ ℕ) : integerNorm (coeff t (f : MvPowerSeries σ 𝒪[L])) ≤ ‖f‖ :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  norm_coeff_le_norm f t

theorem norm_restrictedIntSeries_le_iff {f : RestrictedIntSeries σ L} {r : ℝ} (hr : 0 ≤ r) :
    ‖f‖ ≤ r ↔ ∀ t : σ →₀ ℕ, integerNorm (coeff t (f : MvPowerSeries σ 𝒪[L])) ≤ r := by
  let _ := hr; let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let ncr : NormedCommRing (IsRestricted.subring (R := 𝒪[L]) (fun _ : σ ↦ (1 : ℝ))) :=
    inferInstance
  change ncr.norm f ≤ r ↔ _
  simpa [integerNorm_def] using
    @MvPowerSeries.norm_le_iff σ 𝒪[L] (integerNormedCommRing L).toNormedRing
      (integerIsUltrametricDist L) (fun _ ↦ 1) (fun _ ↦ ⟨zero_lt_one⟩) f r

theorem norm_restrictedIntSeries_le_iff_pow_dvd_coeff {π : 𝒪[L]} (hπ : Irreducible π)
    (f : RestrictedIntSeries σ L) (k : ℕ) :
    ‖f‖ ≤ (Nat.card 𝓀[L] : ℝ)⁻¹ ^ k ↔ ∀ t : σ →₀ ℕ, π ^ k ∣ coeff t (f : MvPowerSeries σ 𝒪[L]) := by
  rw [norm_restrictedIntSeries_le_iff (pow_nonneg (inv_natCard_residueField_pos (L := L)).le _)]
  exact forall_congr' fun t ↦ integerNorm_le_inv_natCard_pow_iff_pow_dvd hπ

@[continuity]
theorem continuous_coeff_restrictedIntSeries (t : σ →₀ ℕ) :
    Continuous fun f : RestrictedIntSeries σ L ↦ coeff t (f : MvPowerSeries σ 𝒪[L]) := by
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  have h := continuous_coeff_isRestrictedSubring (σ := σ) (R := 𝒪[L]) (c := fun _ ↦ (1 : ℝ)) t
  rwa [integerNormedCommRing_topology_eq L] at h

/-- Evaluation of `RestrictedIntSeries σ L` at any tuple `a : σ → 𝒪[L]` (`[Finite σ]`). -/
@[expose]
noncomputable def evalRestrictedIntSeries [Finite σ] (a : σ → 𝒪[L]) :
    RestrictedIntSeries σ L →ₐ[𝒪[L]] 𝒪[L] :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  restrictedEvalFinite a (fun _ ↦ integerNorm_le_one _)

theorem evalRestrictedIntSeries_algebraMap [Finite σ] (a : σ → 𝒪[L]) (r : 𝒪[L]) :
    evalRestrictedIntSeries a (algebraMap 𝒪[L] _ r) = r :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  restrictedEvalFinite_algebraMap a (fun _ ↦ integerNorm_le_one _) r

@[simp]
theorem evalRestrictedIntSeries_C [Finite σ] (a : σ → 𝒪[L]) (r : 𝒪[L]) :
    evalRestrictedIntSeries a (RestrictedIntSeries.C r) = r :=
  evalRestrictedIntSeries_algebraMap a r

@[simp]
theorem evalRestrictedIntSeries_X [Finite σ] (a : σ → 𝒪[L]) (i : σ) :
    evalRestrictedIntSeries a (RestrictedIntSeries.X i) = a i :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L; restrictedEvalFinite_X a (fun _ ↦ integerNorm_le_one _) i

@[simp]
theorem evalRestrictedIntSeries_monomial [Finite σ] (a : σ → 𝒪[L]) (t : σ →₀ ℕ) (r : 𝒪[L]) :
    evalRestrictedIntSeries a (RestrictedIntSeries.monomial t r) =
      r * t.prod fun i k ↦ a i ^ k :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  restrictedEvalFinite_monomial a (fun _ ↦ integerNorm_le_one _) t r

@[simp]
theorem evalRestrictedIntSeries_polynomial [Finite σ] (a : σ → 𝒪[L]) (p : MvPolynomial σ 𝒪[L]) :
    evalRestrictedIntSeries a (RestrictedIntSeries.polynomial p) = MvPolynomial.eval a p :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  restrictedEvalFinite_polynomial a (fun _ ↦ integerNorm_le_one _) p

theorem integerNorm_evalRestrictedIntSeries_le [Finite σ] (a : σ → 𝒪[L])
    (f : RestrictedIntSeries σ L) : integerNorm (evalRestrictedIntSeries a f) ≤ ‖f‖ :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L; norm_restrictedEvalFinite_le a (fun _ ↦ integerNorm_le_one _) f

theorem hasSum_evalRestrictedIntSeries [Finite σ] (a : σ → 𝒪[L])
    (f : RestrictedIntSeries σ L) :
    HasSum (fun t : σ →₀ ℕ ↦ coeff t (f : MvPowerSeries σ 𝒪[L]) * t.prod fun i k ↦ a i ^ k)
      (evalRestrictedIntSeries a f) := by
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  have h := hasSum_restrictedEvalFinite a (fun _ ↦ integerNorm_le_one _) f
  rwa [integerNormedCommRing_topology_eq L] at h

theorem tsum_evalRestrictedIntSeries [Finite σ] (a : σ → 𝒪[L]) (f : RestrictedIntSeries σ L) :
    evalRestrictedIntSeries a f =
      ∑' t : σ →₀ ℕ, coeff t (f : MvPowerSeries σ 𝒪[L]) * t.prod fun i k ↦ a i ^ k := by
  have : T2Space 𝒪[L] := inferInstance
  exact (hasSum_evalRestrictedIntSeries a f).tsum_eq.symm

@[continuity]
theorem continuous_evalRestrictedIntSeries [Finite σ] (a : σ → 𝒪[L]) :
    Continuous (evalRestrictedIntSeries a) := by
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  have h := continuous_restrictedEvalFinite a (fun _ ↦ integerNorm_le_one _)
  rwa [integerNormedCommRing_topology_eq L] at h

/-- Analytic substitution `RestrictedIntSeries σ L →ₐ[𝒪[L]] RestrictedIntSeries τ L`. -/
@[expose]
noncomputable def substRestrictedIntSeries [Finite σ] (g : σ → RestrictedIntSeries τ L) :
    RestrictedIntSeries σ L →ₐ[𝒪[L]] RestrictedIntSeries τ L :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  restrictedAnalyticSubstFinite g (fun _ ↦ norm_restrictedIntSeries_le_one _)

@[simp] theorem substRestrictedIntSeries_X [Finite σ] (g : σ → RestrictedIntSeries τ L) (i : σ) :
    substRestrictedIntSeries g (RestrictedIntSeries.X i) = g i :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  restrictedAnalyticSubstFinite_X g (fun _ ↦ norm_restrictedIntSeries_le_one _) i

theorem substRestrictedIntSeries_algebraMap [Finite σ]
    (g : σ → RestrictedIntSeries τ L) (r : 𝒪[L]) :
    substRestrictedIntSeries g (algebraMap 𝒪[L] _ r) = algebraMap 𝒪[L] _ r := AlgHom.commutes _ r

@[simp] theorem substRestrictedIntSeries_monomial [Finite σ]
    (g : σ → RestrictedIntSeries τ L) (t : σ →₀ ℕ) (r : 𝒪[L]) :
    substRestrictedIntSeries g (RestrictedIntSeries.monomial t r) =
      algebraMap 𝒪[L] _ r * t.prod fun i k ↦ g i ^ k :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  restrictedAnalyticSubstFinite_monomial g (fun _ ↦ norm_restrictedIntSeries_le_one _) t r

@[simp] theorem substRestrictedIntSeries_polynomial [Finite σ]
    (g : σ → RestrictedIntSeries τ L) (p : MvPolynomial σ 𝒪[L]) :
    substRestrictedIntSeries g (RestrictedIntSeries.polynomial p) = MvPolynomial.aeval g p :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  restrictedAnalyticSubstFinite_polynomial g (fun _ ↦ norm_restrictedIntSeries_le_one _) p

theorem norm_substRestrictedIntSeries_le [Finite σ]
    (g : σ → RestrictedIntSeries τ L) (f : RestrictedIntSeries σ L) :
    ‖substRestrictedIntSeries g f‖ ≤ ‖f‖ :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  norm_restrictedAnalyticSubstFinite_le g (fun _ ↦ norm_restrictedIntSeries_le_one _) f

@[continuity] theorem continuous_substRestrictedIntSeries [Finite σ]
    (g : σ → RestrictedIntSeries τ L) : Continuous (substRestrictedIntSeries g) :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  continuous_restrictedAnalyticSubstFinite g (fun _ ↦ norm_restrictedIntSeries_le_one _)

theorem eq_substRestrictedIntSeries [Finite σ] (g : σ → RestrictedIntSeries τ L)
    (ψ : RestrictedIntSeries σ L →ₐ[𝒪[L]] RestrictedIntSeries τ L) (hψ : Continuous ψ)
    (hX : ∀ i, ψ (RestrictedIntSeries.X i) = g i) : ψ = substRestrictedIntSeries g :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  eq_restrictedAnalyticSubstFinite g (fun _ ↦ norm_restrictedIntSeries_le_one _) ψ hψ hX

theorem hasSum_substRestrictedIntSeries [Finite σ] (g : σ → RestrictedIntSeries τ L)
    (f : RestrictedIntSeries σ L) :
    HasSum (fun t : σ →₀ ℕ ↦
        algebraMap 𝒪[L] _ (coeff t (f : MvPowerSeries σ 𝒪[L])) * t.prod fun i k ↦ g i ^ k)
      (substRestrictedIntSeries g f) :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  hasSum_restrictedAnalyticSubstFinite g (fun _ ↦ norm_restrictedIntSeries_le_one _) f

theorem hasSum_coeff_substRestrictedIntSeries [Finite σ] (g : σ → RestrictedIntSeries τ L)
    (f : RestrictedIntSeries σ L) (e : τ →₀ ℕ) :
    HasSum (fun t : σ →₀ ℕ ↦ coeff t (f : MvPowerSeries σ 𝒪[L]) *
        coeff e (t.prod fun i k ↦ (g i : MvPowerSeries τ 𝒪[L]) ^ k))
      (coeff e (substRestrictedIntSeries g f : MvPowerSeries τ 𝒪[L])) := by
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  have h := hasSum_coeff_restrictedAnalyticSubstFinite g
    (fun _ ↦ norm_restrictedIntSeries_le_one _) f e
  rwa [integerNormedCommRing_topology_eq L] at h

theorem coeff_substRestrictedIntSeries [Finite σ] (g : σ → RestrictedIntSeries τ L)
    (f : RestrictedIntSeries σ L) (e : τ →₀ ℕ) :
    coeff e (substRestrictedIntSeries g f : MvPowerSeries τ 𝒪[L]) =
      ∑' t : σ →₀ ℕ, coeff t (f : MvPowerSeries σ 𝒪[L]) *
        coeff e (t.prod fun i k ↦ (g i : MvPowerSeries τ 𝒪[L]) ^ k) :=
  (hasSum_coeff_substRestrictedIntSeries g f e).tsum_eq.symm

@[simp] theorem substRestrictedIntSeries_zero_apply [Finite σ] (f : RestrictedIntSeries σ L) :
    substRestrictedIntSeries (τ := τ) 0 f =
      algebraMap 𝒪[L] _ (constantCoeff (f : MvPowerSeries σ 𝒪[L])) :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L; restrictedAnalyticSubstFinite_zero_apply (fun _ ↦ by simp) f

@[simp] theorem substRestrictedIntSeries_self [Finite σ] :
    substRestrictedIntSeries (fun i : σ ↦ RestrictedIntSeries.X (L := L) i) =
      AlgHom.id 𝒪[L] _ :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  let _ := integerNormOneClass L; restrictedAnalyticSubstFinite_self

theorem substRestrictedIntSeries_comp {υ : Type*} [Finite σ] [Finite τ]
    (g : σ → RestrictedIntSeries τ L) (h : τ → RestrictedIntSeries υ L) :
    (substRestrictedIntSeries h).comp (substRestrictedIntSeries g) =
      substRestrictedIntSeries (fun i ↦ substRestrictedIntSeries h (g i)) :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  restrictedAnalyticSubstFinite_comp g (fun _ ↦ norm_restrictedIntSeries_le_one _) h
    (fun _ ↦ norm_restrictedIntSeries_le_one _)

@[simp] theorem substRestrictedIntSeries_substRestrictedIntSeries {υ : Type*} [Finite σ] [Finite τ]
    (g : σ → RestrictedIntSeries τ L) (h : τ → RestrictedIntSeries υ L)
    (f : RestrictedIntSeries σ L) :
    substRestrictedIntSeries h (substRestrictedIntSeries g f) =
      substRestrictedIntSeries (fun i ↦ substRestrictedIntSeries h (g i)) f :=
  DFunLike.congr_fun (substRestrictedIntSeries_comp g h) f

@[simp]
theorem evalRestrictedIntSeries_substRestrictedIntSeries [Finite σ] [Finite τ]
    (b : τ → 𝒪[L]) (g : σ → RestrictedIntSeries τ L) (f : RestrictedIntSeries σ L) :
    evalRestrictedIntSeries b (substRestrictedIntSeries g f) =
      evalRestrictedIntSeries (fun i ↦ evalRestrictedIntSeries b (g i)) f :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L
  restrictedEvalFinite_restrictedAnalyticSubstFinite g (fun _ ↦ norm_restrictedIntSeries_le_one _)
    b (fun _ ↦ integerNorm_le_one _) f

theorem val_substRestrictedIntSeries_eq_subst [Finite σ] (g : σ → RestrictedIntSeries τ L)
    (hsub : MvPowerSeries.HasSubst fun i ↦ (g i : MvPowerSeries τ 𝒪[L]))
    (f : RestrictedIntSeries σ L) :
    (substRestrictedIntSeries g f : MvPowerSeries τ 𝒪[L]) =
      MvPowerSeries.subst (fun i ↦ (g i : MvPowerSeries τ 𝒪[L])) (f : MvPowerSeries σ 𝒪[L]) := by
  refine MvPowerSeries.ext fun e ↦ ?_
  have hf := MvPowerSeries.coeff_subst_finite hsub (f : MvPowerSeries σ 𝒪[L]) e
  simp only [smul_eq_mul] at hf
  rw [coeff_substRestrictedIntSeries, MvPowerSeries.coeff_subst hsub]
  simp only [smul_eq_mul]
  exact tsum_eq_finsum (L := .unconditional (σ →₀ ℕ)) hf

/-- Translation `X i ↦ X i + c i` on `RestrictedIntSeries σ L` (`[Finite σ]`). -/
@[expose] noncomputable def translateRestrictedIntSeries [Finite σ] (c : σ → 𝒪[L]) :
    RestrictedIntSeries σ L →ₐ[𝒪[L]] RestrictedIntSeries σ L :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L; let _ := integerNormOneClass L
  restrictedTranslateFinite c (fun _ ↦ integerNorm_le_one _)

@[simp] theorem translateRestrictedIntSeries_X [Finite σ] (c : σ → 𝒪[L]) (i : σ) :
    translateRestrictedIntSeries c (RestrictedIntSeries.X i) =
      RestrictedIntSeries.X i + algebraMap 𝒪[L] _ (c i) :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L; let _ := integerNormOneClass L
  restrictedTranslateFinite_X c (fun _ ↦ integerNorm_le_one _) i

@[simp] theorem translateRestrictedIntSeries_zero [Finite σ] :
    translateRestrictedIntSeries (σ := σ) (L := L) 0 = AlgHom.id 𝒪[L] _ :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L; let _ := integerNormOneClass L; restrictedTranslateFinite_zero

theorem translateRestrictedIntSeries_comp [Finite σ] (a b : σ → 𝒪[L]) :
    (translateRestrictedIntSeries b).comp (translateRestrictedIntSeries a) =
      translateRestrictedIntSeries (a + b) :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L; let _ := integerNormOneClass L
  restrictedTranslateFinite_comp a b (fun _ ↦ integerNorm_le_one _) (fun _ ↦ integerNorm_le_one _)

/-- Translation as an `𝒪[L]`-algebra automorphism of `RestrictedIntSeries σ L`. -/
@[expose] noncomputable def translateRestrictedIntSeriesEquiv [Finite σ] (c : σ → 𝒪[L]) :
    RestrictedIntSeries σ L ≃ₐ[𝒪[L]] RestrictedIntSeries σ L :=
  AlgEquiv.ofAlgHom (translateRestrictedIntSeries c) (translateRestrictedIntSeries (-c))
    (by rw [translateRestrictedIntSeries_comp]; simp)
    (by rw [translateRestrictedIntSeries_comp]; simp)

@[simp] theorem norm_translateRestrictedIntSeries [Finite σ] (c : σ → 𝒪[L])
    (f : RestrictedIntSeries σ L) : ‖translateRestrictedIntSeries c f‖ = ‖f‖ :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L; let _ := integerNormOneClass L
  norm_restrictedTranslateFinite c (fun _ ↦ integerNorm_le_one _) f

@[simp] theorem evalRestrictedIntSeries_translateRestrictedIntSeries [Finite σ] (b c : σ → 𝒪[L])
    (f : RestrictedIntSeries σ L) :
    evalRestrictedIntSeries b (translateRestrictedIntSeries c f) =
      evalRestrictedIntSeries (b + c) f :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let _ := integerCompleteSpace L; let _ := integerNormOneClass L
  restrictedEvalFinite_restrictedTranslateFinite b c (fun _ ↦ integerNorm_le_one _)
    (fun _ ↦ integerNorm_le_one _) f

/-- Variable renaming `X i ↦ X (e i)` on `RestrictedIntSeries` along `e : σ → τ` (`[Finite σ]`). -/
@[expose] noncomputable def restrictedIntSeriesRename [Finite σ] (e : σ → τ) :
    RestrictedIntSeries σ L →ₐ[𝒪[L]] RestrictedIntSeries τ L :=
  substRestrictedIntSeries (fun i ↦ RestrictedIntSeries.X (e i))

@[simp] theorem restrictedIntSeriesRename_X [Finite σ] (e : σ → τ) (i : σ) :
    restrictedIntSeriesRename (L := L) e (RestrictedIntSeries.X i) =
      RestrictedIntSeries.X (e i) :=
  substRestrictedIntSeries_X _ i

theorem restrictedIntSeriesRename_algebraMap [Finite σ] (e : σ → τ) (r : 𝒪[L]) :
    restrictedIntSeriesRename (L := L) e (algebraMap 𝒪[L] _ r) = algebraMap 𝒪[L] _ r :=
  AlgHom.commutes _ r

@[simp] theorem restrictedIntSeriesRename_monomial [Finite σ] (e : σ → τ) (t : σ →₀ ℕ)
    (r : 𝒪[L]) : restrictedIntSeriesRename (L := L) e (RestrictedIntSeries.monomial t r) =
      RestrictedIntSeries.monomial (t.mapDomain e) r := by
  rw [restrictedIntSeriesRename, substRestrictedIntSeries_monomial]
  apply RestrictedIntSeries.ext
  rw [Subring.coe_mul, RestrictedIntSeries.val_algebraMap,
    show ((t.prod fun i k ↦ RestrictedIntSeries.X (L := L) (e i) ^ k : RestrictedIntSeries τ L) :
      MvPowerSeries τ 𝒪[L]) = (RestrictedIntSeries τ L).subtype
      (t.prod fun i k ↦ RestrictedIntSeries.X (L := L) (e i) ^ k) from rfl,
    map_finsuppProd, RestrictedIntSeries.val_monomial, MvPowerSeries.monomial_eq',
    Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  simp only [map_pow, Subring.coe_subtype, RestrictedIntSeries.val_X]

theorem norm_restrictedIntSeriesRename_le [Finite σ] (e : σ → τ) (f : RestrictedIntSeries σ L) :
    ‖restrictedIntSeriesRename (L := L) e f‖ ≤ ‖f‖ :=
  norm_substRestrictedIntSeries_le _ f

@[continuity] theorem continuous_restrictedIntSeriesRename [Finite σ] (e : σ → τ) :
    Continuous (restrictedIntSeriesRename (L := L) e) :=
  continuous_substRestrictedIntSeries _

theorem val_restrictedIntSeriesRename [Finite σ] (e : σ → τ) (f : RestrictedIntSeries σ L) :
    (restrictedIntSeriesRename (L := L) e f : MvPowerSeries τ 𝒪[L]) =
      MvPowerSeries.rename e (f : MvPowerSeries σ 𝒪[L]) := by
  rw [MvPowerSeries.rename_eq_subst, restrictedIntSeriesRename,
    val_substRestrictedIntSeries_eq_subst _ (MvPowerSeries.HasSubst.X_comp e)]
  rfl

@[simp] theorem evalRestrictedIntSeries_restrictedIntSeriesRename [Finite σ] [Finite τ]
    (e : σ → τ) (a : τ → 𝒪[L]) (f : RestrictedIntSeries σ L) :
    evalRestrictedIntSeries a (restrictedIntSeriesRename (L := L) e f) =
      evalRestrictedIntSeries (a ∘ e) f := by
  rw [restrictedIntSeriesRename, evalRestrictedIntSeries_substRestrictedIntSeries]
  exact congr_arg (fun h ↦ evalRestrictedIntSeries h f) (funext fun i ↦ by simp)

/-- Coefficientwise application of a ring automorphism `φ : 𝒪[L] ≃+* 𝒪[L]` on
`RestrictedIntSeries σ L`, which is an isometry. -/
@[expose] noncomputable def restrictedIntSeriesMap (φ : 𝒪[L] ≃+* 𝒪[L]) :
    RestrictedIntSeries σ L ≃+* RestrictedIntSeries σ L :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  let eqv : IsRestricted.subring (R := 𝒪[L]) (fun _ : σ ↦ (1 : ℝ)) ≃+*
      IsRestricted.subring (R := 𝒪[L]) (fun _ : σ ↦ (1 : ℝ)) :=
    RingEquiv.ofRingHom
      (restrictedMap (c := fun _ : σ ↦ 1) (φ : 𝒪[L] →+* 𝒪[L]) (C := 1) fun x ↦ by
        change integerNorm (φ x) ≤ 1 * integerNorm x; rw [one_mul, integerNorm_ringEquiv_eq])
      (restrictedMap (c := fun _ : σ ↦ 1) (φ.symm : 𝒪[L] →+* 𝒪[L]) (C := 1) fun x ↦ by
        change integerNorm (φ.symm x) ≤ 1 * integerNorm x; rw [one_mul, integerNorm_ringEquiv_eq])
      (RingHom.ext fun f ↦ Subtype.ext <| MvPowerSeries.ext fun t ↦ by
        simp [RingHom.comp_apply])
      (RingHom.ext fun f ↦ Subtype.ext <| MvPowerSeries.ext fun t ↦ by
        simp [RingHom.comp_apply])
  { toFun := eqv, invFun := eqv.symm, left_inv := eqv.left_inv, right_inv := eqv.right_inv,
    map_mul' := eqv.map_mul, map_add' := eqv.map_add }

@[simp]
theorem val_restrictedIntSeriesMap (φ : 𝒪[L] ≃+* 𝒪[L]) (f : RestrictedIntSeries σ L) :
    (restrictedIntSeriesMap φ f : MvPowerSeries σ 𝒪[L]) =
      MvPowerSeries.map (φ : 𝒪[L] →+* 𝒪[L]) (f : MvPowerSeries σ 𝒪[L]) :=
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  coe_restrictedMap _ _ f

theorem coeff_restrictedIntSeriesMap (φ : 𝒪[L] ≃+* 𝒪[L]) (f : RestrictedIntSeries σ L)
    (t : σ →₀ ℕ) :
    coeff t (restrictedIntSeriesMap φ f : MvPowerSeries σ 𝒪[L]) =
      φ (coeff t (f : MvPowerSeries σ 𝒪[L])) := by
  rw [val_restrictedIntSeriesMap, MvPowerSeries.coeff_map]; rfl

@[simp]
theorem restrictedIntSeriesMap_X (φ : 𝒪[L] ≃+* 𝒪[L]) (i : σ) :
    restrictedIntSeriesMap φ (RestrictedIntSeries.X i) = RestrictedIntSeries.X i := by
  classical
  ext t
  rw [coeff_restrictedIntSeriesMap, RestrictedIntSeries.val_X, MvPowerSeries.coeff_X]
  split_ifs <;> simp

@[simp]
theorem restrictedIntSeriesMap_C (φ : 𝒪[L] ≃+* 𝒪[L]) (a : 𝒪[L]) :
    restrictedIntSeriesMap φ (RestrictedIntSeries.C (σ := σ) a) =
      RestrictedIntSeries.C (σ := σ) (φ a) := by
  classical
  ext t
  rw [coeff_restrictedIntSeriesMap, RestrictedIntSeries.val_C, RestrictedIntSeries.val_C,
    MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
  split_ifs <;> simp

@[simp]
theorem norm_restrictedIntSeriesMap (φ : 𝒪[L] ≃+* 𝒪[L]) (f : RestrictedIntSeries σ L) :
    ‖restrictedIntSeriesMap φ f‖ = ‖f‖ := by
  let _ := integerNormedCommRing L; let _ := integerIsUltrametricDist L
  change ‖restrictedMap (c := fun _ : σ ↦ 1) (φ : 𝒪[L] →+* 𝒪[L]) _ f‖ = ‖f‖
  exact norm_restrictedMap _ _ (integerNorm_ringEquiv_eq φ) f

theorem evalRestrictedIntSeries_restrictedIntSeriesMap [Finite σ]
    (φ : 𝒪[L] ≃+* 𝒪[L]) (a : σ → 𝒪[L]) (f : RestrictedIntSeries σ L) :
    φ (evalRestrictedIntSeries a f) =
      evalRestrictedIntSeries (φ ∘ a) (restrictedIntSeriesMap φ f) := by
  have hφc : @Continuous 𝒪[L] 𝒪[L] (integerNormedCommRing L).toUniformSpace.toTopologicalSpace
      (integerNormedCommRing L).toUniformSpace.toTopologicalSpace φ := by
    let _ := integerNormedCommRing L
    exact AddMonoidHomClass.continuous_of_bound (φ : 𝒪[L] →+* 𝒪[L]) 1 fun x ↦ by
      change integerNorm (φ x) ≤ 1 * integerNorm x
      rw [one_mul, integerNorm_ringEquiv_eq]
  rw [integerNormedCommRing_topology_eq L] at hφc
  have hs := (hasSum_evalRestrictedIntSeries a f).map (φ : 𝒪[L] →+* 𝒪[L]) hφc
  have hs' := hasSum_evalRestrictedIntSeries (φ ∘ a) (restrictedIntSeriesMap φ f)
  have hfun : (fun t : σ →₀ ℕ ↦
        φ (coeff t (f : MvPowerSeries σ 𝒪[L]) * t.prod fun i k ↦ a i ^ k)) =
      (fun t : σ →₀ ℕ ↦
        coeff t (restrictedIntSeriesMap φ f : MvPowerSeries σ 𝒪[L]) *
          t.prod fun i k ↦ (φ ∘ a) i ^ k) := by
    funext t; simp [map_finsuppProd]
  change HasSum (fun t ↦ φ (coeff t (f : MvPowerSeries σ 𝒪[L]) * t.prod fun i k ↦ a i ^ k)) _
    at hs
  rw [hfun] at hs
  exact hs.unique hs'

/-- Any sequence in `RestrictedIntSeries σ L` whose norms tend to `0` is summable. -/
theorem summable_restrictedIntSeries_of_tendsto_norm {H : ℕ → RestrictedIntSeries σ L}
    (hH : Tendsto (fun k ↦ ‖H k‖) atTop (𝓝 0)) : Summable H := by
  have hnonarch : NonarchimedeanAddGroup (RestrictedIntSeries σ L) :=
    { toIsTopologicalAddGroup := inferInstance
      is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_zero_iff_norm_tendsto_zero.2 hH

/-- If all coefficients of `H k` are divisible by `π ^ (u k)` with `u k → ∞`, then `H` is
summable in `RestrictedIntSeries σ L`. -/
theorem summable_restrictedIntSeries_of_tendsto_pow_dvd {π : 𝒪[L]} (hπ : Irreducible π)
    {H : ℕ → RestrictedIntSeries σ L} {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hH : ∀ k t, π ^ u k ∣ coeff t (H k : MvPowerSeries σ 𝒪[L])) : Summable H := by
  refine summable_restrictedIntSeries_of_tendsto_norm ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ (norm_restrictedIntSeries_le_iff_pow_dvd_coeff hπ (H k) (u k)).2 (hH k)) ?_
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_natCard_residueField_pos (L := L)).le
    (inv_natCard_residueField_lt_one (L := L))).comp hu

/-- Ultrametric tail bound for a summable sequence in `RestrictedIntSeries σ L`. -/
theorem norm_tsum_sub_sum_range_le {H : ℕ → RestrictedIntSeries σ L} (hH : Summable H)
    {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ k, N ≤ k → ‖H k‖ ≤ r) :
    ‖∑' k, H k - ∑ k ∈ Finset.range N, H k‖ ≤ r := by
  have hsub : ∑' k, H k - ∑ k ∈ Finset.range N, H k = ∑' m : ℕ, H (m + N) := by
    rw [← hH.sum_add_tsum_nat_add N, add_sub_cancel_left]
  rw [hsub]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hr0
    fun m ↦ hr (m + N) (Nat.le_add_left N m)

/-- Coefficient divisibility tail bound for a summable sequence in `RestrictedIntSeries σ L`. -/
theorem pow_dvd_coeff_tsum_sub_sum_range {π : 𝒪[L]} (hπ : Irreducible π)
    {H : ℕ → RestrictedIntSeries σ L} (hH : Summable H) {N m : ℕ}
    (hdiv : ∀ k, N ≤ k → ∀ t, π ^ m ∣ coeff t (H k : MvPowerSeries σ 𝒪[L])) (t : σ →₀ ℕ) :
    π ^ m ∣ coeff t ((∑' k, H k - ∑ k ∈ Finset.range N, H k : RestrictedIntSeries σ L) :
      MvPowerSeries σ 𝒪[L]) := by
  refine (integerNorm_le_inv_natCard_pow_iff_pow_dvd hπ).1 ?_
  refine (integerNorm_coeff_le_norm_restrictedIntSeries _ t).trans ?_
  refine norm_tsum_sub_sum_range_le hH (pow_nonneg (inv_natCard_residueField_pos (L := L)).le m)
    fun k hk ↦ ?_
  exact (norm_restrictedIntSeries_le_iff_pow_dvd_coeff hπ (H k) m).2 (hdiv k hk)

end RestrictedIntSeriesSection

end Papers.arxiv_2608_19612
